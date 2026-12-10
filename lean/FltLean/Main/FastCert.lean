import FltLean.Main.Certificate
import Mathlib.Algebra.Polynomial.Roots

/-!
# A fast certificate for auxiliary primes

`Certificate.lean` scans every residue mod `q = 2kp+1`.  Here the scan is over `2k` residues only.

* **Primality of `q`** (Pocklington's test, by Fermat's little theorem): if `p` is an odd prime,
  `a^(q-1) ≡ 1 (mod q)`, `gcd(a^(2k) − 1, q) = 1` and `2k ≤ p + 1`, then `q` is prime.
  Reason: for a prime `l ∣ q`, the exponents `e` with `a^e ≡ 1 (mod l)` include `q − 1 = 2kp` and
  `l − 1` but not `2k`, so `p ∣ l − 1`, so `l > p`, so `l² > q`.
* **The `p`-th powers mod `q`** all satisfy `u^(2k) ≡ 1`.  A congruence of degree `2k` to a prime
  modulus has at most `2k` solutions (Lagrange).  So if `r` has `r^(2k) ≡ 1` and
  `r^j ≢ 1` for `0 < j < 2k`, the `p`-th powers are among `1, r, r², …, r^(2k−1)`.
* Sophie Germain's two conditions are then checked on those `2k` residues.
-/

namespace FLTElem

/-- If `x^m = 1` and `x^n = 1` then `x^(gcd m n) = 1`.  Euclid's algorithm on the exponents. -/
lemma pow_gcd_one {M : Type*} [Monoid M] (x : M) :
    ∀ m n : ℕ, x ^ m = 1 → x ^ n = 1 → x ^ Nat.gcd m n = 1 := by
  intro m n
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n hm ih =>
    intro h1 h2
    rw [Nat.gcd_rec]
    refine ih ?_ h1
    have h3 : x ^ n = x ^ (n % m) := by
      conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, h1, one_pow, one_mul]
    rw [← h3]; exact h2

/-- **Pocklington's primality test** in the shape needed here. -/
theorem prime_of_pocklington {p k a : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : 2 * k ≤ p + 1)
    (h1 : (a ^ (2 * k) % (2 * k * p + 1)) ^ p % (2 * k * p + 1) = 1)
    (h2 : Nat.gcd (a ^ (2 * k) - 1) (2 * k * p + 1) = 1) : (2 * k * p + 1).Prime := by
  set q := 2 * k * p + 1 with hq
  have hp0 : 0 < p := hp.pos
  have hkp0 : 0 < k * p := Nat.mul_pos hk hp0
  have hq1 : 1 < q := by rw [hq, mul_assoc]; omega
  by_contra hnp
  set l := q.minFac with hl
  have hlp : l.Prime := Nat.minFac_prime (by omega)
  have hlq : l ∣ q := Nat.minFac_dvd q
  have hsq : l ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have := Fact.mk hlp
  -- a^(2kp) = 1 in ZMod l
  have e1 : ((a : ZMod l) ^ (2 * k)) ^ p = 1 := by
    have h1' : ((a ^ (2 * k) % q) ^ p : ℕ) ≡ 1 [MOD q] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hq1]
    have h1'' : ((a ^ (2 * k)) ^ p : ℕ) ≡ 1 [MOD q] :=
      ((Nat.mod_modEq _ _).pow p).symm.trans h1'
    have h3 : ((a ^ (2 * k)) ^ p : ℕ) ≡ 1 [MOD l] := h1''.of_dvd hlq
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3
    push_cast at this
    exact this
  have ha0 : (a : ZMod l) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), zero_pow hp.ne_zero] at e1
    exact zero_ne_one e1
  have e2 : (a : ZMod l) ^ (l - 1) = 1 := zmod_pow_pred _ ha0
  have e1' : (a : ZMod l) ^ (2 * k * p) = 1 := by rw [pow_mul]; exact e1
  -- p divides l - 1
  have hdvd : p ∣ l - 1 := by
    by_contra hnd
    have hcop : Nat.Coprime p (l - 1) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
    have e3 := pow_gcd_one (a : ZMod l) _ _ e1' e2
    rw [Nat.Coprime.gcd_mul_right_cancel _ hcop] at e3
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left (2 * k) (l - 1)
    have e4 : (a : ZMod l) ^ (2 * k) = 1 := by
      rw [ht, pow_mul, e3, one_pow]
    have hpos : 1 ≤ a ^ (2 * k) := by
      refine Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ?_)
      rintro rfl
      exact ha0 (by simp)
    have h5 : l ∣ a ^ (2 * k) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
      push_cast
      rw [e4]; ring
    have h6 : l ∣ 1 := h2 ▸ Nat.dvd_gcd h5 hlq
    exact hlp.one_lt.ne' (Nat.dvd_one.mp h6)
  have hl1 : 0 < l - 1 := by have := hlp.two_le; omega
  have hle : p ≤ l - 1 := Nat.le_of_dvd hl1 hdvd
  have hl2 : p + 1 ≤ l := by omega
  have h7 : (p + 1) ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left hl2 2) hsq
  have h8 : 2 * k * p ≤ (p + 1) * p := Nat.mul_le_mul_right p hkp
  rw [hq] at h7
  nlinarith

/-- The fast check: `r` has exact order `2k` mod `q`, no `r^j + 1` is a `2k`-th root of one,
and `p` is not one. -/
def fastOK (p k r : ℕ) : Bool :=
  let q := 2 * k * p + 1
  r ^ (2 * k) % q == 1 &&
    (List.range (2 * k)).all (fun j =>
      (j == 0 || !(r ^ j % q == 1)) && !((r ^ j % q + 1) ^ (2 * k) % q == 1)) &&
    !(p ^ (2 * k) % q == 1)

theorem auxPrime_of_fast (p k r : ℕ) (hk : 0 < k) (hq : (2 * k * p + 1).Prime)
    (h : fastOK p k r = true) : AuxPrime p (2 * k * p + 1) := by
  set q := 2 * k * p + 1 with hqdef
  have := Fact.mk hq
  have hq1 : 1 < q := hq.one_lt
  simp only [fastOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨hr, hall⟩, hp⟩ := h
  have hr' : (r : ZMod q) ^ (2 * k) = 1 := (natCast_pow_eq_one_iff hq1 r _).mpr hr
  have hrne : ∀ j, 0 < j → j < 2 * k → (r : ZMod q) ^ j ≠ 1 := by
    intro j hj0 hj h1
    rcases (hall j hj).1 with h | h
    · omega
    · exact h ((natCast_pow_eq_one_iff hq1 r j).mp h1)
  have hr0 : (r : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hr'
    exact zero_ne_one hr'
  -- the powers of r are distinct
  have hinj : Set.InjOn (fun j : ℕ => (r : ZMod q) ^ j) (Finset.range (2 * k) : Set ℕ) := by
    have key : ∀ i j : ℕ, i < j → j < 2 * k → (r : ZMod q) ^ i ≠ (r : ZMod q) ^ j := by
      intro i j hij hj heq
      have h2 : (r : ZMod q) ^ i * 1 = (r : ZMod q) ^ i * (r : ZMod q) ^ (j - i) := by
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' hij.le]; exact heq
      exact hrne (j - i) (by omega) (by omega) (mul_left_cancel₀ (pow_ne_zero _ hr0) h2).symm
    intro i hi j hj heq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hj heq
    · exact key j i h hi heq.symm
  -- so they are all the solutions of u^(2k) = 1
  have hroots : ∀ u : ZMod q, u ^ (2 * k) = 1 → ∃ j, j < 2 * k ∧ u = (r : ZMod q) ^ j := by
    classical
    intro u hu
    have h2k : 0 < 2 * k := by omega
    set S := (Polynomial.nthRoots (2 * k) (1 : ZMod q)).toFinset with hS
    set I := (Finset.range (2 * k)).image (fun j : ℕ => (r : ZMod q) ^ j) with hI
    have hIS : I ⊆ S := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hS, Multiset.mem_toFinset, Polynomial.mem_nthRoots h2k, ← pow_mul, mul_comm, pow_mul,
        hr', one_pow]
    have hcI : I.card = 2 * k := by
      rw [hI, Finset.card_image_of_injOn hinj, Finset.card_range]
    have hcS : S.card ≤ I.card := by
      rw [hcI]
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots _ _)
    have hEq : I = S := Finset.eq_of_subset_of_card_le hIS hcS
    have huS : u ∈ S := by rw [hS, Multiset.mem_toFinset, Polynomial.mem_nthRoots h2k]; exact hu
    rw [← hEq, hI] at huS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huS
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  have hpow : ∀ a : ZMod q, a ≠ 0 → (a ^ p) ^ (2 * k) = 1 := by
    intro a ha
    rw [← pow_mul, mul_comm p]
    have := zmod_pow_pred _ ha
    simpa [hqdef] using this
  refine ⟨hq, ?_, ?_⟩
  · intro a b ha hb hab
    obtain ⟨j, hj, hj'⟩ := hroots _ (hpow a ha)
    have h3 := (hall j hj).2
    apply h3
    rw [← natCast_pow_eq_one_iff hq1]
    push_cast
    rw [ZMod.natCast_mod, Nat.cast_pow, ← hj', hab]
    exact hpow b hb
  · intro a hap
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_pow (by rintro rfl; simp [hqdef] at hq1)] at hap
      have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hap.symm
      have hp0 : p ≠ 0 := by rintro rfl; simp [hqdef] at hq1
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hdvd
      have : p ≤ k * p := Nat.le_mul_of_pos_left p hk
      have h2 : 2 * k * p = 2 * (k * p) := by ring
      omega
    apply hp
    rw [← natCast_pow_eq_one_iff hq1, ← hap]
    exact hpow a ha

/-! ### A table of certificates and a range cover -/

/-- `b^e mod m` by repeated squaring; `f` bounds the number of binary digits of `e`. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powMod m f (b * b % m) (e / 2)
    else b * powMod m f (b * b % m) (e / 2) % m

lemma powMod_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → powMod m f b e = b ^ e % m
  | 0, b, e, h => by
      have : e = 0 := by simpa using h
      subst this; simp [powMod]
  | f + 1, b, e, h => by
      have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      have ih := powMod_eq m f (b * b % m) (e / 2) hlt
      have hsq : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
      rw [powMod]
      split_ifs with h0 h1
      · subst h0; simp
      · rw [ih, hsq]
        have he : e = 2 * (e / 2) := by omega
        conv_rhs => rw [he, pow_mul, pow_two]
      · rw [ih, hsq, Nat.mul_mod_mod]
        have he : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [he, pow_succ, pow_mul, pow_two, mul_comm]

/-- One row `(p, k, r, a)`: Pocklington witness `a` for `q = 2kp+1`, and `r` of order `2k`. -/
def rowOK (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let p := row.1
  let k := row.2.1
  let r := row.2.2.1
  let a := row.2.2.2
  let q := 2 * k * p + 1
  decide (0 < k) && decide (2 * k ≤ p + 1) && decide (p < 2 ^ 64) &&
    powMod q 64 (a ^ (2 * k) % q) p == 1 &&
    Nat.gcd (a ^ (2 * k) - 1) q == 1 && fastOK p k r

theorem auxPrime_of_row {p k r a : ℕ} (hp : p.Prime) (h : rowOK (p, k, r, a) = true) :
    AuxPrime p (2 * k * p + 1) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hkp⟩, hp64⟩, h1⟩, h2⟩, h3⟩ := h
  rw [powMod_eq _ _ _ _ hp64] at h1
  exact auxPrime_of_fast p k r hk (prime_of_pocklington hp hk hkp h1 h2) h3

/-- `n` has a divisor `d` with `lo ≤ d`, `d < n`, searched upward for `fuel` steps. -/
def hasDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 => (decide (d < n) && n % d == 0) || hasDivFrom n (d + 1) fuel

lemma hasDivFrom_sound (n : ℕ) : ∀ fuel d, 2 ≤ d → hasDivFrom n d fuel = true →
    ∃ e, 2 ≤ e ∧ e < n ∧ e ∣ n
  | 0, d, _, h => by simp [hasDivFrom] at h
  | fuel + 1, d, hd, h => by
      simp only [hasDivFrom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact ⟨d, hd, h1, Nat.dvd_of_mod_eq_zero h2⟩
      · exact hasDivFrom_sound n fuel (d + 1) (by omega) h

/-- `n` is visibly composite: its greatest common divisor with a fixed number `P` is a proper
divisor, or a divisor is found by search.  (`P` is any number; in use, a product of primes.) -/
def compOK (P fuel n : ℕ) : Bool :=
  (decide (1 < Nat.gcd n P) && decide (Nat.gcd n P < n)) || hasDivFrom n 2 fuel

lemma compOK_sound {P fuel n : ℕ} (h : compOK P fuel n = true) : ∃ e, 2 ≤ e ∧ e < n ∧ e ∣ n := by
  simp only [compOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · exact ⟨Nat.gcd n P, h1, h2, Nat.gcd_dvd_left n P⟩
  · exact hasDivFrom_sound n fuel 2 le_rfl h

/-- Every `n` in `[lo, lo + c)` is visibly composite. -/
def allComp (P fuel : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, c + 1 => compOK P fuel lo && allComp P fuel (lo + 1) c

lemma allComp_sound (P fuel : ℕ) : ∀ c lo, allComp P fuel lo c = true →
    ∀ n, lo ≤ n → n < lo + c → compOK P fuel n = true
  | 0, lo, _, n, h1, h2 => by omega
  | c + 1, lo, h, n, h1, h2 => by
      simp only [allComp, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · exact h.1
      · exact allComp_sound P fuel c (lo + 1) h.2 n h3 (by omega)

/-- Walk along an increasing list of exponents: every integer in `[lo, hi)` that is not in the
list is visibly composite. -/
def gapsOK (P fuel hi : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => allComp P fuel lo (hi - lo)
  | lo, p :: t => allComp P fuel lo (p - lo) && gapsOK P fuel hi (p + 1) t

lemma gapsOK_sound (P fuel hi : ℕ) : ∀ (L : List ℕ) (lo : ℕ), gapsOK P fuel hi lo L = true →
    ∀ n, lo ≤ n → n < hi → n ∈ L ∨ compOK P fuel n = true
  | [], lo, h, n, h1, h2 => Or.inr (allComp_sound P fuel _ lo h n h1 (by omega))
  | p :: t, lo, h, n, h1, h2 => by
      simp only [gapsOK, Bool.and_eq_true] at h
      rcases lt_trichotomy n p with h3 | h3 | h3
      · exact Or.inr (allComp_sound P fuel _ lo h.1 n h1 (by omega))
      · exact Or.inl (by rw [h3]; exact List.mem_cons_self)
      · rcases gapsOK_sound P fuel hi t (p + 1) h.2 n h3 h2 with h4 | h4
        · exact Or.inl (List.mem_cons_of_mem _ h4)
        · exact Or.inr h4

/-- **A table certifies a range**: if every row checks and every `n` in `[lo, hi)` is a row
exponent or visibly composite, every prime in `[lo, hi)` has an auxiliary prime. -/
theorem range_sound (T : List (ℕ × ℕ × ℕ × ℕ)) (lo hi P fuel : ℕ)
    (hT : T.all rowOK = true)
    (hc : gapsOK P fuel hi lo (T.map Prod.fst) = true) :
    ∀ p, lo ≤ p → p < hi → p.Prime → ∃ q, AuxPrime p q := by
  intro p hlo hhi hp
  rcases gapsOK_sound P fuel hi _ lo hc p hlo hhi with h1 | h1
  · obtain ⟨⟨p', k, r, a⟩, hmem, hfst⟩ := List.mem_map.mp h1
    simp only at hfst
    subst hfst
    have hrow := (List.all_eq_true.mp hT) _ hmem
    exact ⟨_, auxPrime_of_row hp hrow⟩
  · obtain ⟨e, h2, hlt, hdvd⟩ := compOK_sound h1
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

end FLTElem
