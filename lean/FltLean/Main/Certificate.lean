import FltLean.Main.SophieGermain

/-!
# A kernel-checkable certificate for auxiliary primes

For `q = 2kp+1` prime, every nonzero `p`-th power `u` mod `q` satisfies `u^(2k) = 1`
(Fermat's little theorem).  So it suffices to check
* no `u` has `u^(2k) ≡ 1` and `(u+1)^(2k) ≡ 1 (mod q)`,
* `p^(2k) ≢ 1 (mod q)`.
This is a linear scan over residues, done by balanced binary splitting so the kernel
can evaluate it without deep recursion.
-/

namespace FLTElem

/-- `f` holds on all of `[lo, lo + 2^d)`. -/
def chk (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => chk f d lo && chk f d (lo + 2 ^ d)

lemma chk_sound (f : ℕ → Bool) :
    ∀ d lo, chk f d lo = true → ∀ u, lo ≤ u → u < lo + 2 ^ d → f u = true
  | 0, lo, h, u, h1, h2 => by
      have : u = lo := by simp at h2; omega
      subst this; exact h
  | d + 1, lo, h, u, h1, h2 => by
      simp only [chk, Bool.and_eq_true] at h
      rcases lt_or_ge u (lo + 2 ^ d) with h3 | h3
      · exact chk_sound f d lo h.1 u h1 h3
      · exact chk_sound f d _ h.2 u h3 (by rw [pow_succ] at h2; omega)

def stepOK (n q u : ℕ) : Bool := !(u ^ n % q == 1 && (u + 1) ^ n % q == 1)

/-- The certificate check for exponent `p`, multiplier `k`, with `2kp+1 ≤ 2^d`. -/
def certOK (p k d : ℕ) : Bool :=
  decide (2 * k * p + 1 ≤ 2 ^ d) && chk (stepOK (2 * k) (2 * k * p + 1)) d 0 &&
    !(p ^ (2 * k) % (2 * k * p + 1) == 1)

lemma natCast_pow_eq_one_iff {q : ℕ} (hq : 1 < q) (u n : ℕ) :
    ((u : ZMod q) ^ n = 1) ↔ u ^ n % q = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a := 1) hq]

theorem auxPrime_of_cert' (p k d q : ℕ) (hqe : q = 2 * k * p + 1) (hq : q.Prime)
    (h : certOK p k d = true) : AuxPrime p q := by
  subst hqe
  set q := 2 * k * p + 1 with hqdef
  have := Fact.mk hq
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] at h
  obtain ⟨⟨hd, hchk⟩, hp⟩ := h
  have hq1 : 1 < q := hq.one_lt
  have hpow : ∀ a : ZMod q, a ≠ 0 → (a ^ p) ^ (2 * k) = 1 := by
    intro a ha
    rw [← pow_mul, mul_comm p]
    have := zmod_pow_pred _ ha
    simpa [hqdef] using this
  refine ⟨hq, ?_, ?_⟩
  · intro a b ha hb hab
    have hu := chk_sound _ d 0 hchk (a ^ p).val (Nat.zero_le _)
      (by have := ZMod.val_lt (a ^ p); omega)
    have e1 : (((a ^ p).val : ℕ) : ZMod q) = a ^ p := ZMod.natCast_zmod_val _
    have c1 : (a ^ p).val ^ (2 * k) % q = 1 := by
      rw [← natCast_pow_eq_one_iff hq1, e1]; exact hpow a ha
    have c2 : ((a ^ p).val + 1) ^ (2 * k) % q = 1 := by
      rw [← natCast_pow_eq_one_iff hq1]
      push_cast
      rw [e1, hab]; exact hpow b hb
    simp only [stepOK, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hu
    rcases hu with h | h
    · exact h c1
    · exact h c2
  · intro a hap
    have ha : a ≠ 0 := by
      rintro rfl
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp [hqdef] at hq1
      rw [zero_pow hp0] at hap
      have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hap.symm
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hdvd
      have hk : k ≠ 0 := by
        rintro rfl
        simp [hqdef] at hq1
      have : p ≤ k * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hk)
      have h2 : 2 * k * p = 2 * (k * p) := by ring
      omega
    apply hp
    rw [← natCast_pow_eq_one_iff hq1, ← hap]
    exact hpow a ha

theorem auxPrime_of_cert (p k d : ℕ) (hq : (2 * k * p + 1).Prime)
    (h : certOK p k d = true) : AuxPrime p (2 * k * p + 1) :=
  auxPrime_of_cert' p k d _ rfl hq h

/-! ### Covering all primes below a bound, without calling a primality test -/

/-- `n` has a divisor `d` with `2 ≤ d ≤ f` and `d < n`. -/
def hasSmallDiv (n : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => (decide (2 ≤ f + 1) && decide (f + 1 < n) && n % (f + 1) == 0) || hasSmallDiv n f

lemma hasSmallDiv_sound (n : ℕ) : ∀ f, hasSmallDiv n f = true → ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n
  | 0, h => by simp [hasSmallDiv] at h
  | f + 1, h => by
      simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
      · exact ⟨f + 1, h1, h2, Nat.dvd_of_mod_eq_zero h3⟩
      · exact hasSmallDiv_sound n f h

/-- `n` is not a prime below `B`, or is `2`, or is in the list `L`. -/
def coverOK (L : List ℕ) (B fuel n : ℕ) : Bool :=
  decide (n < 2) || n == 2 || decide (B ≤ n) || L.contains n || hasSmallDiv n fuel

theorem cover_sound (L : List ℕ) (B fuel d : ℕ) (hB : B ≤ 2 ^ d)
    (h : chk (coverOK L B fuel) d 0 = true) :
    ∀ p < B, p.Prime → p = 2 ∨ p ∈ L := by
  intro p hpB hp
  have := chk_sound _ d 0 h p (Nat.zero_le _) (by omega)
  simp only [coverOK, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at this
  rcases this with (((h1 | h1) | h1) | h1) | h1
  · have := hp.two_le; omega
  · exact Or.inl h1
  · omega
  · exact Or.inr h1
  · obtain ⟨d', h2, hlt, hdvd⟩ := hasSmallDiv_sound p fuel h1
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

end FLTElem
