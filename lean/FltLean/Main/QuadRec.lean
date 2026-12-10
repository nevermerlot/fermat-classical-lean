import FltLean.Main.GaussLemma
import FltLean.Main.Terjanian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

/-!
# The law of quadratic reciprocity, by hand, and Terjanian's theorem without hypotheses

Built in the main track from remainders and counting only.

* `leg p a` : Legendre's symbol, defined by Euler's formula: `0` if `p ∣ a`, `1` if
  `a^((p-1)/2)` leaves remainder `1` on division by `p`, and `-1` otherwise.
* `leg_recip` : **quadratic reciprocity** for odd primes `p ≠ q`,
  `leg p q * leg q p = (-1)^((p-1)/2 · (q-1)/2)`, from the lemmas of Gauss and Eisenstein
  (`GaussLemma.lean`).
* `jac a n` : Jacobi's symbol, the product of `leg q a` over the prime factors `q` of `n`.
* `jac_recip` : reciprocity for odd `m, n`.
* `jac_isQRSymbol` : `jac` obeys the eight laws that `Terjanian.lean` asks for.
* `terjanian` : for every odd prime `p`, `x^(2p) + y^(2p) = z^(2p)` forces `2p ∣ x` or `2p ∣ y`.
-/

namespace FLTElem.QR

open Finset

/-- Legendre's symbol, by Euler's formula. -/
def leg (p : ℕ) (a : ℤ) : ℤ :=
  if (a : ZMod p) = 0 then 0 else if (a : ZMod p) ^ (p / 2) = 1 then 1 else -1

lemma leg_congr {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) : leg p a = leg p b := by
  unfold leg
  rw [h]

/-- For a prime `p ∤ u`, `u^((p-1)/2) ≡ ±1`. -/
lemma pow_half_eq {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) :
    u ^ (p / 2) = 1 ∨ u ^ (p / 2) = -1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h2 | hodd
  · subst h2
    left
    revert u
    decide +revert
  · have h1 : u ^ (p / 2) * u ^ (p / 2) = 1 := by
      rw [← pow_add]
      have e : p / 2 + p / 2 = p - 1 := by rw [Nat.odd_iff] at hodd; omega
      rw [e]
      exact zmod_pow_pred p hu
    exact mul_self_eq_one_iff.mp h1

lemma neg_one_ne_one {p : ℕ} [Fact p.Prime] (hodd : Odd p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h2le := (Fact.out : p.Prime).two_le
  rw [Nat.odd_iff] at hodd
  omega

/-- The symbol is multiplicative. -/
lemma leg_mul {p : ℕ} [Fact p.Prime] (a b : ℤ) : leg p (a * b) = leg p a * leg p b := by
  unfold leg
  push_cast
  by_cases ha : (a : ZMod p) = 0
  · simp [ha]
  by_cases hb : (b : ZMod p) = 0
  · simp [hb]
  have hab : (a : ZMod p) * b ≠ 0 := mul_ne_zero ha hb
  rw [if_neg hab, if_neg ha, if_neg hb, mul_pow]
  have hu := pow_half_eq ha
  have hv := pow_half_eq hb
  generalize (a : ZMod p) ^ (p / 2) = u at hu ⊢
  generalize (b : ZMod p) ^ (p / 2) = v at hv ⊢
  rcases hu with rfl | rfl
  · simp
  · rcases hv with rfl | rfl
    · by_cases h1 : (-1 : ZMod p) = 1 <;> simp [h1]
    · by_cases h1 : (-1 : ZMod p) = 1 <;> simp [h1]

lemma leg_sq {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0) : leg p (a ^ 2) = 1 := by
  have h := leg_mul (p := p) a a
  rw [← sq] at h
  rw [h]
  unfold leg
  rw [if_neg ha]
  rcases pow_half_eq ha with h1 | h1
  · rw [if_pos h1]
    norm_num
  · by_cases h2 : (a : ZMod p) ^ (p / 2) = 1
    · rw [if_pos h2]
      norm_num
    · rw [if_neg h2]
      norm_num

lemma leg_one {p : ℕ} [Fact p.Prime] : leg p 1 = 1 := by
  have h := leg_sq (p := p) (a := 1) (by simp)
  simpa using h

lemma leg_mul_self {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    leg p a * leg p a = 1 := by
  rw [← leg_mul, ← sq]
  exact leg_sq ha

/-- `chi n` is `1` for `n ≡ 1 (mod 4)` and `-1` otherwise. -/
def chi (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

/-- First supplement: `(-1 / p) = 1` exactly when `p ≡ 1 (mod 4)`. -/
lemma leg_neg_one {p : ℕ} [Fact p.Prime] (hodd : Odd p) : leg p (-1) = chi p := by
  have hne := neg_one_ne_one (p := p) hodd
  unfold leg chi
  push_cast
  rw [if_neg (neg_ne_zero.mpr one_ne_zero)]
  rw [Nat.odd_iff] at hodd
  rcases Nat.even_or_odd (p / 2) with he | ho
  · rw [he.neg_one_pow, if_pos rfl]
    obtain ⟨k, hk⟩ := he
    rw [if_pos (by omega)]
  · rw [ho.neg_one_pow, if_neg hne]
    obtain ⟨k, hk⟩ := ho
    rw [if_neg (by omega)]

/-- Gauss's lemma with Eisenstein's count: for odd `a` prime to the odd prime `p`,
`(a / p) = (-1)^(Σ ⌊x·a/p⌋)`, the sum over `1 ≤ x ≤ (p-1)/2`. -/
lemma leg_eq_neg_one_pow {p : ℕ} [Fact p.Prime] (hodd : Odd p) {a : ℕ} (ha2 : a % 2 = 1)
    (ha0 : (a : ZMod p) ≠ 0) :
    leg p (a : ℤ) = (-1) ^ ∑ x ∈ Ico 1 (p / 2).succ, x * a / p := by
  have hp2 : Fact (p % 2 = 1) := ⟨Nat.odd_iff.mp hodd⟩
  have ha0' : ((a : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ha0
  have hg := gauss_lemma_aux p ha0'
  simp only [Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at hg
  have he := eisenstein_lemma_aux p ha2 ha0
  have e : ∀ m n : ℕ, m % 2 = n % 2 → ((-1 : ZMod p)) ^ m = (-1) ^ n := fun m n h => by
    rw [neg_one_pow_eq_pow_mod_two m, h, ← neg_one_pow_eq_pow_mod_two]
  have hpow : (a : ZMod p) ^ (p / 2) = (-1) ^ ∑ x ∈ Ico 1 (p / 2).succ, x * a / p := by
    rw [hg]
    exact e _ _ he
  have hne := neg_one_ne_one (p := p) hodd
  unfold leg
  rw [Int.cast_natCast, if_neg ha0, hpow]
  rcases Nat.even_or_odd (∑ x ∈ Ico 1 (p / 2).succ, x * a / p) with hS | hS
  · rw [hS.neg_one_pow, if_pos rfl, hS.neg_one_pow]
  · rw [hS.neg_one_pow, if_neg hne, hS.neg_one_pow]

/-- **The law of quadratic reciprocity.** -/
theorem leg_recip {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : Odd p) (hq : Odd q)
    (hpq : p ≠ q) : leg p (q : ℤ) * leg q (p : ℤ) = (-1) ^ (p / 2 * (q / 2)) := by
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h)
  have hp0 : ((p : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h).symm
  rw [leg_eq_neg_one_pow hp (Nat.odd_iff.mp hq) hq0, leg_eq_neg_one_pow hq (Nat.odd_iff.mp hp) hp0,
    ← pow_add, sum_mul_div_add_sum_mul_div_eq_mul p q hq0]

/-- `eps m n` is `-1` when `m ≡ n ≡ 3 (mod 4)` and `1` otherwise. -/
def eps (m n : ℕ) : ℤ := if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1

lemma eps_one_left (n : ℕ) : eps 1 n = 1 := by simp [eps]

lemma eps_one_right (m : ℕ) : eps m 1 = 1 := by simp [eps]

lemma eps_mul_left {p m n : ℕ} (hp : Odd p) (hm : Odd m) :
    eps (p * m) n = eps p n * eps m n := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rw [Nat.odd_iff] at hp; omega
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rw [Nat.odd_iff] at hm; omega
  unfold eps
  rw [Nat.mul_mod]
  by_cases hn : n % 4 = 3
  · rcases hp4 with h | h <;> rcases hm4 with h' | h' <;> rw [h, h'] <;> simp [hn]
  · simp [hn]

lemma eps_mul_right {p m n : ℕ} (hm : Odd m) (hn : Odd n) :
    eps p (m * n) = eps p m * eps p n := by
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rw [Nat.odd_iff] at hm; omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by rw [Nat.odd_iff] at hn; omega
  unfold eps
  rw [Nat.mul_mod]
  by_cases hp : p % 4 = 3
  · rcases hm4 with h | h <;> rcases hn4 with h' | h' <;> rw [h, h'] <;> simp [hp]
  · simp [hp]

lemma neg_one_pow_eq_eps {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ((-1 : ℤ)) ^ (p / 2 * (q / 2)) = eps p q := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rw [Nat.odd_iff] at hp; omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by rw [Nat.odd_iff] at hq; omega
  unfold eps
  rcases hp4 with h1 | h1
  · have he : Even (p / 2) := ⟨p / 4, by omega⟩
    rw [(he.mul_right _).neg_one_pow, if_neg (by omega)]
  · rcases hq4 with h2 | h2
    · have he : Even (q / 2) := ⟨q / 4, by omega⟩
      rw [(he.mul_left _).neg_one_pow, if_neg (by omega)]
    · have e1 : Odd (p / 2) := ⟨p / 4, by omega⟩
      have e2 : Odd (q / 2) := ⟨q / 4, by omega⟩
      rw [(e1.mul e2).neg_one_pow, if_pos ⟨h1, h2⟩]

/-- Reciprocity for two odd primes, equal or not, in the form used below. -/
lemma leg_flip {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : Odd p) (hq : Odd q) :
    leg q (p : ℤ) = eps p q * leg p (q : ℤ) := by
  by_cases hpq : p = q
  · have h0 : leg p (p : ℤ) = 0 := by simp [leg]
    rw [← hpq, h0, mul_zero]
  · have h := leg_recip hp hq hpq
    rw [neg_one_pow_eq_eps hp hq] at h
    have hq0 : ((q : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd)
    have hs := leg_mul_self hq0
    calc leg q (p : ℤ) = (leg p (q : ℤ) * leg p (q : ℤ)) * leg q (p : ℤ) := by rw [hs, one_mul]
      _ = leg p (q : ℤ) * (leg p (q : ℤ) * leg q (p : ℤ)) := by ring
      _ = eps p q * leg p (q : ℤ) := by rw [h]; ring

/-! ### Jacobi's symbol -/

/-- Jacobi's symbol: the product of Legendre's symbols over the prime factors of `n`. -/
def jac (a : ℤ) (n : ℕ) : ℤ := (n.primeFactorsList.map fun q => leg q a).prod

lemma jac_prime {p : ℕ} (hp : p.Prime) (a : ℤ) : jac a p = leg p a := by
  simp [jac, Nat.primeFactorsList_prime hp]

lemma jac_one_right (a : ℤ) : jac a 1 = 1 := by simp [jac]

lemma jac_mul_right (a : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    jac a (m * n) = jac a m * jac a n := by
  unfold jac
  rw [((Nat.perm_primeFactorsList_mul hm hn).map _).prod_eq, List.map_append, List.prod_append]

lemma jac_mul_left (a b : ℤ) (n : ℕ) : jac (a * b) n = jac a n * jac b n := by
  unfold jac
  rw [← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro q hq
  have := Fact.mk (Nat.prime_of_mem_primeFactorsList hq)
  exact leg_mul a b

lemma jac_congr {a b : ℤ} {n : ℕ} (h : a ≡ b [ZMOD (n : ℤ)]) : jac a n = jac b n := by
  unfold jac
  congr 1
  apply List.map_congr_left
  intro q hq
  apply leg_congr
  rw [ZMod.intCast_eq_intCast_iff]
  exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactorsList hq)) h

lemma jac_sq_left {a : ℤ} {n : ℕ} (hc : IsCoprime a (n : ℤ)) : jac (a ^ 2) n = 1 := by
  unfold jac
  apply List.prod_eq_one
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have hqp := Nat.prime_of_mem_primeFactorsList hq
  have := Fact.mk hqp
  apply leg_sq
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hqa
  have hqn : (q : ℤ) ∣ (n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactorsList hq)
  have h1 : IsUnit (q : ℤ) := hc.isUnit_of_dvd' hqa hqn
  rcases Int.isUnit_iff.mp h1 with h | h
  · exact hqp.ne_one (by exact_mod_cast h)
  · have := Int.natCast_nonneg q
    omega

lemma jac_sq_right (a : ℤ) (n : ℕ) : 0 ≤ jac a (n ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jac]
  · rw [sq, jac_mul_right a hn.ne' hn.ne']
    exact mul_self_nonneg _

lemma jac_one_left (n : ℕ) : jac 1 n = 1 := by
  unfold jac
  apply List.prod_eq_one
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have := Fact.mk (Nat.prime_of_mem_primeFactorsList hq)
  exact leg_one

/-- Induction over odd numbers: from `m` to `p·m`, `p` an odd prime. -/
theorem odd_induction {P : ℕ → Prop} (h1 : P 1)
    (hmul : ∀ p m : ℕ, p.Prime → Odd p → Odd m → P m → P (p * m)) : ∀ n : ℕ, Odd n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n = 1
    · rw [h]
      exact h1
    · have hp := Nat.minFac_prime h
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      generalize n.minFac = p at hp hm
      subst hm
      obtain ⟨hpo, hmo⟩ := Nat.odd_mul.mp hn
      have hlt : m < p * m := by nlinarith [hp.two_le, hmo.pos]
      exact hmul p m hp hpo hmo (ih m hlt hmo)

lemma chi_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) : chi (m * n) = chi m * chi n := by
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rw [Nat.odd_iff] at hm; omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by rw [Nat.odd_iff] at hn; omega
  unfold chi
  rw [Nat.mul_mod]
  rcases hm4 with h | h <;> rcases hn4 with h' | h' <;> rw [h, h'] <;> norm_num

lemma jac_neg_one : ∀ n : ℕ, Odd n → jac (-1) n = chi n := by
  apply odd_induction
  · simp [jac, chi]
  · intro p m hp hpo hmo ih
    have := Fact.mk hp
    rw [jac_mul_right _ hp.ne_zero hmo.pos.ne', jac_prime hp, leg_neg_one hpo, ih,
      chi_mul hpo hmo]

theorem jac_recip_prime {p : ℕ} (hp : p.Prime) (hpo : Odd p) :
    ∀ n : ℕ, Odd n → jac (p : ℤ) n = eps p n * jac (n : ℤ) p := by
  have := Fact.mk hp
  apply odd_induction
  · rw [jac_one_right, eps_one_right, jac_prime hp]
    simp [leg_one]
  · intro q m hq hqo hmo ih
    have := Fact.mk hq
    rw [jac_mul_right _ hq.ne_zero hmo.pos.ne', jac_prime hq, ih, eps_mul_right hqo hmo]
    push_cast
    rw [jac_mul_left, jac_prime hp (q : ℤ), leg_flip hpo hqo]
    ring

/-- **Reciprocity for Jacobi's symbol.** -/
theorem jac_recip :
    ∀ m : ℕ, Odd m → ∀ n : ℕ, Odd n → jac (m : ℤ) n = eps m n * jac (n : ℤ) m := by
  apply odd_induction
  · intro n hn
    rw [eps_one_left, jac_one_right]
    simp [jac_one_left]
  · intro p m hp hpo hmo ih n hn
    push_cast
    rw [jac_mul_left, jac_recip_prime hp hpo n hn, ih n hn, eps_mul_left hpo hmo,
      jac_mul_right _ hp.ne_zero hmo.pos.ne']
    ring

/-- Not every nonzero remainder has `u^((p-1)/2) ≡ 1`: that congruence has at most `(p-1)/2`
solutions (Lagrange). -/
lemma exists_nonresidue {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ∃ u : ZMod p, u ≠ 0 ∧ u ^ (p / 2) ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hp := (Fact.out : p.Prime)
  have h3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at hodd
    omega
  have hh : 0 < p / 2 := by omega
  set S := (Polynomial.nthRoots (p / 2) (1 : ZMod p)).toFinset with hS
  have hsub : (Finset.univ.erase (0 : ZMod p)) ⊆ S := by
    intro x hx
    rw [hS, Multiset.mem_toFinset, Polynomial.mem_nthRoots hh]
    exact hcon x (Finset.ne_of_mem_erase hx)
  have hc1 : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hc2 : S.card ≤ p / 2 :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots _ _)
  have hc3 := Finset.card_le_card hsub
  omega

/-- Jacobi's symbol, built here, obeys the eight laws used in the proof of Terjanian's theorem. -/
theorem jac_isQRSymbol : Terjanian.IsQRSymbol jac where
  mul_left := jac_mul_left
  mod_left := fun _ _ _ h => jac_congr h
  sq_left := fun _ _ h => jac_sq_left h
  sq_right := jac_sq_right
  neg_one := fun m n hm h => by
    have hn : Odd n := by rw [Nat.odd_iff] at hm ⊢; omega
    rw [jac_neg_one m hm, jac_neg_one n hn]
    unfold chi
    rw [h]
  recip_one := fun m n hm hn => by
    have hmo : Odd m := by rw [Nat.odd_iff]; omega
    rw [jac_recip m hmo n hn]
    unfold eps
    rw [if_neg (by omega), one_mul]
  recip_three := fun m n hm hn => by
    have hmo : Odd m := by rw [Nat.odd_iff]; omega
    have hno : Odd n := by rw [Nat.odd_iff]; omega
    rw [jac_recip m hmo n hno]
    unfold eps
    rw [if_pos ⟨hm, hn⟩]
    ring
  exists_neg := fun p hp hodd => by
    have := Fact.mk hp
    obtain ⟨u, hu0, hu1⟩ := exists_nonresidue (p := p) hodd
    have hval : ((u.val : ℕ) : ZMod p) = u := ZMod.natCast_zmod_val u
    have key : ∀ m : ℕ, (m : ZMod p) = u → m.Coprime p ∧ jac (m : ℤ) p = -1 := by
      intro m hm
      constructor
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, ← ZMod.natCast_eq_zero_iff, hm]
        exact hu0
      · rw [jac_prime hp]
        unfold leg
        rw [Int.cast_natCast, hm, if_neg hu0, if_neg hu1]
    rcases Nat.even_or_odd u.val with he | ho
    · have h1 : ((u.val + p : ℕ) : ZMod p) = u := by simp
      exact ⟨u.val + p, he.add_odd hodd, (key _ h1).1, (key _ h1).2⟩
    · exact ⟨u.val, ho, (key _ hval).1, (key _ hval).2⟩

end FLTElem.QR

namespace FLTElem

/-- **Terjanian's theorem (1977), with no hypothesis left.**  For every odd prime `p`, an integer
solution of `x^(2p) + y^(2p) = z^(2p)` has `2p ∣ x` or `2p ∣ y`. -/
theorem terjanian {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ((2 * p : ℕ) : ℤ) ∣ x ∨ ((2 * p : ℕ) : ℤ) ∣ y :=
  Terjanian.terjanian QR.jac_isQRSymbol hp hodd h

/-- The same for natural numbers: `2p` divides `x` or `y`. -/
theorem terjanian_nat {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ}
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) : 2 * p ∣ x ∨ 2 * p ∣ y :=
  Terjanian.two_mul_dvd_nat QR.jac_isQRSymbol hp hodd h

end FLTElem
