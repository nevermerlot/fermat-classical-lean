import FltLean.Side.AbcConditional
import FltLean.Main.CaseISize

/-!
# Side track (NON-ELEMENTARY, CONDITIONAL): the first-case leg on our own Sophie Germain theorem

Same conditional theorem as `fermat_of_H1_H2_H3`, with (H3) replaced by

* `H3'`: every odd prime `p` with `4,000,000 ≤ p < 17,320,512` has a Sophie Germain
  auxiliary prime (`AuxPrime p q`).

The first case then follows from the main-track theorem `caseI_of_auxPrime`, and above
17,320,512 from abc and the first-case size bound `2^(p-1) < z`.

`H3'` is a HYPOTHESIS here. The evidence for it is a computation (`germain.py`), not a
kernel-checked proof; see `RESULTS.md`.
-/

namespace FLTSide.Abc

open FLTElem

/-- **First case under abc** (power form): `2^((p-1)(p-6)) < K`. -/
theorem first_case_abc {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p) (h6 : 6 ≤ p)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p)
    (hdiv : ¬ p ∣ x * y * z) : 2 ^ ((p - 1) * (p - 6)) < K := by
  have h1 := first_case_size hp hodd hx hy hc h hdiv
  have h2 := pow_sub_lt_of_abc habc h6 hx hy hc h
  calc 2 ^ ((p - 1) * (p - 6)) = (2 ^ (p - 1)) ^ (p - 6) := pow_mul 2 _ _
    _ ≤ z ^ (p - 6) := Nat.pow_le_pow_left h1.le _
    _ < K := h2

/-- **First case under abc, logarithmic form:** `(p - 6)·(p - 1) < log₂ K`. -/
theorem first_case_abc_log {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p)
    (h6 : 6 ≤ p) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (h : x ^ p + y ^ p = z ^ p) (hdiv : ¬ p ∣ x * y * z) :
    ((p - 6 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) < Real.logb 2 K := by
  have h1 := first_case_abc habc hp hodd h6 hx hy hc h hdiv
  have h2 : (2 : ℝ) ^ ((p - 1) * (p - 6)) < (K : ℝ) := by exact_mod_cast h1
  have h3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h2
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), Nat.cast_mul, mul_one] at h3
  rw [mul_comm]
  exact h3

/-- Arithmetic of the exponents: `(p - 1)(p - 6) ≥ 3·10¹⁴` from `p = 17,320,512` on
(and not before: `17320510 · 17320505 < 3·10¹⁴`). -/
lemma exp_first {p : ℕ} (hp : 17320512 ≤ p) : abcExponent ≤ (p - 1) * (p - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 17320512 := ⟨p - 17320512, by omega⟩
  have e1 : m + 17320512 - 1 = m + 17320511 := by omega
  have e2 : m + 17320512 - 6 = m + 17320506 := by omega
  have e : (m + 17320511) * (m + 17320506) = m * m + 34641017 * m + 300000014698566 := by ring
  rw [e1, e2, abcExponent_eq, e]
  omega

/-- The threshold is sharp: at `p = 17,320,511` the exponent is still below `3·10¹⁴`. -/
lemma exp_first_sharp : (17320511 - 1) * (17320511 - 6) < abcExponent := by
  rw [abcExponent_eq]
  norm_num

lemma key_first {p e K : ℕ} (he : e ≤ (p - 1) * (p - 6)) (hK : K ≤ 2 ^ e) :
    K ≤ 2 ^ ((p - 1) * (p - 6)) :=
  hK.trans (Nat.pow_le_pow_right (by norm_num) he)

/-- (H3') every odd prime `p` with `4,000,000 ≤ p < 17,320,512` has a Sophie Germain
auxiliary prime. A hypothesis; supported by computation, not kernel-checked. -/
def H3' : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 4000000 ≤ p → p < 17320512 → ∃ q : ℕ, AuxPrime p q

/-- Under abc with `K ≤ 2^(3·10¹⁴)`: no coprime solution for a prime `p ≥ 4,000,000`,
given an auxiliary prime for `p` when `p < 17,320,512`. -/
theorem no_coprime_solution_germain {K p : ℕ} (habc : AbcTwo K) (hK : K ≤ 2 ^ abcExponent)
    (hp : p.Prime) (hodd : Odd p) (hge : 4000000 ≤ p)
    (hA : p < 17320512 → ∃ q : ℕ, AuxPrime p q) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : x.Coprime y) : x ^ p + y ^ p ≠ z ^ p := by
  intro h
  have h6 : 6 ≤ p := le_trans (by norm_num) hge
  by_cases hdiv : p ∣ x * y * z
  · have s := case_two_abc habc hp hodd h6 hx hy hc h hdiv
    have hp21 : 2 ^ 21 ≤ p := le_trans (by norm_num) hge
    exact absurd s (not_lt.mpr (key_two hp21 (exp_two hge) hK))
  · rcases Nat.lt_or_ge p 17320512 with hlt | hge2
    · obtain ⟨q, hq⟩ := hA hlt
      have hdiv' : ¬ (p : ℤ) ∣ (x : ℤ) * (y : ℤ) * (z : ℤ) := by exact_mod_cast hdiv
      exact caseI_of_auxPrime hp hodd hq x y z hdiv' (by exact_mod_cast h)
    · have s := first_case_abc habc hp hodd h6 hx hy hc h hdiv
      exact absurd s (not_lt.mpr (key_first (exp_first hge2) hK))

/-- **Conditional theorem, first-case leg on Sophie Germain's theorem.** (H1) abc with
exponent 2 and `K ≤ 2^(3·10¹⁴)`, (H2) Fermat for every odd prime below 4,000,000, and (H3')
an auxiliary prime for every odd prime in `[4,000,000, 17,320,512)` together give Fermat's
Last Theorem (Mathlib's statement). -/
theorem fermat_of_H1_H2_H3' {K : ℕ} (h1 : H1 K) (h2 : H2) (h3 : H3') : FermatLastTheorem := by
  obtain ⟨habc, hK⟩ := h1
  apply FermatLastTheorem.of_odd_primes
  intro p hp hodd
  rcases Nat.lt_or_ge p 4000000 with hlt | hge
  · exact h2 p hp hodd hlt
  · intro a b c ha hb _ h
    obtain ⟨x, y, z, hx, hy, hc, e⟩ :=
      exists_coprime_solution hp.ne_zero (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) h
    exact no_coprime_solution_germain habc hK hp hodd hge (fun hlt => h3 p hp hodd hge hlt)
      hx hy hc e

end FLTSide.Abc

#print axioms FLTSide.Abc.first_case_abc
#print axioms FLTSide.Abc.first_case_abc_log
#print axioms FLTSide.Abc.fermat_of_H1_H2_H3'
