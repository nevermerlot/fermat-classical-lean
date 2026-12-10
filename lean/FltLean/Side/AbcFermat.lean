import FltLean.Main.Three
import FltLean.Main.Five
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Side track (NON-ELEMENTARY, CONDITIONAL): Fermat from abc

Everything here is conditional on an abc inequality, taken as a HYPOTHESIS. Nothing in this
file proves that hypothesis.

* `AbcTwo K`: for all coprime positive `a + b = c`, `c ≤ K · rad(abc)²`.
* `no_solution`: `AbcTwo K`, `6 ≤ n`, `K ≤ 2^(n-6)` ⇒ `xⁿ + yⁿ = zⁿ` has no solution in
  positive integers. `no_solution_of_log`: the same for `n > 6 + log₂ K`.
* `AbcPublished`: our restatement of the integer abc inequality in the statements-only Lean
  archive released by L. Alpöge on 7 December 2026 (file `AbcInequalityRationals.lean`;
  its `theorem statement : Statement := sorry` has no public proof). Read from a public mirror
  of the archive; the archive was not built or run.
* `fermat_of_published`: `AbcPublished` ⇒ no solution for `n ≥ 6 + 2^(2^90)`.
  The tower of powers is kept symbolic: nothing here asks Lean to evaluate it.
* `fermat_of_abcTwo_one`: `AbcTwo 1` ⇒ Mathlib's `FermatLastTheorem`, using exponents 3 and 5
  from the main track and Mathlib's exponent 4.
-/

namespace FLTSide.Abc

open Finset

/-- The radical: the product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- abc with exponent 2 and constant `K` (a hypothesis, not a theorem). -/
def AbcTwo (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → c ≤ K * rad (a * b * c) ^ 2

lemma rad_le {m : ℕ} (hm : 0 < m) : rad m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

lemma rad_pow (m : ℕ) {n : ℕ} (hn : n ≠ 0) : rad (m ^ n) = rad m := by
  unfold rad
  rw [Nat.primeFactors_pow m hn]

/-- Coprime case of `no_solution`. -/
theorem no_solution_coprime {K n : ℕ} (habc : AbcTwo K) (hn : 6 ≤ n) (hK : K ≤ 2 ^ (n - 6))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) : x ^ n + y ^ n ≠ z ^ n := by
  intro e
  have hn0 : n ≠ 0 := by omega
  have hxz : x < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < y ^ n := Nat.pow_pos hy
    omega
  have hyz : y < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < x ^ n := Nat.pow_pos hx
    omega
  have hz2 : 2 ≤ z := by omega
  have hz : 0 < z := by omega
  have h1 := habc (x ^ n) (y ^ n) (z ^ n) (Nat.pow_pos hx) (Nat.pow_pos hy)
    (Nat.Coprime.pow n n hc) e
  have e1 : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by rw [mul_pow, mul_pow]
  rw [e1, rad_pow _ hn0] at h1
  have h2 : rad (x * y * z) ≤ x * y * z := rad_le (Nat.mul_pos (Nat.mul_pos hx hy) hz)
  have h3 : x * y * z < z ^ 3 := by
    have a1 : x * y < z * z := Nat.mul_lt_mul'' hxz hyz
    have a2 : x * y * z < z * z * z := (Nat.mul_lt_mul_right hz).mpr a1
    calc x * y * z < z * z * z := a2
      _ = z ^ 3 := by ring
  have h4 : rad (x * y * z) ^ 2 < z ^ 6 := by
    calc rad (x * y * z) ^ 2 < (z ^ 3) ^ 2 :=
          Nat.pow_lt_pow_left (lt_of_le_of_lt h2 h3) (by norm_num)
      _ = z ^ 6 := by ring
  have h5 : (2 : ℕ) ^ (n - 6) ≤ z ^ (n - 6) := Nat.pow_le_pow_left hz2 _
  have h6 : z ^ (n - 6) * z ^ 6 = z ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have h7 : 0 < (2 : ℕ) ^ (n - 6) := Nat.pow_pos (by norm_num)
  have : z ^ n < z ^ n :=
    calc z ^ n ≤ K * rad (x * y * z) ^ 2 := h1
      _ ≤ 2 ^ (n - 6) * rad (x * y * z) ^ 2 := Nat.mul_le_mul_right _ hK
      _ < 2 ^ (n - 6) * z ^ 6 := (Nat.mul_lt_mul_left h7).mpr h4
      _ ≤ z ^ (n - 6) * z ^ 6 := Nat.mul_le_mul_right _ h5
      _ = z ^ n := h6
  exact lt_irrefl _ this

/-- **Fermat from abc, constant `K` a parameter.** If `c ≤ K · rad(abc)²` for all coprime
positive `a + b = c`, then `xⁿ + yⁿ = zⁿ` has no solution in positive integers as soon as
`n ≥ 6` and `K ≤ 2^(n-6)`. -/
theorem no_solution {K n : ℕ} (habc : AbcTwo K) (hn : 6 ≤ n) (hK : K ≤ 2 ^ (n - 6))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) : x ^ n + y ^ n ≠ z ^ n := by
  intro h
  have hn0 : n ≠ 0 := by omega
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  obtain ⟨g, x', y', hg0, hc, hx', hy'⟩ := Nat.exists_coprime' hg
  have hx'0 : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with r | r
    · rw [r, zero_mul] at hx'; omega
    · exact r
  have hy'0 : 0 < y' := by
    rcases Nat.eq_zero_or_pos y' with r | r
    · rw [r, zero_mul] at hy'; omega
    · exact r
  have hgz : g ∣ z := by
    have h1 : g ^ n ∣ z ^ n := by
      rw [← h, hx', hy', mul_pow, mul_pow]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
    exact (Nat.pow_dvd_pow_iff hn0).mp h1
  obtain ⟨z', hz'⟩ := hgz
  have e : g ^ n * (x' ^ n + y' ^ n) = g ^ n * z' ^ n := by
    have h1 := h
    rw [hx', hy', hz', mul_pow, mul_pow, mul_pow] at h1
    linarith
  exact no_solution_coprime habc hn hK hx'0 hy'0 hc
    (Nat.eq_of_mul_eq_mul_left (pow_pos hg0 n) e)

/-- The same with the threshold written as a logarithm: no solution for `n > 6 + log₂ K`. -/
theorem no_solution_of_log {K n : ℕ} (habc : AbcTwo K) (hn : 6 + Nat.log 2 K < n)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) : x ^ n + y ^ n ≠ z ^ n := by
  refine no_solution habc (by omega) ?_ hx hy
  have h1 : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h2 : 2 ^ (Nat.log 2 K + 1) ≤ 2 ^ (n - 6) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_of_lt (lt_of_lt_of_le h1 h2)

/-! ### The published statement -/

/-- `tower h x`: a tower of `h` twos with `x` on top. `tower 3 x = 2^(2^(2^x))`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

theorem tower_succ (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl

/-- Stated with a variable on top, so that the kernel never meets a closed tower. -/
theorem tower_three (x : ℕ) : tower 3 x = 2 ^ tower 2 x := rfl

/-- abc with exponent `1 + ε` and real constant `K`. -/
def AbcAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- Our restatement of the integer abc inequality of the statements-only archive of
7 December 2026: for every `n`, exponent `1 + 1/(n+1)` with constant `tower 3 (12n + 90)`.
A HYPOTHESIS here; no proof of it is public. -/
def AbcPublished : Prop :=
  ∀ n : ℕ, AbcAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- The case `n = 0` of the published statement is `AbcTwo` with constant `tower 3 90`. -/
theorem abcTwo_of_published (h : AbcPublished) : AbcTwo (tower 3 90) := by
  intro a b c ha hb hab habc
  have h0 := h 0 a b c ha hb hab habc
  have e1 : tower 3 (12 * 0 + 90) = tower 3 90 := congrArg (tower 3) (by norm_num)
  have e2 : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  rw [e1, e2, Real.rpow_two] at h0
  exact_mod_cast h0

/-- `log₂ (tower 3 x) = tower 2 x`, proved with `x` a variable. -/
theorem log_tower_three (x : ℕ) : Nat.log 2 (tower 3 x) = tower 2 x := by
  rw [tower_three]
  exact Nat.log_pow (by norm_num) _

/-- `log₂` of the published constant, kept symbolic (an instance of `log_tower_three`;
the kernel is never asked to unfold the tower). -/
theorem log_published : Nat.log 2 (tower 3 90) = tower 2 90 := log_tower_three 90

/-- Threshold for a constant of the shape `tower 3 x`, with `x` a variable. -/
theorem fermat_of_abcTwo_tower {x₀ : ℕ} (h : AbcTwo (tower 3 x₀)) {n : ℕ}
    (hn : 6 + tower 2 x₀ ≤ n) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x ^ n + y ^ n ≠ z ^ n := by
  refine no_solution h (by omega) ?_ hx hy
  rw [tower_three]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Threshold for the published constant.** Under the published abc statement,
`xⁿ + yⁿ = zⁿ` has no solution in positive integers for `n ≥ 6 + 2^(2^90)`
(`tower 2 90 = 2^(2^90)`, not evaluated). -/
theorem fermat_of_published (h : AbcPublished) {n : ℕ} (hn : 6 + tower 2 90 ≤ n)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) : x ^ n + y ^ n ≠ z ^ n :=
  fermat_of_abcTwo_tower (abcTwo_of_published h) hn hx hy

/-! ### The constant 1 -/

/-- **`K = 1` gives the whole theorem.** If `c ≤ rad(abc)²` for all coprime positive
`a + b = c`, then Fermat's Last Theorem holds (Mathlib's statement). Exponents `n ≥ 6` come
from abc; 3 and 5 from the main track; 4 from Mathlib. -/
theorem fermat_of_abcTwo_one (h : AbcTwo 1) : FermatLastTheorem := by
  intro n hn a b c ha hb hc
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · obtain rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    · exact FLTElem.Three.fermat_three_nat a b c ha hb hc
    · exact fermatLastTheoremFour a b c ha hb hc
    · exact FLTElem.Five.fermat_five_nat a b c ha hb hc
  · exact no_solution h h6 Nat.one_le_two_pow (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

end FLTSide.Abc

#print axioms FLTSide.Abc.no_solution
#print axioms FLTSide.Abc.no_solution_of_log
#print axioms FLTSide.Abc.abcTwo_of_published
#print axioms FLTSide.Abc.log_published
#print axioms FLTSide.Abc.fermat_of_published
#print axioms FLTSide.Abc.fermat_of_abcTwo_one
