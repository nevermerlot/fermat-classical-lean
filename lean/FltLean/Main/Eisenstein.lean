import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The fifth barrier, as a theorem

Take pairs of integers `(a, b)`, added entrywise and multiplied by the rule
`(a, b)·(c, d) = (ac − bd, ad + bc − bd)`.  (Read `(a, b)` as `a + b·w` with `w² = −1 − w`.)
The multiplication is commutative and associative, and `(1, 0)` is its unit.

In these pairs, for every exponent `n` not divisible by 3,

    (1, 0)ⁿ + (0, 1)ⁿ + (−1, −1)ⁿ = (0, 0),

with none of the three pairs zero.  So Fermat's equation `xⁿ + yⁿ + zⁿ = 0` HAS a solution in this
number system.  Any proof of Fermat's Last Theorem must therefore use a property of the whole
numbers that these pairs lack; identities and the rules of arithmetic alone cannot suffice.
-/

namespace FLTElem.Eisenstein

/-- Multiplication of pairs: `(a, b)·(c, d) = (ac − bd, ad + bc − bd)`. -/
def emul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Powers of a pair. -/
def epow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => emul (epow x n) x

/-- The pair `w = (0, 1)`. -/
def w : ℤ × ℤ := (0, 1)

/-- The pair `w² = (−1, −1)`. -/
def w2 : ℤ × ℤ := (-1, -1)

theorem emul_comm (x y : ℤ × ℤ) : emul x y = emul y x := by
  ext <;> simp only [emul] <;> ring

theorem emul_assoc (x y z : ℤ × ℤ) : emul (emul x y) z = emul x (emul y z) := by
  ext <;> simp only [emul] <;> ring

theorem emul_one (x : ℤ × ℤ) : emul x (1, 0) = x := by
  ext <;> simp [emul]

theorem w_sq : emul w w = w2 := by decide

theorem w_cube : emul (emul w w) w = (1, 0) := by decide

lemma epow_one (n : ℕ) : epow (1, 0) n = (1, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epow, ih]; decide

lemma epow_w_add_three (n : ℕ) : epow w (n + 3) = epow w n := by
  ext <;> simp only [epow, emul, w] <;> ring

lemma epow_w2_add_three (n : ℕ) : epow w2 (n + 3) = epow w2 n := by
  ext <;> simp only [epow, emul, w2] <;> ring

/-- **A solution of Fermat's equation in pairs**, for every exponent not divisible by 3. -/
theorem sum_epow (n : ℕ) (h : ¬ 3 ∣ n) : epow (1, 0) n + epow w n + epow w2 n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · interval_cases n
      · exact absurd (dvd_zero 3) h
      · decide
      · decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have e : epow (1, 0) (m + 3) = epow (1, 0) m := by rw [epow_one, epow_one]
      rw [e, epow_w_add_three, epow_w2_add_three]
      exact ih m (by omega) (by omega)

/-- None of the three pairs is zero. -/
theorem ne_zero : ((1, 0) : ℤ × ℤ) ≠ 0 ∧ w ≠ 0 ∧ w2 ≠ 0 := by decide

end FLTElem.Eisenstein
