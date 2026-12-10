import FltLean.Main.Five
import FltLean.Main.Seven
import FltLean.Main.Four
import Mathlib.Tactic.IntervalCases

/-!
# Fermat's Last Theorem for every exponent from 3 to 10

All four base cases are proved in this project by integers-only descent:
3 (`Three`), 4 (`Four`), 5 (`Five`), 7 (`Seven`).  Exponents 6, 8, 9, 10 follow by divisibility.
The first exponent not covered is 11.
-/

namespace FLTElem

/-- Fermat's Last Theorem for the exponent `n`. -/
def FLT (n : ℕ) : Prop := ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n

lemma FLT.mono {m n : ℕ} (hmn : m ∣ n) (hm : FLT m) : FLT n := by
  obtain ⟨k, rfl⟩ := hmn
  intro a b c ha hb hc h
  refine hm (a ^ k) (b ^ k) (c ^ k) (pow_ne_zero _ ha) (pow_ne_zero _ hb) (pow_ne_zero _ hc) ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm k m]
  exact h

theorem flt_three : FLT 3 := Three.fermat_three_nat
theorem flt_four : FLT 4 := Four.fermat_four_nat
theorem flt_five : FLT 5 := Five.fermat_five_nat
theorem flt_seven : FLT 7 := Seven.fermat_seven_nat

/-- **Fermat's Last Theorem for all exponents `3 ≤ n ≤ 10`.** -/
theorem flt_three_to_ten (n : ℕ) (h3 : 3 ≤ n) (h10 : n ≤ 10) : FLT n := by
  interval_cases n
  · exact flt_three
  · exact flt_four
  · exact flt_five
  · exact flt_three.mono (by norm_num)
  · exact flt_seven
  · exact flt_four.mono (by norm_num)
  · exact flt_three.mono (by norm_num)
  · exact flt_five.mono (by norm_num)

end FLTElem
