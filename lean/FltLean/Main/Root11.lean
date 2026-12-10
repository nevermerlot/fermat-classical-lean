import Mathlib.Tactic.Ring

/-!
# Five units among the numbers built from the eleventh root of 2

A "number built from the eleventh root of 2" is an integer polynomial in a symbol `x`, where two
polynomials count as the same when they differ by a multiple of `x¹¹ − 2`.  PARI/GP reports five
fundamental units of this ring (certified, class number 1).  This file checks, as identities of
integer polynomials, that each of the five has an inverse: `U·W = 1 + (x¹¹ − 2)·Q`.
It also records the factorisation that a descent on `V² = Z²² − 4U¹¹` starts from.

Nothing here proves that these five generate all units, and nothing here proves `Hyper 11`.
NEEDS-REVIEW: this is the first step of rebuilding a number field from the integers.
-/

namespace FLTElem.Root11

/-- Unit 1 and its inverse. -/
theorem unit1 (x : ℤ) :
    (-1 - x - x ^ 6) * (1 - x - x ^ 2 + x ^ 3 + x ^ 4 - x ^ 5 + x ^ 7 - x ^ 9) =
      1 + (x ^ 11 - 2) * (1 - x ^ 2 + x ^ 4) := by ring

/-- Unit 2 and its inverse. -/
theorem unit2 (x : ℤ) :
    (1 - x) * (-1 - x - x ^ 2 - x ^ 3 - x ^ 4 - x ^ 5 - x ^ 6 - x ^ 7 - x ^ 8 - x ^ 9 - x ^ 10) =
      1 + (x ^ 11 - 2) * (1) := by ring

/-- Unit 3 and its inverse. -/
theorem unit3 (x : ℤ) :
    (1 + x + x ^ 3 + x ^ 5 + x ^ 7 + x ^ 9) * (1 - x - x ^ 2 + x ^ 4 + x ^ 5 - x ^ 7 - x ^ 8 + x ^ 10) =
      1 + (x ^ 11 - 2) * (x ^ 2 - x ^ 5 + x ^ 8) := by ring

/-- Unit 4 and its inverse. -/
theorem unit4 (x : ℤ) :
    (1 + x ^ 2 + x ^ 3 - x ^ 4 - x ^ 7) * (-1 + x ^ 2 - x ^ 3 + 2 * x ^ 4 - 2 * x ^ 5 + 2 * x ^ 6 - 2 * x ^ 7 + 2 * x ^ 8 - x ^ 9 + x ^ 10) =
      1 + (x ^ 11 - 2) * (1 + x ^ 3 - 2 * x ^ 4 + x ^ 5 - x ^ 6) := by ring

/-- Unit 5 and its inverse. -/
theorem unit5 (x : ℤ) :
    (-1 - 2 * x - x ^ 2 - x ^ 3 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8) * (1 + 2 * x - x ^ 2 - x ^ 3 + x ^ 4 + x ^ 5 - x ^ 6 + x ^ 8 - x ^ 10) =
      1 + (x ^ 11 - 2) * (1 + 2 * x + 2 * x ^ 2 - x ^ 6 - x ^ 7) := by ring

/-- With `θ = x²` (so `θ¹¹ = 4` when `x¹¹ = 2`): `Z²² − 4U¹¹` is `Z² − θU` times a cofactor,
up to a multiple of `x¹¹ − 2`. -/
theorem factor (x Z U : ℤ) :
    Z ^ 22 - 4 * U ^ 11 = (Z ^ 2 - x ^ 2 * U) *
      (Z ^ 20 * (x ^ 2 * U) ^ 0 + Z ^ 18 * (x ^ 2 * U) ^ 1 + Z ^ 16 * (x ^ 2 * U) ^ 2 + Z ^ 14 * (x ^ 2 * U) ^ 3 + Z ^ 12 * (x ^ 2 * U) ^ 4 + Z ^ 10 * (x ^ 2 * U) ^ 5 + Z ^ 8 * (x ^ 2 * U) ^ 6 + Z ^ 6 * (x ^ 2 * U) ^ 7 + Z ^ 4 * (x ^ 2 * U) ^ 8 + Z ^ 2 * (x ^ 2 * U) ^ 9 + Z ^ 0 * (x ^ 2 * U) ^ 10) +
      (x ^ 11 - 2) * ((x ^ 11 + 2) * U ^ 11) := by ring

end FLTElem.Root11
