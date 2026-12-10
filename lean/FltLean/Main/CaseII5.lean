import Mathlib.Tactic.Ring

/-!
# Case II, p = 5: the polynomial identities behind Dirichlet's descent (identities ONLY)

Nothing here proves any case of Fermat's Last Theorem.  These are the three algebraic identities
on which Dirichlet's 1825 argument runs; the descent itself is NOT formalised (see RESULTS.md).
-/

namespace FLTElem.CaseII5

/-- With `x = s + t`, `y = s - t`:  `x^5 + y^5 = 2 s (s^4 + 10 s^2 t^2 + 5 t^4)`. -/
theorem sum_fifth (s t : ℤ) :
    (s + t) ^ 5 + (s - t) ^ 5 = 2 * s * (s ^ 4 + 10 * s ^ 2 * t ^ 2 + 5 * t ^ 4) := by ring

/-- With `s = 5 r`, the cofactor is `5 * (A^2 - 5 B^2)` with `A = t^2 + 25 r^2`, `B = 10 r^2`. -/
theorem cofactor_form (r t : ℤ) :
    (5 * r) ^ 4 + 10 * (5 * r) ^ 2 * t ^ 2 + 5 * t ^ 4
      = 5 * ((t ^ 2 + 25 * r ^ 2) ^ 2 - 5 * (10 * r ^ 2) ^ 2) := by ring

/-- "Fifth power" of the pair `(c, d)` under the rule `(a,b)(a',b') = (aa' + 5bb', ab' + ba')`:
if `A = c (c^4 + 50 c^2 d^2 + 125 d^4)` and `B = 5 d (c^4 + 10 c^2 d^2 + 5 d^4)` then
`A^2 - 5 B^2 = (c^2 - 5 d^2)^5`. -/
theorem fifth_power_form (c d : ℤ) :
    (c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4)) ^ 2
      - 5 * (5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)) ^ 2 = (c ^ 2 - 5 * d ^ 2) ^ 5 := by
  ring

end FLTElem.CaseII5
