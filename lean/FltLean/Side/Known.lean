import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four

/-! Step 2: Mathlib's existing proofs of FLT for n = 3 and n = 4. -/

#check @fermatLastTheoremThree
#check @fermatLastTheoremFour
#print axioms fermatLastTheoremThree
#print axioms fermatLastTheoremFour

example : FermatLastTheoremFor 3 := fermatLastTheoremThree
example : FermatLastTheoremFor 4 := fermatLastTheoremFour
