import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Side track (NON-ELEMENTARY): the "mild irregularity" target, STATED, NOT PROVED

This file contains definitions and a target statement. The targets `RankTarget` and
`IndexTarget` are `Prop`s, not theorems: nothing here proves them, and no proof is known.

* `pRank p G`: the `p`-rank of a commutative group `G` (`#G[p] = p ^ pRank`).
* `classRank p`: the `p`-rank of the class group of the `p`-th cyclotomic field, with
  Mathlib's `ClassGroup`, `𝓞` and `CyclotomicField p ℚ`.
* `MildIrregularity p`: `classRank p < √p − 2`, written in integers as
  `(classRank p + 2)² < p` (`mildIrregularity_iff_real` proves the two forms agree).
* `RankTarget`: `MildIrregularity p` for every prime `p ≥ 5`.

The statement "for every odd prime" is false as written at `p = 3`, because `√3 − 2 < 0`
(`not_mildIrregularity_three`); the target therefore starts at 5.

* `irregularityIndex p`: the number of even `k`, `2 ≤ k ≤ p − 3`, with `p` dividing the
  numerator of Mathlib's Bernoulli number `bernoulli k`; `IndexTarget` is the same target
  for it.
-/

namespace FLTSide.Irregular

open NumberField

/-- The `p`-rank of a commutative group: `Nat.log p` of the number of solutions of
`g ^ p = 1`. For a finite commutative group that number is `p ^ r`, `r` the `p`-rank. -/
noncomputable def pRank (p : ℕ) (G : Type*) [CommGroup G] : ℕ :=
  Nat.log p (Nat.card (powMonoidHom p : G →* G).ker)

/-- The `p`-rank of the class group of the `p`-th cyclotomic field `ℚ(ζ_p)`. -/
noncomputable def classRank (p : ℕ) : ℕ :=
  pRank p (ClassGroup (𝓞 (CyclotomicField p ℚ)))

/-- "Mild irregularity" at `p`: the `p`-rank of the class group of `ℚ(ζ_p)` is below
`√p − 2`. Integer form. -/
def MildIrregularity (p : ℕ) : Prop := (classRank p + 2) ^ 2 < p

/-- The integer form is the real inequality `classRank p < √p − 2`. -/
theorem mildIrregularity_iff_real (p : ℕ) :
    MildIrregularity p ↔ (classRank p : ℝ) < Real.sqrt p - 2 := by
  unfold MildIrregularity
  have h0 : (0 : ℝ) ≤ (classRank p : ℝ) + 2 := by positivity
  rw [lt_sub_iff_add_lt, Real.lt_sqrt h0]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- **TARGET, not proved, not known.** For every prime `p ≥ 5`, the `p`-rank of the class
group of the `p`-th cyclotomic field is below `√p − 2`. -/
def RankTarget : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → MildIrregularity p

/-- At `p = 3` the inequality fails whatever the class group is: `√3 − 2 < 0`. -/
theorem not_mildIrregularity_three : ¬ MildIrregularity 3 := by
  unfold MildIrregularity
  intro h
  nlinarith [Nat.zero_le (classRank 3)]

/-- So the target cannot be stated for every odd prime. -/
theorem not_forall_odd_prime : ¬ ∀ p : ℕ, p.Prime → Odd p → MildIrregularity p :=
  fun h => not_mildIrregularity_three (h 3 Nat.prime_three (by decide))

open scoped Classical in
/-- The index of irregularity of `p`: the number of even `k` with `2 ≤ k ≤ p − 3` such
that `p` divides the numerator of the Bernoulli number `B_k`. -/
noncomputable def irregularityIndex (p : ℕ) : ℕ :=
  ((Finset.Icc 2 (p - 3)).filter fun k => Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card

/-- **TARGET, not proved, not known.** The same bound for the index of irregularity. -/
def IndexTarget : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → (irregularityIndex p + 2) ^ 2 < p

/-- The hypothesis of McCallum's Theorem A (Math. Ann. 294 (1992) 503): the `p`-rank of the
class group of `ℚ(ζ_p)` is below `(p + 5) / 8`. Integer form `8·rank < p + 5`. -/
def McCallumHypothesis (p : ℕ) : Prop := 8 * classRank p < p + 5

/-- **TARGET, not proved, not known.** McCallum's hypothesis for every prime `p ≥ 5`.
(Even granted, the published conclusion is a bound on the number of rational points of the
Fermat curve, not the second case.) -/
def RankEighthTarget : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → McCallumHypothesis p

/-- The `√p − 2` bound implies McCallum's hypothesis, for every `p`:
`8r ≤ (r + 2)² < p`. -/
theorem mcCallum_of_mild {p : ℕ} (h : MildIrregularity p) : McCallumHypothesis p := by
  unfold MildIrregularity at h
  unfold McCallumHypothesis
  have key : 8 * classRank p ≤ (classRank p + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((classRank p : ℤ) - 2)]
  omega

theorem rankEighthTarget_of_rankTarget (h : RankTarget) : RankEighthTarget :=
  fun p hp h5 => mcCallum_of_mild (h p hp h5)

end FLTSide.Irregular

#print axioms FLTSide.Irregular.mildIrregularity_iff_real
#print axioms FLTSide.Irregular.not_forall_odd_prime
#print axioms FLTSide.Irregular.rankEighthTarget_of_rankTarget
