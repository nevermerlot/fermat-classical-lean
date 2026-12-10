import FltLean.Main.Terjanian
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Side track: Terjanian's theorem, unconditionally

`Main/Terjanian.lean` proves Terjanian's theorem for any symbol obeying the laws of quadratic
reciprocity.  Here Mathlib's Jacobi symbol is shown to obey them, which removes the hypothesis.

NON-ELEMENTARY by the import audit only: Mathlib proves quadratic reciprocity with Gauss sums
(`Mathlib.NumberTheory.GaussSum`, finite-field characters).  The statement is about whole numbers,
and the law itself has classical proofs by counting (Gauss's lemma), not reproduced here.
-/

namespace FLTSide

open FLTElem.Terjanian

/-- Mathlib's Jacobi symbol obeys the laws used in `Main/Terjanian.lean`. -/
theorem jacobi_isQRSymbol : IsQRSymbol jacobiSym where
  mul_left := fun a b n => jacobiSym.mul_left a b n
  mod_left := fun a b n h => jacobiSym.mod_left' h
  sq_left := fun a n h => jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp h)
  sq_right := fun a n => by
    rw [jacobiSym.pow_right]
    exact sq_nonneg _
  neg_one := fun m n hm h => by
    have hn : Odd n := by rw [Nat.odd_iff] at hm ⊢; omega
    rw [jacobiSym.at_neg_one hm, jacobiSym.at_neg_one hn, ZMod.χ₄_nat_mod_four m,
      ZMod.χ₄_nat_mod_four n, h]
  recip_one := fun m n hm hn => jacobiSym.quadratic_reciprocity_one_mod_four hm hn
  recip_three := fun m n hm hn => jacobiSym.quadratic_reciprocity_three_mod_four hm hn
  exists_neg := fun p hp hodd => by
    have := Fact.mk hp
    have hp2 : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      rintro rfl
      exact absurd hodd (by decide)
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hp2
    have hk : ((u.val : ℕ) : ZMod p) = u := ZMod.natCast_zmod_val u
    have hjac : jacobiSym (u.val : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
      push_cast
      rw [hk]
      exact hu
    have hcop : ∀ m : ℕ, jacobiSym (m : ℤ) p = -1 → m.Coprime p := by
      intro m hm
      by_contra hc
      have h0 : jacobiSym (m : ℤ) p = 0 :=
        jacobiSym.eq_zero_iff_not_coprime.mpr (by rwa [Int.gcd_natCast_natCast])
      rw [h0] at hm
      norm_num at hm
    rcases Nat.even_or_odd u.val with he | ho
    · have h' : jacobiSym ((u.val + p : ℕ) : ℤ) p = -1 := by
        rw [← hjac]
        exact jacobiSym.mod_left' (by push_cast; exact Int.add_emod_right _ _)
      exact ⟨u.val + p, he.add_odd hodd, hcop _ h', h'⟩
    · exact ⟨u.val, ho, hcop _ hjac, hjac⟩

/-- **Terjanian's theorem (1977).**  For every odd prime `p`, an integer solution of
`x^(2p) + y^(2p) = z^(2p)` has `2p ∣ x` or `2p ∣ y`. -/
theorem terjanian {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ((2 * p : ℕ) : ℤ) ∣ x ∨ ((2 * p : ℕ) : ℤ) ∣ y :=
  FLTElem.Terjanian.terjanian jacobi_isQRSymbol hp hodd h

end FLTSide
