import FltLean.Main.CaseII
import FltLean.Main.ModSquare

/-!
# Second case: size of the largest number, every odd prime

Main track (ELEMENTARY): integers, divisibility, Abel's formulas.

If `xᵖ + yᵖ = zᵖ` in positive integers with `x, y` coprime and `p ∣ xyz`, then
`p^(2p-1) < 2z` (`case_two_size_strong`), and in particular `p^(p-1) < 2z` (`case_two_size`).

Reason: the two numbers not divisible by `p`, taken with the right signs, have a sum divisible
by `p^(2p-1)` (`pow_dvd_add_of_dvd`), and that sum is positive and below `2z`.
-/

namespace FLTElem

/-- In the second case the sum of the two other numbers is at least `p^(2p-1)`. -/
lemma pow_le_add_of_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v w : ℤ} (huv : IsCoprime u v)
    (h : u ^ p + v ^ p = w ^ p) (hw : (p : ℤ) ∣ w) (hpos : 0 < u + v) :
    (p : ℤ) ^ (2 * p - 1) ≤ u + v :=
  Int.le_of_dvd hpos (pow_dvd_add_of_dvd hp hodd huv h hw)

/-- **Second case, size, every odd prime (strong form):** `p^(2p-1) < 2z`. -/
theorem case_two_size_strong {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) (hdiv : p ∣ x * y * z) :
    p ^ (2 * p - 1) < 2 * z := by
  obtain ⟨-, hxz, hyz⟩ := lt_add_of_add_pow hp.two_le hx hy h
  have hZ : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast h
  have hcop : IsCoprime (x : ℤ) (y : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨hzx, hzy⟩ := coprime_of_sol hp.pos hcop hZ
  rcases (Nat.Prime.dvd_mul hp).mp hdiv with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · -- p ∣ x : use z^p + (-y)^p = x^p
      have h3 : (z : ℤ) ^ p + (-(y : ℤ)) ^ p = (x : ℤ) ^ p := by
        rw [hodd.neg_pow]; linarith
      have h4 : (0 : ℤ) < (z : ℤ) + -(y : ℤ) := by
        have : (y : ℤ) < z := by exact_mod_cast hyz
        linarith
      have h5 := pow_le_add_of_dvd hp hodd hzy.neg_right h3 (by exact_mod_cast h2) h4
      have h6 : ((p ^ (2 * p - 1) + y : ℕ) : ℤ) ≤ (z : ℤ) := by
        push_cast; linarith
      have h7 : p ^ (2 * p - 1) + y ≤ z := by exact_mod_cast h6
      omega
    · -- p ∣ y : use z^p + (-x)^p = y^p
      have h3 : (z : ℤ) ^ p + (-(x : ℤ)) ^ p = (y : ℤ) ^ p := by
        rw [hodd.neg_pow]; linarith
      have h4 : (0 : ℤ) < (z : ℤ) + -(x : ℤ) := by
        have : (x : ℤ) < z := by exact_mod_cast hxz
        linarith
      have h5 := pow_le_add_of_dvd hp hodd hzx.neg_right h3 (by exact_mod_cast h2) h4
      have h6 : ((p ^ (2 * p - 1) + x : ℕ) : ℤ) ≤ (z : ℤ) := by
        push_cast; linarith
      have h7 : p ^ (2 * p - 1) + x ≤ z := by exact_mod_cast h6
      omega
  · -- p ∣ z
    have h4 : (0 : ℤ) < (x : ℤ) + (y : ℤ) := by positivity
    have h5 := pow_le_add_of_dvd hp hodd hcop hZ (by exact_mod_cast h1) h4
    have h7 : p ^ (2 * p - 1) ≤ x + y := by exact_mod_cast h5
    omega

/-- **Second case, size, every odd prime:** `p^(p-1) < 2z`. -/
theorem case_two_size {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) (hdiv : p ∣ x * y * z) :
    p ^ (p - 1) < 2 * z :=
  lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega))
    (case_two_size_strong hp hodd hx hy hc h hdiv)

end FLTElem
