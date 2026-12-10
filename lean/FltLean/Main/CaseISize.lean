import FltLean.Main.SophieGermain
import FltLean.Main.ModSquare

/-!
# First case: size of the largest number, every odd prime

Main track (ELEMENTARY): integers, divisibility, Abel's formulas.

If `xᵖ + yᵖ = zᵖ` in positive integers with `x, y` coprime and `p ∤ z` (in particular in the
first case, `p ∤ xyz`), then `2^(p-1) < z`.

Reason: `x + y` is a `p`-th power `aᵖ` (`exists_pow_of_add_pow`), `a ≥ 2` because
`x + y ≥ 2`, and `x + y < 2z`.
-/

namespace FLTElem

/-- **Size when `p ∤ z`, every odd prime:** `2^(p-1) < z`. -/
theorem size_of_not_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) (hz : ¬ p ∣ z) :
    2 ^ (p - 1) < z := by
  obtain ⟨-, hxz, hyz⟩ := lt_add_of_add_pow hp.two_le hx hy h
  have hZ : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast h
  have hcop : IsCoprime (x : ℤ) (y : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have hz' : ¬ (p : ℤ) ∣ (z : ℤ) := by exact_mod_cast hz
  obtain ⟨a, -, ha, -⟩ := exists_pow_of_add_pow hp hodd hcop hZ hz'
  have h2 : (2 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by
    have h1 : (1 : ℤ) ≤ x := by exact_mod_cast hx
    have h1' : (1 : ℤ) ≤ y := by exact_mod_cast hy
    linarith
  have ha2 : (2 : ℤ) ≤ a := by
    by_contra hlt
    rcases le_or_gt a 0 with h0 | h0
    · have h3 := hodd.pow_nonpos h0
      rw [← ha] at h3
      linarith
    · have ha1 : a = 1 := by omega
      rw [ha1, one_pow] at ha
      linarith
  have h3 : (2 : ℤ) ^ p ≤ (x : ℤ) + (y : ℤ) := by
    rw [ha]
    exact pow_le_pow_left₀ (by norm_num) ha2 p
  have h4 : 2 ^ p ≤ x + y := by exact_mod_cast h3
  have h5 : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have e : p = p - 1 + 1 := by
      have := hp.pos
      omega
    rw [← pow_succ', ← e]
  omega

/-- **First case, size, every odd prime:** a coprime solution with `p ∤ xyz` has
`2^(p-1) < z`. -/
theorem first_case_size {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) (hdiv : ¬ p ∣ x * y * z) :
    2 ^ (p - 1) < z :=
  size_of_not_dvd hp hodd hx hy hc h (fun hd => hdiv (hd.mul_left _))

end FLTElem
