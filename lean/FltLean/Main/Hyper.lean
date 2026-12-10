import FltLean.Main.UpToTen

/-!
# Fermat's equation and the equation `V² = Z^(2n) − 4·Uⁿ`

Integers only.  If `xⁿ + yⁿ = zⁿ` then `(xⁿ − yⁿ)² = z^(2n) − 4·(xy)ⁿ`.  So a solution of Fermat's
equation gives a solution of `V² = Z^(2n) − 4·Uⁿ` with `U = xy`, `Z = z`.

`Hyper n` says that this second equation has no solution in coprime integers `U, Z` other than
those with `U = 0` or `Z = 0`.  This file proves, for odd `n`, that `Hyper n` is EQUIVALENT to
Fermat's Last Theorem for `n`.  Nothing here proves either side: it is a change of problem.

Why it matters: `Z^(2n) − 4·Uⁿ` is the product of the `n` numbers `Z² − θU`, `θⁿ = 4`.  A descent
on this equation uses numbers built from the real `n`-th root of 2 and no roots of unity.
-/

namespace FLTElem

/-- The equation `V² = Z^(2n) − 4·Uⁿ` has only the solutions with `U = 0` or `Z = 0` among
coprime `U, Z`. -/
def Hyper (n : ℕ) : Prop :=
  ∀ U Z V : ℤ, IsCoprime U Z → V ^ 2 = Z ^ (2 * n) - 4 * U ^ n → U = 0 ∨ Z = 0

theorem hyper_identity (n : ℕ) (x y z : ℤ) (h : x ^ n + y ^ n = z ^ n) :
    (x ^ n - y ^ n) ^ 2 = z ^ (2 * n) - 4 * (x * y) ^ n := by
  rw [pow_mul', mul_pow, ← h]; ring

/-- A solution of Fermat's equation gives a solution of the second equation. -/
theorem flt_of_hyper {n : ℕ} (hn : n ≠ 0) (h : Hyper n) : FLT n := by
  intro a b c ha hb hc habc
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))
  have hdvd : g ^ n ∣ c ^ n := ⟨a' ^ n + b' ^ n, by rw [← habc]; ring⟩
  obtain ⟨c', rfl⟩ := (Nat.pow_dvd_pow_iff hn).mp hdvd
  have e : (a' ^ n + b' ^ n) * g ^ n = c' ^ n * g ^ n := by
    calc (a' ^ n + b' ^ n) * g ^ n = (a' * g) ^ n + (b' * g) ^ n := by ring
      _ = (g * c') ^ n := habc
      _ = c' ^ n * g ^ n := by ring
  have e' : a' ^ n + b' ^ n = c' ^ n := Nat.eq_of_mul_eq_mul_right (pow_pos hg n) e
  have hZ : (a' : ℤ) ^ n + (b' : ℤ) ^ n = (c' : ℤ) ^ n := by exact_mod_cast e'
  have hab : IsCoprime (a' : ℤ) (b' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hac : IsCoprime (a' : ℤ) (c' : ℤ) := by
    have h1 : IsCoprime ((a' : ℤ) ^ n) ((b' : ℤ) ^ n + (a' : ℤ) ^ n * 1) :=
      (hab.pow (m := n) (n := n)).add_mul_left_right 1
    have h2 : (b' : ℤ) ^ n + (a' : ℤ) ^ n * 1 = (c' : ℤ) ^ n := by linarith
    rw [h2] at h1
    exact (IsCoprime.pow_iff hnpos hnpos).mp h1
  have hbc : IsCoprime (b' : ℤ) (c' : ℤ) := by
    have h1 : IsCoprime ((b' : ℤ) ^ n) ((a' : ℤ) ^ n + (b' : ℤ) ^ n * 1) :=
      (hab.symm.pow (m := n) (n := n)).add_mul_left_right 1
    have h2 : (a' : ℤ) ^ n + (b' : ℤ) ^ n * 1 = (c' : ℤ) ^ n := by linarith
    rw [h2] at h1
    exact (IsCoprime.pow_iff hnpos hnpos).mp h1
  have hU : IsCoprime ((a' : ℤ) * b') c' := IsCoprime.mul_left hac hbc
  rcases h _ _ _ hU (hyper_identity n _ _ _ hZ) with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · have : a' = 0 := by exact_mod_cast h1
      exact ha (by rw [this]; simp)
    · have : b' = 0 := by exact_mod_cast h1
      exact hb (by rw [this]; simp)
  · have : c' = 0 := by exact_mod_cast h0
    exact hc (by rw [this]; simp)

/-- Fermat's Last Theorem for an odd exponent, stated for integers of any sign. -/
theorem FLT.int {n : ℕ} (hodd : Odd n) (h : FLT n) {x y z : ℤ} (e : x ^ n + y ^ n = z ^ n) :
    x = 0 ∨ y = 0 ∨ z = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨hx, hy, hz⟩ := hne
  -- a solution in positive integers is impossible
  have pos : ∀ p q r : ℤ, 0 < p → 0 < q → 0 < r → p ^ n + q ^ n = r ^ n → False := by
    intro p q r hp hq hr hpq
    lift p to ℕ using hp.le
    lift q to ℕ using hq.le
    lift r to ℕ using hr.le
    exact h p q r (by exact_mod_cast hp.ne') (by exact_mod_cast hq.ne') (by exact_mod_cast hr.ne')
      (by exact_mod_cast hpq)
  have hneg : ∀ t : ℤ, (-t) ^ n = -t ^ n := fun t => hodd.neg_pow t
  have hpow_pos : ∀ t : ℤ, 0 < t → 0 < t ^ n := fun t ht => pow_pos ht n
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy' <;>
    rcases lt_or_gt_of_ne hz with hz' | hz'
  · -- x < 0, y < 0, z < 0
    exact pos (-x) (-y) (-z) (by linarith) (by linarith) (by linarith)
      (by rw [hneg, hneg, hneg]; linarith)
  · -- x < 0, y < 0, z > 0 : left side negative, right side positive
    have h1 := hpow_pos (-x) (by linarith)
    have h2 := hpow_pos (-y) (by linarith)
    have h3 := hpow_pos z hz'
    rw [hneg] at h1 h2
    linarith
  · -- x < 0, y > 0, z < 0 : (-z)^n + y^n = (-x)^n
    exact pos (-z) y (-x) (by linarith) hy' (by linarith) (by rw [hneg, hneg]; linarith)
  · -- x < 0, y > 0, z > 0 : (-x)^n + z^n = y^n
    exact pos (-x) z y (by linarith) hz' hy' (by rw [hneg]; linarith)
  · -- x > 0, y < 0, z < 0 : x^n + (-z)^n = (-y)^n
    exact pos x (-z) (-y) hx' (by linarith) (by linarith) (by rw [hneg, hneg]; linarith)
  · -- x > 0, y < 0, z > 0 : z^n + (-y)^n = x^n
    exact pos z (-y) x hz' (by linarith) hx' (by rw [hneg]; linarith)
  · -- x > 0, y > 0, z < 0 : left side positive, right side negative
    have h1 := hpow_pos x hx'
    have h2 := hpow_pos y hy'
    have h3 := hpow_pos (-z) (by linarith)
    rw [hneg] at h3
    linarith
  · exact pos x y z hx' hy' hz' e

/-- Conversely a solution of the second equation gives a solution of Fermat's equation. -/
theorem hyper_of_flt {n : ℕ} (hodd : Odd n) (h : FLT n) : Hyper n := by
  intro U Z V hcop hV
  have hn : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hodd
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hZ2 : Z ^ (2 * n) = (Z ^ n) ^ 2 := by rw [pow_mul']
  have hprod : (Z ^ n - V) * (Z ^ n + V) = 4 * U ^ n := by rw [hZ2] at hV; linear_combination -hV
  -- both factors are even
  have heven : (2 : ℤ) ∣ Z ^ n - V := by
    by_contra hnot
    have h1 : (Z ^ n - V) % 2 = 1 := by omega
    have h2 : (Z ^ n + V) % 2 = 1 := by omega
    have h3 : ((Z ^ n - V) * (Z ^ n + V)) % 2 = 1 := by rw [Int.mul_emod, h1, h2]; rfl
    rw [hprod] at h3
    omega
  obtain ⟨A, hA⟩ := heven
  have hB : Z ^ n + V = 2 * (Z ^ n - A) := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = Z ^ n - A := ⟨_, rfl⟩
  have hsum : A + B = Z ^ n := by rw [hBdef]; ring
  have hmul : A * B = U ^ n := by
    have : (4 : ℤ) * (A * B) = 4 * U ^ n := by
      rw [← hprod, hA, hB, hBdef]; ring
    exact mul_left_cancel₀ (by norm_num) this
  have hcopAB : IsCoprime A B := by
    have h1 : IsCoprime (A * B) (A + B) := by
      rw [hmul, hsum]; exact hcop.pow
    have h2 : IsCoprime A (A + B) := h1.of_mul_left_left
    have h3 : IsCoprime A (B + A * 1) := by rw [mul_one, add_comm]; exact h2
    exact h3.of_add_mul_left_right
  obtain ⟨s, hs⟩ := eq_pow_of_mul_eq_pow_left hcopAB hodd hmul
  obtain ⟨t, ht⟩ := eq_pow_of_mul_eq_pow_right hcopAB hodd hmul
  have hfer : s ^ n + t ^ n = Z ^ n := by rw [← hs, ← ht]; exact hsum
  rcases FLT.int hodd h hfer with h0 | h0 | h0
  · left
    have : U ^ n = 0 := by rw [← hmul, hs, h0, zero_pow hn, zero_mul]
    exact pow_eq_zero_iff hn |>.mp this
  · left
    have : U ^ n = 0 := by rw [← hmul, ht, h0, zero_pow hn, mul_zero]
    exact pow_eq_zero_iff hn |>.mp this
  · right; exact h0

/-- **For odd `n`, Fermat's Last Theorem for `n` is the statement `Hyper n`.** -/
theorem flt_iff_hyper {n : ℕ} (hodd : Odd n) : FLT n ↔ Hyper n :=
  ⟨hyper_of_flt hodd, flt_of_hyper (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)⟩

/-- The target for exponent 11. -/
theorem flt_eleven_iff : FLT 11 ↔ Hyper 11 := flt_iff_hyper (by decide)

/-- Already known in this project for 3, 5, 7: the second equation has only trivial solutions. -/
theorem hyper_three : Hyper 3 := hyper_of_flt (by decide) flt_three
theorem hyper_five : Hyper 5 := hyper_of_flt (by decide) flt_five
theorem hyper_seven : Hyper 7 := hyper_of_flt (by decide) flt_seven

end FLTElem
