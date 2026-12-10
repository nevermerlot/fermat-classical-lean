import FltLean.Main.EvenProgression
import FltLean.Main.TerjanianInt
import FltLean.Main.CaseII

/-!
# Even exponents `2p`: which of the two numbers carries `p`

`even_exponent_progression` gives `a^p + b^p = 2c^p`, `a^p − b^p = (2e)^p`, `x = 2ec`, `y = ±ab`
and `p ∣ e·c`.  Here: **`p² ∣ e` and `p ∤ c`**, so `2p² ∣ x`.

Proof.  Put `w = ab` (so `w = ±y`).  Then `2z^p = a^(2p) + b^(2p)` and `2(z^p − w^p) = (2e)^(2p)`,
and `z ≡ w ≡ 1 (mod 4)`.  If `p ∤ e`, the quotient `(z^p − w^p)/(z − w)` is prime to `2(z − w)`,
so it is a perfect square; that contradicts `TerjanianInt.Qz_not_sq`.  So `p ∣ e`; then
`b^p + (2e)^p = a^p` is a solution for the exponent `p` in the second case, where `p² ∣ 2e`.

This sharpens Terjanian's theorem.  It does not prove FLT for the exponent `2p`.
-/

namespace FLTElem

open TerjanianInt
open Four (eq_of_sq_eq_pos)
open Seven (not_coprime_of_prime_dvd)
open Three (not_coprime_even)

/-- The square of an odd integer is `1` modulo `8`. -/
lemma sq_modEq_one {u : ℤ} (hu : Odd u) : u ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨k, rfl⟩ := hu
  rw [Int.modEq_iff_dvd]
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨-(2 * j ^ 2 + j), by ring⟩
  · exact ⟨-(2 * j ^ 2 + 3 * j + 1), by ring⟩

/-- For odd `p`: `u^p ≡ 1 (mod 4)` forces `u ≡ 1 (mod 4)`. -/
lemma modEq_one_of_pow {p : ℕ} (hodd : Odd p) {u : ℤ} (h : u ^ p ≡ 1 [ZMOD 4]) :
    u ≡ 1 [ZMOD 4] := by
  have hp0 : p ≠ 0 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have huo : Odd u := by
    by_contra hne
    have h2 : Even (u ^ p) := (Int.not_odd_iff_even.mp hne).pow_of_ne_zero hp0
    unfold Int.ModEq at h
    rw [Int.even_iff] at h2
    omega
  have h4 : u % 4 = 1 ∨ u % 4 = 3 := by rw [Int.odd_iff] at huo; omega
  rcases h4 with h4 | h4
  · unfold Int.ModEq
    omega
  · exfalso
    have h5 : u ≡ -1 [ZMOD 4] := by unfold Int.ModEq; omega
    have h6 := h5.pow p
    rw [hodd.neg_one_pow] at h6
    have h7 := h.symm.trans h6
    unfold Int.ModEq at h7
    omega

/-- **Even exponent `2p`, sharpened.** -/
theorem even_exponent_sharp {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ∃ a b c e : ℤ, 0 < c ∧ 0 < e ∧ a ^ p + b ^ p = 2 * c ^ p ∧ a ^ p - b ^ p = (2 * e) ^ p ∧
      x = 2 * e * c ∧ (y = a * b ∨ y = -(a * b)) ∧ (p : ℤ) ^ 2 ∣ e ∧ ¬ (p : ℤ) ∣ c := by
  obtain ⟨a, b, c, e, hc, he, h1, h2, hxe', hyab, -⟩ :=
    even_exponent_progression hp hodd hx hy hz hxy hxe h
  refine ⟨a, b, c, e, hc, he, h1, h2, hxe', hyab, ?_⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at hodd
    omega
  have hp2 : IsCoprime (p : ℤ) 2 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd).symm :
      IsCoprime ((p : ℕ) : ℤ) ((2 : ℕ) : ℤ))
  have hyo : Odd y := by
    by_contra hne
    exact not_coprime_even hxe (Int.not_odd_iff_even.mp hne) hxy
  have hwo : Odd (a * b) := by
    rcases hyab with h' | h'
    · rw [← h']; exact hyo
    · have e1 : a * b = -y := by rw [h']; ring
      rw [e1]; exact hyo.neg
  obtain ⟨hao, hbo⟩ := Int.odd_mul.mp hwo
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact absurd hao (by decide)
  have hw2 : y ^ 2 = (a * b) ^ 2 := by
    rcases hyab with h' | h'
    · rw [h']
    · rw [h']; ring
  -- the three identities
  have hxp : 2 * x ^ p = (a ^ p) ^ 2 - (b ^ p) ^ 2 := by
    rw [hxe', mul_pow, ← h2]
    linear_combination (-(a ^ p - b ^ p)) * h1
  have hyp : (y ^ p) ^ 2 = (a ^ p) ^ 2 * (b ^ p) ^ 2 := by
    calc (y ^ p) ^ 2 = (y ^ 2) ^ p := by ring
      _ = ((a * b) ^ 2) ^ p := by rw [hw2]
      _ = (a ^ p) ^ 2 * (b ^ p) ^ 2 := by ring
  have hsum : (x ^ p) ^ 2 + (y ^ p) ^ 2 = (z ^ p) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm p 2]
    exact h
  have hzz : 2 * z ^ p = (a ^ p) ^ 2 + (b ^ p) ^ 2 := by
    have hA : 0 < (a ^ p) ^ 2 := by positivity
    apply eq_of_sq_eq_pos (by positivity) (add_pos_of_pos_of_nonneg hA (sq_nonneg _))
    linear_combination (-4 : ℤ) * hsum + 4 * hyp
      + (2 * x ^ p + ((a ^ p) ^ 2 - (b ^ p) ^ 2)) * hxp
  have hzw : 2 * (z ^ p - (a * b) ^ p) = ((2 * e) ^ p) ^ 2 := by
    rw [← h2, mul_pow]
    linear_combination hzz
  -- residues modulo 4
  have ha8 : (a ^ p) ^ 2 ≡ 1 [ZMOD 8] := by
    have e1 : (a ^ p) ^ 2 = (a ^ 2) ^ p := by ring
    rw [e1]
    simpa using (sq_modEq_one hao).pow p
  have hb8 : (b ^ p) ^ 2 ≡ 1 [ZMOD 8] := by
    have e1 : (b ^ p) ^ 2 = (b ^ 2) ^ p := by ring
    rw [e1]
    simpa using (sq_modEq_one hbo).pow p
  have hz4 : z ≡ 1 [ZMOD 4] := by
    apply modEq_one_of_pow hodd
    have h8 := ha8.add hb8
    rw [← hzz] at h8
    unfold Int.ModEq at h8 ⊢
    omega
  have hw4 : a * b ≡ 1 [ZMOD 4] := by
    apply modEq_one_of_pow hodd
    obtain ⟨i, hi⟩ : ∃ i, p = i + 2 := ⟨p - 2, by omega⟩
    have e4 : (2 * e) ^ p = 4 * (e ^ 2 * (2 * e) ^ i) := by rw [hi]; ring
    rw [e4] at hzw
    have hdvd : (a * b) ^ p ≡ z ^ p [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨2 * (e ^ 2 * (2 * e) ^ i) ^ 2, ?_⟩
      have h' : 2 * (z ^ p - (a * b) ^ p) = 2 * (4 * (2 * (e ^ 2 * (2 * e) ^ i) ^ 2)) := by
        linear_combination hzw
      linarith
    have hzp : z ^ p ≡ 1 [ZMOD 4] := by simpa using hz4.pow p
    exact hdvd.trans hzp
  -- coprimality and z ≠ w
  obtain ⟨-, hzy⟩ := coprime_of_sol (p := 2 * p) (by omega) hxy h
  have hzwc : IsCoprime z (a * b) := by
    rcases hyab with h' | h'
    · rw [← h']; exact hzy
    · have e1 : a * b = -y := by rw [h']; ring
      rw [e1]; exact hzy.neg_right
  have he2pos : 0 < ((2 * e) ^ p) ^ 2 := by positivity
  have hne : z ≠ a * b := by
    intro heq
    rw [heq, sub_self, mul_zero] at hzw
    linarith
  -- p ∣ e
  have hpe : (p : ℤ) ∣ e := by
    by_contra hpe
    have hQmul := Qz_mul_sub z (a * b) p
    have hprod : Qz z (a * b) p * (2 * (z - a * b)) = ((2 * e) ^ p) ^ 2 := by
      linear_combination 2 * hQmul + hzw
    have hQodd : Odd (Qz z (a * b) p) := by
      have h4 := Qz_modEq hz4 hw4 p
      unfold Int.ModEq at h4
      rw [Int.odd_iff]
      rw [Nat.odd_iff] at hodd
      omega
    have hcop : IsCoprime (Qz z (a * b) p) (z - a * b) := by
      by_contra hg
      obtain ⟨r, hr, hr1, hr2⟩ := exists_prime_dvd_of_not_coprime hg
      have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
      obtain ⟨t, ht⟩ := Qz_sub_dvd z (a * b) (p - 1)
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      have hc' : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := hp.one_le; omega
      rw [hp1, hc'] at ht
      have h3 : (r : ℤ) ∣ (p : ℤ) * (a * b) ^ (p - 1) := by
        have e1 : (p : ℤ) * (a * b) ^ (p - 1) = Qz z (a * b) p - (z - a * b) * t := by
          rw [ht]; ring
        rw [e1]
        exact dvd_sub hr1 (Dvd.dvd.mul_right hr2 t)
      rcases hrZ.dvd_or_dvd h3 with h4 | h4
      · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp h4)
        subst hrp
        have h5 : (r : ℤ) ∣ ((2 * e) ^ r) ^ 2 := by
          rw [← hprod]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hr2 2) _
        have h6 : (r : ℤ) ∣ 2 * e := hpZ.dvd_of_dvd_pow (hpZ.dvd_of_dvd_pow h5)
        exact hpe (hp2.dvd_of_dvd_mul_left h6)
      · have h5 : (r : ℤ) ∣ a * b := prime_dvd_of_dvd_pow hr h4
        have h6 : (r : ℤ) ∣ z := by
          have e1 : z = (z - a * b) + a * b := by ring
          rw [e1]
          exact dvd_add hr2 h5
        exact not_coprime_of_prime_dvd hr h6 h5 hzwc
    have hcop2 : IsCoprime (Qz z (a * b) p) (2 * (z - a * b)) :=
      (isCoprime_two_of_odd hQodd).mul_right hcop
    obtain ⟨s, hs | hs⟩ := Int.sq_of_isCoprime hcop2 hprod
    · exact Qz_not_sq hp hodd hz4 hw4 hne hzwc s hs
    · have hpos := Qz_pos hne hodd
      nlinarith [sq_nonneg s]
  -- a, b coprime
  have hx2e : x = (2 * e) * c := hxe'
  have habc : IsCoprime a b := by
    by_contra hg
    obtain ⟨r, hr, hr1, hr2⟩ := exists_prime_dvd_of_not_coprime hg
    have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    have h3 : (r : ℤ) ∣ (2 * e) ^ p := by
      rw [← h2]
      exact dvd_sub (dvd_pow hr1 hp0) (dvd_pow hr2 hp0)
    have h4 : (r : ℤ) ∣ x := by
      rw [hx2e]
      exact Dvd.dvd.mul_right (hrZ.dvd_of_dvd_pow h3) c
    have h5 : (r : ℤ) ∣ y := by
      rcases hyab with h' | h'
      · rw [h']; exact Dvd.dvd.mul_right hr1 b
      · rw [h']; exact (dvd_neg).mpr (Dvd.dvd.mul_right hr1 b)
    exact not_coprime_of_prime_dvd hr h4 h5 hxy
  constructor
  · -- p² ∣ e, from the second case of the exponent p
    have heq : a ^ p + (-b) ^ p = (2 * e) ^ p := by rw [hodd.neg_pow]; linarith
    have h3 := sq_dvd_of_dvd hp hodd habc.neg_right heq (Dvd.dvd.mul_left hpe 2)
    exact (hp2.pow_left).dvd_of_dvd_mul_left h3
  · -- p ∤ c
    intro hpc
    have h3 : (p : ℤ) ∣ 2 * a ^ p := by
      have e1 : 2 * a ^ p = 2 * c ^ p + (2 * e) ^ p := by linear_combination h1 + h2
      rw [e1]
      exact dvd_add (Dvd.dvd.mul_left (dvd_pow hpc hp0) 2)
        (dvd_pow (Dvd.dvd.mul_left hpe 2) hp0)
    have hpa : (p : ℤ) ∣ a := hpZ.dvd_of_dvd_pow (hp2.dvd_of_dvd_mul_left h3)
    have hpy : (p : ℤ) ∣ y := by
      rcases hyab with h' | h'
      · rw [h']; exact Dvd.dvd.mul_right hpa b
      · rw [h']; exact (dvd_neg).mpr (Dvd.dvd.mul_right hpa b)
    have hpx : (p : ℤ) ∣ x := by
      rw [hxe']
      exact Dvd.dvd.mul_left hpc _
    exact not_coprime_of_prime_dvd hp hpx hpy hxy

/-- In a solution of `x^(2p) + y^(2p) = z^(2p)` with `x` even: `2p² ∣ x`. -/
theorem two_mul_sq_dvd_of_even_exponent {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) : 2 * (p : ℤ) ^ 2 ∣ x := by
  obtain ⟨a, b, c, e, -, -, -, -, hxe', -, hpe, -⟩ :=
    even_exponent_sharp hp hodd hx hy hz hxy hxe h
  rw [hxe', mul_assoc]
  exact mul_dvd_mul_left 2 (Dvd.dvd.mul_right hpe c)

end FLTElem
