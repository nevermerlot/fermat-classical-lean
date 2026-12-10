import FltLean.Main.EvenSharp
import FltLean.Main.PowSubSq

/-!
# Even exponents `2p`: three `2p`-th powers and `8 ∣ x`

In a solution of `x^(2p) + y^(2p) = z^(2p)` (positive, coprime, `x` even, `p` an odd prime):

* `z − x`, `z + x` and `x² + y²` are `2p`-th powers;
* `8 ∣ x`.

Proof.  With `a, b` from `even_exponent_sharp`: `z^p − x^p = (b^p)²` and `z^p + x^p = (a^p)²`, and
`p ∤ ab` because `p ∣ x`.  So `z − x` and `(z^p − x^p)/(z − x)` are coprime with product a square
and a `p`-th power; each is both.  The quotient is an odd square, so it is `1` modulo `8`; it is
also `z² + zx + x²` modulo `8`, which forces `8 ∣ x(z + x)`.

These are necessary conditions.  They do not prove FLT for the exponent `2p`.
-/

namespace FLTElem

open TerjanianInt
open Four (eq_of_sq_eq_pos)
open Seven (not_coprime_of_prime_dvd)
open Three (not_coprime_even)

/-- For `z` odd and `x` even, `(z^n − x^n)/(z − x) ≡ z² + zx + x² (mod 8)` for odd `n ≥ 3`. -/
lemma Qz_mod_eight {z x : ℤ} (hz : Odd z) (hx : Even x) (i : ℕ) :
    Qz z x (2 * i + 3) ≡ z ^ 2 + z * x + x ^ 2 [ZMOD 8] := by
  have hz8 := sq_modEq_one hz
  obtain ⟨w, rfl⟩ := hx
  induction i with
  | zero =>
    have e : Qz z (w + w) (2 * 0 + 3) = z ^ 2 + z * (w + w) + (w + w) ^ 2 := by
      simp [Qz]; ring
    rw [e]
  | succ i ih =>
    have e : 2 * (i + 1) + 3 = 2 * i + 3 + 1 + 1 := by ring
    rw [e]
    have e2 : Qz z (w + w) (2 * i + 3 + 1 + 1)
        = z ^ 2 * Qz z (w + w) (2 * i + 3)
          + 8 * (w ^ 3 * (w + w) ^ (2 * i) * (z + (w + w))) := by
      show z * (z * Qz z (w + w) (2 * i + 3) + (w + w) ^ (2 * i + 3))
          + (w + w) ^ (2 * i + 3 + 1) = _
      ring
    rw [e2]
    have h1 := hz8.mul ih
    rw [one_mul] at h1
    have h2 : z ^ 2 * Qz z (w + w) (2 * i + 3)
        + 8 * (w ^ 3 * (w + w) ^ (2 * i) * (z + (w + w)))
        ≡ z ^ 2 * Qz z (w + w) (2 * i + 3) [ZMOD 8] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(w ^ 3 * (w + w) ^ (2 * i) * (z + (w + w))), by ring⟩
    exact h2.trans h1

/-- If `A` is odd, `B` even, coprime, `A > B`, `A^p − B^p = (w^p)²` and `p ∤ w`, then `8 ∣ B`. -/
theorem eight_dvd_of_pow_sub_pow_eq_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) {A B w : ℤ}
    (hAB : IsCoprime A B) (hpos : 0 < A - B) (hA : Odd A) (hB : Even B) (hw : ¬ (p : ℤ) ∣ w)
    (h : A ^ p - B ^ p = (w ^ p) ^ 2) : (8 : ℤ) ∣ B := by
  obtain ⟨-, s, hs⟩ := sub_eq_pow_of_pow_sub_pow_eq_sq hp hodd hAB hpos hw h
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp2 := hp.two_le
  obtain ⟨i, hi⟩ : ∃ i, p = 2 * i + 3 := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m - 1, by omega⟩
  have hQ8 := Qz_mod_eight hA hB i
  rw [← hi, hs] at hQ8
  have hso : Odd s := by
    have h1 : Odd (A ^ p - B ^ p) := (hA.pow).sub_even (hB.pow_of_ne_zero hp0)
    rw [← Qz_mul_sub A B p, hs] at h1
    have h2 : Odd (s ^ 2) := (Int.odd_mul.mp h1).2
    by_contra hne
    have h3 : Even (s ^ 2) := (Int.not_odd_iff_even.mp hne).pow_of_ne_zero two_ne_zero
    exact (Int.not_odd_iff_even.mpr h3) h2
  have d1 := Int.modEq_iff_dvd.mp hQ8
  have d2 := Int.modEq_iff_dvd.mp (sq_modEq_one hso)
  have d3 := Int.modEq_iff_dvd.mp (sq_modEq_one hA)
  have d4 : (8 : ℤ) ∣ B * (A + B) := by
    have e : B * (A + B) = ((A ^ 2 + A * B + B ^ 2) - s ^ 2) - (1 - s ^ 2) + (1 - A ^ 2) := by
      ring
    rw [e]
    exact dvd_add (dvd_sub d1 d2) d3
  have hc8 : IsCoprime (8 : ℤ) (A + B) := by
    have h8 : (8 : ℤ) = 2 ^ 3 := by norm_num
    rw [h8]
    exact ((isCoprime_two_of_odd (hA.add_even hB)).pow_right).symm
  exact hc8.dvd_of_dvd_mul_right d4

/-- **Even exponent `2p`: three `2p`-th powers, and `8 ∣ x`.** -/
theorem even_exponent_powers {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    (∃ u : ℤ, z - x = u ^ (2 * p)) ∧ (∃ v : ℤ, z + x = v ^ (2 * p)) ∧
      (∃ g : ℤ, x ^ 2 + y ^ 2 = g ^ (2 * p)) ∧ (8 : ℤ) ∣ x := by
  obtain ⟨a, b, c, e, hc, he, h1, h2, hxe', hyab, hpe2, hpc⟩ :=
    even_exponent_sharp hp hodd hx hy hz hxy hxe h
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp2 := hp.two_le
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
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact absurd hbo (by decide)
  have hw2 : y ^ 2 = (a * b) ^ 2 := by
    rcases hyab with h' | h'
    · rw [h']
    · rw [h']; ring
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
  have hminus : z ^ p - x ^ p = (b ^ p) ^ 2 := by
    have h' : 2 * (z ^ p - x ^ p) = 2 * (b ^ p) ^ 2 := by linear_combination hzz - hxp
    linarith
  have hplus : z ^ p - (-x) ^ p = (a ^ p) ^ 2 := by
    rw [hodd.neg_pow]
    have h' : 2 * (z ^ p + x ^ p) = 2 * (a ^ p) ^ 2 := by linear_combination hzz + hxp
    linarith
  obtain ⟨hzx, hzy⟩ := coprime_of_sol (p := 2 * p) (by omega) hxy h
  have hpx : (p : ℤ) ∣ x := by
    rw [hxe']
    exact Dvd.dvd.mul_right
      (Dvd.dvd.mul_left ((dvd_pow_self (p : ℤ) two_ne_zero).trans hpe2) 2) c
  have hpy : ¬ (p : ℤ) ∣ y := fun hd => not_coprime_of_prime_dvd hp hpx hd hxy
  have hpz : ¬ (p : ℤ) ∣ z := fun hd => not_coprime_of_prime_dvd hp hd hpx hzx
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hd
    apply hpy
    rcases hyab with h' | h'
    · rw [h']; exact Dvd.dvd.mul_right hd b
    · rw [h']; exact (dvd_neg).mpr (Dvd.dvd.mul_right hd b)
  have hpb : ¬ (p : ℤ) ∣ b := by
    intro hd
    apply hpy
    rcases hyab with h' | h'
    · rw [h']; exact Dvd.dvd.mul_left hd a
    · rw [h']; exact (dvd_neg).mpr (Dvd.dvd.mul_left hd a)
  have hzo : Odd z := by
    by_contra hne
    exact not_coprime_even hxe (Int.not_odd_iff_even.mp hne) hzx.symm
  have hzx_pos : 0 < z - x := by
    by_contra hle
    have h3 : z ≤ x := by linarith
    have h4 : z ^ p ≤ x ^ p := hodd.strictMono_pow.monotone h3
    have h5 : 0 < (b ^ p) ^ 2 := by positivity
    linarith
  have hzx_pos' : 0 < z - (-x) := by linarith
  obtain ⟨⟨u, hu⟩, -⟩ := sub_eq_pow_of_pow_sub_pow_eq_sq hp hodd hzx hzx_pos hpb hminus
  obtain ⟨⟨v, hv⟩, -⟩ :=
    sub_eq_pow_of_pow_sub_pow_eq_sq hp hodd hzx.neg_right hzx_pos' hpa hplus
  have h8 := eight_dvd_of_pow_sub_pow_eq_sq hp hodd hzx hzx_pos hzo hxe hpb hminus
  have hsq : (x ^ 2) ^ p - (-(y ^ 2)) ^ p = (z ^ p) ^ 2 := by
    rw [hodd.neg_pow]
    linear_combination h
  have hcop2 : IsCoprime (x ^ 2) (-(y ^ 2)) := (hxy.pow).neg_right
  have hpos2 : 0 < x ^ 2 - (-(y ^ 2)) := by
    have := pow_pos hx 2
    have := sq_nonneg y
    linarith
  obtain ⟨⟨g, hg⟩, -⟩ := sub_eq_pow_of_pow_sub_pow_eq_sq hp hodd hcop2 hpos2 hpz hsq
  exact ⟨⟨u, hu⟩, ⟨v, by rw [← hv]; ring⟩, ⟨g, by rw [← hg]; ring⟩, h8⟩

/-- In a solution of `x^(2p) + y^(2p) = z^(2p)` with `x` even: `8p² ∣ x`. -/
theorem eight_mul_sq_dvd_of_even_exponent {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) : 8 * (p : ℤ) ^ 2 ∣ x := by
  obtain ⟨-, -, -, h8⟩ := even_exponent_powers hp hodd hx hy hz hxy hxe h
  have h2 := two_mul_sq_dvd_of_even_exponent hp hodd hx hy hz hxy hxe h
  have hp2 : (p : ℤ) ^ 2 ∣ x := (Dvd.intro_left 2 rfl).trans h2
  have hc : IsCoprime (8 : ℤ) ((p : ℤ) ^ 2) := by
    have h8' : (8 : ℤ) = 2 ^ 3 := by norm_num
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd) :
        IsCoprime ((2 : ℕ) : ℤ) ((p : ℕ) : ℤ))
    rw [h8']
    exact hcop.pow
  exact hc.mul_dvd h8 hp2

end FLTElem
