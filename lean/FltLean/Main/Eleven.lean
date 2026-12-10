import FltLean.Main.KeyImag
import FltLean.Main.CaseII
import FltLean.Main.Seven
import FltLean.Main.Size

/-!
# Exponent 11: what the form `a² + ab + 3b²` gives

Main track (ELEMENTARY): integers, divisibility, congruences, pairs of integers.

Gauss's identity for 11, written out with integers: for all `x, y`
`(x¹¹ + y¹¹)/(x + y) = A² + A·B + 3·B²` with
`A = x⁵ − x³y² − x²y³ − xy⁴ + y⁵`, `B = xy⁴ − x⁴y` (`cof_eq`).

Together with the pair lemma `Key11.key` this gives, for a coprime solution of
`x¹¹ + y¹¹ = z¹¹`:

* `eleven_dvd_of_cof_eq_pow`: if the cofactor is an 11-th power then `11 ∣ x·y·(x − y)`;
* `case_one`: `11 ∣ x·y·z` (first case, with no auxiliary prime);
* `case_two_structure`, `case_two_size`: if `11 ∣ z` and `z ≠ 0` then `z = 11·a·(c² + cd + 3d²)`
  with `11 ∣ a`, `11²⁰ ∣ d`, `d ≠ 0`, hence `11⁴³ ≤ 4·|z|`;
* `eleven_lower_bound`: in positive integers, the smallest of the three numbers exceeds `11³⁸`.

None of this proves the exponent 11: the second case is only bounded, not excluded.
-/

namespace FLTElem.Eleven

open FLTElem Finset

/-- First entry of the pair behind `(x¹¹ + y¹¹)/(x + y)`. -/
def A (x y : ℤ) : ℤ := x ^ 5 - x ^ 3 * y ^ 2 - x ^ 2 * y ^ 3 - x * y ^ 4 + y ^ 5

/-- Second entry of the pair behind `(x¹¹ + y¹¹)/(x + y)`. -/
def B (x y : ℤ) : ℤ := x * y ^ 4 - x ^ 4 * y

/-- `Q c d = 11·d·G c d`. -/
def G (c d : ℤ) : ℤ := c ^ 10 + 5 * c ^ 9 * d - 30 * c ^ 8 * d ^ 2 - 150 * c ^ 7 * d ^ 3
  + 42 * c ^ 6 * d ^ 4 + 672 * c ^ 5 * d ^ 5 + 390 * c ^ 4 * d ^ 6 - 525 * c ^ 3 * d ^ 7
  - 370 * c ^ 2 * d ^ 8 + 31 * c * d ^ 9 + 23 * d ^ 10

lemma p11 : Prime (11 : ℤ) := by
  have h := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 11)
  exact_mod_cast h

/-- Gauss's identity for 11 in integers. -/
lemma cof_eq (x y : ℤ) : cof 11 x y = Key11.N (A x y) (B x y) := by
  simp only [cof, Key11.N, A, B, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub]
  ring

lemma Q_eq (c d : ℤ) : Key11.Q c d = 11 * (d * G c d) := by
  unfold Key11.Q G
  ring

lemma G_eq (c d : ℤ) : ∃ k : ℤ, G c d = (2 * c + d) ^ 10 + 11 * k :=
  ⟨-93 * c ^ 10 - 465 * c ^ 9 * d - 1050 * c ^ 8 * d ^ 2 - 1410 * c ^ 7 * d ^ 3
    - 1218 * c ^ 6 * d ^ 4 - 672 * c ^ 5 * d ^ 5 - 270 * c ^ 4 * d ^ 6 - 135 * c ^ 3 * d ^ 7
    - 50 * c ^ 2 * d ^ 8 + c * d ^ 9 + 2 * d ^ 10, by unfold G; ring⟩

/-- The two entries are coprime when `x, y` are. -/
lemma isCoprime_A_B {x y : ℤ} (hxy : IsCoprime x y) : IsCoprime (A x y) (B x y) := by
  have h1 : IsCoprime (A x y) x := by
    have e : A x y = y ^ 5 + x * (x ^ 4 - x ^ 2 * y ^ 2 - x * y ^ 3 - y ^ 4) := by
      unfold A; ring
    rw [e]
    exact (hxy.symm.pow_left).add_mul_left_left _
  have h2 : IsCoprime (A x y) y := by
    have e : A x y = x ^ 5 + y * (y ^ 4 - x ^ 3 * y - x ^ 2 * y ^ 2 - x * y ^ 3) := by
      unfold A; ring
    rw [e]
    exact (hxy.pow_left).add_mul_left_left _
  have hxd : IsCoprime x (x - y) := by
    have e : x - y = -(y + x * (-1)) := by ring
    rw [e]
    exact (hxy.add_mul_left_right (-1)).neg_right
  have h3 : IsCoprime (A x y) (x - y) := by
    have e : A x y = -x ^ 5 + (x - y) * (2 * x ^ 4 + 2 * x ^ 3 * y + x ^ 2 * y ^ 2 - y ^ 4) := by
      unfold A; ring
    rw [e]
    exact (hxd.pow_left.neg_left).add_mul_left_left _
  have hq : IsCoprime (x * y ^ 4) (x ^ 2 + x * y + y ^ 2) := by
    have a1 : IsCoprime x (x ^ 2 + x * y + y ^ 2) := by
      have e : x ^ 2 + x * y + y ^ 2 = y ^ 2 + x * (x + y) := by ring
      rw [e]
      exact (hxy.pow_right).add_mul_left_right _
    have a2 : IsCoprime y (x ^ 2 + x * y + y ^ 2) := by
      have e : x ^ 2 + x * y + y ^ 2 = x ^ 2 + y * (x + y) := by ring
      rw [e]
      exact (hxy.symm.pow_right).add_mul_left_right _
    exact a1.mul_left a2.pow_left
  have h4 : IsCoprime (A x y) (x ^ 2 + x * y + y ^ 2) := by
    have e : A x y = -(x * y ^ 4)
        + (x ^ 2 + x * y + y ^ 2) * (x ^ 3 - x ^ 2 * y - x * y ^ 2 + y ^ 3) := by
      unfold A; ring
    rw [e]
    exact hq.neg_left.add_mul_left_left _
  have e : B x y = -(x * y * (x - y) * (x ^ 2 + x * y + y ^ 2)) := by
    unfold B; ring
  rw [e]
  exact (((h1.mul_right h2).mul_right h3).mul_right h4).neg_right

/-- `-3` is not a square modulo 11. -/
lemma eleven_dvd_of_dvd_quad {x y : ℤ} (h : (11 : ℤ) ∣ x ^ 2 + x * y + y ^ 2) : (11 : ℤ) ∣ x := by
  have key : ∀ a b : ZMod 11, a ^ 2 + a * b + b ^ 2 = 0 → a = 0 := by decide
  have h' : ((x ^ 2 + x * y + y ^ 2 : ℤ) : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by exact_mod_cast h)
  push_cast at h'
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp (key _ _ h')
  exact_mod_cast h2

/-- **The condition from the pair lemma.** If the cofactor `(x¹¹ + y¹¹)/(x + y)` is an 11-th
power (as it is in the first case), then `11 ∣ x·y·(x − y)`. -/
theorem eleven_dvd_of_cof_eq_pow {x y α : ℤ} (hxy : IsCoprime x y) (h : cof 11 x y = α ^ 11) :
    (11 : ℤ) ∣ x * y * (x - y) := by
  rw [cof_eq] at h
  obtain ⟨c, d, -, hB, -⟩ := Key11.key (isCoprime_A_B hxy) h
  have h11 : (11 : ℤ) ∣ B x y := by
    rw [hB, Q_eq]
    exact dvd_mul_right _ _
  have e : B x y = -(x * y * (x - y)) * (x ^ 2 + x * y + y ^ 2) := by
    unfold B; ring
  rw [e] at h11
  rcases p11.dvd_or_dvd h11 with h1 | h1
  · exact dvd_neg.mp h1
  · exact ((eleven_dvd_of_dvd_quad h1).mul_right y).mul_right (x - y)

/-- **First case of exponent 11, with no auxiliary prime.** In a coprime solution, 11 divides
one of the three numbers. -/
theorem case_one {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 11 + y ^ 11 = z ^ 11) :
    (11 : ℤ) ∣ x * y * z := by
  by_contra hn
  have hx : ¬ (11 : ℤ) ∣ x := fun hd => hn ((hd.mul_right y).mul_right z)
  have hy : ¬ (11 : ℤ) ∣ y := fun hd => hn ((hd.mul_left x).mul_right z)
  have hz : ¬ (11 : ℤ) ∣ z := fun hd => hn (hd.mul_left (x * y))
  have hp : Nat.Prime 11 := by norm_num
  have hodd : Odd 11 := by decide
  obtain ⟨-, α, -, hα⟩ := exists_pow_of_add_pow hp hodd hxy h (by exact_mod_cast hz)
  have d1 := eleven_dvd_of_cof_eq_pow hxy hα
  have hxy' : (11 : ℤ) ∣ x - y := by
    rcases p11.dvd_or_dvd d1 with h1 | h1
    · rcases p11.dvd_or_dvd h1 with h2 | h2
      · exact absurd h2 hx
      · exact absurd h2 hy
    · exact h1
  obtain ⟨hzx, -⟩ := coprime_of_sol (by norm_num : 0 < 11) hxy h
  have h2 : z ^ 11 + (-x) ^ 11 = y ^ 11 := by
    rw [hodd.neg_pow]; linarith
  obtain ⟨-, β, -, hβ⟩ := exists_pow_of_add_pow hp hodd hzx.neg_right h2 (by exact_mod_cast hy)
  have d2 := eleven_dvd_of_cof_eq_pow hzx.neg_right hβ
  have hzx' : (11 : ℤ) ∣ z + x := by
    rcases p11.dvd_or_dvd d2 with h1 | h1
    · rcases p11.dvd_or_dvd h1 with h3 | h3
      · exact absurd h3 hz
      · exact absurd (dvd_neg.mp h3) hx
    · have e : z - -x = z + x := by ring
      rwa [e] at h1
  have a1 : (11 : ℤ) ∣ x ^ 11 - y ^ 11 := hxy'.trans (sub_dvd_pow_sub_pow x y 11)
  have a2 : (11 : ℤ) ∣ z ^ 11 + x ^ 11 := hzx'.trans (hodd.add_dvd_pow_add_pow z x)
  have a3 : (11 : ℤ) ∣ 3 * x ^ 11 := by
    have e : 3 * x ^ 11 = (z ^ 11 + x ^ 11) + (x ^ 11 - y ^ 11) := by linarith
    rw [e]
    exact dvd_add a2 a1
  have a4 : (11 : ℤ) ∣ x ^ 11 := by
    rcases p11.dvd_or_dvd a3 with h1 | h1
    · exact absurd h1 (by decide)
    · exact h1
  exact hx (p11.dvd_of_dvd_pow a4)

/-- The quartic factor of `2A + B` does not vanish at coprime integers (look modulo 3). -/
lemma quartic_ne_zero {x y : ℤ} (hxy : IsCoprime x y) :
    2 * x ^ 4 - 3 * x ^ 3 * y + x ^ 2 * y ^ 2 - 3 * x * y ^ 3 + 2 * y ^ 4 ≠ 0 := by
  intro h0
  have key : ∀ a b : ZMod 3,
      2 * a ^ 4 - 3 * a ^ 3 * b + a ^ 2 * b ^ 2 - 3 * a * b ^ 3 + 2 * b ^ 4 = 0 →
        a = 0 ∧ b = 0 := by decide
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h0
  push_cast at h'
  obtain ⟨ha, hb⟩ := key _ _ h'
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp ha
  have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hb
  exact Seven.not_coprime_of_prime_dvd (by norm_num : Nat.Prime 3) hx hy hxy

/-- **Second case of exponent 11: shape of the member divisible by 11.** -/
theorem case_two_structure {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 11 + y ^ 11 = z ^ 11)
    (hz : (11 : ℤ) ∣ z) (hz0 : z ≠ 0) :
    ∃ a c d : ℤ, z = 11 * a * Key11.N c d ∧ x + y = 11 ^ 10 * a ^ 11 ∧
      cof 11 x y = 11 * Key11.N c d ^ 11 ∧ (11 : ℤ) ∣ a ∧ a ≠ 0 ∧ (11 : ℤ) ^ 20 ∣ d ∧ d ≠ 0 := by
  have hp : Nat.Prime 11 := by norm_num
  have hodd : Odd 11 := by decide
  have hz' : ((11 : ℕ) : ℤ) ∣ z := by exact_mod_cast hz
  obtain ⟨a, α, hsum, hcof, hα, hw⟩ := abel_second_case hp hodd hxy h hz'
  have hsum' : x + y = (11 : ℤ) ^ 10 * a ^ 11 := by exact_mod_cast hsum
  have hcof' : cof 11 x y = 11 * α ^ 11 := by exact_mod_cast hcof
  have hα' : ¬ (11 : ℤ) ∣ α := by exact_mod_cast hα
  have hw' : z = 11 * a * α := by exact_mod_cast hw
  have h21 : (11 : ℤ) ^ 21 ∣ x + y := by
    have := pow_dvd_add_of_dvd hp hodd hxy h hz'
    exact_mod_cast this
  have ha0 : a ≠ 0 := by
    intro ha
    apply hz0
    rw [hw', ha]
    ring
  have ha11 : (11 : ℤ) ∣ a := by
    have h2 : ((11 : ℕ) : ℤ) ^ 2 ∣ z := sq_dvd_of_dvd hp hodd hxy h hz'
    have h3 : (11 : ℤ) * 11 ∣ 11 * (a * α) := by
      have e : (11 : ℤ) * (a * α) = z := by rw [hw']; ring
      rw [e]
      have e2 : (11 : ℤ) * 11 = ((11 : ℕ) : ℤ) ^ 2 := by norm_num
      rw [e2]
      exact h2
    have h4 : (11 : ℤ) ∣ a * α := (mul_dvd_mul_iff_left (by norm_num)).mp h3
    rcases p11.dvd_or_dvd h4 with h5 | h5
    · exact h5
    · exact absurd h5 hα'
  have hs0 : x + y ≠ 0 := by
    rw [hsum']
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha0)
  -- `2A + B` is divisible by `11²²` and is not zero
  have hY : 2 * A x y + B x y
      = (x + y) * (11 * x ^ 4 + (x + y) * (-9 * x ^ 3 + 6 * x ^ 2 * y - 5 * x * y ^ 2 + 2 * y ^ 3)) := by
    unfold A B; ring
  have hY' : 2 * A x y + B x y
      = (x + y) * (2 * x ^ 4 - 3 * x ^ 3 * y + x ^ 2 * y ^ 2 - 3 * x * y ^ 3 + 2 * y ^ 4) := by
    unfold A B; ring
  have hYne : 2 * A x y + B x y ≠ 0 := by
    rw [hY']
    exact mul_ne_zero hs0 (quartic_ne_zero hxy)
  have h11s : (11 : ℤ) ∣ x + y := dvd_trans (dvd_pow_self 11 (by norm_num)) h21
  have h22 : (11 : ℤ) ^ 22 ∣ 2 * A x y + B x y := by
    rw [hY]
    have e : (11 : ℤ) ^ 22 = 11 ^ 21 * 11 := by norm_num
    rw [e]
    exact mul_dvd_mul h21 (dvd_add (dvd_mul_right _ _) (h11s.mul_right _))
  obtain ⟨v, hv, hv21⟩ : ∃ v : ℤ, 2 * A x y + B x y = 11 * v ∧ (11 : ℤ) ^ 21 ∣ v := by
    obtain ⟨t, ht⟩ := h22
    exact ⟨11 ^ 21 * t, by rw [ht]; ring, dvd_mul_right _ _⟩
  have hv0 : v ≠ 0 := by
    intro hv0
    apply hYne
    rw [hv, hv0]
    ring
  -- divide the pair by the pair of norm 11
  have hBv : B x y = 11 * v - 2 * A x y := by linarith
  have hN : Key11.N (A x y) (B x y) = 11 * Key11.N (6 * v - A x y) (-v) := by
    rw [hBv]
    unfold Key11.N
    ring
  have hNα : Key11.N (6 * v - A x y) (-v) = α ^ 11 := by
    have e : (11 : ℤ) * Key11.N (6 * v - A x y) (-v) = 11 * α ^ 11 := by
      rw [← hN, ← cof_eq, hcof']
    exact mul_left_cancel₀ (by norm_num) e
  have hAB := isCoprime_A_B hxy
  have hAv : IsCoprime (A x y) v := by
    have e : B x y = v * 11 + A x y * (-2) := by linarith
    rw [e] at hAB
    exact hAB.of_add_mul_left_right.of_mul_right_left
  have huw : IsCoprime (6 * v - A x y) (-v) := by
    have e : 6 * v - A x y = -A x y + v * 6 := by ring
    rw [e]
    exact (hAv.neg_left.add_mul_left_left 6).neg_right
  obtain ⟨c, d, -, hwQ, hNc⟩ := Key11.key huw hNα
  have hdG : (11 : ℤ) ^ 20 ∣ d * G c d := by
    have h1 : (11 : ℤ) ^ 21 ∣ 11 * (d * G c d) := by
      rw [← Q_eq, ← hwQ]
      exact dvd_neg.mpr hv21
    have e : (11 : ℤ) ^ 21 = 11 * 11 ^ 20 := by norm_num
    rw [e] at h1
    exact (mul_dvd_mul_iff_left (by norm_num)).mp h1
  have hG : ¬ (11 : ℤ) ∣ G c d := by
    intro hg
    obtain ⟨k, hk⟩ := G_eq c d
    have h1 : (11 : ℤ) ∣ (2 * c + d) ^ 10 := by
      have e : (2 * c + d) ^ 10 = G c d - 11 * k := by linarith
      rw [e]
      exact dvd_sub hg (dvd_mul_right _ _)
    have h2 : (11 : ℤ) ∣ 2 * c + d := p11.dvd_of_dvd_pow h1
    have h3 : (11 : ℤ) ∣ 4 * α := by
      rw [← hNc]
      have e : 4 * Key11.N c d = (2 * c + d) * (2 * c + d) + 11 * d ^ 2 := by
        unfold Key11.N; ring
      rw [e]
      exact dvd_add (h2.mul_right _) (dvd_mul_right _ _)
    rcases p11.dvd_or_dvd h3 with h4 | h4
    · exact absurd h4 (by decide)
    · exact hα' h4
  have hd20 : (11 : ℤ) ^ 20 ∣ d := p11.pow_dvd_of_dvd_mul_right 20 hG hdG
  have hd0 : d ≠ 0 := by
    intro hd
    apply hv0
    have e : Key11.Q c 0 = 0 := by unfold Key11.Q; ring
    rw [hd, e] at hwQ
    linarith
  refine ⟨a, c, d, ?_, hsum', ?_, ha11, ha0, hd20, hd0⟩
  · rw [hNc]; exact hw'
  · rw [hNc]; exact hcof'

/-- **Second case of exponent 11: size.** The member divisible by 11 satisfies `11⁴³ ≤ 4·|z|`. -/
theorem case_two_size {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 11 + y ^ 11 = z ^ 11)
    (hz : (11 : ℤ) ∣ z) (hz0 : z ≠ 0) : (11 : ℤ) ^ 43 ≤ 4 * |z| := by
  obtain ⟨a, c, d, hzeq, -, -, ha11, ha0, hd20, hd0⟩ := case_two_structure hxy h hz hz0
  have hd : (11 : ℤ) ^ 20 ≤ |d| := Int.le_of_dvd (abs_pos.mpr hd0) ((dvd_abs _ _).mpr hd20)
  have ha : (11 : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.mpr ha0) ((dvd_abs _ _).mpr ha11)
  have hd2 : (11 : ℤ) ^ 40 ≤ d ^ 2 := by
    have h1 : ((11 : ℤ) ^ 20) ^ 2 ≤ |d| ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
    rw [sq_abs] at h1
    calc (11 : ℤ) ^ 40 = (11 ^ 20) ^ 2 := by norm_num
      _ ≤ d ^ 2 := h1
  have e : 4 * Key11.N c d = (2 * c + d) ^ 2 + 11 * d ^ 2 := by
    unfold Key11.N; ring
  have hN : (11 : ℤ) ^ 41 ≤ 4 * Key11.N c d := by
    rw [e]
    have h1 := sq_nonneg (2 * c + d)
    calc (11 : ℤ) ^ 41 = 11 * 11 ^ 40 := by norm_num
      _ ≤ 11 * d ^ 2 := by linarith
      _ ≤ (2 * c + d) ^ 2 + 11 * d ^ 2 := by linarith
  have hNpos : 0 ≤ Key11.N c d := by
    have h1 : (0 : ℤ) ≤ 11 ^ 41 := by positivity
    linarith
  have h1 : (11 : ℤ) * 11 ^ 41 ≤ |a| * (4 * Key11.N c d) :=
    mul_le_mul ha hN (by positivity) (abs_nonneg a)
  rw [hzeq, abs_mul, abs_mul, abs_of_nonneg hNpos, abs_of_pos (by norm_num : (0 : ℤ) < 11)]
  calc (11 : ℤ) ^ 43 = 11 * (11 * 11 ^ 41) := by norm_num
    _ ≤ 11 * (|a| * (4 * Key11.N c d)) := by linarith
    _ = 4 * (11 * |a| * Key11.N c d) := by ring

/-- Coprime version of `eleven_lower_bound`. -/
theorem eleven_lower_bound_coprime {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hc : Nat.Coprime x y) (h : x ^ 11 + y ^ 11 = z ^ 11) : 11 ^ 38 < x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  obtain ⟨hzlt, hxz, hyz⟩ := lt_add_of_add_pow (by norm_num) hx hy h
  have hZ : (x : ℤ) ^ 11 + (y : ℤ) ^ 11 = (z : ℤ) ^ 11 := by exact_mod_cast h
  have hcop : IsCoprime (x : ℤ) (y : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have h11 := case_one hcop hZ
  obtain ⟨hzx, hzy⟩ := coprime_of_sol (by norm_num : 0 < 11) hcop hZ
  have hodd : Odd 11 := by decide
  have key : 11 * y ^ 10 < x ^ 11 := mul_pow_lt_pow (by norm_num) hx h
  have e43 : (11 : ℕ) ^ 43 = 161051 * 11 ^ 38 := by norm_num
  have e42 : (11 : ℕ) ^ 42 = 14641 * 11 ^ 38 := by norm_num
  have hM : 0 < (11 : ℕ) ^ 38 := by positivity
  -- once `y` is large, `x` is large
  have fin : 11 ^ 42 < y → 11 ^ 38 < x := by
    intro hy42
    by_contra hle
    have hle' : x ≤ 11 ^ 38 := not_lt.mp hle
    have h1 : (11 ^ 42) ^ 10 ≤ y ^ 10 := Nat.pow_le_pow_left hy42.le 10
    have h2 : x ^ 11 ≤ (11 ^ 38) ^ 11 := Nat.pow_le_pow_left hle' 11
    have h3 : ((11 : ℕ) ^ 38) ^ 11 ≤ 11 * (11 ^ 42) ^ 10 := by norm_num
    have : 11 * y ^ 10 < 11 * y ^ 10 :=
      calc 11 * y ^ 10 < x ^ 11 := key
        _ ≤ (11 ^ 38) ^ 11 := h2
        _ ≤ 11 * (11 ^ 42) ^ 10 := h3
        _ ≤ 11 * y ^ 10 := Nat.mul_le_mul_left 11 h1
    exact lt_irrefl _ this
  rcases p11.dvd_or_dvd h11 with h1 | h1
  · rcases p11.dvd_or_dvd h1 with h2 | h2
    · -- 11 ∣ x
      have h3 : (z : ℤ) ^ 11 + (-(y : ℤ)) ^ 11 = (x : ℤ) ^ 11 := by
        rw [hodd.neg_pow]; linarith
      have h4 := case_two_size hzy.neg_right h3 h2 (by exact_mod_cast hx.ne')
      rw [Nat.abs_cast] at h4
      have h5 : 11 ^ 43 ≤ 4 * x := by exact_mod_cast h4
      rw [e43] at h5
      generalize (11 : ℕ) ^ 38 = M at *
      omega
    · -- 11 ∣ y
      have h3 : (z : ℤ) ^ 11 + (-(x : ℤ)) ^ 11 = (y : ℤ) ^ 11 := by
        rw [hodd.neg_pow]; linarith
      have h4 := case_two_size hzx.neg_right h3 h2 (by exact_mod_cast hy.ne')
      rw [Nat.abs_cast] at h4
      have h5 : 11 ^ 43 ≤ 4 * y := by exact_mod_cast h4
      apply fin
      rw [e43] at h5
      rw [e42]
      generalize (11 : ℕ) ^ 38 = M at *
      omega
  · -- 11 ∣ z
    have hz0 : 0 < z := by omega
    have h4 := case_two_size hcop hZ h1 (by exact_mod_cast hz0.ne')
    rw [Nat.abs_cast] at h4
    have h5 : 11 ^ 43 ≤ 4 * z := by exact_mod_cast h4
    apply fin
    rw [e43] at h5
    rw [e42]
    generalize (11 : ℕ) ^ 38 = M at *
    omega

/-- **Exponent 11, every solution in positive integers:** the smallest number exceeds `11³⁸`. -/
theorem eleven_lower_bound {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : x ^ 11 + y ^ 11 = z ^ 11) : 11 ^ 38 < x := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  obtain ⟨g, x', y', hg0, hc, hx', hy'⟩ := Nat.exists_coprime' hg
  have hx'0 : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with r | r
    · rw [r, zero_mul] at hx'; omega
    · exact r
  have hgz : g ∣ z := by
    have h1 : g ^ 11 ∣ z ^ 11 := by
      rw [← h, hx', hy', mul_pow, mul_pow]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
    exact (Nat.pow_dvd_pow_iff (by norm_num)).mp h1
  obtain ⟨z', hz'⟩ := hgz
  have e : g ^ 11 * (x' ^ 11 + y' ^ 11) = g ^ 11 * z' ^ 11 := by
    have h1 := h
    rw [hx', hy', hz', mul_pow, mul_pow, mul_pow] at h1
    linarith
  have h' : x' ^ 11 + y' ^ 11 = z' ^ 11 := Nat.eq_of_mul_eq_mul_left (pow_pos hg0 11) e
  have hxy' : x' ≤ y' := by
    rw [hx', hy'] at hxy
    exact Nat.le_of_mul_le_mul_right hxy hg0
  have h1 := eleven_lower_bound_coprime hx'0 hxy' hc h'
  have h2 : x' ≤ x := by
    rw [hx']
    exact Nat.le_mul_of_pos_right x' hg0
  omega

end FLTElem.Eleven
