import FltLean.Main.Certificate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Fermat's Last Theorem for exponent 5, by descent on pairs for the form `a² - 5b²`

Pairs of integers `(x, y)` are multiplied by the rule
`(x, y)(z, w) = (xz + yw, xw + yz + yw)`, for which `N(x, y) = x² + xy - y²` is multiplicative.
Since `4 N(x, y) = (2x + y)² - 5 y²`, this is the arithmetic of the form `a² - 5b²` with
`a = 2x + y`, `b = y` (including the "half-integer" pairs that Legendre's case needs).

* `rep`      : if `m > 0` and `m ∣ t² - t - 1` then `m = N(c, d)` with `c + t d ≡ 0 (mod m)`.
* `unit_pow` : a pair of norm `1` whose second entry is divisible by 5 is a fifth power.
               (absorbing the unit)
* `key`      : if `x, y` are coprime, `5 ∣ y`, and `N(x, y)` is a fifth power, then `(x, y)` is
               the fifth power of a pair.                                   (the key lemma)
* `no_pair`  : the descent.
* `fermat_five` : `a⁵ + b⁵ ≠ c⁵` for nonzero integers (both cases).

Case I is Sophie Germain's theorem with the auxiliary prime 11.
-/

namespace FLTElem.Five

/-- The norm form `x² + xy - y²`; note `4 N x y = (2x + y)² - 5y²`. -/
def N (x y : ℤ) : ℤ := x ^ 2 + x * y - y ^ 2

/-- First entry of the fifth power of the pair `(c, d)`. -/
def P5 (c d : ℤ) : ℤ := c ^ 5 + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 10 * c * d ^ 4 + 3 * d ^ 5

/-- Second entry of the fifth power of the pair `(c, d)`. -/
def Q5 (c d : ℤ) : ℤ :=
  5 * c ^ 4 * d + 10 * c ^ 3 * d ^ 2 + 20 * c ^ 2 * d ^ 3 + 15 * c * d ^ 4 + 5 * d ^ 5

/-- `Q5 c d = 5 d G(c, d)` and `G(c, d) = N(c² + cd + d², d²)`. -/
def G (c d : ℤ) : ℤ := c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4

theorem four_N (x y : ℤ) : 4 * N x y = (2 * x + y) ^ 2 - 5 * y ^ 2 := by unfold N; ring

/-! ### Divisibility by 5 -/

lemma dvd5_iff (n : ℤ) : (5 : ℤ) ∣ n ↔ (n : ZMod 5) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num

lemma five_dvd_of_not_coprime {n : ℤ} (h : ¬ IsCoprime (5 : ℤ) n) : (5 : ℤ) ∣ n := by
  by_contra hn
  apply h
  have h' : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h' with h1 | h1 | h1 | h1
  · exact ⟨-(n / 5), 1, by omega⟩
  · exact ⟨-(3 * (n / 5) + 1), 3, by omega⟩
  · exact ⟨-(2 * (n / 5) + 1), 2, by omega⟩
  · exact ⟨n / 5 + 1, -1, by omega⟩

lemma five_dvd_P5 {c d : ℤ} (h : (5 : ℤ) ∣ G c d) : (5 : ℤ) ∣ P5 c d := by
  rw [dvd5_iff] at *
  unfold G at h
  unfold P5
  push_cast at *
  revert h
  generalize (c : ZMod 5) = a
  generalize (d : ZMod 5) = b
  revert a b
  decide

lemma five_dvd_mul {a b : ℤ} (h : (5 : ℤ) ∣ a * b) : (5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  simp only [dvd5_iff] at *
  push_cast at h
  exact mul_eq_zero.mp h

/-! ### Representation by the form with a prescribed congruence (descent) -/

/-- If `m > 0` divides `t² - t - 1`, then `m = N(c, d)` with `c + t d ≡ 0 (mod m)`. -/
theorem rep : ∀ (n : ℕ) (m t : ℤ), m.toNat = n → 0 < m → m ∣ t ^ 2 - t - 1 →
    ∃ c d : ℤ, N c d = m ∧ m ∣ c + t * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro m t hn hm hdvd
  by_cases h1 : m = 1
  · subst h1
    exact ⟨1, 0, by simp [N], one_dvd _⟩
  have hm2 : 2 ≤ m := by omega
  obtain ⟨t', ht'd, hlo, hhi⟩ : ∃ t' : ℤ, m ∣ t - t' ∧ 0 ≤ t' ∧ t' < m :=
    ⟨t % m, ⟨t / m, by linarith [Int.emod_add_mul_ediv t m]⟩, Int.emod_nonneg t hm.ne',
      Int.emod_lt_of_pos t hm⟩
  have hdvd' : m ∣ t' ^ 2 - t' - 1 := by
    have : t' ^ 2 - t' - 1 = (t ^ 2 - t - 1) - (t - t') * (t + t' - 1) := by ring
    rw [this]
    exact dvd_sub hdvd (ht'd.mul_right _)
  obtain ⟨k, hk⟩ := hdvd'
  have hkpos : 0 < k := by
    by_cases h2 : t' ≤ 1
    · exfalso
      have hval : t' ^ 2 - t' - 1 = -1 := by interval_cases t' <;> norm_num
      rw [hval] at hk
      have h3 : m ∣ 1 := ⟨-k, by linarith⟩
      have := Int.le_of_dvd one_pos h3
      omega
    · push Not at h2
      have h3 : 0 < t' ^ 2 - t' - 1 := by nlinarith
      rw [hk] at h3
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hm.le (neg_nonneg.mpr hc)]
  have hkm : k < m := by
    have h3 : t' ^ 2 - t' - 1 < m ^ 2 := by
      nlinarith [mul_nonneg hlo (show (0 : ℤ) ≤ m - 1 - t' by linarith),
        mul_nonneg (show (0 : ℤ) ≤ m - 1 by linarith) (show (0 : ℤ) ≤ m - 1 - t' by linarith)]
    rw [hk] at h3
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hm.le]
  obtain ⟨c', d', hN, hφ⟩ := IH k.toNat (by omega) k t' rfl hkpos ⟨m, by rw [hk]; ring⟩
  obtain ⟨y, hy⟩ := hφ
  have hx : k ∣ -t' * c' - t' * d' - d' := by
    have e : -t' * c' - t' * d' - d' = -t' * (c' + t' * d') + (t' ^ 2 - t' - 1) * d' := by ring
    exact ⟨-t' * y + m * d', by rw [e, hy, hk]; ring⟩
  obtain ⟨x, hx⟩ := hx
  have hk0 : k ≠ 0 := hkpos.ne'
  refine ⟨x, y, ?_, ?_⟩
  · have e : (-t' * c' - t' * d' - d') ^ 2 + (-t' * c' - t' * d' - d') * (c' + t' * d')
        - (c' + t' * d') ^ 2 = (t' ^ 2 - t' - 1) * (c' ^ 2 + c' * d' - d' ^ 2) := by ring
    unfold N at hN ⊢
    rw [hx, hy, hk, hN] at e
    have e' : k ^ 2 * (x ^ 2 + x * y - y ^ 2) = k ^ 2 * m := by linear_combination e
    exact mul_left_cancel₀ (pow_ne_zero 2 hk0) e'
  · have e : -t' * c' - t' * d' - d' + t' * (c' + t' * d') = (t' ^ 2 - t' - 1) * d' := by ring
    rw [hx, hy, hk] at e
    have e' : k * (x + t' * y) = k * (m * d') := by linear_combination e
    have e2 := mul_left_cancel₀ hk0 e'
    have e3 : x + t * y = (x + t' * y) + (t - t') * y := by ring
    rw [e3, e2]
    exact dvd_add (dvd_mul_right _ _) (ht'd.mul_right _)

/-- The same for any nonzero `s`, positive or negative. -/
theorem rep' {s t : ℤ} (hs : s ≠ 0) (h : s ∣ t ^ 2 - t - 1) :
    ∃ c d : ℤ, N c d = s ∧ s ∣ c + t * d := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨c, d, hN, hφ⟩ := rep _ (-s) t rfl (by linarith) (neg_dvd.mpr h)
    refine ⟨d, c + d, by unfold N at hN ⊢; linear_combination -hN, ?_⟩
    have e : d + t * (c + d) = t * (c + t * d) - (t ^ 2 - t - 1) * d := by ring
    rw [e]
    exact dvd_sub ((neg_dvd.mp hφ).mul_left _) (h.mul_right _)
  · exact rep _ s t rfl hpos h

/-! ### Units: a pair of norm 1 with second entry divisible by 5 is a fifth power -/

lemma unit_same {X Y : ℤ} (hX : 0 < X) (hY : 5 ≤ Y) (h : X ^ 2 + X * Y - Y ^ 2 = 1) :
    -Y < 34 * Y - 55 * X ∧ 34 * Y - 55 * X < Y := by
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (11 * X - 7 * Y),
      mul_nonneg (show (0 : ℤ) ≤ 11 * X - 7 * Y by linarith) (show (0 : ℤ) ≤ Y by linarith),
      mul_nonneg (show (0 : ℤ) ≤ Y - 5 by linarith) (show (0 : ℤ) ≤ Y by linarith)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 3 * Y - 5 * X by linarith) hX.le,
      mul_nonneg (show (0 : ℤ) ≤ 3 * Y - 5 * X by linarith) (show (0 : ℤ) ≤ Y by linarith),
      mul_nonneg (show (0 : ℤ) ≤ Y - 5 by linarith) (show (0 : ℤ) ≤ Y by linarith)]

lemma unit_opp {W Y : ℤ} (hW : 0 < W) (hY : 5 ≤ Y) (h : W ^ 2 - W * Y - Y ^ 2 = 1) :
    -Y < 89 * Y - 55 * W ∧ 89 * Y - 55 * W < Y := by
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (11 * W - 18 * Y),
      mul_nonneg (show (0 : ℤ) ≤ 11 * W - 18 * Y by linarith) (show (0 : ℤ) ≤ Y by linarith),
      mul_nonneg (show (0 : ℤ) ≤ Y - 5 by linarith) (show (0 : ℤ) ≤ Y by linarith)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 8 * Y - 5 * W by linarith) hW.le,
      mul_nonneg (show (0 : ℤ) ≤ 8 * Y - 5 * W by linarith) (show (0 : ℤ) ≤ Y by linarith),
      mul_nonneg (show (0 : ℤ) ≤ Y - 5 by linarith) (show (0 : ℤ) ≤ Y by linarith)]

lemma natAbs_lt_of_bounds {a b c d : ℤ} (h1 : -b < a) (h2 : a < b) (hc : c = a ∨ c = -a)
    (hd : d = b ∨ d = -b) : c.natAbs < d.natAbs := by omega

/-- **Absorbing the unit.** If `N(X, Y) = 1` and `5 ∣ Y` then `(X, Y)` is the fifth power of a
pair. (Descent on `|Y|`, multiplying by the pair `(34, 55)` or its inverse `(89, -55)`.) -/
theorem unit_pow : ∀ (n : ℕ) (X Y : ℤ), Y.natAbs = n → N X Y = 1 → (5 : ℤ) ∣ Y →
    ∃ e f : ℤ, X = P5 e f ∧ Y = Q5 e f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro X Y hn h h5
  unfold N at h
  by_cases hY0 : Y = 0
  · subst hY0
    have hX : (X - 1) * (X + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hX with e | e
    · have : X = 1 := by linarith
      subst this
      exact ⟨1, 0, by unfold P5; ring, by unfold Q5; ring⟩
    · have : X = -1 := by linarith
      subst this
      exact ⟨-1, 0, by unfold P5; ring, by unfold Q5; ring⟩
  have hX0 : X ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg Y]
  have hY5 : 5 ≤ Y ∨ Y ≤ -5 := by
    obtain ⟨k, rfl⟩ := h5
    omega
  -- multiply by (89, -55)
  have key1 : (34 * Y - 55 * X).natAbs < n → ∃ e f : ℤ, X = P5 e f ∧ Y = Q5 e f := by
    intro hlt
    obtain ⟨e, f, he, hf⟩ := IH _ hlt (89 * X - 55 * Y) (34 * Y - 55 * X) rfl
      (by unfold N; linear_combination h) (dvd_sub (h5.mul_left 34) ⟨11 * X, by ring⟩)
    refine ⟨e + f, e + 2 * f, ?_, ?_⟩
    · have i : P5 (e + f) (e + 2 * f) = 34 * P5 e f + 55 * Q5 e f := by unfold P5 Q5; ring
      rw [i, ← he, ← hf]; ring
    · have i : Q5 (e + f) (e + 2 * f) = 55 * P5 e f + 89 * Q5 e f := by unfold P5 Q5; ring
      rw [i, ← he, ← hf]; ring
  -- multiply by (34, 55)
  have key2 : (55 * X + 89 * Y).natAbs < n → ∃ e f : ℤ, X = P5 e f ∧ Y = Q5 e f := by
    intro hlt
    obtain ⟨e, f, he, hf⟩ := IH _ hlt (34 * X + 55 * Y) (55 * X + 89 * Y) rfl
      (by unfold N; linear_combination h) (dvd_add ⟨11 * X, by ring⟩ (h5.mul_left 89))
    refine ⟨2 * e - f, f - e, ?_, ?_⟩
    · have i : P5 (2 * e - f) (f - e) = 89 * P5 e f - 55 * Q5 e f := by unfold P5 Q5; ring
      rw [i, ← he, ← hf]; ring
    · have i : Q5 (2 * e - f) (f - e) = 34 * Q5 e f - 55 * P5 e f := by unfold P5 Q5; ring
      rw [i, ← he, ← hf]; ring
  rcases hY5 with hp | hneg
  · rcases lt_or_gt_of_ne hX0 with hXn | hXp
    · have hb := unit_opp (W := -X) (Y := Y) (by linarith) hp (by linear_combination h)
      exact key2 (by rw [← hn]; exact natAbs_lt_of_bounds hb.1 hb.2 (Or.inl (by ring)) (Or.inl rfl))
    · have hb := unit_same hXp hp h
      exact key1 (by rw [← hn]; exact natAbs_lt_of_bounds hb.1 hb.2 (Or.inl rfl) (Or.inl rfl))
  · rcases lt_or_gt_of_ne hX0 with hXn | hXp
    · have hb := unit_same (X := -X) (Y := -Y) (by linarith) (by linarith)
        (by linear_combination h)
      exact key1 (by
        rw [← hn]; exact natAbs_lt_of_bounds hb.1 hb.2 (Or.inr (by ring)) (Or.inr (by ring)))
    · have hb := unit_opp (W := X) (Y := -Y) hXp (by linarith) (by linear_combination h)
      exact key2 (by
        rw [← hn]; exact natAbs_lt_of_bounds hb.1 hb.2 (Or.inr (by ring)) (Or.inr (by ring)))

/-! ### The key lemma -/

/-- **Key lemma.** If `x, y` are coprime, `5 ∣ y`, and `N(x, y)` is a fifth power, then `(x, y)`
is the fifth power of a pair. -/
theorem key {x y s : ℤ} (hxy : IsCoprime x y) (h : N x y = s ^ 5) (h5 : (5 : ℤ) ∣ y) :
    ∃ c d : ℤ, x = P5 c d ∧ y = Q5 c d := by
  have hyN : IsCoprime y (s ^ 5) := by
    rw [← h]
    have := (hxy.symm.pow_right (n := 2)).add_mul_left_right (x - y)
    convert this using 1
    unfold N; ring
  have hM : s ^ 5 ≠ 0 := by
    intro h0
    rw [h0] at hyN
    rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hyN) with rfl | rfl <;> omega
  have hs : s ≠ 0 := by
    rintro rfl
    exact hM (by norm_num)
  obtain ⟨u, v, huv⟩ := hyN
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = -x * u := ⟨_, rfl⟩
  have h1 : s ^ 5 ∣ x + t * y := ⟨x * v, by rw [ht]; linear_combination (-x) * huv⟩
  have h2 : s ^ 5 ∣ t ^ 2 - t - 1 := by
    have hc : IsCoprime (s ^ 5) (y ^ 2) :=
      IsCoprime.pow_right (⟨v, u, by linear_combination huv⟩ : IsCoprime (s ^ 5) y)
    have h6 : s ^ 5 ∣ y ^ 2 * (t ^ 2 - t - 1) := by
      have e : y ^ 2 * (t ^ 2 - t - 1) = (x + t * y) * (t * y - x - y) + N x y := by
        unfold N; ring
      rw [e, h]
      exact dvd_add (h1.mul_right _) dvd_rfl
    exact hc.dvd_of_dvd_mul_left h6
  have h3 : s ∣ t ^ 2 - t - 1 := (dvd_pow_self s (by norm_num)).trans h2
  obtain ⟨c, d, hN, hφ⟩ := rep' hs h3
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = P5 c d := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = Q5 c d := ⟨_, rfl⟩
  have hNP : P ^ 2 + P * Q - Q ^ 2 = s ^ 5 := by
    rw [hP, hQ, ← hN]; unfold N P5 Q5; ring
  have hφ5 : s ^ 5 ∣ P + t * Q := by
    have e : P + t * Q = (c + t * d) ^ 5 - (t ^ 2 - t - 1) *
        (10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 * (t + 1) + 5 * c * d ^ 4 * (t ^ 2 + t + 2)
          + d ^ 5 * (t ^ 3 + t ^ 2 + 2 * t + 3)) := by
      rw [hP, hQ]; unfold P5 Q5; ring
    rw [e]
    exact dvd_sub (pow_dvd_pow_of_dvd hφ 5) (h2.mul_right _)
  obtain ⟨Y, hY⟩ : s ^ 5 ∣ y * P - x * Q := by
    have e : y * P - x * Q = y * (P + t * Q) - Q * (x + t * y) := by ring
    rw [e]
    exact dvd_sub (hφ5.mul_left _) (h1.mul_left _)
  obtain ⟨X, hX⟩ : s ^ 5 ∣ x * P + x * Q - y * Q := by
    have e : x * P + x * Q - y * Q
        = (x + t * y) * (P + Q) - t * y * (P + t * Q) + (t ^ 2 - t - 1) * (y * Q) := by ring
    rw [e]
    exact dvd_add (dvd_sub (h1.mul_right _) (hφ5.mul_left _)) (h2.mul_right _)
  unfold N at h
  have hXY : N X Y = 1 := by
    have e : (x * P + x * Q - y * Q) ^ 2 + (x * P + x * Q - y * Q) * (y * P - x * Q)
        - (y * P - x * Q) ^ 2 = (x ^ 2 + x * y - y ^ 2) * (P ^ 2 + P * Q - Q ^ 2) := by ring
    rw [hX, hY, h, hNP] at e
    have e' : (s ^ 5) ^ 2 * (X ^ 2 + X * Y - Y ^ 2) = (s ^ 5) ^ 2 * 1 := by linear_combination e
    exact mul_left_cancel₀ (pow_ne_zero 2 hM) e'
  have ex : x = X * P + Y * Q := by
    have e : (x * P + x * Q - y * Q) * P + (y * P - x * Q) * Q
        = x * (P ^ 2 + P * Q - Q ^ 2) := by ring
    rw [hX, hY, hNP] at e
    have e' : s ^ 5 * (X * P + Y * Q) = s ^ 5 * x := by linear_combination e
    exact (mul_left_cancel₀ hM e').symm
  have ey : y = X * Q + Y * P + Y * Q := by
    have e : (x * P + x * Q - y * Q) * Q + (y * P - x * Q) * (P + Q)
        = y * (P ^ 2 + P * Q - Q ^ 2) := by ring
    rw [hX, hY, hNP] at e
    have e' : s ^ 5 * (X * Q + Y * P + Y * Q) = s ^ 5 * y := by linear_combination e
    exact (mul_left_cancel₀ hM e').symm
  -- the unit `(X, Y)` has `5 ∣ Y`
  obtain ⟨q', hq'⟩ : (5 : ℤ) ∣ Q :=
    ⟨c ^ 4 * d + 2 * c ^ 3 * d ^ 2 + 4 * c ^ 2 * d ^ 3 + 3 * c * d ^ 4 + d ^ 5, by
      rw [hQ]; unfold Q5; ring⟩
  have c5x : IsCoprime x 5 := by
    obtain ⟨k, rfl⟩ := h5
    exact hxy.of_mul_right_left
  have c5P : IsCoprime (5 : ℤ) P := by
    have h7 : IsCoprime (P * X + 5 * (Y * q')) 5 := by
      have e : P * X + 5 * (Y * q') = x := by rw [ex, hq']; ring
      rw [e]; exact c5x
    exact (IsCoprime.of_add_mul_left_left h7).of_mul_left_left.symm
  have h5Y : (5 : ℤ) ∣ Y := by
    have h8 : (5 : ℤ) ∣ Y * P := by
      have e : Y * P = y - 5 * (X * q' + Y * q') := by rw [hq'] at ey; linear_combination -ey
      rw [e]
      exact dvd_sub h5 (dvd_mul_right _ _)
    exact c5P.dvd_of_dvd_mul_right h8
  obtain ⟨e, f, hXe, hYf⟩ := unit_pow _ X Y rfl hXY h5Y
  refine ⟨e * c + f * d, e * d + f * c + f * d, ?_, ?_⟩
  · rw [ex, hXe, hYf, hP, hQ]; unfold P5 Q5; ring
  · rw [ey, hXe, hYf, hP, hQ]; unfold P5 Q5; ring

/-! ### The descent -/

/-- There is no coprime pair `(X, Y)`, `Y ≠ 0`, `5 ∣ Y`, with `N(X, Y)` and `125 Y` both fifth
powers. -/
theorem no_pair : ∀ (n : ℕ) (X Y s w : ℤ), Y.natAbs = n → IsCoprime X Y → Y ≠ 0 → (5 : ℤ) ∣ Y →
    N X Y = s ^ 5 → 125 * Y = w ^ 5 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro X Y s w hn hXY hY0 h5 hN hw
  obtain ⟨c, d, hX, hY⟩ := key hXY hN h5
  have eY : Y = 5 * d * G c d := by rw [hY]; unfold Q5 G; ring
  have hd0 : d ≠ 0 := by
    rintro rfl
    apply hY0
    rw [eY]; ring
  have ccd : IsCoprime c d := by
    have e1 : X = c ^ 5 + d * (10 * c ^ 3 * d + 10 * c ^ 2 * d ^ 2 + 10 * c * d ^ 3 + 3 * d ^ 4) := by
      rw [hX]; unfold P5; ring
    have e2 : Y = d * (5 * G c d) := by rw [eY]; ring
    have h1 := hXY
    rw [e1, e2] at h1
    have h2 : IsCoprime (c ^ 5) d := IsCoprime.of_add_mul_left_left h1.of_mul_right_left
    exact (IsCoprime.pow_left_iff (by norm_num)).mp h2
  have cdG : IsCoprime d (G c d) := by
    have := (ccd.symm.pow_right (n := 4)).add_mul_left_right
      (2 * c ^ 3 + 4 * c ^ 2 * d + 3 * c * d ^ 2 + d ^ 3)
    convert this using 1
    unfold G; ring
  have c5G : IsCoprime (5 : ℤ) (G c d) := by
    have c5X : IsCoprime (5 : ℤ) X := by
      obtain ⟨k, rfl⟩ := h5
      exact hXY.symm.of_mul_left_left
    by_contra hnc
    have hG : (5 : ℤ) ∣ G c d := five_dvd_of_not_coprime hnc
    obtain ⟨k, hk⟩ : (5 : ℤ) ∣ X := by rw [hX]; exact five_dvd_P5 hG
    rw [hk] at c5X
    have hu := isCoprime_self.mp c5X.of_mul_right_left
    rcases Int.isUnit_iff.mp hu with h9 | h9 <;> omega
  have hprod : (5 ^ 4 * d) * G c d = w ^ 5 := by rw [← hw, eY]; ring
  have cop : IsCoprime (5 ^ 4 * d) (G c d) := (c5G.pow_left).mul_left cdG
  obtain ⟨e, he⟩ := eq_pow_of_mul_eq_pow_left cop (by decide) hprod
  obtain ⟨g, hg⟩ := eq_pow_of_mul_eq_pow_right cop (by decide) hprod
  have h5e : (5 : ℤ) ∣ e := by
    have h9 : ((5 : ℕ) : ℤ) ∣ e ^ 5 := ⟨5 ^ 3 * d, by rw [← he]; push_cast; ring⟩
    exact_mod_cast prime_dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h9
  obtain ⟨e', rfl⟩ := h5e
  have hd : d = 5 * e' ^ 5 := by
    have h9 : (5 : ℤ) ^ 4 * d = 5 ^ 4 * (5 * e' ^ 5) := by rw [he]; ring
    exact mul_left_cancel₀ (by norm_num) h9
  have hG16 : 16 * G c d = (2 * c + d) ^ 4 + 10 * (2 * c + d) ^ 2 * d ^ 2 + 5 * d ^ 4 := by
    unfold G; ring
  have a1 : 0 ≤ (2 * c + d) ^ 4 := by positivity
  have a2 : 0 ≤ (2 * c + d) ^ 2 * d ^ 2 := by positivity
  have a3 : 0 < d ^ 4 := by positivity
  have hGpos : 0 < G c d := by linarith
  refine IH (d ^ 2).natAbs ?_ (c ^ 2 + c * d + d ^ 2) (d ^ 2) g (5 * e' ^ 2) rfl ?_
    (pow_ne_zero 2 hd0) ?_ ?_ ?_
  · -- the measure decreases
    rw [← hn]
    have hdabs : 1 ≤ |d| := Int.one_le_abs hd0
    have h4 : |d| ≤ d ^ 4 := by
      have e4 : d ^ 4 = |d| ^ 4 := by rw [← abs_pow, abs_of_nonneg a3.le]
      rw [e4]
      exact le_self_pow₀ hdabs (by norm_num)
    have hlt : |d| < 5 * G c d := by linarith
    obtain ⟨gN, hgN⟩ : ∃ gN : ℕ, G c d = gN := ⟨(G c d).toNat, (Int.toNat_of_nonneg hGpos.le).symm⟩
    have hkey : d.natAbs < 5 * gN := by
      rw [hgN, Int.abs_eq_natAbs] at hlt
      exact_mod_cast hlt
    have hapos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    have e5 : Y.natAbs = 5 * d.natAbs * gN := by
      rw [eY, hgN, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      rfl
    rw [e5, Int.natAbs_pow]
    calc d.natAbs ^ 2 = d.natAbs * d.natAbs := sq _
      _ < d.natAbs * (5 * gN) := Nat.mul_lt_mul_of_pos_left hkey hapos
      _ = 5 * d.natAbs * gN := by ring
  · have := ((ccd.pow_left (m := 2)).add_mul_right_left (c + d)).pow_right (n := 2)
    convert this using 1
    ring
  · exact ⟨5 * e' ^ 10, by rw [hd]; ring⟩
  · rw [← hg]; unfold N G; ring
  · rw [hd]; ring

/-! ### Fermat's Last Theorem for exponent 5 -/

/-- 11 is an auxiliary prime for 5 (kernel-checked certificate). -/
theorem aux11 : AuxPrime 5 (2 * 1 * 5 + 1) :=
  auxPrime_of_cert 5 1 4 (by norm_num) (by decide +kernel)

/-- Case II: no pairwise coprime solution with `5 ∣ z`. -/
lemma no_sol_five_dvd {x y z : ℤ} (hxy : IsCoprime x y) (hzx : IsCoprime z x) (hz : z ≠ 0)
    (h : x ^ 5 + y ^ 5 + z ^ 5 = 0) (h5 : (5 : ℤ) ∣ z) : False := by
  have hsum : (5 : ℤ) ∣ x + y := by
    rw [dvd5_iff] at *
    have h0 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h0 ⊢
    rw [h5] at h0
    revert h0
    generalize (x : ZMod 5) = a
    generalize (y : ZMod 5) = b
    revert a b
    decide
  obtain ⟨v, hv⟩ := hsum
  obtain rfl : y = 5 * v - x := by linarith
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hz
    have h0 : z ^ 5 = 0 := by linear_combination h
    exact pow_eq_zero_iff (n := 5) (by norm_num) |>.mp h0
  obtain ⟨X, hXd⟩ : ∃ X : ℤ, X = x ^ 2 - 5 * v * x + 10 * v ^ 2 := ⟨_, rfl⟩
  have c5x : IsCoprime (5 : ℤ) x := by
    obtain ⟨k, rfl⟩ := h5
    exact hzx.of_mul_left_left
  have cvx : IsCoprime v x := by
    have h1 : IsCoprime x (5 * v) := by
      have := hxy.add_mul_left_right 1
      convert this using 1
      ring
    exact h1.of_mul_right_right.symm
  have c5X : IsCoprime (5 : ℤ) X := by
    have := (c5x.pow_right (n := 2)).add_mul_left_right (-v * x + 2 * v ^ 2)
    convert this using 1
    rw [hXd]; ring
  have cvX : IsCoprime v X := by
    have := (cvx.pow_right (n := 2)).add_mul_left_right (-5 * x + 10 * v)
    convert this using 1
    rw [hXd]; ring
  have hfact : (25 * v) * N X (5 * v ^ 2) = (-z) ^ 5 := by
    rw [hXd]; unfold N; linear_combination h
  have cN5 : IsCoprime (5 : ℤ) (N X (5 * v ^ 2)) := by
    have := (c5X.pow_right (n := 2)).add_mul_left_right (v ^ 2 * (X - 5 * v ^ 2))
    convert this using 1
    unfold N; ring
  have cNv : IsCoprime v (N X (5 * v ^ 2)) := by
    have := (cvX.pow_right (n := 2)).add_mul_left_right (5 * v * (X - 5 * v ^ 2))
    convert this using 1
    unfold N; ring
  have cop : IsCoprime (25 * v) (N X (5 * v ^ 2)) := by
    have h1 : IsCoprime (5 * 5 * v) (N X (5 * v ^ 2)) := (cN5.mul_left cN5).mul_left cNv
    have e : (25 : ℤ) * v = 5 * 5 * v := by ring
    rw [e]; exact h1
  obtain ⟨e, he⟩ := eq_pow_of_mul_eq_pow_left cop (by decide) hfact
  obtain ⟨s, hs⟩ := eq_pow_of_mul_eq_pow_right cop (by decide) hfact
  refine no_pair _ X (5 * v ^ 2) s (e ^ 2) rfl ?_ ?_ ⟨v ^ 2, rfl⟩ hs ?_
  · exact c5X.symm.mul_right cvX.symm.pow_right
  · have : 0 < v ^ 2 := by positivity
    linarith
  · have e2 : (e ^ 2) ^ 5 = (e ^ 5) ^ 2 := by ring
    rw [e2, ← he]; ring

/-- Descent step: a common prime factor of two of the unknowns divides the third. -/
private lemma red5 (n : ℕ)
    (IH : ∀ m < n, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = m → x ≠ 0 → y ≠ 0 → z ≠ 0 →
      x ^ 5 + y ^ 5 + z ^ 5 = 0 → False)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a ^ 5 + b ^ 5 + c ^ 5 = 0)
    (hcop : ¬ IsCoprime a b) (hn : a.natAbs + b.natAbs + c.natAbs = n) : False := by
  obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hcop
  have h3 : (r : ℤ) ∣ c := by
    apply prime_dvd_of_dvd_pow hr (k := 5)
    have : c ^ 5 = -(a ^ 5) - b ^ 5 := by linear_combination h
    rw [this]
    exact dvd_sub (dvd_neg.mpr (dvd_pow h1 (by norm_num))) (dvd_pow h2 (by norm_num))
  obtain ⟨a1, rfl⟩ := h1
  obtain ⟨b1, rfl⟩ := h2
  obtain ⟨c1, rfl⟩ := h3
  have hr0 : (r : ℤ) ^ 5 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne_zero)
  have heq : a1 ^ 5 + b1 ^ 5 + c1 ^ 5 = 0 := by
    have : (r : ℤ) ^ 5 * (a1 ^ 5 + b1 ^ 5 + c1 ^ 5) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left hr0
  have ha1 : 0 < a1.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul ha)
  have e1 : ((r : ℤ) * a1).natAbs = r * a1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have e2 : ((r : ℤ) * b1).natAbs = r * b1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have e3 : ((r : ℤ) * c1).natAbs = r * c1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have l1 : a1.natAbs < r * a1.natAbs := lt_mul_of_one_lt_left ha1 hr.one_lt
  have l2 : b1.natAbs ≤ r * b1.natAbs := Nat.le_mul_of_pos_left _ hr.pos
  have l3 : c1.natAbs ≤ r * c1.natAbs := Nat.le_mul_of_pos_left _ hr.pos
  exact IH (a1.natAbs + b1.natAbs + c1.natAbs) (by omega) a1 b1 c1 rfl
    (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb) (right_ne_zero_of_mul hc) heq

/-- **Fermat's Last Theorem for exponent 5**, symmetric form. -/
theorem fermat_five_sum (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 5 + y ^ 5 + z ^ 5 ≠ 0 := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = n → x ≠ 0 → y ≠ 0 →
      z ≠ 0 → x ^ 5 + y ^ 5 + z ^ 5 = 0 → False from fun h => H _ x y z rfl hx hy hz h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x y z hn hx hy hz h
  by_cases hxy : IsCoprime x y
  swap
  · exact red5 n IH x y z hx hy hz h hxy hn
  by_cases hyz : IsCoprime y z
  swap
  · exact red5 n IH y z x hy hz hx (by linear_combination h) hyz (by omega)
  by_cases hzx : IsCoprime z x
  swap
  · exact red5 n IH z x y hz hx hy (by linear_combination h) hzx (by omega)
  -- Case I is excluded by Sophie Germain's theorem with the auxiliary prime 11
  have h5 : ((5 : ℕ) : ℤ) ∣ x * y * z :=
    sophie_germain (p := 5) (by norm_num) (by decide) aux11 h
  have h5' : (5 : ℤ) ∣ x * y * z := by exact_mod_cast h5
  rcases five_dvd_mul h5' with h6 | h5z
  · rcases five_dvd_mul h6 with h5x | h5y
    · exact no_sol_five_dvd hyz hxy hx (by linear_combination h) h5x
    · exact no_sol_five_dvd hzx hyz hy (by linear_combination h) h5y
  · exact no_sol_five_dvd hxy hzx hz h h5z

/-- **Fermat's Last Theorem for exponent 5** over the integers. -/
theorem fermat_five (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  intro h
  refine fermat_five_sum a b (-c) ha hb (neg_ne_zero.mpr hc) ?_
  have : (-c) ^ 5 = -c ^ 5 := by ring
  rw [this]; linear_combination h

/-- **Fermat's Last Theorem for exponent 5** over the natural numbers. -/
theorem fermat_five_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  intro h
  exact fermat_five a b c (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
    (by exact_mod_cast h)

end FLTElem.Five
