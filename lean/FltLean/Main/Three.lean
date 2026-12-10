import FltLean.Main.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Fermat's Last Theorem for exponent 3, by descent on the form `a² + 3b²`

Euler's argument, with the gap in his key lemma filled, using only integers and
pairs of integers `(a, b)` multiplied by the rule
`(a, b)(c, d) = (ac - 3bd, ad + bc)`, for which `a² + 3b²` is multiplicative.

* `rep`  : if `m` is odd and `m ∣ t² + 3`, then `m = c² + 3d²` with `c ≡ t d (mod m)`.  (descent)
* `key`  : if `p, q` are coprime and `p² + 3q² = r³` with `r` odd, then `(p, q)` is the
           cube of a pair: `p = a³ - 9ab²`, `q = 3a²b - 3b³`.               (Euler's lemma)
* `no_pq`: there are no coprime `p, q ≠ 0` of opposite parity with `2p(p² + 3q²)` a cube.
                                                                              (descent)
* `fermat_three` : `a³ + b³ ≠ c³` for nonzero integers.
-/

namespace FLTElem.Three

/-! ### Parity bookkeeping -/

lemma odd_iff_cast (n : ℤ) : Odd n ↔ (n : ZMod 2) = 1 := by
  have h : (2 : ℤ) ∣ n ↔ (n : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  rw [← Int.not_even_iff_odd, even_iff_two_dvd, h]
  generalize (n : ZMod 2) = x
  revert x; decide

lemma odd_of_pow3 {f : ℤ} (h : Odd (f ^ 3)) : Odd f := by
  simp only [odd_iff_cast] at *
  push_cast at h
  revert h
  generalize (f : ZMod 2) = x
  revert x; decide

lemma odd_norm {a b : ℤ} : Odd (a ^ 2 + 3 * b ^ 2) ↔ Odd (a + b) := by
  simp only [odd_iff_cast]
  push_cast
  generalize (a : ZMod 2) = x
  generalize (b : ZMod 2) = y
  revert x y; decide

lemma odd_norm3 {s q : ℤ} (h : Odd (3 * s + q)) : Odd (q ^ 2 + 3 * s ^ 2) := by
  simp only [odd_iff_cast] at *
  push_cast at *
  revert h
  generalize (s : ZMod 2) = x
  generalize (q : ZMod 2) = y
  revert x y; decide

lemma odd_lin {a b : ℤ} (h : Odd (a + b)) :
    Odd (a - b) ∧ Odd (a + 3 * b) ∧ Odd (a - 3 * b) := by
  simp only [odd_iff_cast] at *
  push_cast at *
  revert h
  generalize (a : ZMod 2) = x
  generalize (b : ZMod 2) = y
  revert x y; decide

lemma coprime_two_of_odd {n : ℤ} (h : Odd n) : IsCoprime (2 : ℤ) n := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, 1, by ring⟩

lemma coprime_three {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) : IsCoprime (3 : ℤ) n := by
  have h' : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h' with h1 | h1
  · exact ⟨-(n / 3), 1, by omega⟩
  · exact ⟨n / 3 + 1, -1, by omega⟩

lemma not_coprime_even {a b : ℤ} (ha : Even a) (hb : Even b) : ¬ IsCoprime a b := by
  rintro ⟨u, v, h⟩
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  have : Even (1 : ℤ) := ⟨u * k + v * l, by rw [← h]; ring⟩
  exact absurd this (by decide)

/-! ### Small numeric facts -/

lemma no_cube_two (w : ℤ) (h : w ^ 3 = 2) : False := by
  have h1 : w < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ w - 2 by linarith)
      (show (0 : ℤ) ≤ w ^ 2 + 2 * w + 4 by nlinarith [sq_nonneg (w + 1)])]
  have h0 : 0 < w := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg w)]
  interval_cases w
  simp at h

lemma natAbs_lt_of_cube {w r A B : ℤ} (hw : w ^ 3 = A) (hr : r ^ 3 = B) (hAB : |A| < |B|) :
    w.natAbs < r.natAbs := by
  have h1 : |w| ^ 3 < |r| ^ 3 := by rw [← abs_pow, ← abs_pow, hw, hr]; exact hAB
  have h2 : |w| < |r| := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg r) h1
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2
  exact_mod_cast h2

lemma abs_bound {a m p N : ℤ} (hp : p = a * m) (ha : a ≠ 0) (hm : m ≠ 0) (hN : 4 ≤ N) :
    |2 * a| < |2 * p * N| := by
  subst hp
  simp only [abs_mul, abs_two]
  have hx : 0 < |a| := abs_pos.mpr ha
  have hy : 1 ≤ |m| := Int.one_le_abs hm
  have hNN : |N| = N := abs_of_nonneg (by linarith)
  rw [hNN]
  have h1 : |a| ≤ |a| * |m| := by nlinarith
  have h2 : 4 * (|a| * |m|) ≤ (|a| * |m|) * N :=
    by nlinarith [mul_le_mul_of_nonneg_left hN (show (0 : ℤ) ≤ |a| * |m| by positivity)]
  nlinarith

/-! ### Representation by `c² + 3d²` with a prescribed congruence (descent) -/

/-- If `m > 0` is odd and divides `t² + 3`, then `m = c² + 3d²` with `c ≡ t d (mod m)`. -/
theorem rep : ∀ (n : ℕ) (m t : ℤ), m.toNat = n → 0 < m → Odd m → m ∣ t ^ 2 + 3 →
    ∃ c d : ℤ, c ^ 2 + 3 * d ^ 2 = m ∧ m ∣ c - t * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro m t hn hm hodd hdvd
  by_cases h1 : m = 1
  · subst h1
    exact ⟨1, 0, by norm_num, one_dvd _⟩
  have hm3 : 3 ≤ m := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  -- an even representative of `t` modulo `m`, of absolute value below `m`
  obtain ⟨t', ht'e, ht'd, hlo, hhi⟩ : ∃ t' : ℤ, Even t' ∧ m ∣ t - t' ∧ -m < t' ∧ t' < m := by
    have h0 := Int.emod_nonneg t hm.ne'
    have h2 := Int.emod_lt_of_pos t hm
    have h3 : m ∣ t - t % m := ⟨t / m, by linarith [Int.emod_add_mul_ediv t m]⟩
    rcases Int.even_or_odd (t % m) with he | ho
    · exact ⟨t % m, he, h3, by linarith, h2⟩
    · have hne0 : t % m ≠ 0 := by
        intro h4
        rw [h4] at ho
        exact absurd ho (by decide)
      refine ⟨t % m - m, ho.sub_odd hodd, ?_, by omega, by linarith⟩
      have : t - (t % m - m) = (t - t % m) + m := by ring
      rw [this]
      exact dvd_add h3 dvd_rfl
  have hdvd' : m ∣ t' ^ 2 + 3 := by
    have : t' ^ 2 + 3 = (t ^ 2 + 3) - (t - t') * (t + t') := by ring
    rw [this]
    exact dvd_sub hdvd (ht'd.mul_right _)
  obtain ⟨k, hk⟩ := hdvd'
  have hsq : t' ^ 2 + 3 < m ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ m - 1 - t' by linarith)
      (show (0 : ℤ) ≤ m - 1 + t' by linarith)]
  have hkpos : 0 < k := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg t', mul_nonneg hm.le (neg_nonneg.mpr hc)]
  have hkm : k < m := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hm.le]
  have hkodd : Odd k := by
    have h4 : Odd (m * k) := by
      rw [← hk]
      exact (ht'e.pow_of_ne_zero two_ne_zero).add_odd (by decide)
    exact (Int.odd_mul.mp h4).2
  obtain ⟨c', d', hN, hφ⟩ :=
    IH k.toNat (by omega) k t' rfl hkpos hkodd ⟨m, by rw [hk]; ring⟩
  obtain ⟨y, hy⟩ := hφ
  have hx : k ∣ t' * c' + 3 * d' := by
    have e : t' * c' + 3 * d' = t' * (c' - t' * d') + (t' ^ 2 + 3) * d' := by ring
    exact ⟨t' * y + m * d', by rw [e, hy, hk]; ring⟩
  obtain ⟨x, hx⟩ := hx
  have hk0 : k ≠ 0 := hkpos.ne'
  refine ⟨x, y, ?_, ?_⟩
  · have e : (t' * c' + 3 * d') ^ 2 + 3 * (c' - t' * d') ^ 2
        = (t' ^ 2 + 3) * (c' ^ 2 + 3 * d' ^ 2) := by ring
    rw [hx, hy, hk, hN] at e
    have e' : k ^ 2 * (x ^ 2 + 3 * y ^ 2) = k ^ 2 * m := by linear_combination e
    exact mul_left_cancel₀ (pow_ne_zero 2 hk0) e'
  · have e : t' * c' + 3 * d' - t' * (c' - t' * d') = (t' ^ 2 + 3) * d' := by ring
    rw [hx, hy, hk] at e
    have e' : k * (x - t' * y) = k * (m * d') := by linear_combination e
    have e2 := mul_left_cancel₀ hk0 e'
    have e3 : x - t * y = (x - t' * y) - (t - t') * y := by ring
    rw [e3, e2]
    exact dvd_sub (dvd_mul_right _ _) (ht'd.mul_right _)

/-! ### Euler's key lemma -/

/-- **Key lemma.** If `p, q` are coprime and `p² + 3q² = r³` with `r` odd, then `(p, q)` is the
cube of a pair `(a, b)` with `a² + 3b² = r`. -/
theorem key {p q r : ℤ} (hpq : IsCoprime p q) (h : p ^ 2 + 3 * q ^ 2 = r ^ 3) (hr : Odd r) :
    ∃ a b : ℤ, p = a ^ 3 - 9 * a * b ^ 2 ∧ q = 3 * a ^ 2 * b - 3 * b ^ 3 ∧
      a ^ 2 + 3 * b ^ 2 = r := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hpq
    exact not_isCoprime_zero_zero hpq
  have hr3pos : 0 < r ^ 3 := by
    rw [← h]
    rcases hne with hp | hq
    · have : 0 < p ^ 2 := by positivity
      nlinarith [sq_nonneg q]
    · have : 0 < q ^ 2 := by positivity
      nlinarith [sq_nonneg p]
  have hrpos : 0 < r := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg r)]
  have hr3 : r ^ 3 ≠ 0 := hr3pos.ne'
  -- `q` is invertible modulo `r³`: choose `t` with `p ≡ t q`
  have hq3 : IsCoprime q (r ^ 3) := by
    rw [← h]
    have h2 := (hpq.symm.pow_right (n := 2)).add_mul_left_right (3 * q)
    convert h2 using 1
    ring
  obtain ⟨u, v, huv⟩ := hq3
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = p * u := ⟨_, rfl⟩
  have h1 : r ^ 3 ∣ p - t * q := ⟨p * v, by rw [ht]; linear_combination (-p) * huv⟩
  have h2 : r ^ 3 ∣ t ^ 2 + 3 := by
    have hc : IsCoprime (r ^ 3) (q ^ 2) :=
      IsCoprime.pow_right (⟨v, u, by linear_combination huv⟩ : IsCoprime (r ^ 3) q)
    have h5 : r ^ 3 ∣ q ^ 2 * (t ^ 2 + 3) := by
      have e : q ^ 2 * (t ^ 2 + 3) = (t * q - p) * (t * q + p) + (p ^ 2 + 3 * q ^ 2) := by ring
      rw [e, h]
      exact dvd_add ((dvd_sub_comm.mp h1).mul_right _) dvd_rfl
    exact hc.dvd_of_dvd_mul_left h5
  have h3 : r ∣ t ^ 2 + 3 := (dvd_pow_self r (by norm_num)).trans h2
  obtain ⟨c, d, hN, hφ⟩ := rep r.toNat r t rfl hrpos hr h3
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = c ^ 3 - 9 * c * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = 3 * c ^ 2 * d - 3 * d ^ 3 := ⟨_, rfl⟩
  have hNP : P ^ 2 + 3 * Q ^ 2 = r ^ 3 := by rw [hP, hQ, ← hN]; ring
  have hφ3 : r ^ 3 ∣ P - t * Q := by
    have e : P - t * Q = (c - t * d) ^ 3 + (t ^ 2 + 3) * (t * d ^ 3 - 3 * c * d ^ 2) := by
      rw [hP, hQ]; ring
    rw [e]
    exact dvd_add (pow_dvd_pow_of_dvd hφ 3) (h2.mul_right _)
  -- the two "pair quotients" are divisible by `r³`
  obtain ⟨Y, hY⟩ : r ^ 3 ∣ p * Q - q * P := by
    have e : p * Q - q * P = (p - t * q) * Q - q * (P - t * Q) := by ring
    rw [e]
    exact dvd_sub (h1.mul_right _) (hφ3.mul_left _)
  obtain ⟨X, hX⟩ : r ^ 3 ∣ p * P + 3 * q * Q := by
    have e : p * P + 3 * q * Q = (p - t * q) * P + t * q * (P - t * Q) + (t ^ 2 + 3) * (q * Q) := by
      ring
    rw [e]
    exact dvd_add (dvd_add (h1.mul_right _) (hφ3.mul_left _)) (h2.mul_right _)
  have hXY : X ^ 2 + 3 * Y ^ 2 = 1 := by
    have e : (p * P + 3 * q * Q) ^ 2 + 3 * (p * Q - q * P) ^ 2
        = (p ^ 2 + 3 * q ^ 2) * (P ^ 2 + 3 * Q ^ 2) := by ring
    rw [hX, hY, h, hNP] at e
    have e' : (r ^ 3) ^ 2 * (X ^ 2 + 3 * Y ^ 2) = (r ^ 3) ^ 2 * 1 := by linear_combination e
    exact mul_left_cancel₀ (pow_ne_zero 2 hr3) e'
  have hY0 : Y = 0 := by
    by_contra hne'
    have : 0 < Y ^ 2 := by positivity
    nlinarith [sq_nonneg X]
  have hX1 : X = 1 ∨ X = -1 := by
    rw [hY0] at hXY
    have e : (X - 1) * (X + 1) = 0 := by linear_combination hXY
    rcases mul_eq_zero.mp e with e1 | e1
    · left; linarith
    · right; linarith
  have eP : r ^ 3 * P = r ^ 3 * (X * p) := by
    have e : p * (p * P + 3 * q * Q) - 3 * q * (p * Q - q * P) = (p ^ 2 + 3 * q ^ 2) * P := by ring
    rw [hX, hY, hY0, h] at e
    linear_combination -e
  have eQ : r ^ 3 * Q = r ^ 3 * (X * q) := by
    have e : q * (p * P + 3 * q * Q) + p * (p * Q - q * P) = (p ^ 2 + 3 * q ^ 2) * Q := by ring
    rw [hX, hY, hY0, h] at e
    linear_combination -e
  have hP' := mul_left_cancel₀ hr3 eP
  have hQ' := mul_left_cancel₀ hr3 eQ
  rcases hX1 with rfl | rfl
  · exact ⟨c, d, by rw [← hP]; linarith, by rw [← hQ]; linarith, hN⟩
  · refine ⟨-c, -d, ?_, ?_, by rw [← hN]; ring⟩
    · rw [hP] at hP'; linear_combination hP'
    · rw [hQ] at hQ'; linear_combination hQ'

/-! ### From a Fermat triple to the descent equation -/

/-- Two odd coprime numbers whose cubes sum to a nonzero cube give `p, q` with
`2p(p² + 3q²)` a cube. -/
lemma toPQ {u v w : ℤ} (hu : Odd u) (hv : Odd v) (huv : IsCoprime u v)
    (h : u ^ 3 + v ^ 3 = w ^ 3) (hw : w ≠ 0) :
    ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ IsCoprime p q ∧ Odd (p + q) ∧
      2 * p * (p ^ 2 + 3 * q ^ 2) = w ^ 3 := by
  obtain ⟨p, hp⟩ := hu.add_odd hv
  obtain ⟨q, hq⟩ := hu.sub_odd hv
  obtain rfl : u = p + q := by linarith
  obtain rfl : v = p - q := by linarith
  refine ⟨p, q, ?_, ?_, ?_, hu, by rw [← h]; ring⟩
  · rintro rfl
    apply hw
    have : w ^ 3 = 0 := by rw [← h]; ring
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
  · rintro rfl
    simp only [add_zero, sub_zero] at huv h
    rcases Int.isUnit_iff.mp (isCoprime_self.mp huv) with rfl | rfl
    · exact no_cube_two w (by rw [← h]; norm_num)
    · exact no_cube_two (-w) (by rw [Odd.neg_pow (by decide), ← h]; norm_num)
  · obtain ⟨a, b, hab⟩ := huv
    exact ⟨a + b, a - b, by linear_combination hab⟩

/-! ### The descent -/

/-- There are no coprime nonzero `p, q` of opposite parity with `2p(p² + 3q²)` a cube. -/
theorem no_pq : ∀ (n : ℕ) (p q r : ℤ), r.natAbs = n → p ≠ 0 → q ≠ 0 → IsCoprime p q →
    Odd (p + q) → 2 * p * (p ^ 2 + 3 * q ^ 2) = r ^ 3 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro p q r hn hp hq hpq hodd h
  have descend : ∀ u v w : ℤ, Odd u → Odd v → IsCoprime u v → u ^ 3 + v ^ 3 = w ^ 3 → w ≠ 0 →
      w.natAbs < n → False := by
    intro u v w hu hv huv huvw hw hlt
    obtain ⟨p', q', hp', hq', hpq', ho', h'⟩ := toPQ hu hv huv huvw hw
    exact IH _ hlt p' q' w rfl hp' hq' hpq' ho' h'
  have hNodd : Odd (p ^ 2 + 3 * q ^ 2) := odd_norm.mpr hodd
  have hNpos : 4 ≤ p ^ 2 + 3 * q ^ 2 := by
    have h1 : 0 < p ^ 2 := by positivity
    have h2 : 0 < q ^ 2 := by positivity
    linarith
  by_cases h3 : (3 : ℤ) ∣ p
  · -- Case B: `3 ∣ p`
    obtain ⟨s, rfl⟩ := h3
    have hs0 : s ≠ 0 := by rintro rfl; exact hp (by ring)
    have c3q : IsCoprime (3 : ℤ) q := hpq.of_mul_left_left
    have csq : IsCoprime s q := hpq.of_mul_left_right
    have hM : Odd (q ^ 2 + 3 * s ^ 2) := odd_norm3 hodd
    have h' : (2 * 3 * 3 * s) * (q ^ 2 + 3 * s ^ 2) = r ^ 3 := by rw [← h]; ring
    have c1 : IsCoprime (2 * 3 * 3 * s) (q ^ 2 + 3 * s ^ 2) := by
      have a2 := coprime_two_of_odd hM
      have a3 : IsCoprime (3 : ℤ) (q ^ 2 + 3 * s ^ 2) :=
        (c3q.pow_right (n := 2)).add_mul_left_right (s ^ 2)
      have as : IsCoprime s (q ^ 2 + 3 * s ^ 2) := by
        have := (csq.pow_right (n := 2)).add_mul_left_right (3 * s)
        convert this using 1
        ring
      exact ((a2.mul_left a3).mul_left a3).mul_left as
    obtain ⟨e, he⟩ := eq_pow_of_mul_eq_pow_left c1 (by decide) h'
    obtain ⟨f, hf⟩ := eq_pow_of_mul_eq_pow_right c1 (by decide) h'
    have hfodd : Odd f := odd_of_pow3 (by rw [← hf]; exact hM)
    obtain ⟨a, b, hqa, hsb, hab⟩ := key csq.symm hf hfodd
    have ha0 : a ≠ 0 := by rintro rfl; apply hq; rw [hqa]; ring
    have hb0 : b ≠ 0 := by rintro rfl; apply hs0; rw [hsb]; ring
    have cab : IsCoprime a b := by
      have e1 : q = a * (a ^ 2 - 9 * b ^ 2) := by rw [hqa]; ring
      have e2 : s = b * (3 * a ^ 2 - 3 * b ^ 2) := by rw [hsb]; ring
      have := csq.symm
      rw [e1, e2] at this
      exact this.of_mul_left_left.of_mul_right_left
    have habodd : Odd (a + b) := odd_norm.mp (by rw [hab]; exact hfodd)
    obtain ⟨o1, -, -⟩ := odd_lin habodd
    have h3e : (3 : ℤ) ∣ e := by
      have : ((3 : ℕ) : ℤ) ∣ e ^ 3 := ⟨2 * 3 * s, by rw [← he]; push_cast; ring⟩
      exact_mod_cast prime_dvd_of_dvd_pow Nat.prime_three this
    obtain ⟨e', rfl⟩ := h3e
    have hprod : (2 * b) * ((a - b) * (a + b)) = e' ^ 3 := by
      have : (27 : ℤ) * ((2 * b) * ((a - b) * (a + b))) = 27 * e' ^ 3 := by
        rw [hsb] at he
        linear_combination he
      exact mul_left_cancel₀ (by norm_num) this
    have cbp : IsCoprime b (a + b) := by
      have := cab.symm.add_mul_left_right 1
      convert this using 1
      ring
    have cbm : IsCoprime b (a - b) := by
      have := cab.symm.add_mul_left_right (-1)
      convert this using 1
      ring
    have c2bp : IsCoprime (2 * b) (a + b) := (coprime_two_of_odd habodd).mul_left cbp
    have c2bm : IsCoprime (2 * b) (a - b) := (coprime_two_of_odd o1).mul_left cbm
    have cmp : IsCoprime (a - b) (a + b) := by
      have x2 : IsCoprime (a - b) 2 := (coprime_two_of_odd o1).symm
      have := (x2.mul_right cbm.symm).add_mul_left_right 1
      convert this using 1
      ring
    obtain ⟨α, hα⟩ := eq_pow_of_mul_eq_pow_left (c2bm.mul_right c2bp) (by decide) hprod
    obtain ⟨g, hg⟩ := eq_pow_of_mul_eq_pow_right (c2bm.mul_right c2bp) (by decide) hprod
    obtain ⟨β, hβ⟩ := eq_pow_of_mul_eq_pow_left cmp (by decide) hg
    obtain ⟨γ, hγ⟩ := eq_pow_of_mul_eq_pow_right cmp (by decide) hg
    have oβ : Odd β := odd_of_pow3 (by rw [← hβ]; exact o1)
    have oγ : Odd γ := odd_of_pow3 (by rw [← hγ]; exact habodd)
    have cβγ : IsCoprime β γ := by
      have : IsCoprime (β ^ 3) (γ ^ 3) := by rw [← hβ, ← hγ]; exact cmp
      exact (IsCoprime.pow_left_iff (by norm_num)).mp
        ((IsCoprime.pow_right_iff (by norm_num)).mp this)
    refine descend γ (-β) α oγ oβ.neg cβγ.symm.neg_right ?_ ?_ ?_
    · rw [Odd.neg_pow (by decide), ← hβ, ← hγ, ← hα]; ring
    · rintro rfl
      apply hb0
      have : 2 * b = 0 := by rw [hα]; ring
      linarith
    · rw [← hn]
      have hm : 9 * (a ^ 2 - b ^ 2) ≠ 0 := by
        intro hm
        apply hs0
        have h0 : a ^ 2 - b ^ 2 = 0 := by linarith
        rw [hsb, show 3 * a ^ 2 * b - 3 * b ^ 3 = 3 * b * (a ^ 2 - b ^ 2) by ring, h0]
        ring
      exact natAbs_lt_of_cube hα.symm h.symm
        (abs_bound (m := 9 * (a ^ 2 - b ^ 2)) (by rw [hsb]; ring) hb0 hm hNpos)
  · -- Case A: `3 ∤ p`
    have c3 : IsCoprime (3 : ℤ) p := coprime_three h3
    have c1 : IsCoprime (2 * p) (p ^ 2 + 3 * q ^ 2) := by
      have a1 : IsCoprime (2 : ℤ) (p ^ 2 + 3 * q ^ 2) := coprime_two_of_odd hNodd
      have a2 : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
        have h4 : IsCoprime p (3 * q ^ 2) := IsCoprime.mul_right c3.symm hpq.pow_right
        have := h4.add_mul_left_right p
        convert this using 1
        ring
      exact a1.mul_left a2
    obtain ⟨e, he⟩ := eq_pow_of_mul_eq_pow_left c1 (by decide) h
    obtain ⟨f, hf⟩ := eq_pow_of_mul_eq_pow_right c1 (by decide) h
    have hfodd : Odd f := odd_of_pow3 (by rw [← hf]; exact hNodd)
    obtain ⟨a, b, hpa, hqb, hab⟩ := key hpq hf hfodd
    have ha0 : a ≠ 0 := by rintro rfl; apply hp; rw [hpa]; ring
    have hb0 : b ≠ 0 := by rintro rfl; apply hq; rw [hqb]; ring
    have e1 : p = a * (a ^ 2 - 9 * b ^ 2) := by rw [hpa]; ring
    have e2 : q = b * (3 * a ^ 2 - 3 * b ^ 2) := by rw [hqb]; ring
    have cab : IsCoprime a b := by
      have := hpq
      rw [e1, e2] at this
      exact this.of_mul_left_left.of_mul_right_left
    have habodd : Odd (a + b) := odd_norm.mp (by rw [hab]; exact hfodd)
    obtain ⟨-, o2, o3⟩ := odd_lin habodd
    have c3a : IsCoprime (3 : ℤ) a := by
      have := c3
      rw [e1] at this
      exact this.of_mul_right_left
    have ca3b : IsCoprime a (3 * b) := IsCoprime.mul_right c3a.symm cab
    have cap : IsCoprime a (a + 3 * b) := by
      have := ca3b.add_mul_left_right 1
      convert this using 1
      ring
    have cam : IsCoprime a (a - 3 * b) := by
      have := ca3b.neg_right.add_mul_left_right 1
      convert this using 1
      ring
    have c2ap : IsCoprime (2 * a) (a + 3 * b) := (coprime_two_of_odd o2).mul_left cap
    have c2am : IsCoprime (2 * a) (a - 3 * b) := (coprime_two_of_odd o3).mul_left cam
    have cmp : IsCoprime (a - 3 * b) (a + 3 * b) := by
      have x2 : IsCoprime (a - 3 * b) 2 := (coprime_two_of_odd o3).symm
      have x3 : IsCoprime (a - 3 * b) 3 := by
        have := c3a.symm.add_mul_right_left (-b)
        convert this using 1
        ring
      have xb : IsCoprime (a - 3 * b) b := by
        have := cab.add_mul_right_left (-3)
        convert this using 1
        ring
      have := ((x2.mul_right x3).mul_right xb).add_mul_left_right 1
      convert this using 1
      ring
    have hprod : (2 * a) * ((a - 3 * b) * (a + 3 * b)) = e ^ 3 := by rw [← he, hpa]; ring
    obtain ⟨α, hα⟩ := eq_pow_of_mul_eq_pow_left (c2am.mul_right c2ap) (by decide) hprod
    obtain ⟨g, hg⟩ := eq_pow_of_mul_eq_pow_right (c2am.mul_right c2ap) (by decide) hprod
    obtain ⟨β, hβ⟩ := eq_pow_of_mul_eq_pow_left cmp (by decide) hg
    obtain ⟨γ, hγ⟩ := eq_pow_of_mul_eq_pow_right cmp (by decide) hg
    have oβ : Odd β := odd_of_pow3 (by rw [← hβ]; exact o3)
    have oγ : Odd γ := odd_of_pow3 (by rw [← hγ]; exact o2)
    have cβγ : IsCoprime β γ := by
      have : IsCoprime (β ^ 3) (γ ^ 3) := by rw [← hβ, ← hγ]; exact cmp
      exact (IsCoprime.pow_left_iff (by norm_num)).mp
        ((IsCoprime.pow_right_iff (by norm_num)).mp this)
    refine descend β γ α oβ oγ cβγ ?_ ?_ ?_
    · rw [← hβ, ← hγ, ← hα]; ring
    · rintro rfl
      apply ha0
      have : 2 * a = 0 := by rw [hα]; ring
      linarith
    · rw [← hn]
      have hm : a ^ 2 - 9 * b ^ 2 ≠ 0 := by
        intro hm
        apply hp
        rw [e1, hm]; ring
      exact natAbs_lt_of_cube hα.symm h.symm (abs_bound e1 ha0 hm hNpos)

/-- No two odd coprime integers have cubes summing to a nonzero cube. -/
lemma no_odd_sum {u v w : ℤ} (hu : Odd u) (hv : Odd v) (huv : IsCoprime u v)
    (h : u ^ 3 + v ^ 3 = w ^ 3) (hw : w ≠ 0) : False := by
  obtain ⟨p, q, hp, hq, hpq, ho, h'⟩ := toPQ hu hv huv h hw
  exact no_pq _ p q w rfl hp hq hpq ho h'

/-! ### Fermat's Last Theorem for exponent 3 -/

/-- Descent step: a common prime factor of two of the unknowns divides the third. -/
private lemma red3 (n : ℕ)
    (IH : ∀ m < n, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = m → x ≠ 0 → y ≠ 0 → z ≠ 0 →
      x ^ 3 + y ^ 3 + z ^ 3 = 0 → False)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hcop : ¬ IsCoprime a b) (hn : a.natAbs + b.natAbs + c.natAbs = n) : False := by
  obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hcop
  have h3 : (r : ℤ) ∣ c := by
    apply prime_dvd_of_dvd_pow hr (k := 3)
    have : c ^ 3 = -(a ^ 3) - b ^ 3 := by linear_combination h
    rw [this]
    exact dvd_sub (dvd_neg.mpr (dvd_pow h1 (by norm_num))) (dvd_pow h2 (by norm_num))
  obtain ⟨a1, rfl⟩ := h1
  obtain ⟨b1, rfl⟩ := h2
  obtain ⟨c1, rfl⟩ := h3
  have hr0 : (r : ℤ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne_zero)
  have heq : a1 ^ 3 + b1 ^ 3 + c1 ^ 3 = 0 := by
    have : (r : ℤ) ^ 3 * (a1 ^ 3 + b1 ^ 3 + c1 ^ 3) = 0 := by linear_combination h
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

/-- **Fermat's Last Theorem for exponent 3**, symmetric form. -/
theorem fermat_three_sum (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 3 + y ^ 3 + z ^ 3 ≠ 0 := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = n → x ≠ 0 → y ≠ 0 →
      z ≠ 0 → x ^ 3 + y ^ 3 + z ^ 3 = 0 → False from fun h => H _ x y z rfl hx hy hz h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x y z hn hx hy hz h
  by_cases hxy : IsCoprime x y
  swap
  · exact red3 n IH x y z hx hy hz h hxy hn
  by_cases hyz : IsCoprime y z
  swap
  · exact red3 n IH y z x hy hz hx (by linear_combination h) hyz (by omega)
  by_cases hzx : IsCoprime z x
  swap
  · exact red3 n IH z x y hz hx hy (by linear_combination h) hzx (by omega)
  have neg3 : ∀ t : ℤ, (-t) ^ 3 = -t ^ 3 := fun t => by ring
  rcases Int.even_or_odd x with ex | ox
  · have oy : Odd y := by
      rcases Int.even_or_odd y with ey | oy
      · exact absurd hxy (not_coprime_even ex ey)
      · exact oy
    have oz : Odd z := by
      rcases Int.even_or_odd z with ez | oz
      · exact absurd hzx (not_coprime_even ez ex)
      · exact oz
    exact no_odd_sum oy oz hyz (w := -x) (by rw [neg3]; linear_combination h)
      (neg_ne_zero.mpr hx)
  · rcases Int.even_or_odd y with ey | oy
    · have oz : Odd z := by
        rcases Int.even_or_odd z with ez | oz
        · exact absurd hyz (not_coprime_even ey ez)
        · exact oz
      exact no_odd_sum ox oz hzx.symm (w := -y) (by rw [neg3]; linear_combination h)
        (neg_ne_zero.mpr hy)
    · exact no_odd_sum ox oy hxy (w := -z) (by rw [neg3]; linear_combination h)
        (neg_ne_zero.mpr hz)

/-- **Fermat's Last Theorem for exponent 3** over the integers. -/
theorem fermat_three (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 3 + b ^ 3 ≠ c ^ 3 := by
  intro h
  refine fermat_three_sum a b (-c) ha hb (neg_ne_zero.mpr hc) ?_
  have : (-c) ^ 3 = -c ^ 3 := by ring
  rw [this]; linear_combination h

/-- **Fermat's Last Theorem for exponent 3** over the natural numbers. -/
theorem fermat_three_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 3 + b ^ 3 ≠ c ^ 3 := by
  intro h
  exact fermat_three a b c (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
    (by exact_mod_cast h)

end FLTElem.Three
