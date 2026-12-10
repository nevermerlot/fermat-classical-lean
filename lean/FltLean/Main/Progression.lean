import FltLean.Main.Size

/-!
# Two shape conditions for every exponent

* `no_progression`: for every `n ≥ 3` there is no solution of `x^n + y^n = z^n` in positive
  integers with `x, y, z` in arithmetic progression.  (For `n = 2` there is one: `3, 4, 5`.)
* `lt_sq_of_solution`: in a solution with `x ≤ y` and `n ≥ 2`, `z < x²`.

Proof of the first.  Write `x = y − d`, `z = y + d` with `y, d` coprime.  Expanding,
`(d + y)^n = P + yQ` and `(d − y)^n = P − yQ` with `P = d^n + y²S`, `Q = n d^(n−1) + y²R`.
* `n` odd: `y^n = 2P`, so `y ∣ 2d^n`, `y ∣ 2`, and `1, 2, 3` is not a solution.
* `n` even: `y^n = 2yQ`, so `y ∣ 2n`; the size bound `n·y^(n−1) < x^n` gives `y > n`, so `y = 2n`;
  then `y^(n−2) = d^(n−1) + 2yR`, so `y ∣ d^(n−1)`, so `y = 1`.
-/

namespace FLTElem

/-- The even and odd parts of `(d ± y)^N` as polynomials in `y`, to the order needed. -/
lemma binom_split (d y : ℤ) (N : ℕ) : ∃ S R : ℤ,
    (d + y) ^ N = (d ^ N + y ^ 2 * S) + y * (N * d ^ (N - 1) + y ^ 2 * R) ∧
    (d - y) ^ N = (d ^ N + y ^ 2 * S) - y * (N * d ^ (N - 1) + y ^ 2 * R) := by
  induction N with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨S, R, h1, h2⟩ := ih
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    refine ⟨d * S + ((m + 1 : ℕ) * d ^ m + y ^ 2 * R), S + d * R, ?_, ?_⟩
    · rw [pow_succ, h1]; push_cast; ring
    · rw [pow_succ, h2]; push_cast; ring

lemma no_progression_coprime {n : ℕ} (hn : 3 ≤ n) {x d : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hc : x.Coprime d) : x ^ n + (x + d) ^ n ≠ (x + 2 * d) ^ n := by
  intro h
  have hyd : (x + d).Coprime d := by simpa using hc
  have hzZ : ((x + 2 * d : ℕ) : ℤ) = (d : ℤ) + ((x + d : ℕ) : ℤ) := by push_cast; ring
  have hxZ : (d : ℤ) - ((x + d : ℕ) : ℤ) = -(x : ℤ) := by push_cast; ring
  set y := x + d with hy
  have hy0 : 0 < y := by omega
  have hxy : x < y := by omega
  obtain ⟨S, R, h1, h2⟩ := binom_split (d : ℤ) (y : ℤ) n
  have hZ : (x : ℤ) ^ n + (y : ℤ) ^ n = ((d : ℤ) + y) ^ n := by
    rw [← hzZ]
    exact_mod_cast h
  rw [hxZ] at h2
  have hydZ : IsCoprime (y : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hyd
  have hy0Z : (y : ℤ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hn1 : n = (n - 1) + 1 := by omega
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_pow] at h2
    have e1 : (y : ℤ) ^ n = 2 * (y * ((n : ℤ) * d ^ (n - 1) + y ^ 2 * R)) := by
      linear_combination hZ + h1 - h2
    have e2 : (y : ℤ) * y ^ (n - 1) = y * (2 * ((n : ℤ) * d ^ (n - 1) + y ^ 2 * R)) := by
      rw [← pow_succ', ← hn1]
      linear_combination e1
    have e3 := mul_left_cancel₀ hy0Z e2
    have d1 : (y : ℤ) ∣ 2 * (n : ℤ) * (d : ℤ) ^ (n - 1) := by
      have hdvd : (y : ℤ) ∣ (y : ℤ) ^ (n - 1) := dvd_pow_self _ (by omega)
      have e4 : 2 * (n : ℤ) * (d : ℤ) ^ (n - 1) = (y : ℤ) ^ (n - 1) - y * (2 * y * R) := by
        linear_combination -e3
      rw [e4]
      exact dvd_sub hdvd (Dvd.intro _ rfl)
    have d2 : (y : ℤ) ∣ 2 * (n : ℤ) := (hydZ.pow_right).dvd_of_dvd_mul_right d1
    have d3 : y ∣ 2 * n := by exact_mod_cast d2
    have hsz := mul_pow_lt_pow (by omega : 2 ≤ n) hx h
    have hny : n < y := by
      have h5 : x ^ n < y ^ n := Nat.pow_lt_pow_left hxy (by omega)
      have h6 : y ^ n = y * y ^ (n - 1) := by rw [← pow_succ', ← hn1]
      rw [h6] at h5
      exact lt_of_mul_lt_mul_right (lt_trans hsz h5) (Nat.zero_le _)
    have hy2n : y = 2 * n := by
      obtain ⟨k, hk⟩ := d3
      rcases k with _ | _ | k
      · omega
      · omega
      · exfalso
        have h9 : y * 2 ≤ y * (k + 1 + 1) := Nat.mul_le_mul_left y (by omega)
        omega
    have hyn : (y : ℤ) = 2 * n := by exact_mod_cast hy2n
    have hn2 : n - 1 = (n - 2) + 1 := by omega
    have e6 : (y : ℤ) ^ (n - 1) = y * y ^ (n - 2) := by rw [hn2, pow_succ']
    have e5 : (y : ℤ) * y ^ (n - 2) = y * ((d : ℤ) ^ (n - 1) + 2 * y * R) := by
      rw [← e6, e3]
      linear_combination (-(d : ℤ) ^ (n - 1)) * hyn
    have e7 := mul_left_cancel₀ hy0Z e5
    have d4 : (y : ℤ) ∣ (d : ℤ) ^ (n - 1) := by
      have hdvd : (y : ℤ) ∣ (y : ℤ) ^ (n - 2) := dvd_pow_self _ (by omega)
      have e8 : (d : ℤ) ^ (n - 1) = (y : ℤ) ^ (n - 2) - y * (2 * R) := by
        linear_combination -e7
      rw [e8]
      exact dvd_sub hdvd (Dvd.intro _ rfl)
    have d5 : y ∣ d ^ (n - 1) := by exact_mod_cast d4
    have hy1 : y = 1 := (Nat.Coprime.pow_right (n - 1) hyd).eq_one_of_dvd d5
    omega
  · rw [hodd.neg_pow] at h2
    have e1 : (y : ℤ) ^ n = 2 * (d : ℤ) ^ n + y * (2 * y * S) := by
      linear_combination hZ + h1 + h2
    have d1 : (y : ℤ) ∣ 2 * (d : ℤ) ^ n := by
      have hdvd : (y : ℤ) ∣ (y : ℤ) ^ n := dvd_pow_self _ (by omega)
      have e4 : 2 * (d : ℤ) ^ n = (y : ℤ) ^ n - y * (2 * y * S) := by linear_combination -e1
      rw [e4]
      exact dvd_sub hdvd (Dvd.intro _ rfl)
    have d2 : (y : ℤ) ∣ 2 := (hydZ.pow_right).dvd_of_dvd_mul_right d1
    have d3 : y ∣ 2 := by exact_mod_cast d2
    have hy2 : y ≤ 2 := Nat.le_of_dvd (by norm_num) d3
    obtain ⟨hlt, -, -⟩ := lt_add_of_add_pow (by omega : 2 ≤ n) hx hy0 h
    omega

/-- **No solution in arithmetic progression**, for every exponent `n ≥ 3`. -/
theorem no_progression {n : ℕ} (hn : 3 ≤ n) {x d : ℕ} (hx : 0 < x) (hd : 0 < d) :
    x ^ n + (x + d) ^ n ≠ (x + 2 * d) ^ n := by
  intro h
  have hg : 0 < Nat.gcd x d := Nat.gcd_pos_of_pos_left d hx
  obtain ⟨g, x', d', hg0, hc, hx', hd'⟩ := Nat.exists_coprime' hg
  have hx'0 : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with r | r
    · rw [r, zero_mul] at hx'; omega
    · exact r
  have hd'0 : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with r | r
    · rw [r, zero_mul] at hd'; omega
    · exact r
  apply no_progression_coprime hn hx'0 hd'0 hc
  have e : (x' * g) ^ n + (x' * g + d' * g) ^ n = (x' * g + 2 * (d' * g)) ^ n := by
    rw [← hx', ← hd']
    exact h
  have a1 : x' * g + d' * g = (x' + d') * g := by ring
  have a2 : x' * g + 2 * (d' * g) = (x' + 2 * d') * g := by ring
  rw [a1, a2, mul_pow, mul_pow, mul_pow] at e
  have e2 : g ^ n * (x' ^ n + (x' + d') ^ n) = g ^ n * (x' + 2 * d') ^ n := by
    rw [mul_add]
    linarith [e]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hg0 n) e2

/-- In a solution with `x ≤ y`, the largest number is below the square of the smallest. -/
theorem lt_sq_of_solution {n : ℕ} (hn : 2 ≤ n) {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : x ^ n + y ^ n = z ^ n) : z < x ^ 2 := by
  by_contra hle
  have hle' : x ^ 2 ≤ z := not_lt.mp hle
  have h1 := mul_pow_lt_pow hn hx h
  have h2 : (x ^ 2) ^ n ≤ z ^ n := Nat.pow_le_pow_left hle' n
  have h3 : x ^ n ≤ y ^ n := Nat.pow_le_pow_left hxy n
  have hy0 : 0 < y := by omega
  have hn1 : n = (n - 1) + 1 := by omega
  have h5 : y ^ n = y * y ^ (n - 1) := by rw [← pow_succ', ← hn1]
  have h6 : y ≤ y ^ (n - 1) := Nat.le_self_pow (by omega) y
  have h4 : x ^ n * x ^ n ≤ 2 * (y * y ^ (n - 1)) := by
    have e : (x ^ 2) ^ n = x ^ n * x ^ n := by ring
    rw [← e, ← h5]
    linarith
  have h7 : (n * y ^ (n - 1)) * (n * y ^ (n - 1)) < x ^ n * x ^ n := Nat.mul_lt_mul'' h1 h1
  have h8 : 2 * y ^ (n - 1) ≤ n * y ^ (n - 1) := Nat.mul_le_mul_right _ hn
  have h9 := Nat.mul_le_mul h8 h8
  have h10 : y * y ^ (n - 1) ≤ y ^ (n - 1) * y ^ (n - 1) := Nat.mul_le_mul_right _ h6
  nlinarith

end FLTElem
