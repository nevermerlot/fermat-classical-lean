import FltLean.Main.Three
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Prime

/-!
# Fermat's Last Theorem for exponent 7, by descent on one quartic

Integers only.  With `e₁ = x+y+z`, `e₂ = xy+yz+zx`, `e₃ = xyz`, the sum `x⁷+y⁷+z⁷` is a quadratic
polynomial in `e₃`; its discriminant being a square gives, for any integer solution of
`x⁷+y⁷+z⁷ = 0` with `e₁ ≠ 0`, integers `a, b ≠ 0, c` with

    c² = a⁴ + 294 a² b² - 343 b⁴ .                                    (E)

* `no_sol`       : (E) has no solution with `a, b` coprime and `b ≠ 0`  (Fermat-style descent).
* `fermat_seven` : `a⁷ + b⁷ ≠ c⁷` for nonzero integers.  No case distinction is needed.

The reduction to (E) is classical (Genocchi); the descent below was worked out for this project.
-/

namespace FLTElem.Seven

open FLTElem.Three (odd_iff_cast not_coprime_even)

/-! ### Small tools -/

lemma odd8 {a : ℤ} (h : Odd a) :
    (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  generalize (k : ZMod 8) = x
  revert x
  decide

lemma even8 {a : ℤ} (h : Even a) :
    (a : ZMod 8) = 0 ∨ (a : ZMod 8) = 2 ∨ (a : ZMod 8) = 4 ∨ (a : ZMod 8) = 6 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  generalize (k : ZMod 8) = x
  revert x
  decide

lemma odd_not_two_dvd {X : ℤ} (h : Odd X) : ¬ (2 : ℤ) ∣ X :=
  fun h2 => (Int.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h2)

lemma odd_of_sq_eq_sq {u v : ℤ} (h : u ^ 2 = v ^ 2) (hv : Odd v) : Odd u := by
  by_contra hu
  rw [Int.not_odd_iff_even] at hu
  have h1 : Even (v ^ 2) := by rw [← h]; exact hu.pow_of_ne_zero two_ne_zero
  exact (Int.not_even_iff_odd.mpr hv.pow) h1

lemma prime_dvd_mul {r : ℕ} (hr : r.Prime) {m n : ℤ} (h : (r : ℤ) ∣ m * n) :
    (r : ℤ) ∣ m ∨ (r : ℤ) ∣ n := by
  simp only [Int.natCast_dvd] at *
  rw [Int.natAbs_mul] at h
  exact (Nat.Prime.dvd_mul hr).mp h

lemma not_coprime_of_prime_dvd {r : ℕ} (hr : r.Prime) {a b : ℤ} (h1 : (r : ℤ) ∣ a)
    (h2 : (r : ℤ) ∣ b) : ¬ IsCoprime a b := by
  rintro ⟨u, v, huv⟩
  have h3 : (r : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (h1.mul_left u) (h2.mul_left v)
  have h4 : r ∣ 1 := by exact_mod_cast h3
  exact hr.one_lt.ne' (Nat.dvd_one.mp h4)

lemma prime_eq_two {r : ℕ} (hr : r.Prime) (h : (r : ℤ) ∣ 2) : r = 2 := by
  have h1 : r ∣ 2 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h1

lemma prime_eq_seven {r : ℕ} (hr : r.Prime) (h : (r : ℤ) ∣ 7) : r = 7 := by
  have h1 : r ∣ 7 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h1

/-- A prime dividing `343 w⁴` is `7` or divides `w`. -/
lemma prime_dvd_343 {r : ℕ} (hr : r.Prime) {w : ℤ} (h : (r : ℤ) ∣ 343 * w ^ 4) :
    r = 7 ∨ (r : ℤ) ∣ w := by
  rcases prime_dvd_mul hr h with h1 | h1
  · left
    have e : (343 : ℤ) = 7 ^ 3 := by norm_num
    rw [e] at h1
    exact prime_eq_seven hr (prime_dvd_of_dvd_pow hr h1)
  · exact Or.inr (prime_dvd_of_dvd_pow hr h1)

lemma seven_dvd_of_pow {n : ℤ} {k : ℕ} (h : (7 : ℤ) ∣ n ^ k) : (7 : ℤ) ∣ n := by
  have h1 : ((7 : ℕ) : ℤ) ∣ n ^ k := by exact_mod_cast h
  exact_mod_cast prime_dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h1

lemma pos_of_mul_add {x y : ℤ} (h1 : 0 < x * y) (h2 : 0 < x + y) : 0 < x ∧ 0 < y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with h | ⟨hx, hy⟩
  · exact h
  · linarith

/-- Coprime positive factors of a `k`-th power are `k`-th powers. -/
theorem pow_of_mul_pos {a b c : ℤ} {k : ℕ} (hab : IsCoprime a b) (ha : 0 < a) (hk : k ≠ 0)
    (h : a * b = c ^ k) : ∃ d : ℤ, 0 < d ∧ a = d ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd a c : ℤ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    have h1 : 0 ≤ g := by rw [hg]; exact Int.natCast_nonneg _
    have h2 : g ≠ 0 := by
      rw [hg]
      intro h0
      have : Int.gcd a c = 0 := by exact_mod_cast h0
      exact ha.ne' (Int.gcd_eq_zero_iff.mp this).1
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  obtain ⟨a', ha'⟩ : g ∣ a := by rw [hg]; exact Int.gcd_dvd_left _ _
  obtain ⟨c', hc'⟩ : g ∣ c := by rw [hg]; exact Int.gcd_dvd_right _ _
  have hcop : IsCoprime a' c' := by
    obtain ⟨x, y, hb⟩ : ∃ x y : ℤ, g = a * x + c * y :=
      ⟨_, _, by rw [hg]; exact Int.gcd_eq_gcd_ab a c⟩
    refine ⟨x, y, ?_⟩
    apply mul_left_cancel₀ hg0.ne'
    rw [ha', hc'] at hb
    linear_combination -hb
  have h1 : a' * b = g ^ j * c' ^ (j + 1) := by
    apply mul_left_cancel₀ hg0.ne'
    rw [ha', hc'] at h
    rw [mul_pow] at h
    linear_combination h
  have d1 : a' ∣ g ^ j :=
    (hcop.pow_right (n := j + 1)).dvd_of_dvd_mul_right ⟨b, h1.symm⟩
  have hgb : IsCoprime g b := by
    rw [ha'] at hab
    exact hab.of_mul_left_left
  have d2 : g ^ j ∣ a' :=
    (hgb.pow_left (m := j)).dvd_of_dvd_mul_right ⟨c' ^ (j + 1), h1⟩
  have ha'pos : 0 < a' := by
    rw [ha'] at ha
    exact (mul_pos_iff_of_pos_left hg0).mp ha
  have habs : a'.natAbs = (g ^ j).natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr d1) (Int.natAbs_dvd_natAbs.mpr d2)
  rcases Int.natAbs_eq_natAbs_iff.mp habs with e | e
  · exact ⟨g, hg0, by rw [ha', e]; ring⟩
  · exfalso
    have : 0 < g ^ j := pow_pos hg0 j
    linarith

lemma sq_eq_of_pow4 {x y : ℤ} (h : x ^ 4 = y ^ 4) : x ^ 2 = y ^ 2 := by
  have e : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with e1 | e1
  · linarith
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    rw [hx, hy]

/-- Coprime positive `P, R` with `P R = 343 w⁴`: one is a fourth power, the other `343` times
a fourth power. -/
lemma split343 {P R w : ℤ} (hP : 0 < P) (hR : 0 < R) (hc : IsCoprime P R)
    (h : P * R = 343 * w ^ 4) :
    ∃ μ ν : ℤ, 0 < μ ∧ 0 < ν ∧ IsCoprime μ ν ∧ (μ * ν) ^ 2 = w ^ 2 ∧
      ((P = μ ^ 4 ∧ R = 343 * ν ^ 4) ∨ (P = 343 * μ ^ 4 ∧ R = ν ^ 4)) := by
  have h7 : (7 : ℤ) ∣ P ∨ (7 : ℤ) ∣ R := by
    have h1 : ((7 : ℕ) : ℤ) ∣ P * R := ⟨49 * w ^ 4, by rw [h]; push_cast; ring⟩
    rcases prime_dvd_mul (by norm_num : Nat.Prime 7) h1 with h2 | h2
    · exact Or.inl (by exact_mod_cast h2)
    · exact Or.inr (by exact_mod_cast h2)
  have h4 : (4 : ℕ) ≠ 0 := by norm_num
  rcases h7 with h7 | h7
  · -- 343 ∣ P
    obtain ⟨P0, hP0⟩ := h7
    have c7 : IsCoprime (7 : ℤ) R := by rw [hP0] at hc; exact hc.of_mul_left_left
    have hd : (7 : ℤ) ^ 3 ∣ P := (c7.pow_left (m := 3)).dvd_of_dvd_mul_right ⟨w ^ 4, by rw [h]; norm_num⟩
    obtain ⟨P1, hP1⟩ := hd
    have hP1' : P = 343 * P1 := by rw [hP1]; norm_num
    have hP1pos : 0 < P1 := by rw [hP1'] at hP; linarith
    have hcop : IsCoprime P1 R := by rw [hP1'] at hc; exact hc.of_mul_left_right
    have hprod : P1 * R = w ^ 4 := by
      have : (343 : ℤ) * (P1 * R) = 343 * w ^ 4 := by rw [← h, hP1']; ring
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨μ, hμ, e1⟩ := pow_of_mul_pos hcop hP1pos h4 hprod
    obtain ⟨ν, hν, e2⟩ := pow_of_mul_pos hcop.symm hR h4 (by rw [mul_comm]; exact hprod)
    refine ⟨μ, ν, hμ, hν, ?_, ?_, Or.inr ⟨by rw [hP1', e1], e2⟩⟩
    · rw [e1, e2] at hcop
      exact (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp hcop)
    · apply sq_eq_of_pow4
      rw [mul_pow, ← e1, ← e2, hprod]
  · obtain ⟨R0, hR0⟩ := h7
    have c7 : IsCoprime (7 : ℤ) P := by rw [hR0] at hc; exact hc.symm.of_mul_left_left
    have hd : (7 : ℤ) ^ 3 ∣ R :=
      (c7.pow_left (m := 3)).dvd_of_dvd_mul_right ⟨w ^ 4, by rw [mul_comm, h]; norm_num⟩
    obtain ⟨R1, hR1⟩ := hd
    have hR1' : R = 343 * R1 := by rw [hR1]; norm_num
    have hR1pos : 0 < R1 := by rw [hR1'] at hR; linarith
    have hcop : IsCoprime P R1 := by rw [hR1'] at hc; exact hc.of_mul_right_right
    have hprod : P * R1 = w ^ 4 := by
      have : (343 : ℤ) * (P * R1) = 343 * w ^ 4 := by rw [← h, hR1']; ring
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨μ, hμ, e1⟩ := pow_of_mul_pos hcop hP h4 hprod
    obtain ⟨ν, hν, e2⟩ := pow_of_mul_pos hcop.symm hR1pos h4 (by rw [mul_comm]; exact hprod)
    refine ⟨μ, ν, hμ, hν, ?_, ?_, Or.inl ⟨e1, by rw [hR1', e2]⟩⟩
    · rw [e1, e2] at hcop
      exact (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp hcop)
    · apply sq_eq_of_pow4
      rw [mul_pow, ← e1, ← e2, hprod]

/-! ### Branches that die modulo 8 -/

lemma deadA {a T n : ℤ} (ha : Odd a) (hn : Odd n)
    (h : a ^ 2 = 16 * T ^ 4 - 147 * T ^ 2 * n ^ 2 + 343 * n ^ 4) : False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := odd8 ha
  have h2 := odd8 hn
  revert h0 h1 h2
  generalize (a : ZMod 8) = x
  generalize (n : ZMod 8) = y
  generalize (T : ZMod 8) = w
  revert x y w
  decide +kernel

lemma deadB {a m T : ℤ} (ha : Even a) (hm : Odd m) (hT : Odd T)
    (h : a ^ 2 = m ^ 4 - 147 * m ^ 2 * T ^ 2 + 5488 * T ^ 4) : False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := even8 ha
  have h2 := odd8 hm
  have h3 := odd8 hT
  revert h0 h1 h2 h3
  generalize (a : ZMod 8) = x
  generalize (m : ZMod 8) = y
  generalize (T : ZMod 8) = w
  revert x y w
  decide +kernel

lemma four_dvd_C {a m T : ℤ} (ha : Odd a) (hm : Odd m)
    (h : a ^ 2 = m ^ 4 - 147 * m ^ 2 * T ^ 2 + 5488 * T ^ 4) : (4 : ℤ) ∣ T := by
  have key : (T : ZMod 8) = 0 ∨ (T : ZMod 8) = 4 := by
    have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at h0
    have h1 := odd8 ha
    have h2 := odd8 hm
    revert h0 h1 h2
    generalize (a : ZMod 8) = x
    generalize (m : ZMod 8) = y
    generalize (T : ZMod 8) = w
    revert x y w
    decide +kernel
  rcases key with k | k
  · have h8 : ((8 : ℕ) : ℤ) ∣ T := (ZMod.intCast_zmod_eq_zero_iff_dvd T 8).mp k
    obtain ⟨j, hj⟩ := h8
    exact ⟨2 * j, by rw [hj]; push_cast; ring⟩
  · have h8 : ((8 : ℕ) : ℤ) ∣ T - 4 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (T - 4) 8).mp (by push_cast; rw [k]; decide)
    obtain ⟨j, hj⟩ := h8
    exact ⟨2 * j + 1, by have : T = 4 + ((8 : ℕ) : ℤ) * j := by linarith
                         rw [this]; push_cast; ring⟩

lemma deadD {m μ ν : ℤ} (hm : Odd m)
    (h : m ^ 2 = 294 * μ ^ 2 * ν ^ 2 + 343 * ν ^ 4 - μ ^ 4) : False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := odd8 hm
  revert h0 h1
  generalize (m : ZMod 8) = x
  generalize (μ : ZMod 8) = y
  generalize (ν : ZMod 8) = w
  revert x y w
  decide +kernel

lemma deadE {T μ ν : ℤ} (hμ : Odd μ) (hν : Odd ν)
    (h : 64 * T ^ 2 = 294 * μ ^ 2 * ν ^ 2 + 343 * ν ^ 4 - μ ^ 4) : False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := odd8 hμ
  have h2 := odd8 hν
  revert h0 h1 h2
  generalize (T : ZMod 8) = x
  generalize (μ : ZMod 8) = y
  generalize (ν : ZMod 8) = w
  revert x y w
  decide +kernel

lemma deadF {k b c1 : ℤ} (hk : Odd k) (hb : Odd b) (h : k ^ 2 - 1372 * b ^ 4 = c1 ^ 2) :
    False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := odd8 hk
  have h2 := odd8 hb
  revert h0 h1 h2
  generalize (k : ZMod 8) = x
  generalize (b : ZMod 8) = y
  generalize (c1 : ZMod 8) = w
  revert x y w
  decide +kernel

/-! ### The quartic `c² = a⁴ + 294 a² b² - 343 b⁴` -/

/-- In a coprime solution, `7 ∤ a`. -/
lemma seven_not_dvd {a b c : ℤ} (hcop : IsCoprime a b)
    (h : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) : ¬ (7 : ℤ) ∣ a := by
  rintro ⟨a1, rfl⟩
  have hc : (7 : ℤ) ∣ c :=
    seven_dvd_of_pow (k := 2) ⟨343 * a1 ^ 4 + 2058 * a1 ^ 2 * b ^ 2 - 49 * b ^ 4, by rw [h]; ring⟩
  obtain ⟨c1, rfl⟩ := hc
  have h1 : c1 ^ 2 = 7 * (7 * a1 ^ 4 + 42 * a1 ^ 2 * b ^ 2 - b ^ 4) := by
    have : (49 : ℤ) * c1 ^ 2 = 49 * (7 * (7 * a1 ^ 4 + 42 * a1 ^ 2 * b ^ 2 - b ^ 4)) := by
      linear_combination h
    exact mul_left_cancel₀ (by norm_num) this
  have hc1 : (7 : ℤ) ∣ c1 := seven_dvd_of_pow (k := 2) ⟨_, h1⟩
  obtain ⟨c2, rfl⟩ := hc1
  have hb4 : (7 : ℤ) ∣ b ^ 4 := by
    have e : (7 : ℤ) * b ^ 4 = 7 * (7 * (a1 ^ 4 + 6 * a1 ^ 2 * b ^ 2 - c2 ^ 2)) := by
      linear_combination h1
    exact ⟨_, mul_left_cancel₀ (by norm_num) e⟩
  have hb : (7 : ℤ) ∣ b := seven_dvd_of_pow hb4
  obtain ⟨b1, rfl⟩ := hb
  obtain ⟨u, v, huv⟩ := hcop
  have : (7 : ℤ) ∣ 1 := ⟨u * a1 + v * b1, by rw [← huv]; ring⟩
  omega

/-- No solution with `a, b` both odd. -/
lemma no_odd_odd {a b c : ℤ} (ha : Odd a) (hb : Odd b)
    (h : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) : False := by
  -- modulo 8: 4 ∣ c and a² + 147 b² ≡ 4
  have key : ((c : ZMod 8) = 0 ∨ (c : ZMod 8) = 4) ∧ ((a ^ 2 + 147 * b ^ 2 - 4 : ℤ) : ZMod 8) = 0 := by
    have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at h0 ⊢
    have h1 := odd8 ha
    have h2 := odd8 hb
    revert h0 h1 h2
    generalize (a : ZMod 8) = x
    generalize (b : ZMod 8) = y
    generalize (c : ZMod 8) = w
    revert x y w
    decide +kernel
  obtain ⟨hc, hS⟩ := key
  have hc4 : (4 : ℤ) ∣ c := by
    rcases hc with k | k
    · obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 8).mp k
      exact ⟨2 * j, by rw [hj]; push_cast; ring⟩
    · obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 4) 8).mp (by push_cast; rw [k]; decide)
      exact ⟨2 * j + 1, by have : c = 4 + ((8 : ℕ) : ℤ) * j := by linarith
                           rw [this]; push_cast; ring⟩
  obtain ⟨c1, rfl⟩ := hc4
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hS
  push_cast at hj
  have hS' : a ^ 2 + 147 * b ^ 2 = 4 * (2 * j + 1) := by linarith
  refine deadF (k := 2 * j + 1) (b := b) (c1 := c1) ⟨j, rfl⟩ hb ?_
  have e : (a ^ 2 + 147 * b ^ 2) ^ 2 - (4 * c1) ^ 2 = 21952 * b ^ 4 := by rw [h]; ring
  rw [hS'] at e
  have : (16 : ℤ) * ((2 * j + 1) ^ 2 - 1372 * b ^ 4) = 16 * c1 ^ 2 := by linear_combination e
  exact mul_left_cancel₀ (by norm_num) this

/-- First step of the descent, valid when `a, b` have opposite parity. -/
lemma step1 {a b c : ℤ} (hcop : IsCoprime a b) (hpar : Odd (a + b)) (hb : b ≠ 0)
    (h : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ IsCoprime m n ∧ (m * n) ^ 2 = 4 * b ^ 2 ∧
      4 * a ^ 2 = 4 * m ^ 4 - 147 * m ^ 2 * n ^ 2 + 1372 * n ^ 4 := by
  have h7 := seven_not_dvd hcop h
  -- parities
  have hpar2 : Odd c ∧ Odd (a ^ 2 + 147 * b ^ 2) := by
    have h0 := congrArg (Int.cast : ℤ → ZMod 2) h
    simp only [odd_iff_cast] at hpar ⊢
    push_cast at h0 hpar ⊢
    revert h0 hpar
    generalize (a : ZMod 2) = x
    generalize (b : ZMod 2) = y
    generalize (c : ZMod 2) = w
    revert x y w
    decide
  obtain ⟨hc, hS⟩ := hpar2
  obtain ⟨S, hSdef⟩ : ∃ S : ℤ, S = a ^ 2 + 147 * b ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hS
  obtain ⟨U, hU⟩ := hS.sub_odd hc
  obtain ⟨V, hV⟩ := hS.add_odd hc
  have eUV : U + V = S := by linarith
  have eVU : V - U = c := by linarith
  have hprod : U * V = 343 * (2 * b) ^ 4 := by
    have e1 : (4 : ℤ) * (U * V) = (S - c) * (S + c) := by rw [hU, hV]; ring
    have e2 : (S - c) * (S + c) = 21952 * b ^ 4 := by
      have : (S - c) * (S + c) = S ^ 2 - c ^ 2 := by ring
      rw [this, h, hSdef]; ring
    have : (4 : ℤ) * (U * V) = 4 * (343 * (2 * b) ^ 4) := by rw [e1, e2]; ring
    exact mul_left_cancel₀ (by norm_num) this
  have hb4 : 0 < b ^ 4 := by positivity
  have hSpos : 0 < S := by
    rw [hSdef]
    have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg a]
  obtain ⟨hUpos, hVpos⟩ := pos_of_mul_add (by rw [hprod]; nlinarith) (by rw [eUV]; exact hSpos)
  have hcopUV : IsCoprime U V := by
    by_contra hnc
    obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hnc
    have hrS : (r : ℤ) ∣ S := by rw [← eUV]; exact dvd_add h1 h2
    have hrc : (r : ℤ) ∣ c := by rw [← eVU]; exact dvd_sub h2 h1
    have hrp : (r : ℤ) ∣ 343 * (2 * b) ^ 4 := by rw [← hprod]; exact h1.mul_right _
    rcases prime_dvd_343 hr hrp with e7 | h2b
    · subst e7
      have hc7 : (7 : ℤ) ∣ c := by exact_mod_cast hrc
      obtain ⟨c1, rfl⟩ := hc7
      apply h7
      exact seven_dvd_of_pow (k := 4)
        ⟨7 * c1 ^ 2 - 42 * a ^ 2 * b ^ 2 + 49 * b ^ 4, by linear_combination -h⟩
    · rcases prime_dvd_mul hr h2b with h2' | hrb
      · have e2 := prime_eq_two hr h2'
        subst e2
        exact odd_not_two_dvd hS (by exact_mod_cast hrS)
      · have hra2 : (r : ℤ) ∣ a ^ 2 := by
          have : a ^ 2 = S - 147 * b ^ 2 := by rw [hSdef]; ring
          rw [this]
          exact dvd_sub hrS ((hrb.pow (by norm_num)).mul_left _)
        exact not_coprime_of_prime_dvd hr (prime_dvd_of_dvd_pow hr hra2) hrb hcop
  obtain ⟨μ, ν, hμ, hν, hcμν, hsq, hcase⟩ := split343 hUpos hVpos hcopUV hprod
  have fin : ∀ m n : ℤ, 0 < m → 0 < n → IsCoprime m n → (m * n) ^ 2 = (2 * b) ^ 2 →
      S = m ^ 4 + 343 * n ^ 4 →
      ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ IsCoprime m n ∧ (m * n) ^ 2 = 4 * b ^ 2 ∧
        4 * a ^ 2 = 4 * m ^ 4 - 147 * m ^ 2 * n ^ 2 + 1372 * n ^ 4 := by
    intro m n hm hn hc' hsq' hsum
    refine ⟨m, n, hm, hn, hc', by rw [hsq']; ring, ?_⟩
    have e1 : 4 * a ^ 2 = 4 * S - 147 * (4 * b ^ 2) := by rw [hSdef]; ring
    have e2 : m ^ 2 * n ^ 2 = 4 * b ^ 2 := by rw [← mul_pow, hsq']; ring
    rw [e1, hsum, ← e2]; ring
  rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact fin μ ν hμ hν hcμν hsq (by rw [← eUV, e1, e2])
  · exact fin ν μ hν hμ hcμν.symm (by rw [mul_comm]; exact hsq) (by rw [← eUV, e1, e2]; ring)

/-- No solution with `a` even and `b` odd. -/
lemma no_even_odd {a b c : ℤ} (hapos : 0 < a) (hcop : IsCoprime a b) (ha : Even a) (hb : Odd b)
    (h : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) : False := by
  have h7 := seven_not_dvd hcop h
  have hb0 : b ≠ 0 := by rintro rfl; exact absurd hb (by decide)
  obtain ⟨m, n, hm, hn, hcmn, hsq, hA⟩ := step1 hcop (ha.add_odd hb) hb0 h
  rcases Int.even_or_odd m with hme | hmo
  · -- m = 2T, n odd
    obtain ⟨T, hT⟩ := hme
    have hT2 : m = 2 * T := by linarith
    subst hT2
    have hno : Odd n := by
      rcases Int.even_or_odd n with hne | hno
      · exact absurd hcmn (not_coprime_even ⟨T, by ring⟩ hne)
      · exact hno
    have hA' : a ^ 2 = 16 * T ^ 4 - 147 * T ^ 2 * n ^ 2 + 343 * n ^ 4 := by
      have : (4 : ℤ) * a ^ 2 = 4 * (16 * T ^ 4 - 147 * T ^ 2 * n ^ 2 + 343 * n ^ 4) := by
        linear_combination hA
      exact mul_left_cancel₀ (by norm_num) this
    have cTn : IsCoprime T n := hcmn.of_mul_left_right
    obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = 8 * a - (32 * T ^ 2 - 147 * n ^ 2) := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = 8 * a + (32 * T ^ 2 - 147 * n ^ 2) := ⟨_, rfl⟩
    have hPR : P * R = 343 * n ^ 4 := by rw [hPdef, hRdef]; linear_combination 64 * hA'
    have hsumPR : P + R = 16 * a := by rw [hPdef, hRdef]; ring
    have hdiff : R - P = 2 * (32 * T ^ 2 - 147 * n ^ 2) := by rw [hPdef, hRdef]; ring
    have hn4 : 0 < n ^ 4 := by positivity
    obtain ⟨hPpos, hRpos⟩ := pos_of_mul_add (by rw [hPR]; linarith) (by rw [hsumPR]; linarith)
    have hPodd : Odd P := by
      have e : P = 2 * (4 * a - 16 * T ^ 2 + 73 * n ^ 2) + n ^ 2 := by rw [hPdef]; ring
      rw [e]
      exact (even_two_mul _).add_odd hno.pow
    have hcopPR : IsCoprime P R := by
      by_contra hnc
      obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hnc
      have hr2 : r ≠ 2 := by
        rintro rfl
        exact odd_not_two_dvd hPodd (by exact_mod_cast h1)
      have hr2' : ¬ (r : ℤ) ∣ 2 := fun h' => hr2 (prime_eq_two hr h')
      have hra : (r : ℤ) ∣ a := by
        have h3 : (r : ℤ) ∣ (2 : ℤ) ^ 4 * a := by
          have : (2 : ℤ) ^ 4 * a = P + R := by rw [hsumPR]; norm_num
          rw [this]; exact dvd_add h1 h2
        rcases prime_dvd_mul hr h3 with h4 | h4
        · exact absurd (prime_dvd_of_dvd_pow hr h4) hr2'
        · exact h4
      have hrp : (r : ℤ) ∣ 343 * n ^ 4 := by rw [← hPR]; exact h1.mul_right _
      rcases prime_dvd_343 hr hrp with e7 | hrn
      · subst e7
        exact h7 (by exact_mod_cast hra)
      · have h5 : (r : ℤ) ∣ 2 * (32 * T ^ 2 - 147 * n ^ 2) := by rw [← hdiff]; exact dvd_sub h2 h1
        have h6 : (r : ℤ) ∣ 32 * T ^ 2 - 147 * n ^ 2 := (prime_dvd_mul hr h5).resolve_left hr2'
        have h7' : (r : ℤ) ∣ (2 : ℤ) ^ 5 * T ^ 2 := by
          have : (2 : ℤ) ^ 5 * T ^ 2 = (32 * T ^ 2 - 147 * n ^ 2) + 147 * n ^ 2 := by ring
          rw [this]
          exact dvd_add h6 ((hrn.pow (by norm_num)).mul_left _)
        have hrT : (r : ℤ) ∣ T := by
          rcases prime_dvd_mul hr h7' with h8 | h8
          · exact absurd (prime_dvd_of_dvd_pow hr h8) hr2'
          · exact prime_dvd_of_dvd_pow hr h8
        exact not_coprime_of_prime_dvd hr hrT hrn cTn
    obtain ⟨μ, ν, hμ, hν, hcμν, hsq2, hcase⟩ := split343 hPpos hRpos hcopPR hPR
    have hμνodd : Odd (μ * ν) := odd_of_sq_eq_sq hsq2 hno
    obtain ⟨hμo, hνo⟩ := Int.odd_mul.mp hμνodd
    have hn2 : n ^ 2 = μ ^ 2 * ν ^ 2 := by rw [← hsq2]; ring
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine deadE (T := T) hμo hνo ?_
      rw [e1, e2, hn2] at hdiff
      linear_combination -hdiff
    · refine no_odd_odd (a := ν) (b := μ) (c := 8 * T) hνo hμo ?_
      rw [e1, e2, hn2] at hdiff
      linear_combination -hdiff
  · -- m odd: then n = 2T with T odd, which dies modulo 8
    have hne : Even n := by
      have h1 : Even ((m * n) ^ 2) := ⟨2 * b ^ 2, by rw [hsq]; ring⟩
      have h2 : Even (m * n) := (Int.even_pow.mp h1).1
      rcases Int.even_mul.mp h2 with h3 | h3
      · exact absurd h3 (Int.not_even_iff_odd.mpr hmo)
      · exact h3
    obtain ⟨T, hT⟩ := hne
    have hT2 : n = 2 * T := by linarith
    subst hT2
    have hTo : Odd T := by
      have e : (m * T) ^ 2 = b ^ 2 := by
        have : (4 : ℤ) * (m * T) ^ 2 = 4 * b ^ 2 := by rw [← hsq]; ring
        exact mul_left_cancel₀ (by norm_num) this
      exact (Int.odd_mul.mp (odd_of_sq_eq_sq e hb)).2
    refine deadB (a := a) (m := m) (T := T) ha hmo hTo ?_
    have : (4 : ℤ) * a ^ 2 = 4 * (m ^ 4 - 147 * m ^ 2 * T ^ 2 + 5488 * T ^ 4) := by
      linear_combination hA
    exact mul_left_cancel₀ (by norm_num) this

/-- The descent: no solution with `a` odd, `b` even and nonzero. -/
theorem no_odd_even : ∀ (N : ℕ) (a b c : ℤ), b.natAbs = N → 0 < a → b ≠ 0 → IsCoprime a b →
    Odd a → Even b → c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro a b c hN hapos hb0 hcop ha hb h
  have h7 := seven_not_dvd hcop h
  obtain ⟨m, n, hm, hn, hcmn, hsq, hA⟩ := step1 hcop (ha.add_even hb) hb0 h
  rcases Int.even_or_odd m with hme | hmo
  · -- m even: dies modulo 8
    obtain ⟨T, hT⟩ := hme
    have hT2 : m = 2 * T := by linarith
    subst hT2
    have hno : Odd n := by
      rcases Int.even_or_odd n with hne | hno
      · exact absurd hcmn (not_coprime_even ⟨T, by ring⟩ hne)
      · exact hno
    refine deadA (a := a) (T := T) (n := n) ha hno ?_
    have : (4 : ℤ) * a ^ 2 = 4 * (16 * T ^ 4 - 147 * T ^ 2 * n ^ 2 + 343 * n ^ 4) := by
      linear_combination hA
    exact mul_left_cancel₀ (by norm_num) this
  · -- m odd, n = 2T, and then 4 ∣ T
    have hne : Even n := by
      have h1 : Even ((m * n) ^ 2) := ⟨2 * b ^ 2, by rw [hsq]; ring⟩
      have h2 : Even (m * n) := (Int.even_pow.mp h1).1
      rcases Int.even_mul.mp h2 with h3 | h3
      · exact absurd h3 (Int.not_even_iff_odd.mpr hmo)
      · exact h3
    obtain ⟨T, hT⟩ := hne
    have hT2 : n = 2 * T := by linarith
    subst hT2
    have hA' : a ^ 2 = m ^ 4 - 147 * m ^ 2 * T ^ 2 + 5488 * T ^ 4 := by
      have : (4 : ℤ) * a ^ 2 = 4 * (m ^ 4 - 147 * m ^ 2 * T ^ 2 + 5488 * T ^ 4) := by
        linear_combination hA
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨τ, rfl⟩ := four_dvd_C ha hmo hA'
    have hτ0 : τ ≠ 0 := by rintro rfl; simp at hn
    have cmτ : IsCoprime m τ := by
      have e : (2 : ℤ) * (4 * τ) = (2 * 4) * τ := by ring
      rw [e] at hcmn
      exact hcmn.of_mul_right_right
    -- a = m² + 2e
    obtain ⟨e, he⟩ := ha.sub_odd (hmo.pow (n := 2))
    have hae : a = m ^ 2 + 2 * e := by linarith
    obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = e + 588 * τ ^ 2 := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = m ^ 2 + e - 588 * τ ^ 2 := ⟨_, rfl⟩
    have hsumPR : P + R = a := by rw [hPdef, hRdef, hae]; ring
    have hdiff : R - P = m ^ 2 - 294 * (2 * τ) ^ 2 := by rw [hPdef, hRdef]; ring
    have hPR : P * R = 343 * (2 * τ) ^ 4 := by
      have hA2 := hA'
      rw [hae] at hA2
      have : (4 : ℤ) * (P * R) = 4 * (343 * (2 * τ) ^ 4) := by
        rw [hPdef, hRdef]; linear_combination hA2
      exact mul_left_cancel₀ (by norm_num) this
    have hτ4 : 0 < τ ^ 4 := by positivity
    obtain ⟨hPpos, hRpos⟩ := pos_of_mul_add (by rw [hPR]; nlinarith) (by rw [hsumPR]; exact hapos)
    have hcopPR : IsCoprime P R := by
      by_contra hnc
      obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hnc
      have hra : (r : ℤ) ∣ a := by rw [← hsumPR]; exact dvd_add h1 h2
      have hrp : (r : ℤ) ∣ 343 * (2 * τ) ^ 4 := by rw [← hPR]; exact h1.mul_right _
      rcases prime_dvd_343 hr hrp with e7 | h2τ
      · subst e7
        exact h7 (by exact_mod_cast hra)
      · rcases prime_dvd_mul hr h2τ with h2' | hrτ
        · have e2 := prime_eq_two hr h2'
          subst e2
          exact odd_not_two_dvd ha (by exact_mod_cast hra)
        · have hrm2 : (r : ℤ) ∣ m ^ 2 := by
            have : m ^ 2 = (R - P) + 294 * (2 * τ) ^ 2 := by rw [hdiff]; ring
            rw [this]
            exact dvd_add (dvd_sub h2 h1) (((hrτ.mul_left 2).pow (by norm_num)).mul_left _)
          exact not_coprime_of_prime_dvd hr (prime_dvd_of_dvd_pow hr hrm2) hrτ cmτ
    obtain ⟨μ, ν, hμ, hν, hcμν, hsq2, hcase⟩ := split343 hPpos hRpos hcopPR hPR
    have hτ2 : (2 * τ) ^ 2 = μ ^ 2 * ν ^ 2 := by rw [← hsq2]; ring
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine deadD (m := m) (μ := μ) (ν := ν) hmo ?_
      rw [e1, e2, hτ2] at hdiff
      linear_combination -hdiff
    · -- a new solution (ν, μ, m)
      have hnew : m ^ 2 = ν ^ 4 + 294 * ν ^ 2 * μ ^ 2 - 343 * μ ^ 4 := by
        rw [e1, e2, hτ2] at hdiff
        linear_combination -hdiff
      have hμνe : Even (μ * ν) := by
        have h1 : Even ((μ * ν) ^ 2) := ⟨2 * τ ^ 2, by rw [hsq2]; ring⟩
        exact (Int.even_pow.mp h1).1
      rcases Int.even_or_odd μ with hμe | hμo
      · have hνo : Odd ν := by
          rcases Int.even_or_odd ν with hνe | hνo
          · exact absurd hcμν (not_coprime_even hμe hνe)
          · exact hνo
        -- |μ| < |b|
        have hlt : μ.natAbs < N := by
          rw [← hN]
          have hb2 : b ^ 2 = 16 * m ^ 2 * τ ^ 2 := by
            have : (4 : ℤ) * b ^ 2 = 4 * (16 * m ^ 2 * τ ^ 2) := by rw [← hsq]; ring
            exact mul_left_cancel₀ (by norm_num) this
          have hm1 : 1 ≤ m ^ 2 := by nlinarith
          have hν1 : 1 ≤ ν ^ 2 := by nlinarith
          have hτ1 : 0 < τ ^ 2 := by positivity
          have h4τ : μ ^ 2 * ν ^ 2 = 4 * τ ^ 2 := by rw [← hτ2]; ring
          have hμ2 : μ ^ 2 ≤ 4 * τ ^ 2 := by nlinarith [sq_nonneg μ]
          have hsqlt : μ ^ 2 < b ^ 2 := by rw [hb2]; nlinarith
          have habs := sq_lt_sq.mp hsqlt
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at habs
          exact_mod_cast habs
        exact IH _ hlt ν μ m rfl hν hμ.ne' hcμν.symm hνo hμe hnew
      · have hνe : Even ν := by
          rcases Int.even_mul.mp hμνe with h3 | h3
          · exact absurd h3 (Int.not_even_iff_odd.mpr hμo)
          · exact h3
        exact no_even_odd hν hcμν.symm hνe hμo hnew

/-- **The quartic has no solutions with `b ≠ 0`.** -/
theorem no_sol {a b c : ℤ} (hcop : IsCoprime a b) (hb : b ≠ 0)
    (h : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) : False := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : 0 < b ^ 4 := by positivity
    nlinarith [sq_nonneg c]
  have main : ∀ a : ℤ, 0 < a → IsCoprime a b →
      c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4 → False := by
    intro a hapos hcop h
    rcases Int.even_or_odd a with hae | hao <;> rcases Int.even_or_odd b with hbe | hbo
    · exact not_coprime_even hae hbe hcop
    · exact no_even_odd hapos hcop hae hbo h
    · exact no_odd_even _ a b c rfl hapos hb hcop hao hbe h
    · exact no_odd_odd hao hbo h
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · exact main (-a) (by linarith) hcop.neg_left (by rw [h]; ring)
  · exact main a hpos hcop h

/-! ### Fermat's Last Theorem for exponent 7 -/

/-- If `x⁷ + y⁷ + z⁷ = 0` in integers then `x y z = 0`. -/
theorem fermat_seven_sum (x y z : ℤ) (h : x ^ 7 + y ^ 7 + z ^ 7 = 0) : x * y * z = 0 := by
  by_cases he1 : x + y + z = 0
  · -- z = -x - y and x⁷ + y⁷ - (x+y)⁷ = -7xy(x+y)(x²+xy+y²)²
    have hz : z = -x - y := by linarith
    subst hz
    have e : x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2 = 0 := by
      have : (-7 : ℤ) * (x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2) = -7 * 0 := by
        linear_combination h
      exact mul_left_cancel₀ (by norm_num) this
    rcases mul_eq_zero.mp e with e1 | e1
    · have : x * y * (-x - y) = -(x * y * (x + y)) := by ring
      rw [this, e1]; ring
    · have hq : x ^ 2 + x * y + y ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
      have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
      rw [hy]; ring
  · exfalso
    obtain ⟨e1, he1d⟩ : ∃ e1 : ℤ, e1 = x + y + z := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℤ, A = 2 * (x * y + y * z + z * x) - (x + y + z) ^ 2 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℤ, D = 2 * (x + y + z) * (x * y * z) + (x + y + z) ^ 4
        - 3 * (x + y + z) ^ 2 * (x * y + y * z + z * x) + (x * y + y * z + z * x) ^ 2 := ⟨_, rfl⟩
    rw [← he1d] at he1
    have hid : 112 * D ^ 2 = 7 * A ^ 4 + 42 * A ^ 2 * (e1 ^ 2) ^ 2 - (e1 ^ 2) ^ 4 := by
      have : 112 * D ^ 2 = 7 * A ^ 4 + 42 * A ^ 2 * (e1 ^ 2) ^ 2 - (e1 ^ 2) ^ 4
          + 64 * e1 * (x ^ 7 + y ^ 7 + z ^ 7) := by
        rw [hD, hA, he1d]; ring
      rw [this, h]; ring
    -- 7 ∣ e1
    have h7e : (7 : ℤ) ∣ e1 := by
      have h8 : (7 : ℤ) ∣ e1 ^ 8 :=
        ⟨A ^ 4 + 6 * A ^ 2 * (e1 ^ 2) ^ 2 - 16 * D ^ 2, by linear_combination hid⟩
      exact seven_dvd_of_pow h8
    obtain ⟨f, rfl⟩ := h7e
    have hf0 : f ≠ 0 := by rintro rfl; exact he1 (by ring)
    -- (4D)² = A⁴ + 294 A² B² - 343 B⁴ with B = 7 f²
    obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 7 * f ^ 2 := ⟨_, rfl⟩
    have hB0 : B ≠ 0 := by
      rw [hB]
      have : 0 < f ^ 2 := by positivity
      linarith
    have hE : (4 * D) ^ 2 = A ^ 4 + 294 * A ^ 2 * B ^ 2 - 343 * B ^ 4 := by
      have : (7 : ℤ) * (4 * D) ^ 2 = 7 * (A ^ 4 + 294 * A ^ 2 * B ^ 2 - 343 * B ^ 4) := by
        rw [hB]; linear_combination hid
      exact mul_left_cancel₀ (by norm_num) this
    -- divide out the gcd of A and B
    obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd A B : ℤ) := ⟨_, rfl⟩
    have hg0 : g ≠ 0 := by
      rw [hg]
      intro h0
      have : Int.gcd A B = 0 := by exact_mod_cast h0
      exact hB0 (Int.gcd_eq_zero_iff.mp this).2
    obtain ⟨a, ha⟩ : g ∣ A := by rw [hg]; exact Int.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : g ∣ B := by rw [hg]; exact Int.gcd_dvd_right _ _
    have hcop : IsCoprime a b := by
      obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, g = A * u + B * v :=
        ⟨_, _, by rw [hg]; exact Int.gcd_eq_gcd_ab A B⟩
      refine ⟨u, v, ?_⟩
      apply mul_left_cancel₀ hg0
      rw [ha, hb] at huv
      linear_combination -huv
    have hb0 : b ≠ 0 := by rintro rfl; exact hB0 (by rw [hb]; ring)
    have hE2 : (4 * D) ^ 2 = (g ^ 2) ^ 2 * (a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) := by
      rw [hE, ha, hb]; ring
    have hdvd : g ^ 2 ∣ 4 * D := by
      have : (g ^ 2) ^ 2 ∣ (4 * D) ^ 2 := ⟨_, hE2⟩
      exact (Int.pow_dvd_pow_iff (by norm_num)).mp this
    obtain ⟨c, hc⟩ := hdvd
    have hfin : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4 := by
      have : (g ^ 2) ^ 2 * c ^ 2 = (g ^ 2) ^ 2 * (a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) := by
        rw [← hE2, hc]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hg0)) this
    exact no_sol hcop hb0 hfin

/-- **Fermat's Last Theorem for exponent 7** over the integers. -/
theorem fermat_seven (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 7 + b ^ 7 ≠ c ^ 7 := by
  intro h
  have h1 : a ^ 7 + b ^ 7 + (-c) ^ 7 = 0 := by
    have : (-c) ^ 7 = -c ^ 7 := by ring
    rw [this]; linarith
  have h2 := fermat_seven_sum a b (-c) h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact ha h4
    · exact hb h4
  · exact hc (neg_eq_zero.mp h3)

/-- **Fermat's Last Theorem for exponent 7** over the natural numbers. -/
theorem fermat_seven_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 7 + b ^ 7 ≠ c ^ 7 := by
  intro h
  exact fermat_seven a b c (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
    (by exact_mod_cast h)

/-! ### A stronger statement: symmetric functions only

`x⁷ + y⁷ + z⁷` is a polynomial `P7` in `e₁ = x+y+z`, `e₂ = xy+yz+zx`, `e₃ = xyz`.  The descent
never uses `x, y, z` themselves, so it classifies ALL integer zeros of `P7`: they have `e₁ = 0`
and (`e₂ = 0` or `e₃ = 0`).  The zeros with `e₁ = e₂ = 0` are the cubics `t³ = e₃`, whose roots
`∛e₃·(1, ω, ω²)` are the Eisenstein-integer solutions of Fermat's equation.  So this theorem says:
three numbers that are the roots of one cubic with integer coefficients and whose seventh powers
sum to zero are either a trivial solution or the cube-roots-of-unity solution. -/

/-- The seventh power sum in terms of the elementary symmetric functions. -/
def P7 (e1 e2 e3 : ℤ) : ℤ :=
  e1 ^ 7 - 7 * e1 ^ 5 * e2 + 14 * e1 ^ 3 * e2 ^ 2 - 7 * e1 * e2 ^ 3 + 7 * e1 ^ 4 * e3
    - 21 * e1 ^ 2 * e2 * e3 + 7 * e2 ^ 2 * e3 + 7 * e1 * e3 ^ 2

theorem power_sum_seven (x y z : ℤ) :
    x ^ 7 + y ^ 7 + z ^ 7 = P7 (x + y + z) (x * y + y * z + z * x) (x * y * z) := by
  unfold P7; ring

/-- **All integer zeros of `P7`.** -/
theorem sym_seven {e1 e2 e3 : ℤ} (h : P7 e1 e2 e3 = 0) : e1 = 0 ∧ (e2 = 0 ∨ e3 = 0) := by
  have key : e1 = 0 := by
    by_contra he1
    obtain ⟨A, hA⟩ : ∃ A : ℤ, A = 2 * e2 - e1 ^ 2 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℤ, D = 2 * e1 * e3 + e1 ^ 4 - 3 * e1 ^ 2 * e2 + e2 ^ 2 := ⟨_, rfl⟩
    have hid : 112 * D ^ 2 = 7 * A ^ 4 + 42 * A ^ 2 * (e1 ^ 2) ^ 2 - (e1 ^ 2) ^ 4 := by
      have : 112 * D ^ 2 = 7 * A ^ 4 + 42 * A ^ 2 * (e1 ^ 2) ^ 2 - (e1 ^ 2) ^ 4
          + 64 * e1 * P7 e1 e2 e3 := by
        rw [hD, hA]; unfold P7; ring
      rw [this, h]; ring
    have h7e : (7 : ℤ) ∣ e1 := by
      have h8 : (7 : ℤ) ∣ e1 ^ 8 :=
        ⟨A ^ 4 + 6 * A ^ 2 * (e1 ^ 2) ^ 2 - 16 * D ^ 2, by linear_combination hid⟩
      exact seven_dvd_of_pow h8
    obtain ⟨f, hf⟩ := h7e
    have hf0 : f ≠ 0 := by rintro rfl; exact he1 (by rw [hf]; ring)
    obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 7 * f ^ 2 := ⟨_, rfl⟩
    have hB0 : B ≠ 0 := by
      rw [hB]
      have : 0 < f ^ 2 := by positivity
      linarith
    have hE : (4 * D) ^ 2 = A ^ 4 + 294 * A ^ 2 * B ^ 2 - 343 * B ^ 4 := by
      have : (7 : ℤ) * (4 * D) ^ 2 = 7 * (A ^ 4 + 294 * A ^ 2 * B ^ 2 - 343 * B ^ 4) := by
        rw [hB]; rw [hf] at hid; linear_combination hid
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd A B : ℤ) := ⟨_, rfl⟩
    have hg0 : g ≠ 0 := by
      rw [hg]
      intro h0
      have : Int.gcd A B = 0 := by exact_mod_cast h0
      exact hB0 (Int.gcd_eq_zero_iff.mp this).2
    obtain ⟨a, ha⟩ : g ∣ A := by rw [hg]; exact Int.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : g ∣ B := by rw [hg]; exact Int.gcd_dvd_right _ _
    have hcop : IsCoprime a b := by
      obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, g = A * u + B * v :=
        ⟨_, _, by rw [hg]; exact Int.gcd_eq_gcd_ab A B⟩
      refine ⟨u, v, ?_⟩
      apply mul_left_cancel₀ hg0
      rw [ha, hb] at huv
      linear_combination -huv
    have hb0 : b ≠ 0 := by rintro rfl; exact hB0 (by rw [hb]; ring)
    have hE2 : (4 * D) ^ 2 = (g ^ 2) ^ 2 * (a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) := by
      rw [hE, ha, hb]; ring
    have hdvd : g ^ 2 ∣ 4 * D := by
      have : (g ^ 2) ^ 2 ∣ (4 * D) ^ 2 := ⟨_, hE2⟩
      exact (Int.pow_dvd_pow_iff (by norm_num)).mp this
    obtain ⟨c, hc⟩ := hdvd
    have hfin : c ^ 2 = a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4 := by
      have : (g ^ 2) ^ 2 * c ^ 2 = (g ^ 2) ^ 2 * (a ^ 4 + 294 * a ^ 2 * b ^ 2 - 343 * b ^ 4) := by
        rw [← hE2, hc]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hg0)) this
    exact no_sol hcop hb0 hfin
  refine ⟨key, ?_⟩
  subst key
  have h2 : e2 ^ 2 * e3 = 0 := by
    have : (7 : ℤ) * (e2 ^ 2 * e3) = 7 * 0 := by unfold P7 at h; linear_combination h
    exact mul_left_cancel₀ (by norm_num) this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inl (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3)
  · exact Or.inr h3

end FLTElem.Seven
