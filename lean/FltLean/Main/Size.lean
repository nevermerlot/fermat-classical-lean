import FltLean.Main.PrimePower
import FltLean.Main.ModSquare

/-!
# How large a counterexample must be, for every odd prime exponent

Integers only.  Let `p` be an odd prime and `x^p + y^p = z^p` with `0 < x < y`, `x, y` coprime.

* `three_pow_lt_two_mul` : `3^p < 2·y`.
* `mul_pow_lt_pow` : `p·y^(p−1) < x^p` (any exponent `n ≥ 2`, no coprimality needed).

So `y > 3^p / 2` and `x > y^(1 − 1/p)`: all three numbers grow exponentially with `p`.

Proof of the first.  If `p` divides one of `x, y, z`, the matching one of `z − y`, `z − x`,
`x + y` is divisible by `p^(2p−1)` (`pow_dvd_add_of_dvd`), and each of those is below `2y`.
Otherwise `x + y = c^p` and `z − x = b^p` (Abel's formulas); `z − x ≥ 2` gives `b ≥ 2`,
`x + y > z − x` gives `c > b`, so `x + y ≥ 3^p`.

These are lower bounds for a counterexample.  They prove FLT for no exponent.
-/

namespace FLTElem

open Terjanian

/-- For `b < a`: `(aⁿ − bⁿ)/(a − b) > n·b^(n−1)` when `n ≥ 2`. -/
lemma Qn_lt {a b : ℕ} (hab : b < a) : ∀ n : ℕ, (n + 2) * b ^ (n + 1) + 1 ≤ Qn a b (n + 2)
  | 0 => by
      have e : Qn a b (0 + 2) = a * (a * 0 + b ^ 0) + b ^ 1 := rfl
      rw [e]
      simp
      omega
  | n + 1 => by
      have ih := Qn_lt hab n
      have e : Qn a b (n + 1 + 2) = a * Qn a b (n + 2) + b ^ (n + 2) := rfl
      rw [e]
      have h1 : (b + 1) * ((n + 2) * b ^ (n + 1) + 1) ≤ a * Qn a b (n + 2) :=
        Nat.mul_le_mul hab ih
      have e3 : b ^ (n + 1 + 1) = b * b ^ (n + 1) := pow_succ' b (n + 1)
      rw [e3]
      generalize b ^ (n + 1) = B at h1 ⊢
      generalize Qn a b (n + 2) = Q at h1 ⊢
      nlinarith [Nat.zero_le (n * B), Nat.zero_le B, Nat.zero_le b, Nat.zero_le (b * B)]

/-- In `xⁿ + yⁿ = zⁿ` with `n ≥ 2` and `x > 0`: `n·y^(n−1) < xⁿ`. -/
theorem mul_pow_lt_pow {n : ℕ} (hn : 2 ≤ n) {x y z : ℕ} (hx : 0 < x)
    (h : x ^ n + y ^ n = z ^ n) : n * y ^ (n - 1) < x ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hyz : y < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < x ^ n := Nat.pow_pos hx
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hQ := Qn_lt hyz m
  have hmul := Qn_mul_sub z y (m + 2)
  have hle : Qn z y (m + 2) ≤ x ^ (m + 2) := by
    have h1 : ((Qn z y (m + 2) : ℕ) : ℤ) ≤ ((x ^ (m + 2) : ℕ) : ℤ) := by
      push_cast
      have hZ : (x : ℤ) ^ (m + 2) + (y : ℤ) ^ (m + 2) = (z : ℤ) ^ (m + 2) := by exact_mod_cast h
      have hd : (1 : ℤ) ≤ (z : ℤ) - y := by
        have : (y : ℤ) < z := by exact_mod_cast hyz
        linarith
      have hq : (0 : ℤ) ≤ (Qn z y (m + 2) : ℤ) := Int.natCast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hd hq]
    exact_mod_cast h1
  have e : m + 2 - 1 = m + 1 := by omega
  rw [e]
  exact lt_of_lt_of_le (Nat.lt_of_succ_le hQ) hle

/-- **Size of a counterexample**, every odd prime `p`: `3^p < 2·y`. -/
theorem three_pow_lt_two_mul {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hxy : x < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) : 3 ^ p < 2 * y := by
  have hy : 0 < y := by omega
  obtain ⟨h1, h2, h3⟩ := lt_add_of_add_pow hp.two_le hx hy h
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at hodd
    omega
  have hZ : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast h
  have hcop : IsCoprime (x : ℤ) (y : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨hzx, hzy⟩ := coprime_of_sol hp.pos hcop hZ
  have ex : (z : ℤ) ^ p + (-(y : ℤ)) ^ p = (x : ℤ) ^ p := by rw [hodd.neg_pow]; linarith
  have ey : (z : ℤ) ^ p + (-(x : ℤ)) ^ p = (y : ℤ) ^ p := by rw [hodd.neg_pow]; linarith
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have h1' : (z : ℤ) < x + y := by exact_mod_cast h1
  have h2' : (x : ℤ) < z := by exact_mod_cast h2
  have h3' : (y : ℤ) < z := by exact_mod_cast h3
  have hxy' : (x : ℤ) < y := by exact_mod_cast hxy
  have hpow : (3 : ℤ) ^ p ≤ (p : ℤ) ^ (2 * p - 1) := by
    have a1 : (3 : ℤ) ^ p ≤ (p : ℤ) ^ p :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp3) p
    have a2 : (p : ℤ) ^ p ≤ (p : ℤ) ^ (2 * p - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
    exact le_trans a1 a2
  have key : (3 : ℤ) ^ p < 2 * (y : ℤ) := by
    by_cases hpx : (p : ℤ) ∣ x
    · have hd := pow_dvd_add_of_dvd hp hodd hzy.neg_right ex hpx
      have hle := Int.le_of_dvd (by linarith) hd
      linarith
    by_cases hpy : (p : ℤ) ∣ y
    · have hd := pow_dvd_add_of_dvd hp hodd hzx.neg_right ey hpy
      have hle := Int.le_of_dvd (by linarith) hd
      linarith
    by_cases hpz : (p : ℤ) ∣ z
    · have hd := pow_dvd_add_of_dvd hp hodd hcop hZ hpz
      have hle := Int.le_of_dvd (by linarith) hd
      linarith
    · obtain ⟨c, γ, hc1, -⟩ := exists_pow_of_add_pow hp hodd hcop hZ hpz
      obtain ⟨b, β, hb1, -⟩ := exists_pow_of_add_pow hp hodd hzx.neg_right ey hpy
      have hb : 2 ≤ b := by
        by_contra hlt
        have hb' : b ≤ 1 := by omega
        have h4 : b ^ p ≤ 1 ^ p := hodd.strictMono_pow.monotone hb'
        rw [one_pow, ← hb1] at h4
        linarith
      have hcb : b < c := by
        by_contra hle
        have hle' : c ≤ b := by omega
        have h4 : c ^ p ≤ b ^ p := hodd.strictMono_pow.monotone hle'
        rw [← hc1, ← hb1] at h4
        linarith
      have h3c : (3 : ℤ) ^ p ≤ c ^ p := hodd.strictMono_pow.monotone (by omega)
      rw [← hc1] at h3c
      linarith
  exact_mod_cast key

end FLTElem
