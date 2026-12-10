import FltLean.Main.CaseII
import FltLean.Main.Terjanian

/-!
# No prime powers in a solution (Abel's question; Möller's theorem), for every odd prime

Let `p` be an odd prime and `x^p + y^p = z^p` with `0 < x < y`, `x, y` coprime.  Then

* `z` is not a power of a prime;
* `y` is not a power of a prime;
* if `x` is a power of a prime, then `z = y + 1`.

Integers only.  The first part needs no cofactor: `x + y` divides `z^p` and lies strictly between
`z` and `2z`.  The other two use `(w^p − v^p)/(w − v) ≡ p·w^(p−1) (mod p²)` when `p ∣ w − v`.
-/

namespace FLTElem

open Terjanian

lemma Qn_ge (a b : ℕ) : ∀ n : ℕ, a ^ n ≤ Qn a b (n + 1)
  | 0 => by simp [Qn]
  | n + 1 => by
      have ih := Qn_ge a b n
      have e : Qn a b (n + 1 + 1) = a * Qn a b (n + 1) + b ^ (n + 1) := by simp only [Qn]
      rw [e, pow_succ']
      exact le_trans (Nat.mul_le_mul_left a ih) (Nat.le_add_right _ _)

lemma Qn_gt {a b : ℕ} (hb : 0 < b) (n : ℕ) : a ^ (n + 1) + 1 ≤ Qn a b (n + 2) := by
  have ih := Qn_ge a b n
  have e : Qn a b (n + 2) = a * Qn a b (n + 1) + b ^ (n + 1) := by simp only [Qn]
  have hb' : 1 ≤ b ^ (n + 1) := Nat.one_le_pow _ _ hb
  rw [e, pow_succ']
  exact Nat.add_le_add (Nat.mul_le_mul_left a ih) hb'

/-- If `x, y` are coprime and `xⁿ + yⁿ = zⁿ` then `z` is coprime to both. -/
lemma coprime_of_add_pow {n : ℕ} (hn : n ≠ 0) {x y z : ℕ} (hxy : x.Coprime y)
    (h : x ^ n + y ^ n = z ^ n) : x.Coprime z ∧ y.Coprime z := by
  constructor
  · apply Nat.coprime_of_dvd
    intro k hk hkx hkz
    have h1 : k ∣ x ^ n + y ^ n := by rw [h]; exact dvd_pow hkz hn
    have h2 : k ∣ y ^ n := (Nat.dvd_add_right (dvd_pow hkx hn)).mp h1
    have h3 := Nat.dvd_gcd hkx (hk.dvd_of_dvd_pow h2)
    rw [hxy.gcd_eq_one] at h3
    exact hk.ne_one (Nat.dvd_one.mp h3)
  · apply Nat.coprime_of_dvd
    intro k hk hky hkz
    have h1 : k ∣ y ^ n + x ^ n := by rw [add_comm, h]; exact dvd_pow hkz hn
    have h2 : k ∣ x ^ n := (Nat.dvd_add_right (dvd_pow hky hn)).mp h1
    have h3 := Nat.dvd_gcd (hk.dvd_of_dvd_pow h2) hky
    rw [hxy.gcd_eq_one] at h3
    exact hk.ne_one (Nat.dvd_one.mp h3)

/-- For odd `n > 1`: in `xⁿ + yⁿ = zⁿ` with `x, y > 0`, `z` is not a power of a prime. -/
theorem sum_ne_prime_pow {n : ℕ} (hn : Odd n) (hn1 : 1 < n) {x y z ℓ k : ℕ} (hx : 0 < x)
    (hy : 0 < y) (h : x ^ n + y ^ n = z ^ n) (hℓ : ℓ.Prime) : z ≠ ℓ ^ k := by
  intro hz
  have hn0 : n ≠ 0 := by omega
  -- z < x + y
  have hlt : z < x + y := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m ≠ 0 := by omega
    have a1 : x ^ m < (x + y) ^ m := Nat.pow_lt_pow_left (by omega) hm
    have a2 : y ^ m < (x + y) ^ m := Nat.pow_lt_pow_left (by omega) hm
    have h1 : z ^ (m + 1) < (x + y) ^ (m + 1) := by
      rw [← h, pow_succ, pow_succ, pow_succ]
      nlinarith [a1, a2, hx, hy]
    exact (Nat.pow_lt_pow_iff_left hn0).mp h1
  -- x + y < 2z
  have hxz : x < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < y ^ n := Nat.pow_pos hy
    omega
  have hyz : y < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < x ^ n := Nat.pow_pos hx
    omega
  -- x + y divides zⁿ
  have hdvd : x + y ∣ z ^ n := by
    have h1 := cof_mul hn (x : ℤ) (y : ℤ)
    have h2 : ((x + y : ℕ) : ℤ) ∣ ((z ^ n : ℕ) : ℤ) := by
      rw [← h]
      push_cast
      exact Dvd.intro_left _ h1
    exact Int.natCast_dvd_natCast.mp h2
  subst hz
  rw [← pow_mul] at hdvd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  rw [hi] at hlt
  have hki : k < i := (Nat.pow_lt_pow_iff_right hℓ.one_lt).mp hlt
  have h3 : 2 * ℓ ^ k ≤ ℓ ^ i :=
    calc 2 * ℓ ^ k ≤ ℓ * ℓ ^ k := Nat.mul_le_mul_right _ hℓ.two_le
      _ = ℓ ^ (k + 1) := by ring
      _ ≤ ℓ ^ i := Nat.pow_le_pow_right hℓ.pos hki
  omega

/-- Core: `u^p + v^p = w^p`, `v, w` coprime, `u` a power of a prime ⇒ `w = v + 1`. -/
theorem sub_eq_one_of_prime_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v w ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hv : 0 < v) (hvw : v < w) (hc : v.Coprime w)
    (h : u ^ p + v ^ p = w ^ p) (hu : u = ℓ ^ k) : w = v + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by omega⟩
  have hd : 0 < d := by omega
  by_contra hne
  have hd1 : d ≠ 1 := fun h1 => hne (by rw [h1])
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at hodd
    omega
  have hZ : (u : ℤ) ^ p + (v : ℤ) ^ p = ((v : ℤ) + d) ^ p := by exact_mod_cast h
  have hmul := Qn_mul_sub (v + d) v p
  push_cast at hmul
  obtain ⟨t, ht⟩ := Qn_sub_dvd (v + d) v hp.pos
  push_cast at ht
  have hlow := Qn_gt (a := v + d) hv (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega, show p - 2 + 2 = p by omega] at hlow
  generalize Qn (v + d) v p = Q at hmul ht hlow
  have hu' : (u : ℤ) = (ℓ : ℤ) ^ k := by exact_mod_cast hu
  have hprod : d * Q = ℓ ^ (k * p) := by
    have h1 : ((d * Q : ℕ) : ℤ) = ((ℓ ^ (k * p) : ℕ) : ℤ) := by
      push_cast
      rw [pow_mul, ← hu']
      linear_combination hmul - hZ
    exact_mod_cast h1
  have hQp : p < Q := by
    have h2 : 2 ^ (p - 1) ≤ (v + d) ^ (p - 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨i, -, hdi⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro _ hprod)
  obtain ⟨j, -, hQj⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro_left _ hprod)
  have hi : i ≠ 0 := by
    rintro rfl
    exact hd1 (by simpa using hdi)
  have hj : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hQj
    omega
  have hℓd : ℓ ∣ d := by rw [hdi]; exact dvd_pow_self ℓ hi
  have hℓQ : ℓ ∣ Q := by rw [hQj]; exact dvd_pow_self ℓ hj
  have hℓp : ℓ = p := by
    have hz1 : (ℓ : ℤ) ∣ (p : ℤ) * (v : ℤ) ^ (p - 1) := by
      have e : (p : ℤ) * (v : ℤ) ^ (p - 1) = (Q : ℤ) - (d : ℤ) * t := by rw [ht]; ring
      rw [e]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hℓQ)
        (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hℓd) t)
    have hn1 : ℓ ∣ p * v ^ (p - 1) := by exact_mod_cast hz1
    rcases (Nat.Prime.dvd_mul hℓ).mp hn1 with h1 | h1
    · exact (Nat.prime_dvd_prime_iff_eq hℓ hp).mp h1
    · exfalso
      have hℓv : ℓ ∣ v := hℓ.dvd_of_dvd_pow h1
      have h2 := Nat.dvd_gcd hℓv (dvd_add hℓv hℓd)
      rw [hc.gcd_eq_one] at h2
      exact hℓ.ne_one (Nat.dvd_one.mp h2)
  subst hℓp
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj1 : j = 1 := by omega
    rw [hj1, pow_one] at hQj
    omega
  have hp2Q : (ℓ : ℤ) ^ 2 ∣ (Q : ℤ) := by
    rw [hQj]
    push_cast
    exact pow_dvd_pow _ hj2
  have hcof : (Q : ℤ) = cof ℓ ((v : ℤ) + d) (-(v : ℤ)) := by
    have h1 := cof_mul hodd ((v : ℤ) + d) (-(v : ℤ))
    rw [hodd.neg_pow] at h1
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    apply mul_left_cancel₀ hd0
    linear_combination hmul - h1
  have hsub := cof_sub_dvd hp hodd (y := (v : ℤ) + d) (z := -(v : ℤ)) (by
    have e : (v : ℤ) + d + -(v : ℤ) = d := by ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hℓd)
  rw [← hcof] at hsub
  have h4 : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) * ((v : ℤ) + d) ^ (ℓ - 1) := by
    have h5 := dvd_sub hp2Q hsub
    rwa [sub_sub_cancel] at h5
  have hpZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h5 : (ℓ : ℤ) ∣ ((v : ℤ) + d) ^ (ℓ - 1) := by
    rw [sq] at h4
    exact (mul_dvd_mul_iff_left hpZ.ne_zero).mp h4
  have h6 : (ℓ : ℤ) ∣ (v : ℤ) + d := hpZ.dvd_of_dvd_pow h5
  have h7 : ℓ ∣ v + d := by exact_mod_cast h6
  have h8 : ℓ ∣ v := (Nat.dvd_add_right hℓd).mp (by rw [add_comm]; exact h7)
  have h9 := Nat.dvd_gcd h8 h7
  rw [hc.gcd_eq_one] at h9
  exact hp.ne_one (Nat.dvd_one.mp h9)

/-- **No prime powers in a solution**, for every odd prime exponent `p`. -/
theorem abel_moeller {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hxy : x < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) :
    (∀ ℓ k : ℕ, ℓ.Prime → z ≠ ℓ ^ k) ∧ (∀ ℓ k : ℕ, ℓ.Prime → y ≠ ℓ ^ k) ∧
      (∀ ℓ k : ℕ, ℓ.Prime → x = ℓ ^ k → z = y + 1) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy : 0 < y := by omega
  obtain ⟨hxz, hyz⟩ := coprime_of_add_pow hp0 hc h
  have hyltz : y < z := by
    apply (Nat.pow_lt_pow_iff_left hp0).mp
    have : 0 < x ^ p := Nat.pow_pos hx
    omega
  refine ⟨fun ℓ k hℓ => sum_ne_prime_pow hodd hp.one_lt hx hy h hℓ, ?_, ?_⟩
  · intro ℓ k hℓ hyk
    have h1 := sub_eq_one_of_prime_pow hp hodd hℓ hx (by omega) hxz
      (by rw [add_comm]; exact h) hyk
    omega
  · intro ℓ k hℓ hxk
    exact sub_eq_one_of_prime_pow hp hodd hℓ hy hyltz hyz h hxk

end FLTElem
