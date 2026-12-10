import FltLean.Main.TerjanianInt
import FltLean.Main.Seven

/-!
# The equation `a^p − b^p = z²`

`p` is an odd prime, `Qz a b p = (a^p − b^p)/(a − b)`.

* `isCoprime_Qz_sub`: for coprime `a, b` with `p ∤ a − b`, the two factors `a − b` and `Qz a b p`
  of `a^p − b^p` are coprime.
* `dvd_of_pow_sub_pow_eq_sq`: for coprime `a ≡ b ≡ 1 (mod 4)`, `a ≠ b`: if `a^p − b^p = z²` then
  `p ∣ z`.  (Otherwise `Qz a b p` is a perfect square, which `TerjanianInt.Qz_not_sq` forbids.)
  Terjanian's theorem is the case where `a`, `b`, `z` come from an even-exponent solution.
* `sub_eq_pow_of_pow_sub_pow_eq_sq`: for coprime `A, B` with `A > B`: if `A^p − B^p = (w^p)²` and
  `p ∤ w`, then `A − B` is a `2p`-th power and `Qz A B p` is a square.
-/

namespace FLTElem

open TerjanianInt
open Seven (not_coprime_of_prime_dvd)

lemma isCoprime_Qz_sub {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : IsCoprime a b)
    (hpn : ¬ (p : ℤ) ∣ a - b) : IsCoprime (Qz a b p) (a - b) := by
  by_contra hg
  obtain ⟨r, hr, hr1, hr2⟩ := exists_prime_dvd_of_not_coprime hg
  have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  obtain ⟨t, ht⟩ := Qz_sub_dvd a b (p - 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hc' : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := hp.one_le; omega
  rw [hp1, hc'] at ht
  have h3 : (r : ℤ) ∣ (p : ℤ) * b ^ (p - 1) := by
    have e1 : (p : ℤ) * b ^ (p - 1) = Qz a b p - (a - b) * t := by rw [ht]; ring
    rw [e1]
    exact dvd_sub hr1 (Dvd.dvd.mul_right hr2 t)
  rcases hrZ.dvd_or_dvd h3 with h4 | h4
  · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp h4)
    subst hrp
    exact hpn hr2
  · have h5 : (r : ℤ) ∣ b := prime_dvd_of_dvd_pow hr h4
    have h6 : (r : ℤ) ∣ a := by
      have e1 : a = (a - b) + b := by ring
      rw [e1]
      exact dvd_add hr2 h5
    exact not_coprime_of_prime_dvd hr h6 h5 hab

theorem dvd_of_pow_sub_pow_eq_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) {a b z : ℤ}
    (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (hab : IsCoprime a b) (hne : a ≠ b)
    (h : a ^ p - b ^ p = z ^ 2) : (p : ℤ) ∣ z := by
  by_contra hpz
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hQmul := Qz_mul_sub a b p
  have hprod : Qz a b p * (a - b) = z ^ 2 := by rw [← h, ← hQmul]; ring
  have hpn : ¬ (p : ℤ) ∣ a - b := by
    intro hd
    have h5 : (p : ℤ) ∣ z ^ 2 := by
      rw [← hprod]
      exact Dvd.dvd.mul_left hd _
    exact hpz (hpZ.dvd_of_dvd_pow h5)
  have hcop := isCoprime_Qz_sub hp hab hpn
  obtain ⟨s, hs | hs⟩ := Int.sq_of_isCoprime hcop hprod
  · exact Qz_not_sq hp hodd ha hb hne hab s hs
  · have hpos := Qz_pos hne hodd
    nlinarith [sq_nonneg s]

/-- For odd `p`: if `k^p` is a perfect square then `k` is a perfect square. -/
lemma sq_of_pow_eq_sq {p : ℕ} (hodd : Odd p) {k s : ℤ} (h : k ^ p = s ^ 2) :
    ∃ u : ℤ, k = u ^ 2 := by
  obtain ⟨m, rfl⟩ := hodd
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨0, by simp⟩
  have h1 : (k ^ m) ^ 2 ∣ s ^ 2 := ⟨k, by rw [← h]; ring⟩
  have h2 : k ^ m ∣ s := (Int.pow_dvd_pow_iff two_ne_zero).mp h1
  obtain ⟨u, rfl⟩ := h2
  refine ⟨u, ?_⟩
  have h3 : (k ^ m) ^ 2 * k = (k ^ m) ^ 2 * u ^ 2 := by
    rw [← mul_pow, ← h]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero m hk)) h3

theorem sub_eq_pow_of_pow_sub_pow_eq_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) {A B w : ℤ}
    (hAB : IsCoprime A B) (hpos : 0 < A - B) (hw : ¬ (p : ℤ) ∣ w)
    (h : A ^ p - B ^ p = (w ^ p) ^ 2) :
    (∃ u : ℤ, A - B = u ^ (2 * p)) ∧ ∃ s : ℤ, Qz A B p = s ^ 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : A ≠ B := by
    intro h'
    rw [h', sub_self] at hpos
    exact lt_irrefl _ hpos
  have hQmul := Qz_mul_sub A B p
  have hprod : Qz A B p * (A - B) = (w ^ p) ^ 2 := by rw [← h, ← hQmul]; ring
  have hpn : ¬ (p : ℤ) ∣ A - B := by
    intro hd
    have h5 : (p : ℤ) ∣ (w ^ p) ^ 2 := by
      rw [← hprod]
      exact Dvd.dvd.mul_left hd _
    exact hw (hpZ.dvd_of_dvd_pow (hpZ.dvd_of_dvd_pow h5))
  have hcop := isCoprime_Qz_sub hp hAB hpn
  have hQpos := Qz_pos hne hodd
  constructor
  · have hprod' : Qz A B p * (A - B) = (w ^ 2) ^ p := by rw [hprod]; ring
    obtain ⟨d, hd⟩ := eq_pow_of_mul_eq_pow_right hcop hodd hprod'
    have hprod2 : (A - B) * Qz A B p = (w ^ p) ^ 2 := by rw [mul_comm]; exact hprod
    obtain ⟨t, ht | ht⟩ := Int.sq_of_isCoprime hcop.symm hprod2
    · obtain ⟨u, hu⟩ := sq_of_pow_eq_sq hodd (hd.symm.trans ht)
      exact ⟨u, by rw [hd, hu, ← pow_mul]⟩
    · nlinarith [sq_nonneg t]
  · obtain ⟨s, hs | hs⟩ := Int.sq_of_isCoprime hcop hprod
    · exact ⟨s, hs⟩
    · nlinarith [sq_nonneg s]

end FLTElem
