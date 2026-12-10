import FltLean.Main.QuadRec

/-!
# Terjanian's lemma for integers `a ≡ b ≡ 1 (mod 4)`, squares or not

`Main/Terjanian.lean` proves `(Q_m / Q_n) = (m / n)` when `a, b` are odd squares.  The squares are
not needed: it is enough that `a ≡ b ≡ 1 (mod 4)`, and `a, b` may be negative.  Here
`Qz a b n = (aⁿ − bⁿ)/(a − b)`.

* `key` : for coprime integers `a ≡ b ≡ 1 (mod 4)`, `a ≠ b`, and odd coprime `m, n`,
  `(Q_m / Q_n) = (m / n)`.
* `Qz_not_sq` : hence for an odd prime `p`, `(a^p − b^p)/(a − b)` is not a perfect square.

Integers, remainders, and the law of quadratic reciprocity proved in `Main/QuadRec.lean`.
-/

namespace FLTElem.TerjanianInt

open FLTElem.QR

/-- `Qz a b n = aⁿ⁻¹ + aⁿ⁻²b + … + bⁿ⁻¹` for integers `a, b`. -/
def Qz (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => a * Qz a b n + b ^ n

lemma Qz_one (a b : ℤ) : Qz a b 1 = 1 := by simp [Qz]

lemma Qz_mul_sub (a b : ℤ) (n : ℕ) : (a - b) * Qz a b n = a ^ n - b ^ n := by
  induction n with
  | zero => simp [Qz]
  | succ n ih =>
    simp only [Qz]
    linear_combination a * ih

lemma Qz_add {a b : ℤ} (hne : a ≠ b) (m k : ℕ) :
    Qz a b (m + k) = a ^ m * Qz a b k + b ^ k * Qz a b m := by
  have h0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  apply mul_left_cancel₀ h0
  linear_combination Qz_mul_sub a b (m + k) - a ^ m * Qz_mul_sub a b k
    - b ^ k * Qz_mul_sub a b m

lemma Qz_succ' {a b : ℤ} (hne : a ≠ b) (n : ℕ) : Qz a b (n + 1) = b * Qz a b n + a ^ n := by
  have h := Qz_add hne n 1
  rw [Qz_one] at h
  rw [h]
  ring

/-- For odd `n` and `a ≠ b` the quotient is positive. -/
lemma Qz_pos {a b : ℤ} (hne : a ≠ b) {n : ℕ} (hn : Odd n) : 0 < Qz a b n := by
  have h := Qz_mul_sub a b n
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : a ^ n < b ^ n := hn.strictMono_pow hlt
    by_contra hle
    have h2 : 0 ≤ (b - a) * (-Qz a b n) :=
      mul_nonneg (by linarith) (by linarith [not_lt.mp hle])
    nlinarith
  · have h1 : b ^ n < a ^ n := hn.strictMono_pow hgt
    by_contra hle
    have h2 : 0 ≤ (a - b) * (-Qz a b n) :=
      mul_nonneg (by linarith) (by linarith [not_lt.mp hle])
    nlinarith

/-- If `a ≡ b ≡ 1 (mod 4)` then `Qₙ ≡ n (mod 4)`. -/
lemma Qz_modEq {a b : ℤ} (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (n : ℕ) :
    Qz a b n ≡ (n : ℤ) [ZMOD 4] := by
  induction n with
  | zero => simp [Qz, Int.ModEq]
  | succ n ih =>
    have h := (ha.mul ih).add (hb.pow n)
    simp only [Qz]
    push_cast
    simpa using h

/-- `Qₙ ≡ n·bⁿ⁻¹ (mod a − b)`. -/
lemma Qz_sub_dvd (a b : ℤ) (n : ℕ) :
    ∃ t : ℤ, Qz a b (n + 1) = ((n : ℤ) + 1) * b ^ n + (a - b) * t := by
  induction n with
  | zero => exact ⟨0, by simp [Qz]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨Qz a b (n + 1) + b * t, ?_⟩
    have h : Qz a b (n + 1 + 1) = a * Qz a b (n + 1) + b ^ (n + 1) := rfl
    rw [h]
    push_cast
    linear_combination b * ht

/-- The quotient as a natural number. -/
def q (a b : ℤ) (n : ℕ) : ℕ := (Qz a b n).natAbs

lemma q_cast {a b : ℤ} (hne : a ≠ b) {n : ℕ} (hn : Odd n) : ((q a b n : ℕ) : ℤ) = Qz a b n :=
  Int.natAbs_of_nonneg (Qz_pos hne hn).le

lemma q_mod_four {a b : ℤ} (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (hne : a ≠ b) {n : ℕ}
    (hn : Odd n) : q a b n % 4 = n % 4 := by
  have h := Qz_modEq ha hb n
  unfold Int.ModEq at h
  have hq := q_cast hne hn
  omega

lemma q_odd {a b : ℤ} (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (hne : a ≠ b) {n : ℕ}
    (hn : Odd n) : Odd (q a b n) := by
  have h := q_mod_four ha hb hne hn
  rw [Nat.odd_iff] at hn ⊢
  omega

/-- Reciprocity for an integer `c ≡ 1 (mod 4)` of either sign: `(c / N) = (N / |c|)`. -/
lemma jac_recip_int {c : ℤ} (hc : c ≡ 1 [ZMOD 4]) {N : ℕ} (hN : Odd N) :
    jac c N = jac (N : ℤ) c.natAbs := by
  unfold Int.ModEq at hc
  have hN4 : N % 4 = 1 ∨ N % 4 = 3 := by rw [Nat.odd_iff] at hN; omega
  rcases le_or_gt 0 c with h0 | h0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = (k : ℤ) := ⟨c.natAbs, by omega⟩
    have hk4 : k % 4 = 1 := by omega
    have hk : Odd k := by rw [Nat.odd_iff]; omega
    have e : ((k : ℤ)).natAbs = k := by omega
    have he : eps k N = 1 := by simp [eps, hk4]
    rw [e, jac_recip k hk N hN, he, one_mul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = -(k : ℤ) := ⟨c.natAbs, by omega⟩
    have hk4 : k % 4 = 3 := by omega
    have hk : Odd k := by rw [Nat.odd_iff]; omega
    have e : (-(k : ℤ)).natAbs = k := by omega
    rw [e, neg_eq_neg_one_mul, jac_mul_left, jac_neg_one N hN, jac_recip k hk N hN]
    rcases hN4 with h | h
    · simp [chi, eps, hk4, h]
    · simp [chi, eps, hk4, h]

/-- If `c ≡ 1 (mod 4)` is prime to `d` and `N = c·t + d^(2j)`, then `(c / N) = 1`. -/
lemma jac_top_eq_one {c d : ℤ} (hc : c ≡ 1 [ZMOD 4]) (hcd : IsCoprime c d) {N : ℕ}
    (hN : Odd N) {j : ℕ} {t : ℤ} (hrep : (N : ℤ) = c * t + d ^ (j + j)) : jac c N = 1 := by
  rw [jac_recip_int hc hN]
  have hcong : (N : ℤ) ≡ (d ^ j) ^ 2 [ZMOD (c.natAbs : ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.natAbs_dvd]
    exact ⟨-t, by rw [hrep]; ring⟩
  rw [jac_congr hcong]
  apply jac_sq_left
  have h1 : IsCoprime (d ^ j) c := hcd.symm.pow_left
  rcases Int.natAbs_eq c with h | h
  · rw [← h]
    exact h1
  · have h2 : (c.natAbs : ℤ) = -c := by omega
    rw [h2]
    exact h1.neg_right

/-- **Terjanian's lemma for integers.**  For coprime `a ≡ b ≡ 1 (mod 4)`, `a ≠ b`, and `m, n` odd
and coprime, `(Q_m / Q_n) = (m / n)`. -/
theorem key {a b : ℤ} (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (hne : a ≠ b)
    (hab : IsCoprime a b) :
    ∀ n : ℕ, Odd n → ∀ m : ℕ, Odd m → m.Coprime n →
      jac (Qz a b m) (q a b n) = jac (m : ℤ) n := by
  have hq : ∀ {n : ℕ}, Odd n → ((q a b n : ℕ) : ℤ) = Qz a b n := fun hn => q_cast hne hn
  have hq4 : ∀ {n : ℕ}, Odd n → q a b n % 4 = n % 4 := fun hn => q_mod_four ha hb hne hn
  have hqo : ∀ {n : ℕ}, Odd n → Odd (q a b n) := fun hn => q_odd ha hb hne hn
  have hA1 : ∀ n : ℕ, Odd n → jac a (q a b n) = 1 := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + j + 1 := by
      rcases hn with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    apply jac_top_eq_one ha hab (hqo hn) (j := j) (t := Qz a b (j + j))
    rw [hq hn]
    rfl
  have hB1 : ∀ n : ℕ, Odd n → jac b (q a b n) = 1 := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + j + 1 := by
      rcases hn with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    apply jac_top_eq_one hb hab.symm (hqo hn) (j := j) (t := Qz a b (j + j))
    rw [hq hn, Qz_succ' hne]
  have hApow : ∀ s n : ℕ, Odd n → jac (a ^ s) (q a b n) = 1 := by
    intro s n hn
    induction s with
    | zero => rw [pow_zero, jac_one_left]
    | succ s ih => rw [pow_succ, jac_mul_left, ih, hA1 n hn, mul_one]
  have hBpow : ∀ s n : ℕ, Odd n → jac (b ^ s) (q a b n) = 1 := by
    intro s n hn
    induction s with
    | zero => rw [pow_zero, jac_one_left]
    | succ s ih => rw [pow_succ, jac_mul_left, ih, hB1 n hn, mul_one]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn0 : 0 < n := hn.pos
    have e2 := Qz_add hne n n
    rw [← two_mul] at e2
    -- Step A: `m < n`, by reciprocity and the induction hypothesis
    have hlt : ∀ m : ℕ, Odd m → m.Coprime n → m < n →
        jac (Qz a b m) (q a b n) = jac (m : ℤ) n := by
      intro m hm hmn hmlt
      have ihm := ih m hmlt hm n hn hmn.symm
      have r1 := jac_recip (q a b m) (hqo hm) (q a b n) (hqo hn)
      rw [hq hm, hq hn] at r1
      have he : eps (q a b m) (q a b n) = eps m n := by
        unfold eps
        rw [hq4 hm, hq4 hn]
      rw [r1, he, ihm, jac_recip m hm n hn]
    -- Step B: `n < m < 2n`, through `s = 2n − m`
    have hmid : ∀ m : ℕ, Odd m → m.Coprime n → n < m → m < 2 * n →
        jac (Qz a b m) (q a b n) = jac (m : ℤ) n := by
      intro m hm hmn h1 h2
      obtain ⟨s, hs⟩ : ∃ s, s + m = 2 * n := ⟨2 * n - m, by omega⟩
      have hsodd : Odd s := by rw [Nat.odd_iff] at hm ⊢; omega
      have hslt : s < n := by omega
      have hsn : s.Coprime n := by
        have hd1 : Nat.gcd s n ∣ s + m := by
          rw [hs]
          exact Dvd.dvd.mul_left (Nat.gcd_dvd_right s n) 2
        have hd2 : Nat.gcd s n ∣ m := (Nat.dvd_add_right (Nat.gcd_dvd_left s n)).mp hd1
        have hd3 := Nat.dvd_gcd hd2 (Nat.gcd_dvd_right s n)
        rw [hmn.gcd_eq_one] at hd3
        exact Nat.dvd_one.mp hd3
      have e1 := Qz_add hne s m
      rw [hs] at e1
      have hcong : a ^ s * Qz a b m ≡ -1 * (b ^ m * Qz a b s) [ZMOD ((q a b n : ℕ) : ℤ)] := by
        rw [hq hn, Int.modEq_iff_dvd]
        refine ⟨-(a ^ n + b ^ n), ?_⟩
        linear_combination e1 - e2
      have step1 := jac_congr hcong
      rw [jac_mul_left, jac_mul_left, jac_mul_left, hApow s n hn, hBpow m n hn, one_mul, one_mul]
        at step1
      have hneg : jac (-1) (q a b n) = jac (-1) n := by
        rw [jac_neg_one _ (hqo hn), jac_neg_one _ hn]
        unfold chi
        rw [hq4 hn]
      have hmod : (m : ℤ) ≡ -1 * (s : ℤ) [ZMOD (n : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hsz : (s : ℤ) + m = 2 * n := by exact_mod_cast hs
        exact ⟨-2, by linear_combination -hsz⟩
      have step2 := jac_congr hmod
      rw [jac_mul_left] at step2
      rw [step1, step2, hneg, hlt s hsodd hsn hslt]
    -- Step C: every `m`, reducing modulo `2n`
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro hm hmn
      rcases lt_trichotomy m n with h | h | h
      · exact hlt m hm hmn h
      · have h1 : n = 1 := by
          rw [h] at hmn
          exact (Nat.coprime_self n).mp hmn
        rw [h, h1, Qz_one, jac_one_left, jac_one_right]
      · by_cases h2 : m < 2 * n
        · exact hmid m hm hmn h h2
        · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 2 * n := ⟨m - 2 * n, by omega⟩
          have hm'odd : Odd m' := by rw [Nat.odd_iff] at hm ⊢; omega
          have hm'n : m'.Coprime n := by
            have hd1 : Nat.gcd m' n ∣ m := by
              rw [hm']
              exact dvd_add (Nat.gcd_dvd_left _ _) (Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2)
            have hd3 := Nat.dvd_gcd hd1 (Nat.gcd_dvd_right m' n)
            rw [hmn.gcd_eq_one] at hd3
            exact Nat.dvd_one.mp hd3
          have ih' := ihm m' (by omega) hm'odd hm'n
          have e1 := Qz_add hne m' (2 * n)
          rw [← hm'] at e1
          have hcong : Qz a b m ≡ b ^ (2 * n) * Qz a b m' [ZMOD ((q a b n : ℕ) : ℤ)] := by
            rw [hq hn, Int.modEq_iff_dvd]
            refine ⟨-(a ^ m' * (a ^ n + b ^ n)), ?_⟩
            rw [e1, e2]
            ring
          have step := jac_congr hcong
          rw [jac_mul_left, hBpow (2 * n) n hn, one_mul, ih'] at step
          have hmod : (m : ℤ) ≡ (m' : ℤ) [ZMOD (n : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨-2, by rw [hm']; push_cast; ring⟩
          rw [step, jac_congr hmod]

/-- **For an odd prime `p` and coprime integers `a ≡ b ≡ 1 (mod 4)`, `a ≠ b`, the number
`(a^p − b^p)/(a − b)` is not a perfect square.** -/
theorem Qz_not_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) {a b : ℤ} (ha : a ≡ 1 [ZMOD 4])
    (hb : b ≡ 1 [ZMOD 4]) (hne : a ≠ b) (hab : IsCoprime a b) (s : ℤ) : Qz a b p ≠ s ^ 2 := by
  intro hs
  obtain ⟨m, hm, hmp, hneg⟩ := jac_isQRSymbol.exists_neg p hp hodd
  have h1 := key ha hb hne hab p hodd m hm hmp
  have h2 : q a b p = s.natAbs ^ 2 := by
    unfold q
    rw [hs, Int.natAbs_pow]
  rw [h2, hneg] at h1
  have h3 := jac_sq_right (Qz a b m) s.natAbs
  linarith

end FLTElem.TerjanianInt
