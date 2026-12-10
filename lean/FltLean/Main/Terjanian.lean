import FltLean.Main.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Terjanian's theorem (1977): the first case for even exponents, for EVERY odd prime

For every odd prime `p`: if `x^(2p) + y^(2p) = z^(2p)` in integers, then `2p ∣ x` or `2p ∣ y`.
There is no bound on `p`.

The proof is elementary.  Write `Q_n = (aⁿ − bⁿ)/(a − b) = aⁿ⁻¹ + aⁿ⁻²b + … + bⁿ⁻¹` with `a = z²`,
`b = y²` (the even one of `x, y` is called `x`).  If `p ∤ x` then `a − b` and `Q_p` are coprime with
product `x^(2p)`, so `Q_p` is a perfect square.  But for odd `m, n` the quadratic symbol satisfies
`(Q_m / Q_n) = (m / n)`, by Euclid's algorithm on `(m, n)` and the law of quadratic reciprocity;
choosing `m` a non-residue of `p` gives `(Q_m / Q_p) = −1`, impossible for a square `Q_p`.

**What is assumed.**  This file does not construct the quadratic (Legendre–Jacobi) symbol.  It
proves the theorem for any function `J` that obeys the laws listed in `IsQRSymbol` — the law of
quadratic reciprocity and its supplements.  The side track (`Side/TerjanianJacobi.lean`) checks that
Mathlib's Jacobi symbol obeys them, which gives the unconditional theorem there.
-/

namespace FLTElem.Terjanian

/-- The laws of the quadratic symbol used below.  `J a n` stands for the symbol `(a / n)`. -/
structure IsQRSymbol (J : ℤ → ℕ → ℤ) : Prop where
  /-- multiplicative in the upper entry -/
  mul_left : ∀ (a b : ℤ) (n : ℕ), J (a * b) n = J a n * J b n
  /-- depends only on the upper entry modulo the lower -/
  mod_left : ∀ (a b : ℤ) (n : ℕ), a ≡ b [ZMOD (n : ℤ)] → J a n = J b n
  /-- a square prime to `n` has symbol `1` -/
  sq_left : ∀ (a : ℤ) (n : ℕ), IsCoprime a (n : ℤ) → J (a ^ 2) n = 1
  /-- over a square the symbol is never `-1` -/
  sq_right : ∀ (a : ℤ) (n : ℕ), 0 ≤ J a (n ^ 2)
  /-- `(-1 / n)` depends only on `n` modulo 4 -/
  neg_one : ∀ m n : ℕ, Odd m → m % 4 = n % 4 → J (-1) m = J (-1) n
  /-- reciprocity when one entry is `1 mod 4` -/
  recip_one : ∀ m n : ℕ, m % 4 = 1 → Odd n → J m n = J n m
  /-- reciprocity when both entries are `3 mod 4` -/
  recip_three : ∀ m n : ℕ, m % 4 = 3 → n % 4 = 3 → J m n = -J n m
  /-- every odd prime has an odd non-residue -/
  exists_neg : ∀ p : ℕ, p.Prime → Odd p → ∃ m : ℕ, Odd m ∧ m.Coprime p ∧ J m p = -1

/-- `Qn a b n = aⁿ⁻¹ + aⁿ⁻²b + … + bⁿ⁻¹`, by the rule `Q₀ = 0`, `Qₙ₊₁ = a·Qₙ + bⁿ`. -/
def Qn (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a * Qn a b n + b ^ n

lemma Qn_one (a b : ℕ) : Qn a b 1 = 1 := by simp [Qn]

/-- `(a − b)·Qₙ = aⁿ − bⁿ`. -/
lemma Qn_mul_sub (a b n : ℕ) : ((a : ℤ) - b) * Qn a b n = (a : ℤ) ^ n - (b : ℤ) ^ n := by
  induction n with
  | zero => simp [Qn]
  | succ n ih =>
    simp only [Qn]
    push_cast
    linear_combination (a : ℤ) * ih

/-- `Q_{m+k} = aᵐ·Q_k + bᵏ·Q_m`. -/
lemma Qn_add {a b : ℕ} (hne : a ≠ b) (m k : ℕ) :
    (Qn a b (m + k) : ℤ) = (a : ℤ) ^ m * Qn a b k + (b : ℤ) ^ k * Qn a b m := by
  have h0 : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply mul_left_cancel₀ h0
  linear_combination Qn_mul_sub a b (m + k) - (a : ℤ) ^ m * Qn_mul_sub a b k
    - (b : ℤ) ^ k * Qn_mul_sub a b m

lemma Qn_succ' {a b : ℕ} (hne : a ≠ b) (n : ℕ) :
    (Qn a b (n + 1) : ℤ) = (b : ℤ) * Qn a b n + (a : ℤ) ^ n := by
  have h := Qn_add hne n 1
  rw [Qn_one] at h
  rw [h]
  push_cast
  ring

lemma isCoprime_left {a b : ℕ} (hab : IsCoprime (a : ℤ) b) (n : ℕ) :
    IsCoprime (a : ℤ) (Qn a b (n + 1)) := by
  have h : (Qn a b (n + 1) : ℤ) = (b : ℤ) ^ n + (a : ℤ) * Qn a b n := by
    simp only [Qn]
    push_cast
    ring
  rw [h]
  exact (hab.pow_right).add_mul_left_right _

lemma isCoprime_right {a b : ℕ} (hne : a ≠ b) (hab : IsCoprime (a : ℤ) b) (n : ℕ) :
    IsCoprime (b : ℤ) (Qn a b (n + 1)) := by
  have h : (Qn a b (n + 1) : ℤ) = (a : ℤ) ^ n + (b : ℤ) * Qn a b n := by
    rw [Qn_succ' hne]
    ring
  rw [h]
  exact (hab.symm.pow_right).add_mul_left_right _

/-- If `a ≡ b ≡ 1 (mod 4)` then `Qₙ ≡ n (mod 4)`. -/
lemma Qn_mod_four {a b : ℕ} (ha : a % 4 = 1) (hb : b % 4 = 1) (n : ℕ) :
    Qn a b n % 4 = n % 4 := by
  induction n with
  | zero => simp [Qn]
  | succ n ih =>
    have h1 : a * Qn a b n % 4 = n % 4 := by rw [Nat.mul_mod, ha, one_mul, Nat.mod_mod, ih]
    have h2 : b ^ n % 4 = 1 := by simp [Nat.pow_mod, hb]
    simp only [Qn]
    generalize a * Qn a b n = u at h1 ⊢
    generalize b ^ n = v at h2 ⊢
    omega

lemma Qn_odd {a b : ℕ} (ha : a % 4 = 1) (hb : b % 4 = 1) {n : ℕ} (hn : Odd n) :
    Odd (Qn a b n) := by
  have h := Qn_mod_four ha hb n
  rw [Nat.odd_iff] at hn ⊢
  omega

/-- `Qₙ ≡ n·bⁿ⁻¹ (mod a − b)`. -/
lemma Qn_sub_dvd_succ (a b n : ℕ) :
    ∃ t : ℤ, (Qn a b (n + 1) : ℤ) = ((n : ℤ) + 1) * (b : ℤ) ^ n + ((a : ℤ) - b) * t := by
  induction n with
  | zero => exact ⟨0, by simp [Qn]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨Qn a b (n + 1) + b * t, ?_⟩
    have h : (Qn a b (n + 1 + 1) : ℤ) = (a : ℤ) * Qn a b (n + 1) + (b : ℤ) ^ (n + 1) := by
      simp only [Qn]
      push_cast
      ring
    rw [h]
    push_cast
    linear_combination (b : ℤ) * ht

lemma Qn_sub_dvd (a b : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ t : ℤ, (Qn a b n : ℤ) = (n : ℤ) * (b : ℤ) ^ (n - 1) + ((a : ℤ) - b) * t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht⟩ := Qn_sub_dvd_succ a b k
  exact ⟨t, by rw [ht, Nat.add_sub_cancel]; push_cast; ring⟩

variable {J : ℤ → ℕ → ℤ}

/-- **Terjanian's lemma.**  For `a, b` coprime odd squares and `m, n` odd and coprime,
`(Q_m / Q_n) = (m / n)`. -/
theorem key (hJ : IsQRSymbol J) {a b : ℕ} (ha : a % 4 = 1) (hb : b % 4 = 1) (hne : a ≠ b)
    (hab : IsCoprime (a : ℤ) b) (hsa : ∃ A : ℕ, a = A ^ 2) (hsb : ∃ B : ℕ, b = B ^ 2) :
    ∀ n : ℕ, Odd n → ∀ m : ℕ, Odd m → m.Coprime n →
      J (Qn a b m) (Qn a b n) = J m n := by
  obtain ⟨A, hA⟩ := hsa
  obtain ⟨B, hB⟩ := hsb
  have hAz : (a : ℤ) = (A : ℤ) * A := by rw [hA]; push_cast; ring
  have hBz : (b : ℤ) = (B : ℤ) * B := by rw [hB]; push_cast; ring
  have hQ4 := Qn_mod_four ha hb
  -- powers of `a` and of `b` are squares prime to `Qₙ`
  have hsqA : ∀ s n : ℕ, 0 < n → J ((a : ℤ) ^ s) (Qn a b n) = 1 := by
    intro s n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := isCoprime_left hab k
    rw [hAz] at h1
    have h2 : IsCoprime ((A : ℤ) ^ s) (Qn a b (k + 1)) := (IsCoprime.of_mul_left_left h1).pow_left
    have e : (a : ℤ) ^ s = ((A : ℤ) ^ s) ^ 2 := by rw [hAz]; ring
    rw [e]
    exact hJ.sq_left _ _ h2
  have hsqB : ∀ s n : ℕ, 0 < n → J ((b : ℤ) ^ s) (Qn a b n) = 1 := by
    intro s n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := isCoprime_right hne hab k
    rw [hBz] at h1
    have h2 : IsCoprime ((B : ℤ) ^ s) (Qn a b (k + 1)) := (IsCoprime.of_mul_left_left h1).pow_left
    have e : (b : ℤ) ^ s = ((B : ℤ) ^ s) ^ 2 := by rw [hBz]; ring
    rw [e]
    exact hJ.sq_left _ _ h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn0 : 0 < n := hn.pos
    have e2 := Qn_add hne n n
    rw [← two_mul] at e2
    -- Step A: `m < n`, by reciprocity and the induction hypothesis
    have hlt : ∀ m : ℕ, Odd m → m.Coprime n → m < n → J (Qn a b m) (Qn a b n) = J m n := by
      intro m hm hmn hmlt
      have ihm := ih m hmlt hm n hn hmn.symm
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rw [Nat.odd_iff] at hm; omega
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by rw [Nat.odd_iff] at hn; omega
      rcases hm4 with hm4 | hm4
      · calc J (Qn a b m) (Qn a b n) = J (Qn a b n) (Qn a b m) :=
              hJ.recip_one _ _ (by rw [hQ4]; exact hm4) (Qn_odd ha hb hn)
          _ = J n m := ihm
          _ = J m n := (hJ.recip_one m n hm4 hn).symm
      · rcases hn4 with hn4 | hn4
        · calc J (Qn a b m) (Qn a b n) = J (Qn a b n) (Qn a b m) :=
                (hJ.recip_one _ _ (by rw [hQ4]; exact hn4) (Qn_odd ha hb hm)).symm
            _ = J n m := ihm
            _ = J m n := hJ.recip_one n m hn4 hm
        · calc J (Qn a b m) (Qn a b n) = -J (Qn a b n) (Qn a b m) :=
                hJ.recip_three _ _ (by rw [hQ4]; exact hm4) (by rw [hQ4]; exact hn4)
            _ = -J n m := by rw [ihm]
            _ = J m n := (hJ.recip_three m n hm4 hn4).symm
    -- Step B: `n < m < 2n`, through `s = 2n − m`
    have hmid : ∀ m : ℕ, Odd m → m.Coprime n → n < m → m < 2 * n →
        J (Qn a b m) (Qn a b n) = J m n := by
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
      have e1 := Qn_add hne s m
      rw [hs] at e1
      have hcong : (a : ℤ) ^ s * Qn a b m ≡ -1 * ((b : ℤ) ^ m * Qn a b s)
          [ZMOD ((Qn a b n : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((a : ℤ) ^ n + (b : ℤ) ^ n), ?_⟩
        linear_combination e1 - e2
      have step1 := hJ.mod_left _ _ _ hcong
      rw [hJ.mul_left, hJ.mul_left, hJ.mul_left, hsqA s n hn0, hsqB m n hn0, one_mul, one_mul]
        at step1
      have hneg : J (-1) (Qn a b n) = J (-1) n := hJ.neg_one _ _ (Qn_odd ha hb hn) (hQ4 n)
      have hmod : (m : ℤ) ≡ -1 * (s : ℤ) [ZMOD (n : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hsz : (s : ℤ) + m = 2 * n := by exact_mod_cast hs
        exact ⟨-2, by linear_combination -hsz⟩
      have step2 := hJ.mod_left _ _ _ hmod
      rw [hJ.mul_left] at step2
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
        rw [h, h1, Qn_one]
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
          have e1 := Qn_add hne m' (2 * n)
          rw [← hm'] at e1
          have hcong : (Qn a b m : ℤ) ≡ (b : ℤ) ^ (2 * n) * Qn a b m'
              [ZMOD ((Qn a b n : ℕ) : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-((a : ℤ) ^ m' * ((a : ℤ) ^ n + (b : ℤ) ^ n)), ?_⟩
            rw [e1, e2]
            ring
          have step := hJ.mod_left _ _ _ hcong
          rw [hJ.mul_left, hsqB (2 * n) n hn0, one_mul, ih'] at step
          have hmod : (m : ℤ) ≡ (m' : ℤ) [ZMOD (n : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨-2, by rw [hm']; push_cast; ring⟩
          rw [step, hJ.mod_left _ _ _ hmod]

/-- The even one of `x, y` is divisible by `p`. -/
theorem dvd_of_even (hJ : IsQRSymbol J) {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ}
    (hxy : x.Coprime y) (hx : Even x) (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) : p ∣ x := by
  by_contra hpx
  have hp0 : 2 * p ≠ 0 := by have := hp.pos; omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hpx (dvd_zero p)
  have hy : Odd y := by
    rw [← Nat.not_even_iff_odd]
    intro hy
    have h2 : 2 ∣ Nat.gcd x y := Nat.dvd_gcd hx.two_dvd hy.two_dvd
    rw [hxy.gcd_eq_one] at h2
    omega
  have hz : Odd z := by
    rw [← Nat.not_even_iff_odd]
    intro hz
    have h1 := Nat.even_iff.mp (Nat.even_pow.mpr ⟨hx, hp0⟩)
    have h2 := Nat.odd_iff.mp (hy.pow : Odd (y ^ (2 * p)))
    have h3 := Nat.even_iff.mp (Nat.even_pow.mpr ⟨hz, hp0⟩)
    omega
  have sq4 : ∀ w : ℕ, Odd w → w ^ 2 % 4 = 1 := by
    intro w hw
    obtain ⟨k, rfl⟩ := hw
    have e : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega
  have ha4 := sq4 z hz
  have hb4 := sq4 y hy
  have hzy : Nat.Coprime z y := by
    apply Nat.coprime_of_dvd
    intro k hk hkz hky
    have h1 : k ∣ y ^ (2 * p) + x ^ (2 * p) := by
      rw [add_comm, h]
      exact dvd_pow hkz hp0
    have h3 : k ∣ x ^ (2 * p) := (Nat.dvd_add_right (dvd_pow hky hp0)).mp h1
    have h5 := Nat.dvd_gcd (hk.dvd_of_dvd_pow h3) hky
    rw [hxy.gcd_eq_one] at h5
    exact hk.ne_one (Nat.dvd_one.mp h5)
  have hab : IsCoprime ((z ^ 2 : ℕ) : ℤ) ((y ^ 2 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow 2 2 hzy)
  have heq : (z ^ 2) ^ p = x ^ (2 * p) + (y ^ 2) ^ p := by rw [← pow_mul, ← pow_mul, h]
  have hne : z ^ 2 ≠ y ^ 2 := by
    intro e
    rw [e] at heq
    have h0 : x ^ (2 * p) = 0 := by omega
    exact hx0 ((pow_eq_zero_iff hp0).mp h0)
  have hprod : (((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ)) * Qn (z ^ 2) (y ^ 2) p
      = ((x : ℤ) ^ p) ^ 2 := by
    rw [Qn_mul_sub]
    have hc : (((z ^ 2) ^ p : ℕ) : ℤ) = ((x ^ (2 * p) + (y ^ 2) ^ p : ℕ) : ℤ) := by rw [heq]
    push_cast at hc ⊢
    linear_combination hc
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpab : ¬ (p : ℤ) ∣ ((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ) := by
    intro hd
    have h1 : (p : ℤ) ∣ ((x : ℤ) ^ p) ^ 2 := by
      rw [← hprod]
      exact Dvd.dvd.mul_right hd _
    have h2 : (p : ℤ) ∣ (x : ℤ) := hpZ.dvd_of_dvd_pow (hpZ.dvd_of_dvd_pow h1)
    exact hpx (Int.natCast_dvd_natCast.mp h2)
  have hcop : IsCoprime (((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ)) (Qn (z ^ 2) (y ^ 2) p : ℤ) := by
    obtain ⟨t, ht⟩ := Qn_sub_dvd (z ^ 2) (y ^ 2) hp.pos
    have c1 : IsCoprime (((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ)) ((y ^ 2 : ℕ) : ℤ) := by
      have hc := hab.add_mul_left_left (-1)
      have e : ((z ^ 2 : ℕ) : ℤ) + ((y ^ 2 : ℕ) : ℤ) * (-1)
          = ((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ) := by ring
      rw [e] at hc
      exact hc
    have c2 : IsCoprime (((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ)) (p : ℤ) := by
      by_contra hnc
      obtain ⟨r, hr, hr1, hr2⟩ := FLTElem.exists_prime_dvd_of_not_coprime hnc
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp hr2)
      rw [hrp] at hr1
      exact hpab hr1
    rw [ht]
    exact (c2.mul_right c1.pow_right).add_mul_left_right t
  have hprod' : (Qn (z ^ 2) (y ^ 2) p : ℤ) * (((z ^ 2 : ℕ) : ℤ) - ((y ^ 2 : ℕ) : ℤ))
      = ((x : ℤ) ^ p) ^ 2 := by
    rw [mul_comm]
    exact hprod
  obtain ⟨s, hs⟩ := Int.sq_of_isCoprime hcop.symm hprod'
  have hs' : (Qn (z ^ 2) (y ^ 2) p : ℤ) = s ^ 2 := by
    rcases hs with hs | hs
    · exact hs
    · have h0 : (0 : ℤ) ≤ Qn (z ^ 2) (y ^ 2) p := Int.natCast_nonneg _
      linarith [sq_nonneg s]
  have ht : Qn (z ^ 2) (y ^ 2) p = s.natAbs ^ 2 := by
    have h1 : (Qn (z ^ 2) (y ^ 2) p : ℤ) = ((s.natAbs : ℕ) : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      exact hs'
    exact_mod_cast h1
  obtain ⟨m, hm, hmp, hJm⟩ := hJ.exists_neg p hp hodd
  have hkey := key hJ ha4 hb4 hne hab ⟨z, rfl⟩ ⟨y, rfl⟩ p hodd m hm hmp
  rw [ht, hJm] at hkey
  have h0 := hJ.sq_right (Qn (z ^ 2) (y ^ 2) m) s.natAbs
  linarith

/-- Coprime natural solutions. -/
theorem two_mul_dvd_coprime (hJ : IsQRSymbol J) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {x y z : ℕ} (hxy : x.Coprime y) (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    2 * p ∣ x ∨ 2 * p ∣ y := by
  have h2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  have hpar : Even x ∨ Even y := by
    by_contra hcon
    rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hcon
    obtain ⟨hx, hy⟩ := hcon
    have sq1 : ∀ w : ℕ, Odd w → w ^ (2 * p) % 4 = 1 := by
      intro w hw
      obtain ⟨k, rfl⟩ := hw
      have e : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      have e4 : (4 * (k * k + k) + 1) % 4 = 1 := by omega
      rw [pow_mul, Nat.pow_mod, e, e4]
      simp
    have sq01 : ∀ w : ℕ, w ^ 2 % 4 = 0 ∨ w ^ 2 % 4 = 1 := by
      intro w
      have hw : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]
      generalize w % 4 = r at hw ⊢
      interval_cases r <;> decide
    have h1 := sq1 x hx
    have h2 := sq1 y hy
    have h3 := sq01 (z ^ p)
    rw [← pow_mul, mul_comm p 2, ← h] at h3
    omega
  rcases hpar with hx | hy
  · exact Or.inl (Nat.Coprime.mul_dvd_of_dvd_of_dvd h2p hx.two_dvd
      (dvd_of_even hJ hp hodd hxy hx h))
  · exact Or.inr (Nat.Coprime.mul_dvd_of_dvd_of_dvd h2p hy.two_dvd
      (dvd_of_even hJ hp hodd hxy.symm hy (by rw [add_comm]; exact h)))

/-- All natural solutions. -/
theorem two_mul_dvd_nat (hJ : IsQRSymbol J) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {x y z : ℕ} (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) : 2 * p ∣ x ∨ 2 * p ∣ y := by
  have hp0 : 2 * p ≠ 0 := by have := hp.pos; omega
  rcases Nat.eq_zero_or_pos (Nat.gcd x y) with hg | hg
  · left
    rw [(Nat.gcd_eq_zero_iff.mp hg).1]
    exact dvd_zero _
  · obtain ⟨d, x', y', hd, hc, rfl, rfl⟩ := Nat.exists_coprime' hg
    have hdz : d ∣ z := by
      rw [← Nat.pow_dvd_pow_iff hp0, ← h]
      exact dvd_add (pow_dvd_pow_of_dvd (Dvd.intro_left x' rfl) _)
        (pow_dvd_pow_of_dvd (Dvd.intro_left y' rfl) _)
    obtain ⟨z', rfl⟩ := hdz
    have h' : x' ^ (2 * p) + y' ^ (2 * p) = z' ^ (2 * p) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hd (2 * p))
      calc d ^ (2 * p) * (x' ^ (2 * p) + y' ^ (2 * p))
          = (x' * d) ^ (2 * p) + (y' * d) ^ (2 * p) := by ring
        _ = (d * z') ^ (2 * p) := h
        _ = d ^ (2 * p) * z' ^ (2 * p) := by ring
    rcases two_mul_dvd_coprime hJ hp hodd hc h' with h1 | h1
    · exact Or.inl (Dvd.dvd.mul_right h1 d)
    · exact Or.inr (Dvd.dvd.mul_right h1 d)

/-- **Terjanian's theorem**, for any symbol obeying the laws of quadratic reciprocity:
for every odd prime `p`, an integer solution of `x^(2p) + y^(2p) = z^(2p)` has `2p ∣ x` or
`2p ∣ y`. -/
theorem terjanian (hJ : IsQRSymbol J) {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ((2 * p : ℕ) : ℤ) ∣ x ∨ ((2 * p : ℕ) : ℤ) ∣ y := by
  have e : ∀ t : ℤ, ((t.natAbs : ℕ) : ℤ) ^ (2 * p) = t ^ (2 * p) := fun t => by
    rw [pow_mul, pow_mul, Int.natAbs_sq]
  have hN : x.natAbs ^ (2 * p) + y.natAbs ^ (2 * p) = z.natAbs ^ (2 * p) := by
    have h1 : ((x.natAbs : ℕ) : ℤ) ^ (2 * p) + ((y.natAbs : ℕ) : ℤ) ^ (2 * p)
        = ((z.natAbs : ℕ) : ℤ) ^ (2 * p) := by
      rw [e, e, e]
      exact h
    exact_mod_cast h1
  rcases two_mul_dvd_nat hJ hp hodd hN with h1 | h1
  · exact Or.inl (Int.natCast_dvd.mpr h1)
  · exact Or.inr (Int.natCast_dvd.mpr h1)

end FLTElem.Terjanian
