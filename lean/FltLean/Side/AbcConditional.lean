import FltLean.Side.AbcFermat
import FltLean.Main.CaseIISize
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Side track (NON-ELEMENTARY, CONDITIONAL): Fermat from abc plus two published computations

Everything here is conditional. The three hypotheses of `fermat_of_H1_H2_H3` are NOT proved
in this project:

* `H1 K`: abc with exponent 2 and a constant `K ≤ 2^(3·10¹⁴)`;
* `H2`: Fermat's Last Theorem for every odd prime exponent below 4,000,000;
* `H3`: the first case for every odd prime exponent below 7.5·10¹⁷.

Large powers are kept symbolic: the exponent `3·10¹⁴` is the constant `abcExponent`, and
every statement about `2 ^ abcExponent` or the published tower is an instance of a lemma
proved with a variable in that place.
-/

namespace FLTSide.Abc

open FLTElem

/-- From abc: in a coprime solution with exponent `n ≥ 6`, `z^(n-6) < K`. -/
theorem pow_sub_lt_of_abc {K n : ℕ} (habc : AbcTwo K) (hn : 6 ≤ n) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (e : x ^ n + y ^ n = z ^ n) : z ^ (n - 6) < K := by
  by_contra hle
  have hle' : K ≤ z ^ (n - 6) := not_lt.mp hle
  have hn0 : n ≠ 0 := by omega
  have hxz : x < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < y ^ n := Nat.pow_pos hy
    omega
  have hyz : y < z := by
    apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < x ^ n := Nat.pow_pos hx
    omega
  have hz : 0 < z := by omega
  have h1 := habc (x ^ n) (y ^ n) (z ^ n) (Nat.pow_pos hx) (Nat.pow_pos hy)
    (Nat.Coprime.pow n n hc) e
  have e1 : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by rw [mul_pow, mul_pow]
  rw [e1, rad_pow _ hn0] at h1
  have h2 : rad (x * y * z) ≤ x * y * z := rad_le (Nat.mul_pos (Nat.mul_pos hx hy) hz)
  have h3 : x * y * z < z ^ 3 := by
    have a1 : x * y < z * z := Nat.mul_lt_mul'' hxz hyz
    have a2 : x * y * z < z * z * z := (Nat.mul_lt_mul_right hz).mpr a1
    calc x * y * z < z * z * z := a2
      _ = z ^ 3 := by ring
  have h4 : rad (x * y * z) ^ 2 < z ^ 6 := by
    calc rad (x * y * z) ^ 2 < (z ^ 3) ^ 2 :=
          Nat.pow_lt_pow_left (lt_of_le_of_lt h2 h3) (by norm_num)
      _ = z ^ 6 := by ring
  have h6 : z ^ (n - 6) * z ^ 6 = z ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have h7 : 0 < z ^ (n - 6) := Nat.pow_pos hz
  have : z ^ n < z ^ n :=
    calc z ^ n ≤ K * rad (x * y * z) ^ 2 := h1
      _ ≤ z ^ (n - 6) * rad (x * y * z) ^ 2 := Nat.mul_le_mul_right _ hle'
      _ < z ^ (n - 6) * z ^ 6 := (Nat.mul_lt_mul_left h7).mpr h4
      _ = z ^ n := h6
  exact lt_irrefl _ this

/-! ### B. The two inequalities -/

/-- **Second case under abc** (power form): `(p^(p-1))^(p-6) < 2^(p-6) · K`. -/
theorem case_two_abc {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p) (h6 : 6 ≤ p)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p)
    (hdiv : p ∣ x * y * z) : (p ^ (p - 1)) ^ (p - 6) < 2 ^ (p - 6) * K := by
  have h1 := case_two_size hp hodd hx hy hc h hdiv
  have h2 := pow_sub_lt_of_abc habc h6 hx hy hc h
  calc (p ^ (p - 1)) ^ (p - 6) ≤ (2 * z) ^ (p - 6) := Nat.pow_le_pow_left h1.le _
    _ = 2 ^ (p - 6) * z ^ (p - 6) := mul_pow _ _ _
    _ < 2 ^ (p - 6) * K := (Nat.mul_lt_mul_left (Nat.pow_pos (by norm_num))).mpr h2

/-- **Any coprime counterexample under abc** (power form, stronger than asked):
`(p²)^(p-6) < K`. No case distinction is needed. -/
theorem any_case_abc {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p) (h6 : 6 ≤ p)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) :
    (p ^ 2) ^ (p - 6) < K := by
  obtain ⟨-, hy2⟩ := sq_lt_of_solution hp hodd hx hy hc h
  obtain ⟨-, -, hyz⟩ := lt_add_of_add_pow hp.two_le hx hy h
  have h2 := pow_sub_lt_of_abc habc h6 hx hy hc h
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (le_of_lt (lt_trans hy2 hyz)) _) h2

/-- **First case under abc** (power form): `p^(p-6) < K`. (True for any coprime
counterexample; stated as asked.) -/
theorem case_one_abc {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p) (h6 : 6 ≤ p)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) :
    p ^ (p - 6) < K :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_self_pow (by norm_num) p) _)
    (any_case_abc habc hp hodd h6 hx hy hc h)

/-- **Second case under abc, logarithmic form:**
`(p - 6)·((p - 1)·log₂ p − 1) < log₂ K`. -/
theorem case_two_abc_log {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p)
    (h6 : 6 ≤ p) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (h : x ^ p + y ^ p = z ^ p) (hdiv : p ∣ x * y * z) :
    ((p - 6 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * Real.logb 2 p - 1) < Real.logb 2 K := by
  have h1 := case_two_abc habc hp hodd h6 hx hy hc h hdiv
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with r | r
    · rw [r, mul_zero] at h1
      exact absurd h1 (Nat.not_lt_zero _)
    · exact r
  have h2 : (((p : ℝ) ^ (p - 1)) ^ (p - 6)) < (2 : ℝ) ^ (p - 6) * (K : ℝ) := by
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos (pow_pos hp0 _) _) h2
  rw [Real.logb_mul (by positivity) hK0, Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h3
  linarith

/-- **First case under abc, logarithmic form:** `(p - 6)·log₂ p < log₂ K`. -/
theorem case_one_abc_log {K p : ℕ} (habc : AbcTwo K) (hp : p.Prime) (hodd : Odd p)
    (h6 : 6 ≤ p) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (h : x ^ p + y ^ p = z ^ p) :
    ((p - 6 : ℕ) : ℝ) * Real.logb 2 p < Real.logb 2 K := by
  have h1 := case_one_abc habc hp hodd h6 hx hy hc h
  have h2 : ((p : ℝ) ^ (p - 6)) < (K : ℝ) := by exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hp0 _) h2
  rw [Real.logb_pow] at h3
  exact h3

/-! ### C. The conditional theorem -/

/-- The exponent in (H1): `3·10¹⁴`. Kept as a named constant so that `2 ^ abcExponent` is
never evaluated. -/
def abcExponent : ℕ := 3 * 10 ^ 14

/-- (H1) abc with exponent 2 and a constant `K ≤ 2^(3·10¹⁴)`. A hypothesis. -/
def H1 (K : ℕ) : Prop := AbcTwo K ∧ K ≤ 2 ^ abcExponent

/-- (H2) Fermat's Last Theorem for every odd prime exponent below 4,000,000. A hypothesis
here (published: Buhler, Crandall, Ernvall, Metsänkylä 1993). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → p < 4000000 → FermatLastTheoremFor p

/-- The first case for exponent `p`: every solution in positive integers has `p ∣ xyz`. -/
def CaseOne (p : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → x ^ p + y ^ p = z ^ p → p ∣ x * y * z

/-- (H3) The first case for every odd prime exponent below 7.5·10¹⁷. A hypothesis here
(published: Coppersmith 1990). -/
def H3 : Prop := ∀ p : ℕ, p.Prime → Odd p → p < 750000000000000000 → CaseOne p

/-- Generic: `2^(p-6)·K ≤ (p^(p-1))^(p-6)` once `p ≥ 2²¹` and the exponents compare. -/
lemma key_two {p e K : ℕ} (hp : 2 ^ 21 ≤ p) (he : (p - 6) + e ≤ 21 * ((p - 1) * (p - 6)))
    (hK : K ≤ 2 ^ e) : 2 ^ (p - 6) * K ≤ (p ^ (p - 1)) ^ (p - 6) :=
  calc 2 ^ (p - 6) * K ≤ 2 ^ (p - 6) * 2 ^ e := Nat.mul_le_mul_left _ hK
    _ = 2 ^ ((p - 6) + e) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (21 * ((p - 1) * (p - 6))) := Nat.pow_le_pow_right (by norm_num) he
    _ = (2 ^ 21) ^ ((p - 1) * (p - 6)) := pow_mul 2 21 _
    _ ≤ p ^ ((p - 1) * (p - 6)) := Nat.pow_le_pow_left hp _
    _ = (p ^ (p - 1)) ^ (p - 6) := pow_mul p _ _

/-- Generic: `K ≤ p^(p-6)` once `e ≤ p - 6`. -/
lemma key_one {p e K : ℕ} (hp : 2 ≤ p) (he : e ≤ p - 6) (hK : K ≤ 2 ^ e) : K ≤ p ^ (p - 6) :=
  calc K ≤ 2 ^ e := hK
    _ ≤ 2 ^ (p - 6) := Nat.pow_le_pow_right (by norm_num) he
    _ ≤ p ^ (p - 6) := Nat.pow_le_pow_left hp _

lemma abcExponent_eq : abcExponent = 300000000000000 := by
  unfold abcExponent
  norm_num

/-- Arithmetic of the exponents for the second case: `p ≥ 4,000,000` is enough. -/
lemma exp_two {p : ℕ} (hp : 4000000 ≤ p) :
    (p - 6) + abcExponent ≤ 21 * ((p - 1) * (p - 6)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 4000000 := ⟨p - 4000000, by omega⟩
  have e1 : m + 4000000 - 6 = m + 3999994 := by omega
  have e2 : m + 4000000 - 1 = m + 3999999 := by omega
  have e : 21 * ((m + 3999999) * (m + 3999994))
      = 21 * (m * m) + 167999853 * m + 335999412000126 := by ring
  rw [e1, e2, abcExponent_eq, e]
  have h0 : 0 ≤ m * m := Nat.zero_le _
  omega

/-- Arithmetic of the exponents for the first case: `p ≥ 7.5·10¹⁷` is far more than enough. -/
lemma exp_one {p : ℕ} (hp : 750000000000000000 ≤ p) : abcExponent ≤ p - 6 := by
  rw [abcExponent_eq]
  omega

/-- Divide out the common factor of a solution. -/
lemma exists_coprime_solution {n : ℕ} (hn0 : n ≠ 0) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ n + b ^ n = c ^ n) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x ^ n + y ^ n = z ^ n := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨g, x', y', hg0, hc, hx', hy'⟩ := Nat.exists_coprime' hg
  have hx'0 : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with r | r
    · rw [r, zero_mul] at hx'; omega
    · exact r
  have hy'0 : 0 < y' := by
    rcases Nat.eq_zero_or_pos y' with r | r
    · rw [r, zero_mul] at hy'; omega
    · exact r
  have hgz : g ∣ c := by
    have h1 : g ^ n ∣ c ^ n := by
      rw [← h, hx', hy', mul_pow, mul_pow]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
    exact (Nat.pow_dvd_pow_iff hn0).mp h1
  obtain ⟨z', hz'⟩ := hgz
  have e : g ^ n * (x' ^ n + y' ^ n) = g ^ n * z' ^ n := by
    have h1 := h
    rw [hx', hy', hz', mul_pow, mul_pow, mul_pow] at h1
    linarith
  exact ⟨x', y', z', hx'0, hy'0, hc, Nat.eq_of_mul_eq_mul_left (pow_pos hg0 n) e⟩

/-- Under abc with `K ≤ 2^(3·10¹⁴)`: no coprime solution for a prime `p ≥ 4,000,000`,
given the first case for `p` when `p < 7.5·10¹⁷`. -/
theorem no_coprime_solution {K p : ℕ} (habc : AbcTwo K) (hK : K ≤ 2 ^ abcExponent)
    (hp : p.Prime) (hodd : Odd p) (hge : 4000000 ≤ p)
    (hI : p < 750000000000000000 → CaseOne p) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : x.Coprime y) : x ^ p + y ^ p ≠ z ^ p := by
  intro h
  have h6 : 6 ≤ p := le_trans (by norm_num) hge
  by_cases hdiv : p ∣ x * y * z
  · have s := case_two_abc habc hp hodd h6 hx hy hc h hdiv
    have hp21 : 2 ^ 21 ≤ p := le_trans (by norm_num) hge
    exact absurd s (not_lt.mpr (key_two hp21 (exp_two hge) hK))
  · rcases Nat.lt_or_ge p 750000000000000000 with hlt | hge2
    · exact hdiv (hI hlt x y z hx hy h)
    · have s := case_one_abc habc hp hodd h6 hx hy hc h
      exact absurd s (not_lt.mpr (key_one hp.two_le (exp_one hge2) hK))

/-- **Conditional theorem.** (H1) abc with exponent 2 and `K ≤ 2^(3·10¹⁴)`, (H2) Fermat for
every odd prime below 4,000,000, and (H3) the first case for every odd prime below
7.5·10¹⁷ together give Fermat's Last Theorem (Mathlib's statement). Exponent 4 and the
reduction to odd primes are Mathlib's. -/
theorem fermat_of_H1_H2_H3 {K : ℕ} (h1 : H1 K) (h2 : H2) (h3 : H3) : FermatLastTheorem := by
  obtain ⟨habc, hK⟩ := h1
  apply FermatLastTheorem.of_odd_primes
  intro p hp hodd
  rcases Nat.lt_or_ge p 4000000 with hlt | hge
  · exact h2 p hp hodd hlt
  · intro a b c ha hb _ h
    obtain ⟨x, y, z, hx, hy, hc, e⟩ :=
      exists_coprime_solution hp.ne_zero (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) h
    exact no_coprime_solution habc hK hp hodd hge (fun hlt => h3 p hp hodd hlt) hx hy hc e

/-! ### E. The published constant against the bound in (H1) -/

theorem tower_two (x : ℕ) : tower 2 x = 2 ^ tower 1 x := rfl

theorem tower_one (x : ℕ) : tower 1 x = 2 ^ x := rfl

lemma le_tower_one (x : ℕ) : x ≤ tower 1 x := by
  rw [tower_one]
  exact (Nat.lt_two_pow_self).le

lemma two_pow_le_tower_two {b x : ℕ} (h : b ≤ x) : 2 ^ b ≤ tower 2 x := by
  rw [tower_two]
  exact Nat.pow_le_pow_right (by norm_num) (le_trans h (le_tower_one x))

lemma two_pow_lt_tower_three {e x : ℕ} (h : e < tower 2 x) : 2 ^ e < tower 3 x := by
  rw [tower_three]
  exact Nat.pow_lt_pow_right (by norm_num) h

lemma abcExponent_lt_two_pow : abcExponent < 2 ^ 49 := by
  rw [abcExponent_eq]
  norm_num

/-- `3·10¹⁴ < 2^(2^90)`: the exponent allowed by (H1) against `log₂` of the published
constant. -/
theorem abcExponent_lt_log_published : abcExponent < tower 2 90 :=
  lt_of_lt_of_le abcExponent_lt_two_pow (two_pow_le_tower_two (by norm_num : 49 ≤ 90))

/-- **The published constant is larger than (H1) allows:** `2^(3·10¹⁴) < 2^(2^(2^90))`.
So the published statement does not supply (H1). -/
theorem H1_bound_lt_published : 2 ^ abcExponent < tower 3 90 :=
  two_pow_lt_tower_three abcExponent_lt_log_published

theorem published_constant_not_within_H1 : ¬ tower 3 90 ≤ 2 ^ abcExponent :=
  not_le.mpr H1_bound_lt_published

end FLTSide.Abc

#print axioms FLTSide.Abc.case_two_abc
#print axioms FLTSide.Abc.case_one_abc
#print axioms FLTSide.Abc.case_two_abc_log
#print axioms FLTSide.Abc.case_one_abc_log
#print axioms FLTSide.Abc.fermat_of_H1_H2_H3
#print axioms FLTSide.Abc.H1_bound_lt_published
