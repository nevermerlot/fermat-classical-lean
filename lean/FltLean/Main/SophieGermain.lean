import FltLean.Main.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Sophie Germain's theorem (Case I of Fermat's Last Theorem)

If `p` is an odd prime and `q` is an *auxiliary prime* for `p`, i.e.

* (i)  there are no two consecutive nonzero `p`-th powers modulo `q`, and
* (ii) `p` is not a `p`-th power modulo `q`,

then `x ^ p + y ^ p + z ^ p = 0` in integers forces `p ∣ x * y * z`.
-/

open Finset

namespace FLTElem

/-- Sophie Germain's two conditions on an auxiliary prime `q` for the exponent `p`. -/
structure AuxPrime (p q : ℕ) : Prop where
  prime : q.Prime
  /-- (i) no two consecutive nonzero `p`-th power residues mod `q` -/
  noConsec : ∀ a b : ZMod q, a ≠ 0 → b ≠ 0 → a ^ p + 1 ≠ b ^ p
  /-- (ii) `p` is not a `p`-th power residue mod `q` -/
  notPow : ∀ a : ZMod q, a ^ p ≠ (p : ZMod q)

/-- The cofactor `(y^p + z^p)/(y+z)` for odd `p`. -/
def cof (p : ℕ) {R : Type*} [CommRing R] (y z : R) : R :=
  ∑ i ∈ range p, y ^ i * (-z) ^ (p - 1 - i)

lemma cof_mul {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p) (y z : R) :
    cof p y z * (y + z) = y ^ p + z ^ p := by
  have h := (Commute.all y (-z)).geom_sum₂_mul p
  rw [hp.neg_pow] at h
  simpa [cof, sub_neg_eq_add] using h

lemma cof_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (y z : R) :
    f (cof p y z) = cof p (f y) (f z) := by
  simp [cof]

/-- If `y + z = 0` then the cofactor is `p * y^(p-1)`. -/
lemma cof_of_add_eq_zero {R : Type*} [CommRing R] {p : ℕ} {y z : R} (h : y + z = 0) :
    cof p y z = p * y ^ (p - 1) := by
  have hz : -z = y := by linear_combination -h
  unfold cof
  rw [hz]
  have : ∀ i ∈ range p, y ^ i * y ^ (p - 1 - i) = y ^ (p - 1) := by
    intro i hi
    rw [← pow_add]
    congr 1
    have := mem_range.mp hi
    omega
  rw [sum_congr rfl this]
  simp

/-- Condition (i) in three-term form. -/
lemma AuxPrime.three {p q : ℕ} (hp : Odd p) (h : AuxPrime p q) [Fact q.Prime]
    {a b c : ZMod q} (habc : a ^ p + b ^ p + c ^ p = 0) : a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb, hc⟩ := hne
  refine h.noConsec (a / b) (-c / b) (div_ne_zero ha hb) (div_ne_zero (neg_ne_zero.mpr hc) hb) ?_
  have hbp : b ^ p ≠ 0 := pow_ne_zero _ hb
  rw [div_pow, div_pow, hp.neg_pow]
  field_simp
  linear_combination habc

/-- Key factorisation step: if `y, z` are coprime, `y^p + z^p = w^p` and `p ∤ w`, then both
`y + z` and the cofactor are `p`-th powers. -/
lemma exists_pow_of_add_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {y z w : ℤ}
    (hyz : IsCoprime y z) (h : y ^ p + z ^ p = w ^ p) (hw : ¬ (p : ℤ) ∣ w) :
    ∃ a α : ℤ, y + z = a ^ p ∧ cof p y z = α ^ p := by
  have hmul : (y + z) * cof p y z = w ^ p := by rw [mul_comm, cof_mul hodd, h]
  have hcop : IsCoprime (y + z) (cof p y z) := by
    by_contra hg
    obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hg
    have := Fact.mk hr
    have e1 : ((y : ZMod r) + z) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (y + z) r).mpr h1
      simpa using this
    have e2 : cof p (y : ZMod r) (z : ZMod r) = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (cof p y z) r).mpr h2
      have hc := cof_map (Int.castRingHom (ZMod r)) p y z
      simp only [eq_intCast] at hc
      rw [← hc]; exact h0
    rw [cof_of_add_eq_zero e1] at e2
    rcases mul_eq_zero.mp e2 with e3 | e3
    · -- r ∣ p, so r = p, so p ∣ y + z ∣ w ^ p
      have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp e3
      have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      subst this
      have : (r : ℤ) ∣ w ^ r := hmul ▸ Dvd.dvd.mul_right h1 _
      exact hw (prime_dvd_of_dvd_pow hr this)
    · -- r ∣ y, hence r ∣ z, contradicting coprimality
      have ey : (y : ZMod r) = 0 := (pow_eq_zero_iff (n := p - 1) (by have := hp.two_le; omega)).mp e3
      have ez : (z : ZMod r) = 0 := by rw [ey, zero_add] at e1; exact e1
      obtain ⟨u, v, huv⟩ := hyz
      have := congrArg (Int.cast : ℤ → ZMod r) huv
      simp [ey, ez] at this
  exact ⟨(eq_pow_of_mul_eq_pow_left hcop hodd hmul).choose,
    (eq_pow_of_mul_eq_pow_right hcop hodd hmul).choose,
    (eq_pow_of_mul_eq_pow_left hcop hodd hmul).choose_spec,
    (eq_pow_of_mul_eq_pow_right hcop hodd hmul).choose_spec⟩

lemma cast_ne_zero_of_isCoprime {q : ℕ} [Fact q.Prime] {x y : ℤ} (h : IsCoprime x y)
    (hx : (x : ZMod q) = 0) : (y : ZMod q) ≠ 0 := by
  intro hy
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (Int.cast : ℤ → ZMod q) huv
  simp [hx, hy] at this

/-- The heart of Sophie Germain's argument: the auxiliary prime cannot divide `x`. -/
lemma core {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : AuxPrime p q) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z)
    (hqx : ((x : ℤ) : ZMod q) = 0) : False := by
  have := Fact.mk hq.prime
  have dvd_neg' : ∀ {t : ℤ}, ¬ (p : ℤ) ∣ t → ¬ (p : ℤ) ∣ -t := fun ht h' => ht ((dvd_neg).mp h')
  obtain ⟨a, α, ha, hα⟩ := exists_pow_of_add_pow hp hodd hyz
    (w := -x) (by rw [hodd.neg_pow]; linear_combination h) (dvd_neg' hx)
  obtain ⟨b, -, hb, -⟩ := exists_pow_of_add_pow hp hodd hzx
    (w := -y) (by rw [hodd.neg_pow]; linear_combination h) (dvd_neg' hy)
  obtain ⟨c, γ, hc, hγ⟩ := exists_pow_of_add_pow hp hodd hxy
    (w := -z) (by rw [hodd.neg_pow]; linear_combination h) (dvd_neg' hz)
  -- cast everything to `ZMod q`
  have Ha : (y : ZMod q) + z = (a : ZMod q) ^ p := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) ha
  have Hb : (z : ZMod q) + x = (b : ZMod q) ^ p := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hb
  have Hc : (x : ZMod q) + y = (c : ZMod q) ^ p := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hc
  have Hα : cof p (y : ZMod q) (z : ZMod q) = (α : ZMod q) ^ p := by
    have := congrArg (Int.castRingHom (ZMod q)) hα
    rw [cof_map] at this
    simpa using this
  have Hγ : cof p (x : ZMod q) (y : ZMod q) = (γ : ZMod q) ^ p := by
    have := congrArg (Int.castRingHom (ZMod q)) hγ
    rw [cof_map] at this
    simpa using this
  have Yne : (y : ZMod q) ≠ 0 := cast_ne_zero_of_isCoprime hxy hqx
  have Zne : (z : ZMod q) ≠ 0 := cast_ne_zero_of_isCoprime hzx.symm hqx
  -- b^p + c^p + (-a)^p = 2x = 0 mod q
  have hsum : (b : ZMod q) ^ p + (c : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
    rw [hodd.neg_pow, ← Ha, ← Hb, ← Hc, hqx]; ring
  rcases hq.three hodd hsum with hb0 | hc0 | ha0
  · rw [hb0, zero_pow hp.ne_zero, hqx, add_zero] at Hb; exact Zne Hb
  · rw [hc0, zero_pow hp.ne_zero, hqx, zero_add] at Hc; exact Yne Hc
  · have ha0' : (a : ZMod q) = 0 := neg_eq_zero.mp ha0
    rw [ha0', zero_pow hp.ne_zero] at Ha
    -- cof(y,z) = p * y^(p-1)
    rw [cof_of_add_eq_zero Ha] at Hα
    -- cof(x,y) * y = y^p  hence cof(x,y) = y^(p-1)
    have h3 : cof p (x : ZMod q) (y : ZMod q) * ((x : ZMod q) + y) = (x : ZMod q) ^ p + (y : ZMod q) ^ p :=
      cof_mul hodd _ _
    rw [hqx, zero_add, zero_pow hp.ne_zero, zero_add] at h3
    have hpp : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    have h4 : cof p (0 : ZMod q) (y : ZMod q) = (y : ZMod q) ^ (p - 1) := by
      apply mul_right_cancel₀ Yne
      rw [h3, ← pow_succ, hpp]
    rw [hqx, h4] at Hγ
    have γne : (γ : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at Hγ
      exact pow_ne_zero _ Yne Hγ
    refine hq.notPow ((α : ZMod q) / γ) ?_
    rw [div_pow, ← Hα, ← Hγ]
    field_simp

/-- **Sophie Germain's theorem**, pairwise-coprime version. -/
theorem sophie_germain_coprime {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : AuxPrime p q)
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hdiv
  have hx : ¬ (p : ℤ) ∣ x := fun h' => hdiv ((h'.mul_right y).mul_right z)
  have hy : ¬ (p : ℤ) ∣ y := fun h' => hdiv ((h'.mul_left x).mul_right z)
  have hz : ¬ (p : ℤ) ∣ z := fun h' => hdiv (h'.mul_left (x * y))
  have := Fact.mk hq.prime
  have hcast : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) h
  rcases hq.three hodd hcast with h0 | h0 | h0
  · exact core hp hodd hq h hxy hyz hzx hx hy hz h0
  · exact core hp hodd hq (by linear_combination h) hyz hzx hxy hy hz hx h0
  · exact core hp hodd hq (by linear_combination h) hzx hxy hyz hz hx hy h0

/-- Descent step: a common prime factor of two of the unknowns divides the third,
and can be divided out. -/
private lemma red {p : ℕ} (hp : p.Prime) (n : ℕ)
    (IH : ∀ m < n, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = m →
      x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z)
    (a b c : ℤ) (ha : a ≠ 0) (h : a ^ p + b ^ p + c ^ p = 0) (hcop : ¬ IsCoprime a b)
    (hn : a.natAbs + b.natAbs + c.natAbs = n) : (p : ℤ) ∣ a * b * c := by
  obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hcop
  have h3 : (r : ℤ) ∣ c := by
    apply prime_dvd_of_dvd_pow hr (k := p)
    have : c ^ p = -(a ^ p) - b ^ p := by linear_combination h
    rw [this]
    exact dvd_sub (dvd_neg.mpr (dvd_pow h1 hp.ne_zero)) (dvd_pow h2 hp.ne_zero)
  obtain ⟨a1, rfl⟩ := h1
  obtain ⟨b1, rfl⟩ := h2
  obtain ⟨c1, rfl⟩ := h3
  have hr0 : (r : ℤ) ^ p ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne_zero)
  have heq : a1 ^ p + b1 ^ p + c1 ^ p = 0 := by
    have : (r : ℤ) ^ p * (a1 ^ p + b1 ^ p + c1 ^ p) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left hr0
  have ha1 : 0 < a1.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul ha)
  have e1 : ((r : ℤ) * a1).natAbs = r * a1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have e2 : ((r : ℤ) * b1).natAbs = r * b1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have e3 : ((r : ℤ) * c1).natAbs = r * c1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  have l1 : a1.natAbs < r * a1.natAbs := lt_mul_of_one_lt_left ha1 hr.one_lt
  have l2 : b1.natAbs ≤ r * b1.natAbs := Nat.le_mul_of_pos_left _ hr.pos
  have l3 : c1.natAbs ≤ r * c1.natAbs := Nat.le_mul_of_pos_left _ hr.pos
  have := IH (a1.natAbs + b1.natAbs + c1.natAbs) (by omega) a1 b1 c1 rfl heq
  have e : (r : ℤ) * a1 * (r * b1) * (r * c1) = (r : ℤ) ^ 3 * (a1 * b1 * c1) := by ring
  rw [e]
  exact this.mul_left _

/-- **Sophie Germain's theorem.** If the odd prime `p` has an auxiliary prime `q`, then any
integer solution of `x^p + y^p + z^p = 0` has `p ∣ x * y * z`. -/
theorem sophie_germain {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : AuxPrime p q)
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0) : (p : ℤ) ∣ x * y * z := by
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = n →
      x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z from H _ x y z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro x y z hn h
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : z = 0
    · simp [hz]
    by_cases hxy : IsCoprime x y
    · by_cases hyz : IsCoprime y z
      · by_cases hzx : IsCoprime z x
        · exact sophie_germain_coprime hp hodd hq h hxy hyz hzx
        · have := red hp n IH z x y hz (by linear_combination h) hzx (by omega)
          rwa [show z * x * y = x * y * z by ring] at this
      · have := red hp n IH y z x hy (by linear_combination h) hyz (by omega)
        rwa [show y * z * x = x * y * z by ring] at this
    · exact red hp n IH x y z hx h hxy hn

/-- Case I of Fermat's Last Theorem for an odd prime exponent having an auxiliary prime. -/
theorem caseI_of_auxPrime {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : AuxPrime p q)
    (a b c : ℤ) (hdvd : ¬ (p : ℤ) ∣ a * b * c) : a ^ p + b ^ p ≠ c ^ p := by
  intro h
  have h' : a ^ p + b ^ p + (-c) ^ p = 0 := by rw [hodd.neg_pow]; linear_combination h
  have := sophie_germain hp hodd hq h'
  rw [mul_neg, dvd_neg] at this
  exact hdvd this

end FLTElem
