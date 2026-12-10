import FltLean.Main.Certificate
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Wendt's determinant and the two failure criteria

For a prime `q = 2kp+1`:
* condition (i) of Sophie Germain fails  iff  `q ∣ W(2k)`, where
  `W(n) = Res(X^n - 1, (X+1)^n - 1)` is Wendt's determinant;
* condition (ii) fails  iff  `q ∣ (2k)^(2k) - 1`.
-/

open Polynomial

namespace FLTElem

/-- Wendt's determinant, as the resultant of `X^n - 1` and `(X+1)^n - 1`. -/
noncomputable def wendt (n : ℕ) : ℤ :=
  resultant (X ^ n - 1 : ℤ[X]) ((X + 1) ^ n - 1) n n

variable {p k q : ℕ}

lemma two_k_ne_zero (hq : q.Prime) (hqe : q = 2 * k * p + 1) : 2 * k ≠ 0 := by
  intro h
  rw [hqe, h] at hq
  simp at hq
  exact Nat.not_prime_one hq

/-- In `ZMod q` with `q = 2kp+1` prime: `u^(2k) = 1` iff `u` is a nonzero `p`-th power. -/
lemma pow_two_k_eq_one_iff [Fact q.Prime] (hqe : q = 2 * k * p + 1) (u : ZMod q) :
    u ^ (2 * k) = 1 ↔ ∃ c : ZMod q, c ≠ 0 ∧ c ^ p = u := by
  have hk := two_k_ne_zero Fact.out hqe
  have hq1 : q - 1 = p * (2 * k) := by rw [hqe, Nat.add_sub_cancel, mul_comm]
  constructor
  · intro hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow hk] at hu
      exact zero_ne_one hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hord : orderOf g = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 u hu0)))
    have h1 : g ^ (m * (2 * k)) = 1 := by
      rw [pow_mul, hm]
      ext
      simpa using hu
    have h2 : p * (2 * k) ∣ m * (2 * k) := by
      rw [← hq1, ← hord]
      exact orderOf_dvd_of_pow_eq_one h1
    obtain ⟨t, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hk) h2
    refine ⟨((g ^ t : (ZMod q)ˣ) : ZMod q), Units.ne_zero _, ?_⟩
    have := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) hm
    simp only [Units.val_mk0] at this
    rw [← this, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
  · rintro ⟨c, hc, rfl⟩
    rw [← pow_mul, ← hq1]
    exact ZMod.pow_card_sub_one_eq_one hc

/-- **Criterion (ii).** `p` is a `p`-th power residue mod `q = 2kp+1` iff `q ∣ (2k)^(2k) - 1`. -/
theorem condII_fails_iff (hq : q.Prime) (hqe : q = 2 * k * p + 1) :
    (∃ a : ZMod q, a ^ p = (p : ZMod q)) ↔ (q : ℤ) ∣ (2 * k : ℤ) ^ (2 * k) - 1 := by
  have := Fact.mk hq
  have hk := two_k_ne_zero hq hqe
  -- p * (2k) = -1 in ZMod q
  have hmul : (p : ZMod q) * ((2 * k : ℕ) : ZMod q) = -1 := by
    have h0 : ((2 * k * p + 1 : ℕ) : ZMod q) = 0 := by
      rw [← hqe]; exact ZMod.natCast_self q
    push_cast at h0 ⊢
    linear_combination h0
  have hprod : (p : ZMod q) ^ (2 * k) * ((2 * k : ℕ) : ZMod q) ^ (2 * k) = 1 := by
    rw [← mul_pow, hmul, pow_mul]; simp
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul
    exact one_ne_zero (neg_eq_zero.mp hmul.symm)
  have key : (p : ZMod q) ^ (2 * k) = 1 ↔ ((2 * k : ℕ) : ZMod q) ^ (2 * k) = 1 := by
    constructor
    · intro h; rwa [h, one_mul] at hprod
    · intro h; rwa [h, mul_one] at hprod
  have hcast : (q : ℤ) ∣ (2 * k : ℤ) ^ (2 * k) - 1 ↔ ((2 * k : ℕ) : ZMod q) ^ (2 * k) = 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  rw [hcast, ← key, pow_two_k_eq_one_iff hqe]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ha⟩
    rintro rfl
    have hp : p ≠ 0 := by rintro rfl; simp at hp0
    rw [zero_pow hp] at ha
    exact hp0 ha.symm
  · rintro ⟨a, -, ha⟩
    exact ⟨a, ha⟩

section resultant

variable {K : Type*} [Field K] [Fintype K]

/-- Over a finite field, an irreducible factor of `X^n - 1`, where `n ∣ |K| - 1`, is linear:
so two polynomials one of which is `X^n - 1` are coprime iff they have no common root. -/
lemma not_isCoprime_iff_common_root {n : ℕ} (hn : n ∣ Fintype.card K - 1) (g : K[X]) :
    ¬ IsCoprime (X ^ n - 1 : K[X]) g ↔ ∃ u : K, u ^ n = 1 ∧ g.eval u = 0 := by
  classical
  constructor
  · intro hcop
    by_contra hno
    apply hcop
    -- any irreducible common divisor is `X - C a`
    refine isCoprime_of_dvd _ _ ?_ ?_
    · rintro ⟨h1, -⟩
      have : (X ^ n - 1 : K[X]).eval 0 = 0 := by rw [h1]; simp
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hcard : 1 < Fintype.card K := Fintype.one_lt_card
        have := Nat.eq_zero_of_zero_dvd hn
        omega
      · simp [hpos.ne'] at this
    · intro z hz hz0 hzf hzg
      obtain ⟨π, hπirr, hπz⟩ := WfDvdMonoid.exists_irreducible_factor hz hz0
      have hπf := hπz.trans hzf
      have hπg := hπz.trans hzg
      -- π ∣ X^n - 1 ∣ X^(card-1) - 1 ∣ X^card - X
      obtain ⟨m, hm⟩ := hn
      have hd1 : (X ^ n - 1 : K[X]) ∣ X ^ (Fintype.card K) - X := by
        have h1 : (X ^ n - 1 : K[X]) ∣ X ^ (n * m) - 1 := pow_one_sub_dvd_pow_mul_sub_one X n m
        have h2 : (X ^ (Fintype.card K) - X : K[X]) = X * (X ^ (n * m) - 1) := by
          rw [← hm, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
        rw [h2]
        exact h1.mul_left X
      have hπh : π ∣ X ^ (Fintype.card K) - X := hπf.trans hd1
      have hne : (X ^ (Fintype.card K) - X : K[X]) ≠ 0 :=
        X_pow_sub_X_ne_zero Fintype.one_lt_card
      have hroots := FiniteField.roots_X_pow_card_sub_X K
      have hsplit : (X ^ (Fintype.card K) - X : K[X]).roots.card =
          (X ^ (Fintype.card K) - X : K[X]).natDegree := by
        rw [hroots, natDegree_X_pow_sub_X Fintype.one_lt_card]
        simp
      have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit
      rw [← hprod] at hπh
      have hπp : Prime π := hπirr.prime
      rcases hπp.dvd_or_dvd hπh with h | h
      · exact hπirr.not_isUnit (isUnit_of_dvd_unit h
          (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne))))
      · obtain ⟨f, hf, hπa⟩ := hπp.exists_mem_multiset_dvd h
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hf
        have hXa : (X - C a : K[X]) ∣ π := hπirr.dvd_symm (irreducible_X_sub_C a) hπa
        apply hno
        refine ⟨a, ?_, ?_⟩
        · have := dvd_iff_isRoot.mp (hXa.trans hπf)
          simpa [sub_eq_zero] using this
        · exact dvd_iff_isRoot.mp (hXa.trans hπg)
  · rintro ⟨u, hu, hgu⟩ ⟨a, b, hab⟩
    have := congrArg (eval u) hab
    simp [hu, hgu] at this

end resultant

/-- Wendt's determinant reduced mod `q` vanishes iff `X^n - 1` and `(X+1)^n - 1` have a common
root mod `q`, for `n ∣ q - 1`, `n ≠ 0`. -/
theorem wendt_dvd_iff (hq : q.Prime) {n : ℕ} (hn0 : n ≠ 0) (hn : n ∣ q - 1) :
    (q : ℤ) ∣ wendt n ↔ ∃ u : ZMod q, u ^ n = 1 ∧ (u + 1) ^ n = 1 := by
  have := Fact.mk hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod q)), wendt,
    ← resultant_map_map]
  have hf : ((X ^ n - 1 : ℤ[X]).map (Int.castRingHom (ZMod q))) = X ^ n - 1 := by simp
  have hg : (((X + 1) ^ n - 1 : ℤ[X]).map (Int.castRingHom (ZMod q))) = (X + 1) ^ n - 1 := by simp
  rw [hf, hg]
  have df : (X ^ n - 1 : (ZMod q)[X]).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (R := ZMod q) (n := n) (1 : ZMod q)
  have dg : ((X + 1) ^ n - 1 : (ZMod q)[X]).natDegree = n := by
    have h1 : ((X + 1 : (ZMod q)[X]) ^ n).natDegree = n := by
      rw [natDegree_pow, show (X + 1 : (ZMod q)[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
    have := natDegree_sub_eq_left_of_natDegree_lt (p := (X + 1 : (ZMod q)[X]) ^ n) (q := 1)
      (by rw [h1]; simpa using Nat.pos_of_ne_zero hn0)
    rw [this, h1]
  have hres : resultant (X ^ n - 1 : (ZMod q)[X]) ((X + 1) ^ n - 1) n n
      = resultant (X ^ n - 1 : (ZMod q)[X]) ((X + 1) ^ n - 1) := by
    conv_rhs => unfold resultant
    rw [df, dg]; rfl
  rw [hres, resultant_eq_zero_iff]
  have hne : (X ^ n - 1 : (ZMod q)[X]) ≠ 0 := by
    intro h; rw [h] at df; simp at df; exact hn0 df.symm
  have hn' : n ∣ Fintype.card (ZMod q) - 1 := by rwa [ZMod.card]
  rw [not_isCoprime_iff_common_root hn']
  simp [hne, sub_eq_zero]

/-- **Criterion (i).** There are two consecutive nonzero `p`-th power residues mod `q = 2kp+1`
iff `q` divides Wendt's determinant `W(2k)`. -/
theorem condI_fails_iff (hq : q.Prime) (hqe : q = 2 * k * p + 1) :
    (∃ a b : ZMod q, a ≠ 0 ∧ b ≠ 0 ∧ a ^ p + 1 = b ^ p) ↔ (q : ℤ) ∣ wendt (2 * k) := by
  have := Fact.mk hq
  rw [wendt_dvd_iff hq (two_k_ne_zero hq hqe) ⟨p, by rw [hqe, Nat.add_sub_cancel]⟩]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨a ^ p, (pow_two_k_eq_one_iff hqe _).mpr ⟨a, ha, rfl⟩,
      (pow_two_k_eq_one_iff hqe _).mpr ⟨b, hb, hab.symm⟩⟩
  · rintro ⟨u, hu, hu1⟩
    obtain ⟨a, ha, rfl⟩ := (pow_two_k_eq_one_iff hqe u).mp hu
    obtain ⟨b, hb, hb'⟩ := (pow_two_k_eq_one_iff hqe _).mp hu1
    exact ⟨a, b, ha, hb, hb'.symm⟩

/-- `q = 2kp+1` (prime) is an auxiliary prime for `p` iff it divides neither Wendt's
determinant `W(2k)` nor `(2k)^(2k) - 1`. -/
theorem auxPrime_iff (hq : q.Prime) (hqe : q = 2 * k * p + 1) :
    AuxPrime p q ↔ ¬ (q : ℤ) ∣ wendt (2 * k) ∧ ¬ (q : ℤ) ∣ (2 * k : ℤ) ^ (2 * k) - 1 := by
  rw [← condI_fails_iff hq hqe, ← condII_fails_iff hq hqe]
  constructor
  · intro h
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ => h.noConsec a b ha hb hab, fun ⟨a, ha⟩ => h.notPow a ha⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hq, fun a b ha hb hab => h1 ⟨a, b, ha, hb, hab⟩, fun a ha => h2 ⟨a, ha⟩⟩

end FLTElem
