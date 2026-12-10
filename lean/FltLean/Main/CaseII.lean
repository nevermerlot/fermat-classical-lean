import FltLean.Main.FastCert
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# The second case, for every odd prime exponent: Abel's formulas and `p² ∣ z`

Integers only.  Let `p` be an odd prime and `y^p + z^p = w^p` with `y, z` coprime and `p ∣ w`.

* `cof_sub_dvd` : if `p ∣ y + z` then `(y^p + z^p)/(y + z) ≡ p·y^(p-1) (mod p²)`.
* `abel_second_case` : `y + z = p^(p-1)·a^p`, the cofactor is `p·α^p` with `p ∤ α`, and `w = p·a·α`.
* `sq_dvd_of_dvd` : if `x^p + y^p = z^p`, `x, y` coprime and `p ∣ z`, then `p² ∣ z`.
* `pow_dvd_add_of_dvd` : in the same situation `p^(2p-1) ∣ x + y`.
* `prime_dvd_cof` : a prime `r ≠ p` dividing `(y^p + z^p)/(y + z)` has `p ∣ r - 1` (Euler).

None of this proves the second case.  It says what a solution would have to look like.
-/

namespace FLTElem

open Finset

/-- If `s² = 0` then `(y - s)^j = y^j - j·y^(j-1)·s`. -/
lemma sub_pow_of_sq_zero {R : Type*} [CommRing R] (y s : R) (hs : s ^ 2 = 0) :
    ∀ j : ℕ, (y - s) ^ j = y ^ j - j * y ^ (j - 1) * s
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ (y - s) j, sub_pow_of_sq_zero y s hs j]
      rcases j with _ | j
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        linear_combination ((j : R) + 1) * y ^ j * hs

/-- In a ring where `(y+z)² = 0` and `p·(y+z) = 0`, the cofactor is `p·y^(p-1)`. -/
lemma cof_of_sq_zero {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p) {y z : R}
    (hs : (y + z) ^ 2 = 0) (hps : (p : R) * (y + z) = 0) : cof p y z = p * y ^ (p - 1) := by
  obtain ⟨m, hm⟩ := hp
  have hz : -z = y - (y + z) := by ring
  have hterm : ∀ i ∈ range p, y ^ i * (-z) ^ (p - 1 - i) =
      y ^ (p - 1) - ((p - 1 - i : ℕ) : R) * (y ^ (p - 2) * (y + z)) := by
    intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨k, hk⟩ : ∃ k, p - 1 - i = k := ⟨_, rfl⟩
    rw [hz, hk, sub_pow_of_sq_zero y (y + z) hs k]
    rcases k with _ | k
    · have : i = p - 1 := by omega
      rw [this]; simp
    · have e1 : p - 1 = i + (k + 1) := by omega
      have e2 : p - 2 = i + k := by omega
      rw [e1, e2]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hS : ∑ i ∈ range p, (p - 1 - i) = p * m := by
    have h1 : ∑ i ∈ range p, (p - 1 - i) = ∑ i ∈ range p, i := sum_range_reflect (fun j => j) p
    have h2 := sum_range_id_mul_two p
    have h3 : p - 1 = 2 * m := by omega
    rw [h3] at h2
    rw [h1]
    have h4 : (∑ i ∈ range p, i) * 2 = (p * m) * 2 := by rw [h2]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h4
  unfold cof
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, card_range, ← sum_mul, ← Nat.cast_sum, hS,
    nsmul_eq_mul]
  push_cast
  linear_combination (-(m : R) * y ^ (p - 2)) * hps

/-- If `p ∣ y + z` then the cofactor is `≡ p·y^(p-1) (mod p²)`. -/
lemma cof_sub_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {y z : ℤ} (h : (p : ℤ) ∣ y + z) :
    (p : ℤ) ^ 2 ∣ cof p y z - p * y ^ (p - 1) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (y + z) ^ 2 := by
    push_cast; exact pow_dvd_pow_of_dvd h 2
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ p * (y + z) := by
    push_cast; rw [pow_two]; exact mul_dvd_mul_left _ h
  have e1 : ((y : ZMod (p ^ 2)) + z) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y + z) ^ 2) (p ^ 2)).mpr h1
    push_cast at this; exact this
  have e2 : ((p : ZMod (p ^ 2))) * ((y : ZMod (p ^ 2)) + z) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) * (y + z)) (p ^ 2)).mpr h2
    push_cast at this; exact this
  have e3 := cof_of_sq_zero hodd e1 e2
  have hc := cof_map (Int.castRingHom (ZMod (p ^ 2))) p y z
  simp only [eq_intCast] at hc
  have e4 : ((cof p y z - p * y ^ (p - 1) : ℤ) : ZMod (p ^ 2)) = 0 := by
    push_cast; rw [hc, e3]; ring
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp e4
  push_cast at this
  exact this

/-- `p ∣ y^p + z^p` implies `p ∣ y + z` (Fermat's little theorem). -/
lemma dvd_add_of_dvd_pow_add {p : ℕ} (hp : p.Prime) {y z : ℤ} (h : (p : ℤ) ∣ y ^ p + z ^ p) :
    (p : ℤ) ∣ y + z := by
  have := Fact.mk hp
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ p + z ^ p) p).mpr h
  push_cast at h0
  rw [zmod_pow_prime, zmod_pow_prime] at h0
  have h1 : ((y + z : ℤ) : ZMod p) = 0 := by push_cast; exact h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1

/-- **Abel's formulas, second case.** -/
theorem abel_second_case {p : ℕ} (hp : p.Prime) (hodd : Odd p) {y z w : ℤ}
    (hyz : IsCoprime y z) (h : y ^ p + z ^ p = w ^ p) (hw : (p : ℤ) ∣ w) :
    ∃ a α : ℤ, y + z = (p : ℤ) ^ (p - 1) * a ^ p ∧ cof p y z = p * α ^ p ∧ ¬ (p : ℤ) ∣ α ∧
      w = p * a * α := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmul : (y + z) * cof p y z = w ^ p := by rw [mul_comm, cof_mul hodd, h]
  -- p ∣ y + z
  have hs : (p : ℤ) ∣ y + z := dvd_add_of_dvd_pow_add hp (by rw [h]; exact dvd_pow hw hp0)
  -- p ∤ y
  have hy : ¬ (p : ℤ) ∣ y := by
    intro hy
    have hz : (p : ℤ) ∣ z := (dvd_add_right hy).mp hs
    obtain ⟨u, v, huv⟩ := hyz
    have : (p : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hy u) (dvd_mul_of_dvd_right hz v)
    exact hpZ.not_dvd_one this
  -- cof = p * c with p ∤ c
  obtain ⟨e, he⟩ := cof_sub_dvd hp hodd hs
  set c : ℤ := y ^ (p - 1) + p * e with hc
  have hcof : cof p y z = p * c := by rw [hc]; linear_combination he
  have hpc : ¬ (p : ℤ) ∣ c := by
    intro hd
    have : (p : ℤ) ∣ y ^ (p - 1) := by
      have h2 : (p : ℤ) ∣ c - p * e := dvd_sub hd (dvd_mul_right _ _)
      rw [hc] at h2
      simpa using h2
    exact hy (hpZ.dvd_of_dvd_pow this)
  have hmul' : ((p : ℤ) * (y + z)) * c = w ^ p := by rw [← hmul, hcof]; ring
  -- coprimality
  have hcop : IsCoprime ((p : ℤ) * (y + z)) c := by
    by_contra hg
    obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hg
    have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    have hrp : r ≠ p := by
      rintro rfl
      exact hpc h2
    have h1' : (r : ℤ) ∣ y + z := by
      rcases hrZ.dvd_or_dvd h1 with h3 | h3
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp h3)) hrp
      · exact h3
    have h2' : (r : ℤ) ∣ cof p y z := by rw [hcof]; exact dvd_mul_of_dvd_right h2 _
    have := Fact.mk hr
    have e1 : ((y : ZMod r) + z) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (y + z) r).mpr h1'
      simpa using this
    have e2 : cof p (y : ZMod r) (z : ZMod r) = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (cof p y z) r).mpr h2'
      have hc' := cof_map (Int.castRingHom (ZMod r)) p y z
      simp only [eq_intCast] at hc'
      rw [← hc']; exact h0
    rw [cof_of_add_eq_zero e1] at e2
    rcases mul_eq_zero.mp e2 with e3 | e3
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp e3))
    · have ey : (y : ZMod r) = 0 :=
        (pow_eq_zero_iff (n := p - 1) (by have := hp.two_le; omega)).mp e3
      have ez : (z : ZMod r) = 0 := by rw [ey, zero_add] at e1; exact e1
      obtain ⟨u, v, huv⟩ := hyz
      have := congrArg (Int.cast : ℤ → ZMod r) huv
      simp [ey, ez] at this
  obtain ⟨A, hA⟩ := eq_pow_of_mul_eq_pow_left hcop hodd hmul'
  obtain ⟨α, hα⟩ := eq_pow_of_mul_eq_pow_right hcop hodd hmul'
  have hpA : (p : ℤ) ∣ A := prime_dvd_of_dvd_pow hp (by rw [← hA]; exact dvd_mul_right _ _)
  obtain ⟨a, rfl⟩ := hpA
  have hpp : (p : ℤ) ^ p = p * (p : ℤ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
  have hsum : y + z = (p : ℤ) ^ (p - 1) * a ^ p := by
    have h3 : (p : ℤ) * (y + z) = p * ((p : ℤ) ^ (p - 1) * a ^ p) := by
      rw [hA, mul_pow, hpp]; ring
    exact mul_left_cancel₀ hpZ.ne_zero h3
  refine ⟨a, α, hsum, by rw [hcof, hα], ?_, ?_⟩
  · intro hd
    exact hpc (by rw [hα]; exact dvd_pow hd hp0)
  · have h4 : w ^ p = ((p : ℤ) * a * α) ^ p := by
      rw [← hmul', hA, hα]; ring
    exact hodd.strictMono_pow.injective h4

/-- From `x^p + y^p = z^p` with `x, y` coprime: `z` is coprime to `x` and to `y`. -/
lemma coprime_of_sol {p : ℕ} (hp0 : 0 < p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ p + y ^ p = z ^ p) : IsCoprime z x ∧ IsCoprime z y := by
  have hxz : IsCoprime x z := by
    have h1 : IsCoprime (x ^ p) (y ^ p + x ^ p * 1) :=
      (hxy.pow (m := p) (n := p)).add_mul_left_right 1
    have h2 : y ^ p + x ^ p * 1 = z ^ p := by linarith
    rw [h2] at h1
    exact (IsCoprime.pow_iff hp0 hp0).mp h1
  have hyz : IsCoprime y z := by
    have h1 : IsCoprime (y ^ p) (x ^ p + y ^ p * 1) :=
      (hxy.symm.pow (m := p) (n := p)).add_mul_left_right 1
    have h2 : x ^ p + y ^ p * 1 = z ^ p := by linarith
    rw [h2] at h1
    exact (IsCoprime.pow_iff hp0 hp0).mp h1
  exact ⟨hxz.symm, hyz.symm⟩

/-- **In the second case `p²` divides `z`.**  If `x^p + y^p = z^p` with `x, y` coprime and
`p ∣ z`, then `p² ∣ z`. -/
theorem sq_dvd_of_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ p + y ^ p = z ^ p) (hz : (p : ℤ) ∣ z) : (p : ℤ) ^ 2 ∣ z := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨hzx, hzy⟩ := coprime_of_sol hp.pos hxy h
  -- p divides neither x nor y
  have hnx : ¬ (p : ℤ) ∣ x := fun hd => hpZ.not_dvd_one (by
    obtain ⟨u, v, huv⟩ := hzx
    exact huv ▸ dvd_add (dvd_mul_of_dvd_right hz u) (dvd_mul_of_dvd_right hd v))
  have hny : ¬ (p : ℤ) ∣ y := fun hd => hpZ.not_dvd_one (by
    obtain ⟨u, v, huv⟩ := hzy
    exact huv ▸ dvd_add (dvd_mul_of_dvd_right hz u) (dvd_mul_of_dvd_right hd v))
  -- x + y = p^(p-1) a^p
  obtain ⟨a, α, hsum, -, -, -⟩ := abel_second_case hp hodd hxy h hz
  -- z - y = b^p and z - x = c^p
  obtain ⟨b, -, hb, -⟩ := exists_pow_of_add_pow hp hodd (y := z) (z := -y) (w := x)
    (hzy.neg_right) (by rw [hodd.neg_pow]; linear_combination -h) hnx
  obtain ⟨c, -, hc, -⟩ := exists_pow_of_add_pow hp hodd (y := z) (z := -x) (w := y)
    (hzx.neg_right) (by rw [hodd.neg_pow]; linear_combination -h) hny
  -- p ∣ b^p + c^p, hence p ∣ b + c, hence p² ∣ b^p + c^p
  have hxy' : (p : ℤ) ∣ x + y := by
    rw [hsum]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hbc : b ^ p + c ^ p = 2 * z - (x + y) := by rw [← hb, ← hc]; ring
  have h1 : (p : ℤ) ∣ b ^ p + c ^ p := by
    rw [hbc]; exact dvd_sub (dvd_mul_of_dvd_right hz 2) hxy'
  have h2 : (p : ℤ) ∣ b + c := dvd_add_of_dvd_pow_add hp h1
  have h3 : (p : ℤ) ∣ cof p b c := by
    obtain ⟨e, he⟩ := cof_sub_dvd hp hodd h2
    have : cof p b c = p * (b ^ (p - 1) + p * e) := by linear_combination he
    rw [this]; exact dvd_mul_right _ _
  have h4 : (p : ℤ) ^ 2 ∣ b ^ p + c ^ p := by
    rw [← cof_mul hodd, pow_two]; exact mul_dvd_mul h3 h2
  have h5 : (p : ℤ) ^ 2 ∣ x + y := by
    rw [hsum]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h6 : (p : ℤ) ^ 2 ∣ 2 * z := by
    have : 2 * z = (b ^ p + c ^ p) + (x + y) := by rw [hbc]; ring
    rw [this]; exact dvd_add h4 h5
  -- remove the factor 2
  obtain ⟨z', rfl⟩ := hz
  have h7 : (p : ℤ) ∣ 2 * z' := by
    have h8 : (p : ℤ) * p ∣ p * (2 * z') := by
      have : (p : ℤ) * (2 * z') = 2 * (p * z') := by ring
      rw [this, ← pow_two]; exact h6
    exact (mul_dvd_mul_iff_left hpZ.ne_zero).mp h8
  have h9 : (p : ℤ) ∣ z' := by
    rcases hpZ.dvd_or_dvd h7 with h | h
    · exfalso
      have hle := Int.le_of_dvd (by norm_num) h
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      omega
    · exact h
  rw [pow_two]
  exact mul_dvd_mul_left _ h9

/-- **In the second case `p^(2p-1)` divides `x + y`.** -/
theorem pow_dvd_add_of_dvd {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ p + y ^ p = z ^ p) (hz : (p : ℤ) ∣ z) : (p : ℤ) ^ (2 * p - 1) ∣ x + y := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a, α, hsum, -, hα, hw⟩ := abel_second_case hp hodd hxy h hz
  have h2 := sq_dvd_of_dvd hp hodd hxy h hz
  have ha : (p : ℤ) ∣ a := by
    rw [hw, pow_two, mul_assoc] at h2
    have h3 : (p : ℤ) ∣ a * α := (mul_dvd_mul_iff_left hpZ.ne_zero).mp h2
    exact (hpZ.dvd_or_dvd h3).resolve_right hα
  have he : 2 * p - 1 = (p - 1) + p := by have := hp.one_le; omega
  rw [hsum, he, pow_add]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ha p)

/-- **Prime factors of the cofactor** (Euler).  If `y, z` are coprime and the prime `r` divides
`(y^p + z^p)/(y + z)`, then `r = p` or `r ≡ 1 (mod p)`. -/
theorem prime_dvd_cof {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : r.Prime) {y z : ℤ}
    (hyz : IsCoprime y z) (h : (r : ℤ) ∣ cof p y z) : r = p ∨ p ∣ r - 1 := by
  have := Fact.mk hr
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have e0 : cof p (y : ZMod r) (z : ZMod r) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (cof p y z) r).mpr h
    have hc := cof_map (Int.castRingHom (ZMod r)) p y z
    simp only [eq_intCast] at hc
    rw [← hc]; exact h0
  have e1 : (y : ZMod r) ^ p + (z : ZMod r) ^ p = 0 := by
    rw [← cof_mul hodd, e0, zero_mul]
  have hy : (y : ZMod r) ≠ 0 := by
    intro hy0
    have hz0 : (z : ZMod r) = 0 := by
      rw [hy0, zero_pow hp.ne_zero, zero_add] at e1
      exact pow_eq_zero_iff hp.ne_zero |>.mp e1
    exact cast_ne_zero_of_isCoprime hyz hy0 hz0
  have hz : (z : ZMod r) ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow hp.ne_zero, add_zero] at e1
    exact hy (pow_eq_zero_iff hp.ne_zero |>.mp e1)
  by_cases hdvd : p ∣ r - 1
  · exact Or.inr hdvd
  left
  set t : ZMod r := -(z : ZMod r) / y with ht
  have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz) hy
  have htp : t ^ p = 1 := by
    rw [ht, div_pow, hodd.neg_pow, div_eq_one_iff_eq (pow_ne_zero _ hy)]
    linear_combination -e1
  have htr : t ^ (r - 1) = 1 := zmod_pow_pred r ht0
  have hcop : Nat.Coprime p (r - 1) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd
  have h1 := pow_gcd_one t p (r - 1) htp htr
  rw [Nat.Coprime.gcd_eq_one hcop, pow_one] at h1
  have hsum : (y : ZMod r) + z = 0 := by
    have h2 : -(z : ZMod r) = y := (div_eq_one_iff_eq hy).mp h1
    linear_combination -h2
  rw [cof_of_add_eq_zero hsum] at e0
  rcases mul_eq_zero.mp e0 with e3 | e3
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff p r).mp e3)
  · exact absurd (pow_eq_zero_iff hp1 |>.mp e3) hy

end FLTElem
