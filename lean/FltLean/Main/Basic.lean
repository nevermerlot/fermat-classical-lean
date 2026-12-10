import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Hand proofs of the basic integer facts used by the main track

These replace library lemmas whose Mathlib proofs pass through ideal theory or finite-field
theory, so that the main-track theorems depend only on integer arithmetic.

* `exists_prime_dvd_of_not_coprime` : two integers that are not coprime share a prime factor.
* `prime_dvd_of_dvd_pow`            : a prime dividing a power divides the base.
* `eq_pow_of_mul_eq_pow_left/right` : coprime factors of an odd power are themselves powers.
* `zmod_pow_prime`, `zmod_pow_pred` : Fermat's little theorem, by the binomial theorem.
-/

namespace FLTElem

lemma exists_prime_dvd_of_not_coprime {a b : ℤ} (h : ¬ IsCoprime a b) :
    ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ a ∧ (r : ℤ) ∣ b := by
  have hg : Int.gcd a b ≠ 1 := by
    intro hg
    apply h
    have := Int.gcd_eq_gcd_ab a b
    rw [hg] at this
    exact ⟨Int.gcdA a b, Int.gcdB a b, by push_cast at this; linarith⟩
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg
  exact ⟨r, hr, (Int.natCast_dvd_natCast.mpr hrg).trans (Int.gcd_dvd_left _ _),
    (Int.natCast_dvd_natCast.mpr hrg).trans (Int.gcd_dvd_right _ _)⟩

lemma prime_dvd_of_dvd_pow {r : ℕ} (hr : r.Prime) {n : ℤ} {k : ℕ} (h : (r : ℤ) ∣ n ^ k) :
    (r : ℤ) ∣ n := by
  rw [Int.natCast_dvd] at *
  rw [Int.natAbs_pow] at h
  exact hr.dvd_of_dvd_pow h

/-- If `a * b = c ^ k` with `a, b` coprime and `k` odd, then `a` is a `k`-th power. -/
theorem eq_pow_of_mul_eq_pow_left {a b c : ℤ} {k : ℕ} (hab : IsCoprime a b) (hk : Odd k)
    (h : a * b = c ^ k) : ∃ d : ℤ, a = d ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    obtain ⟨i, rfl⟩ := hk
    exact ⟨2 * i, rfl⟩
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha]; simp⟩
  -- `g = gcd(a, c)`, `a = g a'`, `c = g c'`
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd a c : ℤ) := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by
    rw [hg]
    intro h0
    have : Int.gcd a c = 0 := by exact_mod_cast h0
    exact ha (Int.gcd_eq_zero_iff.mp this).1
  obtain ⟨a', ha'⟩ : g ∣ a := by rw [hg]; exact Int.gcd_dvd_left _ _
  obtain ⟨c', hc'⟩ : g ∣ c := by rw [hg]; exact Int.gcd_dvd_right _ _
  have hcop : IsCoprime a' c' := by
    obtain ⟨x, y, hb⟩ : ∃ x y : ℤ, g = a * x + c * y :=
      ⟨_, _, by rw [hg]; exact Int.gcd_eq_gcd_ab a c⟩
    refine ⟨x, y, ?_⟩
    apply mul_left_cancel₀ hg0
    rw [ha', hc'] at hb
    linear_combination -hb
  have h1 : a' * b = g ^ j * c' ^ (j + 1) := by
    apply mul_left_cancel₀ hg0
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
  have habs : a'.natAbs = (g ^ j).natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr d1) (Int.natAbs_dvd_natAbs.mpr d2)
  rcases Int.natAbs_eq_natAbs_iff.mp habs with e | e
  · exact ⟨g, by rw [ha', e]; ring⟩
  · refine ⟨-g, ?_⟩
    have : Odd (j + 1) := hk
    rw [ha', e, this.neg_pow]
    ring

theorem eq_pow_of_mul_eq_pow_right {a b c : ℤ} {k : ℕ} (hab : IsCoprime a b) (hk : Odd k)
    (h : a * b = c ^ k) : ∃ d : ℤ, b = d ^ k :=
  eq_pow_of_mul_eq_pow_left hab.symm hk (by rw [mul_comm]; exact h)

/-! ### Fermat's little theorem, by the binomial theorem -/

/-- `a ^ q = a` in `ZMod q` for `q` prime: induction on `a`, using `(x + 1)^q = x^q + 1`. -/
theorem zmod_pow_prime (q : ℕ) [Fact q.Prime] (a : ZMod q) : a ^ q = a := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  induction n with
  | zero => simp [(Fact.out : q.Prime).ne_zero]
  | succ n ih => push_cast; rw [add_pow_char, ih, one_pow]

/-- **Fermat's little theorem**: `a ^ (q - 1) = 1` in `ZMod q` for `a ≠ 0`. -/
theorem zmod_pow_pred (q : ℕ) [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0) : a ^ (q - 1) = 1 := by
  have h := zmod_pow_prime q a
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (Fact.out : q.Prime).one_le
  apply mul_right_cancel₀ ha
  rw [← pow_succ, hq, h, one_mul]

end FLTElem
