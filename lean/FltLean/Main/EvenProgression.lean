import FltLean.Main.Four
import FltLean.Main.QuadRec

/-!
# Even exponents `2p`: a solution gives three `p`-th powers in arithmetic progression

Integers only.  Let `p` be an odd prime and `x^(2p) + y^(2p) = z^(2p)` with `x, y, z > 0`,
`x, y` coprime and `x` even.  Then there are integers `a, b, c, e` with `c, e > 0` and

  `a^p + b^p = 2·c^p`,   `a^p − b^p = (2e)^p`,   `x = 2·e·c`,   `y = ±a·b`,   `p ∣ e·c`.

So `b^p, c^p, a^p` are three different `p`-th powers in arithmetic progression (common difference
`2^(p−1)·e^p`), and at the same time `b^p + (2e)^p = a^p` is a solution of Fermat's equation for
the exponent `p`.

Proof: `(x^p, y^p, z^p)` is a Pythagorean triple, so `x^p = 2mn`, `y^p = m² − n²`; the coprime
factors `m − n`, `m + n` of `y^p` are `p`-th powers, and so are the coprime factors of `x^p`.
`p ∣ e·c` is Terjanian's theorem.

This does not prove FLT for the exponent `2p`.  It names what is missing: the statement that
`a^p + b^p = 2c^p` forces `a = b` or `c = 0` (Dénes's conjecture; proved by Darmon and Merel with
modular forms, not elementarily).
-/

namespace FLTElem

open Four (triple eq_of_sq_eq_pos)
open Three (not_coprime_even)

lemma pos_of_odd_pow_pos {p : ℕ} (hodd : Odd p) {a : ℤ} (h : 0 < a ^ p) : 0 < a := by
  by_contra hle
  have h1 : a ≤ 0 := not_lt.mp hle
  have h2 : a ^ p ≤ 0 ^ p := hodd.strictMono_pow.monotone h1
  have hp0 : p ≠ 0 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rw [zero_pow hp0] at h2
  linarith

lemma isCoprime_two_of_odd {w : ℤ} (h : Odd w) : IsCoprime w 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨1, -k, by rw [hk]; ring⟩

/-- **Even exponent `2p`: three `p`-th powers in arithmetic progression.** -/
theorem even_exponent_progression {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ∃ a b c e : ℤ, 0 < c ∧ 0 < e ∧ a ^ p + b ^ p = 2 * c ^ p ∧ a ^ p - b ^ p = (2 * e) ^ p ∧
      x = 2 * e * c ∧ (y = a * b ∨ y = -(a * b)) ∧ (p : ℤ) ∣ e * c := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hyo : Odd y := by
    by_contra hne
    exact not_coprime_even hxe (Int.not_odd_iff_even.mp hne) hxy
  have hsq : (y ^ p) ^ 2 + (x ^ p) ^ 2 = (z ^ p) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm p 2]
    linarith
  have hcop : IsCoprime (y ^ p) (x ^ p) := hxy.symm.pow (m := p) (n := p)
  have hxp0 : x ^ p ≠ 0 := pow_ne_zero p hx.ne'
  obtain ⟨m, n, hm, hn, hmn, -, hymn, hxmn⟩ :=
    triple hcop hyo.pow (hxe.pow_of_ne_zero hp0) hxp0 (pow_pos hz p) hsq
  have hx2 : x ^ p = 2 * m * n :=
    eq_of_sq_eq_pos (pow_pos hx p) (mul_pos (mul_pos two_pos hm) hn) hxmn
  have hprod : (m - n) * (m + n) = y ^ p := by rw [hymn]; ring
  have hdo : Odd (m - n) := by
    have h1 : Odd ((m - n) * (m + n)) := by rw [hprod]; exact hyo.pow
    exact (Int.odd_mul.mp h1).1
  have hcm : IsCoprime (m - n) m := by
    have h1 := (hmn.symm.neg_left).add_mul_left_left 1
    have e : -n + m * 1 = m - n := by ring
    rwa [e] at h1
  have hcs : IsCoprime (m - n) (m + n) := by
    have h1 := ((isCoprime_two_of_odd hdo).mul_right hcm).add_mul_left_right (-1)
    have e : 2 * m + (m - n) * (-1) = m + n := by ring
    rwa [e] at h1
  obtain ⟨t, ht⟩ := eq_pow_of_mul_eq_pow_left hcs hodd hprod
  obtain ⟨r, hr⟩ := eq_pow_of_mul_eq_pow_right hcs hodd hprod
  have hyrt : y = r * t := by
    apply hodd.strictMono_pow.injective
    show y ^ p = (r * t) ^ p
    rw [mul_pow, ← hr, ← ht, ← hprod]
    ring
  have hpx : (p : ℤ) ∣ x := by
    rcases terjanian hp hodd h with h1 | h1
    · exact dvd_trans (by push_cast; exact Dvd.intro_left _ rfl) h1
    · exfalso
      have h2 : (2 : ℤ) ∣ y := dvd_trans (by push_cast; exact Dvd.intro _ rfl) h1
      exact (Int.not_even_iff_odd.mpr hyo) (even_iff_two_dvd.mpr h2)
  have hp2 : IsCoprime (p : ℤ) 2 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd).symm :
      IsCoprime ((p : ℕ) : ℤ) ((2 : ℕ) : ℤ))
  -- the common tail: from coprime `u·(2v) = x^p` get `u = c^p`, `2v = (2e)^p`, `x = 2ec`
  have tail : ∀ u v : ℤ, 0 < u → 0 < v → IsCoprime u (2 * v) → u * (2 * v) = x ^ p →
      ∃ c e : ℤ, 0 < c ∧ 0 < e ∧ u = c ^ p ∧ 2 * v = (2 * e) ^ p ∧ x = 2 * e * c ∧
        (p : ℤ) ∣ e * c := by
    intro u v hu hv huv hprod2
    obtain ⟨c, hc⟩ := eq_pow_of_mul_eq_pow_left huv hodd hprod2
    obtain ⟨f, hf⟩ := eq_pow_of_mul_eq_pow_right huv hodd hprod2
    have hfe : Even f := by
      by_contra hne'
      have hfo : Odd f := Int.not_even_iff_odd.mp hne'
      have h1 : Odd (2 * v) := by rw [hf]; exact hfo.pow
      exact (Int.not_even_iff_odd.mpr h1) (even_two_mul v)
    obtain ⟨e, he⟩ := hfe
    have he2 : f = 2 * e := by rw [he]; ring
    rw [he2] at hf
    have hcpos : 0 < c := pos_of_odd_pow_pos hodd (by rw [← hc]; exact hu)
    have hepos : 0 < e := by
      have h1 : 0 < 2 * e := pos_of_odd_pow_pos hodd (by rw [← hf]; linarith)
      linarith
    have hxe' : x = 2 * e * c := by
      apply hodd.strictMono_pow.injective
      show x ^ p = (2 * e * c) ^ p
      rw [mul_pow, ← hf, ← hc, ← hprod2]
      ring
    refine ⟨c, e, hcpos, hepos, hc, hf, hxe', ?_⟩
    rw [hxe', mul_assoc] at hpx
    exact hp2.dvd_of_dvd_mul_left hpx
  rcases Int.even_or_odd n with hne | hno
  · -- `n` even, `m` odd
    have hmo : Odd m := by
      have e : m = (m - n) + n := by ring
      rw [e]
      exact hdo.add_even hne
    obtain ⟨c, e, hcpos, hepos, hc, hf, hxe', hdiv⟩ :=
      tail m n hm hn ((isCoprime_two_of_odd hmo).mul_right hmn) (by rw [hx2]; ring)
    refine ⟨r, t, c, e, hcpos, hepos, ?_, ?_, hxe', Or.inl hyrt, hdiv⟩
    · rw [← hr, ← ht, ← hc]; ring
    · rw [← hr, ← ht, ← hf]; ring
  · -- `n` odd, `m` even
    obtain ⟨c, e, hcpos, hepos, hc, hf, hxe', hdiv⟩ :=
      tail n m hn hm ((isCoprime_two_of_odd hno).mul_right hmn.symm) (by rw [hx2]; ring)
    refine ⟨r, -t, c, e, hcpos, hepos, ?_, ?_, hxe', Or.inr ?_, hdiv⟩
    · rw [hodd.neg_pow, ← hr, ← ht, ← hc]; ring
    · rw [hodd.neg_pow, ← hr, ← ht, ← hf]; ring
    · rw [hyrt]; ring

/-- Dénes's statement for the exponent `p`: `a^p + b^p = 2c^p` only when `a = b` or `c = 0`. -/
def Denes (p : ℕ) : Prop := ∀ a b c : ℤ, a ^ p + b ^ p = 2 * c ^ p → a = b ∨ c = 0

/-- If Dénes's statement holds for the odd prime `p`, the exponent `2p` has no solution in
positive coprime integers with `x` even. -/
theorem no_solution_of_denes {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hD : Denes p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x) :
    x ^ (2 * p) + y ^ (2 * p) ≠ z ^ (2 * p) := by
  intro h
  obtain ⟨a, b, c, e, hc, he, h1, h2, -⟩ := even_exponent_progression hp hodd hx hy hz hxy hxe h
  rcases hD a b c h1 with hab | hc0
  · rw [hab, sub_self] at h2
    have h3 : 0 < (2 * e) ^ p := pow_pos (by linarith) p
    linarith
  · linarith

end FLTElem
