import FltLean.Main.CaseII

/-!
# Congruences modulo `p²` that every solution must satisfy, for every odd prime `p`

Integers only.  Let `p` be an odd prime and `x^p + y^p = z^p` with `x, y` coprime.  Then, in both
cases and with no bound on `p`:

* `p² ∣ x + y − z`;
* `x^p ≡ x`, `y^p ≡ y`, `z^p ≡ z (mod p²)`;
* so each of `x, y, z` that is not divisible by `p` satisfies `v^(p−1) ≡ 1 (mod p²)`.

The proof: if `p ∤ w` and `y^p + z^p = w^p`, then `y + z = a^p` and the cofactor is `α^p`
(Abel's formulas).  The cofactor times `y + z` is `≡ y + z (mod p)` by Fermat's little theorem,
so `α ≡ 1 (mod p)`, so `w = a·α ≡ a (mod p)`, so `w^p ≡ a^p = y + z (mod p²)`.  Adding the three
such congruences gives `2(x + y − z) ≡ 0`.  In the second case use `p² ∣ z` and `p² ∣ x + y`.

None of this proves either case.  It says what a solution would have to look like.
-/

namespace FLTElem

/-- `u ≡ v (mod p)` implies `u^p ≡ v^p (mod p²)`. -/
lemma sq_dvd_pow_sub_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v : ℤ}
    (h : (p : ℤ) ∣ u - v) : (p : ℤ) ^ 2 ∣ u ^ p - v ^ p := by
  have h1 := cof_mul hodd u (-v)
  rw [hodd.neg_pow] at h1
  have h2 := cof_sub_dvd hp hodd (y := u) (z := -v) (by rwa [← sub_eq_add_neg])
  have h3 : (p : ℤ) ∣ cof p u (-v) := by
    have h4 : (p : ℤ) ∣ cof p u (-v) - p * u ^ (p - 1) :=
      dvd_trans (dvd_pow_self _ two_ne_zero) h2
    have h5 := dvd_add h4 (dvd_mul_right (p : ℤ) (u ^ (p - 1)))
    rwa [sub_add_cancel] at h5
  have e : u ^ p - v ^ p = cof p u (-v) * (u - v) := by
    rw [sub_eq_add_neg u v, h1]; ring
  rw [e, sq]
  exact mul_dvd_mul h3 h

/-- **Key step.**  If `y, z` are coprime, `y^p + z^p = w^p` and `p ∤ w`, then
`w^p ≡ y + z (mod p²)`. -/
theorem sq_dvd_pow_sub_add {p : ℕ} (hp : p.Prime) (hodd : Odd p) {y z w : ℤ}
    (hyz : IsCoprime y z) (h : y ^ p + z ^ p = w ^ p) (hw : ¬ (p : ℤ) ∣ w) :
    (p : ℤ) ^ 2 ∣ w ^ p - (y + z) := by
  have := Fact.mk hp
  obtain ⟨a, α, hsum, hcof⟩ := exists_pow_of_add_pow hp hodd hyz h hw
  have hmul := cof_mul hodd y z
  have hwa : w = α * a := by
    apply hodd.strictMono_pow.injective
    show w ^ p = (α * a) ^ p
    rw [mul_pow, ← hcof, ← hsum, hmul, h]
  have hne : ((y + z : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have h2 : (p : ℤ) ∣ w ^ p := by
      rw [← h, ← hmul]
      exact Dvd.dvd.mul_left h1 _
    exact hw ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h2)
  have hα : ((α : ℤ) : ZMod p) = 1 := by
    have h1 : ((cof p y z * (y + z) : ℤ) : ZMod p) = ((y ^ p + z ^ p : ℤ) : ZMod p) := by
      rw [hmul]
    rw [hcof] at h1
    push_cast at h1
    simp only [zmod_pow_prime] at h1
    have hne' : (y : ZMod p) + (z : ZMod p) ≠ 0 := by
      intro h0
      apply hne
      push_cast
      exact h0
    exact mul_right_cancel₀ hne' (by rw [h1, one_mul])
  have hdiv : (p : ℤ) ∣ w - a := by
    have h1 : (p : ℤ) ∣ α - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hα, sub_self]
    have e : w - a = (α - 1) * a := by rw [hwa]; ring
    rw [e]
    exact Dvd.dvd.mul_right h1 a
  have h9 := sq_dvd_pow_sub_pow hp hodd hdiv
  rwa [← hsum] at h9

/-- **Every solution, both cases, every odd prime `p`.**  If `x^p + y^p = z^p` with `x, y`
coprime, then `p² ∣ x + y − z` and `x^p ≡ x`, `y^p ≡ y`, `z^p ≡ z (mod p²)`. -/
theorem sq_dvd_pow_sub_self {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hxy : IsCoprime x y) (h : x ^ p + y ^ p = z ^ p) :
    (p : ℤ) ^ 2 ∣ x + y - z ∧ (p : ℤ) ^ 2 ∣ x ^ p - x ∧ (p : ℤ) ^ 2 ∣ y ^ p - y ∧
      (p : ℤ) ^ 2 ∣ z ^ p - z := by
  obtain ⟨hzx, hzy⟩ := coprime_of_sol hp.pos hxy h
  have h2p : 2 ≤ 2 * p - 1 := by have := hp.two_le; omega
  have ex : z ^ p + (-y) ^ p = x ^ p := by rw [hodd.neg_pow]; linarith
  have ey : z ^ p + (-x) ^ p = y ^ p := by rw [hodd.neg_pow]; linarith
  have hX : ¬ (p : ℤ) ∣ x → (p : ℤ) ^ 2 ∣ x ^ p - (z + -y) :=
    fun hx => sq_dvd_pow_sub_add hp hodd hzy.neg_right ex hx
  have hY : ¬ (p : ℤ) ∣ y → (p : ℤ) ^ 2 ∣ y ^ p - (z + -x) :=
    fun hy => sq_dvd_pow_sub_add hp hodd hzx.neg_right ey hy
  have hZ : ¬ (p : ℤ) ∣ z → (p : ℤ) ^ 2 ∣ z ^ p - (x + y) :=
    fun hz => sq_dvd_pow_sub_add hp hodd hxy h hz
  have hx2 : (p : ℤ) ∣ x → (p : ℤ) ^ 2 ∣ x ∧ (p : ℤ) ^ 2 ∣ z + -y := fun hx =>
    ⟨sq_dvd_of_dvd hp hodd hzy.neg_right ex hx,
      dvd_trans (pow_dvd_pow _ h2p) (pow_dvd_add_of_dvd hp hodd hzy.neg_right ex hx)⟩
  have hy2 : (p : ℤ) ∣ y → (p : ℤ) ^ 2 ∣ y ∧ (p : ℤ) ^ 2 ∣ z + -x := fun hy =>
    ⟨sq_dvd_of_dvd hp hodd hzx.neg_right ey hy,
      dvd_trans (pow_dvd_pow _ h2p) (pow_dvd_add_of_dvd hp hodd hzx.neg_right ey hy)⟩
  have hz2 : (p : ℤ) ∣ z → (p : ℤ) ^ 2 ∣ z ∧ (p : ℤ) ^ 2 ∣ x + y := fun hz =>
    ⟨sq_dvd_of_dvd hp hodd hxy h hz,
      dvd_trans (pow_dvd_pow _ h2p) (pow_dvd_add_of_dvd hp hodd hxy h hz)⟩
  have hS : (p : ℤ) ^ 2 ∣ x + y - z := by
    by_cases hx : (p : ℤ) ∣ x
    · obtain ⟨h1, h2⟩ := hx2 hx
      have e : x + y - z = x - (z + -y) := by ring
      rw [e]
      exact dvd_sub h1 h2
    by_cases hy : (p : ℤ) ∣ y
    · obtain ⟨h1, h2⟩ := hy2 hy
      have e : x + y - z = y - (z + -x) := by ring
      rw [e]
      exact dvd_sub h1 h2
    by_cases hz : (p : ℤ) ∣ z
    · obtain ⟨h1, h2⟩ := hz2 hz
      exact dvd_sub h2 h1
    · have h1 := hX hx
      have h2 := hY hy
      have h3 := hZ hz
      have h4 : (p : ℤ) ^ 2 ∣ (x + y - z) * 2 := by
        have e : (x + y - z) * 2 =
            (x ^ p - (z + -y)) + (y ^ p - (z + -x)) - (z ^ p - (x + y)) := by
          linear_combination (-1 : ℤ) * h
        rw [e]
        exact dvd_sub (dvd_add h1 h2) h3
      have hc : IsCoprime ((p : ℤ) ^ 2) 2 := by
        have h5 : IsCoprime ((p : ℕ) : ℤ) ((2 : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd).symm
        exact_mod_cast h5.pow_left
      exact hc.dvd_of_dvd_mul_right h4
  refine ⟨hS, ?_, ?_, ?_⟩
  · by_cases hx : (p : ℤ) ∣ x
    · exact dvd_sub (dvd_trans (hx2 hx).1 (dvd_pow_self x hp.ne_zero)) (hx2 hx).1
    · have e : x ^ p - x = (x ^ p - (z + -y)) - (x + y - z) := by ring
      rw [e]
      exact dvd_sub (hX hx) hS
  · by_cases hy : (p : ℤ) ∣ y
    · exact dvd_sub (dvd_trans (hy2 hy).1 (dvd_pow_self y hp.ne_zero)) (hy2 hy).1
    · have e : y ^ p - y = (y ^ p - (z + -x)) - (x + y - z) := by ring
      rw [e]
      exact dvd_sub (hY hy) hS
  · by_cases hz : (p : ℤ) ∣ z
    · exact dvd_sub (dvd_trans (hz2 hz).1 (dvd_pow_self z hp.ne_zero)) (hz2 hz).1
    · have e : z ^ p - z = (z ^ p - (x + y)) + (x + y - z) := by ring
      rw [e]
      exact dvd_add (hZ hz) hS

/-- If `p ∤ v` and `v^p ≡ v (mod p²)` then `v^(p−1) ≡ 1 (mod p²)`. -/
lemma sq_dvd_pow_pred_sub_one {p : ℕ} (hp : p.Prime) {v : ℤ} (hv : ¬ (p : ℤ) ∣ v)
    (h : (p : ℤ) ^ 2 ∣ v ^ p - v) : (p : ℤ) ^ 2 ∣ v ^ (p - 1) - 1 := by
  have e1 : v ^ p = v ^ (p - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  have e : v ^ p - v = (v ^ (p - 1) - 1) * v := by rw [e1]; ring
  rw [e] at h
  have hc : IsCoprime ((p : ℤ) ^ 2) v := by
    by_contra hc
    obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hc
    have h3 : (r : ℤ) ∣ (p : ℤ) := prime_dvd_of_dvd_pow hr h1
    have h4 : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (Int.natCast_dvd_natCast.mp h3)
    exact hv (h4 ▸ h2)
  exact hc.dvd_of_dvd_mul_right h

/-- **The numbers of a solution are Wieferich bases.**  If `x^p + y^p = z^p` with `x, y` coprime,
then each of `x, y, z` not divisible by `p` satisfies `v^(p−1) ≡ 1 (mod p²)`. -/
theorem fermat_quotient_of_solution {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hxy : IsCoprime x y) (h : x ^ p + y ^ p = z ^ p) :
    (¬ (p : ℤ) ∣ x → (p : ℤ) ^ 2 ∣ x ^ (p - 1) - 1) ∧
      (¬ (p : ℤ) ∣ y → (p : ℤ) ^ 2 ∣ y ^ (p - 1) - 1) ∧
      (¬ (p : ℤ) ∣ z → (p : ℤ) ^ 2 ∣ z ^ (p - 1) - 1) := by
  obtain ⟨-, h1, h2, h3⟩ := sq_dvd_pow_sub_self hp hodd hxy h
  exact ⟨fun hx => sq_dvd_pow_pred_sub_one hp hx h1, fun hy => sq_dvd_pow_pred_sub_one hp hy h2,
    fun hz => sq_dvd_pow_pred_sub_one hp hz h3⟩

/-- In `xⁿ + yⁿ = zⁿ` with `n ≥ 2` and `x, y > 0`: `z < x + y`, `x < z`, `y < z`. -/
lemma lt_add_of_add_pow {n : ℕ} (hn : 2 ≤ n) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ n + y ^ n = z ^ n) : z < x + y ∧ x < z ∧ y < z := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m ≠ 0 := by omega
    have a1 : x ^ m < (x + y) ^ m := Nat.pow_lt_pow_left (by omega) hm
    have a2 : y ^ m < (x + y) ^ m := Nat.pow_lt_pow_left (by omega) hm
    have h1 : z ^ (m + 1) < (x + y) ^ (m + 1) := by
      rw [← h, pow_succ, pow_succ, pow_succ]
      nlinarith [a1, a2, hx, hy]
    exact (Nat.pow_lt_pow_iff_left hn0).mp h1
  · apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < y ^ n := Nat.pow_pos hy
    omega
  · apply (Nat.pow_lt_pow_iff_left hn0).mp
    have : 0 < x ^ n := Nat.pow_pos hx
    omega

/-- **Size.**  In a solution `x^p + y^p = z^p` in positive coprime numbers, both `x` and `y`
exceed `p²`. -/
theorem sq_lt_of_solution {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) : p ^ 2 < x ∧ p ^ 2 < y := by
  obtain ⟨h1, h2, h3⟩ := lt_add_of_add_pow hp.two_le hx hy h
  have hZ : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast h
  obtain ⟨hS, -⟩ := sq_dvd_pow_sub_self hp hodd (Nat.isCoprime_iff_coprime.mpr hc) hZ
  have hpos : (0 : ℤ) < (x : ℤ) + y - z := by
    have : (z : ℤ) < (x : ℤ) + y := by exact_mod_cast h1
    linarith
  have hle : (p : ℤ) ^ 2 ≤ (x : ℤ) + y - z := Int.le_of_dvd hpos hS
  have h2' : (x : ℤ) < z := by exact_mod_cast h2
  have h3' : (y : ℤ) < z := by exact_mod_cast h3
  constructor
  · have : (p : ℤ) ^ 2 < x := by linarith
    exact_mod_cast this
  · have : (p : ℤ) ^ 2 < y := by linarith
    exact_mod_cast this

end FLTElem
