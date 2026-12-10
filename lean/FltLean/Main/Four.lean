import FltLean.Main.Seven

/-!
# Fermat's own descent: `x⁴ + y⁴ = z²` has no solution in nonzero integers

In-project proof (integers only), so that the whole ladder of exponents 3 to 10 depends on no
outside proof.  Two uses of the parametrisation of primitive Pythagorean triples.
-/

namespace FLTElem.Four

open FLTElem.Three (not_coprime_even)
open FLTElem.Seven (odd8 even8 pow_of_mul_pos pos_of_mul_add not_coprime_of_prime_dvd
  odd_not_two_dvd)

/-- Primitive Pythagorean triples: `A` odd, `B` even and nonzero, `A² + B² = c²`, `c > 0`. -/
lemma triple {A B c : ℤ} (hcop : IsCoprime A B) (hA : Odd A) (hB : Even B) (hB0 : B ≠ 0)
    (hc : 0 < c) (h : A ^ 2 + B ^ 2 = c ^ 2) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ IsCoprime m n ∧ c = m ^ 2 + n ^ 2 ∧ A = m ^ 2 - n ^ 2 ∧
      B ^ 2 = (2 * m * n) ^ 2 := by
  have hcodd : Odd c := by
    have h1 : Odd (c ^ 2) := by rw [← h]; exact hA.pow.add_even (hB.pow_of_ne_zero two_ne_zero)
    rcases Int.even_or_odd c with he | ho
    · exact absurd (he.pow_of_ne_zero two_ne_zero) (Int.not_even_iff_odd.mpr h1)
    · exact ho
  obtain ⟨U, hU⟩ := hcodd.sub_odd hA
  obtain ⟨V, hV⟩ := hcodd.add_odd hA
  obtain ⟨B1, hB1⟩ := hB
  have hB1' : B = 2 * B1 := by linarith
  have eUV : U + V = c := by linarith
  have eVU : V - U = A := by linarith
  have hprod : U * V = B1 ^ 2 := by
    have e1 : (4 : ℤ) * (U * V) = (c - A) * (c + A) := by rw [hU, hV]; ring
    have e2 : (c - A) * (c + A) = B ^ 2 := by linear_combination -h
    have : (4 : ℤ) * (U * V) = 4 * B1 ^ 2 := by rw [e1, e2, hB1']; ring
    exact mul_left_cancel₀ (by norm_num) this
  have hB10 : B1 ≠ 0 := by rintro rfl; exact hB0 (by rw [hB1']; ring)
  have hB1sq : 0 < B1 ^ 2 := by positivity
  obtain ⟨hUpos, hVpos⟩ := pos_of_mul_add (by rw [hprod]; exact hB1sq) (by rw [eUV]; exact hc)
  have hcopUV : IsCoprime U V := by
    by_contra hnc
    obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hnc
    have hrc : (r : ℤ) ∣ c := by rw [← eUV]; exact dvd_add h1 h2
    have hrA : (r : ℤ) ∣ A := by rw [← eVU]; exact dvd_sub h2 h1
    have hrB2 : (r : ℤ) ∣ B ^ 2 := by
      have : B ^ 2 = c ^ 2 - A ^ 2 := by linear_combination h
      rw [this]
      exact dvd_sub (hrc.pow (by norm_num)) (hrA.pow (by norm_num))
    exact not_coprime_of_prime_dvd hr hrA (prime_dvd_of_dvd_pow hr hrB2) hcop
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  obtain ⟨n, hn, eU⟩ := pow_of_mul_pos hcopUV hUpos h2 hprod
  obtain ⟨m, hm, eV⟩ := pow_of_mul_pos hcopUV.symm hVpos h2 (by rw [mul_comm]; exact hprod)
  refine ⟨m, n, hm, hn, ?_, by rw [← eUV, eU, eV]; ring, by rw [← eVU, eU, eV], ?_⟩
  · rw [eU, eV] at hcopUV
    exact ((IsCoprime.pow_left_iff (by norm_num)).mp
      ((IsCoprime.pow_right_iff (by norm_num)).mp hcopUV)).symm
  · rw [hB1']
    have : (2 * B1) ^ 2 = 4 * (U * V) := by rw [hprod]; ring
    rw [this, eU, eV]; ring

lemma dead_sq {x m n : ℤ} (hx : Odd x) (hn : Odd n) (h : x ^ 2 = m ^ 2 - n ^ 2) : False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := odd8 hx
  have h2 := odd8 hn
  revert h0 h1 h2
  generalize (x : ZMod 8) = a
  generalize (n : ZMod 8) = b
  generalize (m : ZMod 8) = c
  revert a b c
  decide +kernel

lemma dead_odd_odd {x y z : ℤ} (hx : Odd x) (hy : Odd y) (h : x ^ 4 + y ^ 4 = z ^ 2) : False := by
  have h0 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h0
  have h1 := odd8 hx
  have h2 := odd8 hy
  revert h0 h1 h2
  generalize (x : ZMod 8) = a
  generalize (y : ZMod 8) = b
  generalize (z : ZMod 8) = c
  revert a b c
  decide +kernel

lemma eq_of_sq_eq_pos {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (h : u ^ 2 = v ^ 2) : u = v := by
  have e : (u - v) * (u + v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with e1 | e1
  · linarith
  · linarith

/-- One step of the descent, for `x` odd and `y` even. -/
lemma desc {x y z : ℤ} (hcop : IsCoprime x y) (hx : Odd x) (hy : Even y) (hy0 : y ≠ 0)
    (hz : 0 < z) (h : x ^ 4 + y ^ 4 = z ^ 2) :
    ∃ α β γ : ℤ, α ≠ 0 ∧ β ≠ 0 ∧ 0 < γ ∧ IsCoprime α β ∧ α ^ 4 + β ^ 4 = γ ^ 2 ∧ γ < z := by
  have hy2pos : 0 < y ^ 2 := by positivity
  -- first triple: (x², y², z)
  obtain ⟨m, n, hm, hn, hcmn, ez, ex2, ey4⟩ :=
    triple (A := x ^ 2) (B := y ^ 2) (c := z) (IsCoprime.pow hcop) hx.pow
      (hy.pow_of_ne_zero two_ne_zero) hy2pos.ne' hz (by rw [← h]; ring)
  have ey2 : y ^ 2 = 2 * m * n := eq_of_sq_eq_pos hy2pos (by positivity) ey4
  -- second triple: (x, n, m)
  have hne : Even n := by
    rcases Int.even_or_odd n with he | ho
    · exact he
    · exact absurd ex2 (fun e => dead_sq hx ho e)
  have hcxn : IsCoprime x n := by
    by_contra hnc
    obtain ⟨r, hr, h1, h2⟩ := exists_prime_dvd_of_not_coprime hnc
    have hrm2 : (r : ℤ) ∣ m ^ 2 := by
      have : m ^ 2 = x ^ 2 + n ^ 2 := by linear_combination -ex2
      rw [this]
      exact dvd_add (h1.pow (by norm_num)) (h2.pow (by norm_num))
    exact not_coprime_of_prime_dvd hr (prime_dvd_of_dvd_pow hr hrm2) h2 hcmn
  obtain ⟨p, q, hp, hq, hcpq, em, ex, en2⟩ :=
    triple (A := x) (B := n) (c := m) hcxn hx hne hn.ne' hm (by linear_combination ex2)
  have en : n = 2 * p * q := eq_of_sq_eq_pos hn (by positivity) en2
  -- y = 2 y1 and y1² = p q (p² + q²)
  obtain ⟨y1, hy1⟩ := hy
  have hy1' : y = 2 * y1 := by linarith
  have hprod : p * (q * (p ^ 2 + q ^ 2)) = y1 ^ 2 := by
    have : (4 : ℤ) * (p * (q * (p ^ 2 + q ^ 2))) = 4 * y1 ^ 2 := by
      have e1 : y ^ 2 = 4 * y1 ^ 2 := by rw [hy1']; ring
      rw [← e1, ey2, en, em]; ring
    exact mul_left_cancel₀ (by norm_num) this
  have hS : 0 < p ^ 2 + q ^ 2 := by positivity
  have cpS : IsCoprime p (p ^ 2 + q ^ 2) := by
    have := (hcpq.pow_right (n := 2)).add_mul_left_right p
    convert this using 1
    ring
  have cqS : IsCoprime q (p ^ 2 + q ^ 2) := by
    have := (hcpq.symm.pow_right (n := 2)).add_mul_left_right q
    convert this using 1
    ring
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  obtain ⟨α, hα, eα⟩ := pow_of_mul_pos (hcpq.mul_right cpS) hp h2 hprod
  obtain ⟨β, hβ, eβ⟩ := pow_of_mul_pos (hcpq.symm.mul_right cqS) hq h2
    (by rw [← hprod]; ring : q * (p * (p ^ 2 + q ^ 2)) = y1 ^ 2)
  obtain ⟨γ, hγ, eγ⟩ := pow_of_mul_pos (cpS.symm.mul_right cqS.symm) hS h2
    (by rw [← hprod]; ring : (p ^ 2 + q ^ 2) * (p * q) = y1 ^ 2)
  refine ⟨α, β, γ, hα.ne', hβ.ne', hγ, ?_, by rw [← eγ, eα, eβ]; ring, ?_⟩
  · rw [eα, eβ] at hcpq
    exact (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp hcpq)
  · -- γ ≤ γ² = m ≤ m² < m² + n² = z
    have h1 : γ ≤ γ ^ 2 := by nlinarith
    have h3 : m ≤ m ^ 2 := by nlinarith
    have h4 : 0 < n ^ 2 := by positivity
    rw [ez]
    rw [← eγ, ← em] at h1
    linarith

/-- `x⁴ + y⁴ = z²` has no solution with `x, y` coprime and nonzero (descent on `z`). -/
theorem no_coprime : ∀ (N : ℕ) (x y z : ℤ), z.natAbs = N → x ≠ 0 → y ≠ 0 → 0 < z →
    IsCoprime x y → x ^ 4 + y ^ 4 = z ^ 2 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro x y z hN hx0 hy0 hz hcop h
  have step : ∀ α β γ : ℤ, α ≠ 0 → β ≠ 0 → 0 < γ → IsCoprime α β → α ^ 4 + β ^ 4 = γ ^ 2 →
      γ < z → False := by
    intro α β γ hα hβ hγ hc' h' hlt
    exact IH γ.natAbs (by omega) α β γ rfl hα hβ hγ hc' h'
  rcases Int.even_or_odd x with hxe | hxo <;> rcases Int.even_or_odd y with hye | hyo
  · exact not_coprime_even hxe hye hcop
  · obtain ⟨α, β, γ, hα, hβ, hγ, hc', h', hlt⟩ :=
      desc hcop.symm hyo hxe hx0 hz (by rw [← h]; ring)
    exact step α β γ hα hβ hγ hc' h' hlt
  · obtain ⟨α, β, γ, hα, hβ, hγ, hc', h', hlt⟩ := desc hcop hxo hye hy0 hz h
    exact step α β γ hα hβ hγ hc' h' hlt
  · exact dead_odd_odd hxo hyo h

/-- **Fermat.** `x⁴ + y⁴ = z²` has no solution in integers with `x y ≠ 0`. -/
theorem fermat_four_sq (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro h
  -- divide out the gcd of x and y
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by
    rw [hg]
    intro h0
    have : Int.gcd x y = 0 := by exact_mod_cast h0
    exact hx (Int.gcd_eq_zero_iff.mp this).1
  obtain ⟨a, ha⟩ : g ∣ x := by rw [hg]; exact Int.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ y := by rw [hg]; exact Int.gcd_dvd_right _ _
  have hcop : IsCoprime a b := by
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, g = x * u + y * v :=
      ⟨_, _, by rw [hg]; exact Int.gcd_eq_gcd_ab x y⟩
    refine ⟨u, v, ?_⟩
    apply mul_left_cancel₀ hg0
    rw [ha, hb] at huv
    linear_combination -huv
  have ha0 : a ≠ 0 := by rintro rfl; exact hx (by rw [ha]; ring)
  have hb0 : b ≠ 0 := by rintro rfl; exact hy (by rw [hb]; ring)
  have hE : z ^ 2 = (g ^ 2) ^ 2 * (a ^ 4 + b ^ 4) := by rw [← h, ha, hb]; ring
  have hdvd : g ^ 2 ∣ z := by
    have : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨_, hE⟩
    exact (Int.pow_dvd_pow_iff (by norm_num)).mp this
  obtain ⟨c, hc⟩ := hdvd
  have hfin : a ^ 4 + b ^ 4 = c ^ 2 := by
    have : (g ^ 2) ^ 2 * (a ^ 4 + b ^ 4) = (g ^ 2) ^ 2 * c ^ 2 := by rw [← hE, hc]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hg0)) this
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : 0 < a ^ 4 := by positivity
    nlinarith [sq_nonneg (b ^ 2)]
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · exact no_coprime _ a b (-c) rfl ha0 hb0 (by linarith) hcop (by rw [hfin]; ring)
  · exact no_coprime _ a b c rfl ha0 hb0 hpos hcop hfin

/-- **Fermat's Last Theorem for exponent 4** over the integers. -/
theorem fermat_four (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : a ^ 4 + b ^ 4 ≠ c ^ 4 := by
  intro h
  exact fermat_four_sq a b (c ^ 2) ha hb (by rw [h]; ring)

/-- **Fermat's Last Theorem for exponent 4** over the natural numbers. -/
theorem fermat_four_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (_hc : c ≠ 0) :
    a ^ 4 + b ^ 4 ≠ c ^ 4 := by
  intro h
  exact fermat_four a b c (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast h)

end FLTElem.Four
