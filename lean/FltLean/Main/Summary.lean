import FltLean.Main.UpToTen
import FltLean.Main.CaseIFast
import FltLean.Main.CaseII

/-!
# Everything the main track proves about a would-be counterexample, in one statement

Nothing new is proved here; the file assembles `flt_three`, `flt_four`, `flt_five`, `flt_seven`,
`Fast.caseI` (Case I for odd primes below one million) and `sq_dvd_of_dvd` (second case).
-/

namespace FLTElem

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5 or 7. -/
theorem flt_of_small_divisor {n : ℕ} (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n) : FLT n := by
  rcases h with h | h | h | h
  · exact FLT.mono h flt_three
  · exact FLT.mono h flt_four
  · exact FLT.mono h flt_five
  · exact FLT.mono h flt_seven

/-- If `p` is an odd prime below one million dividing `n`, every integer solution of
`aⁿ + bⁿ = cⁿ` has `p ∣ abc`. -/
theorem dvd_of_solution {n p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 1000000) (hpn : p ∣ n)
    {a b c : ℤ} (h : a ^ n + b ^ n = c ^ n) : (p : ℤ) ∣ a * b * c := by
  obtain ⟨m, rfl⟩ := hpn
  by_contra hnd
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd' : ¬ (p : ℤ) ∣ a ^ m * b ^ m * c ^ m := by
    intro hd
    rw [← mul_pow, ← mul_pow] at hd
    exact hnd (hprime.dvd_of_dvd_pow hd)
  refine Fast.caseI p hp h2 hlt (a ^ m) (b ^ m) (c ^ m) hnd' ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm m p]
  exact h

/-- **What a counterexample to Fermat's Last Theorem would have to look like.**
If `aⁿ + bⁿ = cⁿ` in positive integers with `n ≥ 3`, then `n ≥ 11`, `n` is not divisible by
3, 4, 5 or 7, and every prime factor of `n` below one million divides `abc`. -/
theorem counterexample_shape {n a b c : ℕ} (hn : 3 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ^ n + b ^ n = c ^ n) :
    11 ≤ n ∧ ¬ 3 ∣ n ∧ ¬ 4 ∣ n ∧ ¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p < 1000000 → p ∣ a * b * c := by
  have hno : ∀ d, d ∣ n → FLT d → False := fun d hd hF => FLT.mono hd hF a b c ha hb hc h
  have h3 : ¬ 3 ∣ n := fun hd => hno 3 hd flt_three
  have h4 : ¬ 4 ∣ n := fun hd => hno 4 hd flt_four
  have h5 : ¬ 5 ∣ n := fun hd => hno 5 hd flt_five
  have h7 : ¬ 7 ∣ n := fun hd => hno 7 hd flt_seven
  have h11 : 11 ≤ n := by
    by_contra hlt
    have hle : n ≤ 10 := by omega
    clear h hno
    interval_cases n <;> omega
  refine ⟨h11, h3, h4, h5, h7, ?_⟩
  intro p hp hpn hlt
  by_cases h2 : p = 2
  · subst h2
    by_contra hnd
    have hodd : Odd (a * b * c) := Nat.odd_iff.mpr (by omega)
    obtain ⟨hab, hco⟩ := Nat.odd_mul.mp hodd
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.mp hab
    have he : Even (a ^ n + b ^ n) := (hao.pow).add_odd (hbo.pow)
    rw [h] at he
    exact (Nat.not_even_iff_odd.mpr (hco.pow)) he
  · have hz : (p : ℤ) ∣ (a : ℤ) * b * c :=
      dvd_of_solution hp h2 hlt hpn (by exact_mod_cast h)
    exact_mod_cast hz

/-- For an odd prime exponent `p` below one million, every solution of `x^p + y^p = z^p` in
integers with `x, y` coprime has `p² ∣ xyz`.  (Case I is impossible; in the second case the
number divisible by `p` is divisible by `p²`.) -/
theorem sq_dvd_of_solution {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 1000000) {x y z : ℤ}
    (hxy : IsCoprime x y) (h : x ^ p + y ^ p = z ^ p) : (p : ℤ) ^ 2 ∣ x * y * z := by
  have hodd : Odd p := hp.odd_of_ne_two h2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨hzx, hzy⟩ := coprime_of_sol hp.pos hxy h
  have hd : (p : ℤ) ∣ x * y * z := by
    by_contra hnd
    exact Fast.caseI p hp h2 hlt x y z hnd h
  rcases hpZ.dvd_or_dvd hd with hd' | hz
  · rcases hpZ.dvd_or_dvd hd' with hx | hy
    · have := sq_dvd_of_dvd hp hodd (x := z) (y := -y) (z := x) hzy.neg_right
        (by rw [hodd.neg_pow]; linear_combination -h) hx
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right this y) z
    · have := sq_dvd_of_dvd hp hodd (x := z) (y := -x) (z := y) hzx.neg_right
        (by rw [hodd.neg_pow]; linear_combination -h) hy
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this x) z
  · exact Dvd.dvd.mul_left (sq_dvd_of_dvd hp hodd hxy h hz) (x * y)

/-- An auxiliary prime for `p` divides `xyz` for every solution, in either case.
(Only Sophie Germain's first condition is used.) -/
theorem aux_dvd_of_solution {p q : ℕ} (hodd : Odd p) (hq : AuxPrime p q) {x y z : ℤ}
    (h : x ^ p + y ^ p = z ^ p) : (q : ℤ) ∣ x * y * z := by
  have := Fact.mk hq.prime
  have h0 : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (-(z : ZMod q)) ^ p = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod q) h
    push_cast at this
    rw [hodd.neg_pow]
    linear_combination this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rcases hq.three hodd h0 with h1 | h1 | h1
  · rw [h1]; ring
  · rw [h1]; ring
  · rw [neg_eq_zero.mp h1]; ring

end FLTElem
