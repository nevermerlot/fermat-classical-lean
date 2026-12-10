import FltLean.Main.Legendre

/-!
# Unconditional consequences for `k = 1` and `k = 2`

* Sophie Germain's original theorem: if `p` and `2p+1` are both odd primes, Case I holds for `p`.
* Legendre's extension for `k = 2`: the same when `4p+1` is prime.
-/

namespace FLTElem

/-- If `p` is an odd prime and `2p+1` is prime, then `2p+1` is an auxiliary prime for `p`. -/
theorem auxPrime_two_mul_add_one {p : ℕ} (hp : p.Prime) (hq : (2 * p + 1).Prime) :
    AuxPrime p (2 * p + 1) := by
  have h3 : ¬ ((2 * p + 1 : ℕ) : ℤ) ∣ 3 := by
    intro h
    have h' : (2 * p + 1) ∣ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  exact Legendre.auxPrime_k1 hq (by ring) h3 h3

/-- **Sophie Germain's original theorem.** -/
theorem caseI_of_prime_two_mul_add_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : (2 * p + 1).Prime) (a b c : ℤ) (hdvd : ¬ (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p :=
  caseI_of_auxPrime hp (hp.odd_of_ne_two h2) (auxPrime_two_mul_add_one hp hq) a b c hdvd

/-- If `p` is a prime and `4p+1` is prime, then `4p+1` is an auxiliary prime for `p`. -/
theorem auxPrime_four_mul_add_one {p : ℕ} (hp : p.Prime) (hq : (4 * p + 1).Prime) :
    AuxPrime p (4 * p + 1) := by
  have key : ¬ (4 * p + 1) ∣ 255 := by
    intro hdiv
    have hle := Nat.le_of_dvd (by norm_num) hdiv
    have h2 := hp.two_le
    have hp63 : p ≤ 63 := by omega
    interval_cases p <;> first | (norm_num at hdiv; done) | (norm_num at hp; done)
  have h255 : ¬ ((4 * p + 1 : ℕ) : ℤ) ∣ 255 := fun h => key (by exact_mod_cast h)
  have h15 : ¬ ((4 * p + 1 : ℕ) : ℤ) ∣ 15 := fun h => h255 (h.trans (by norm_num))
  exact Legendre.auxPrime_k2 hq (by ring) h15 h255

/-- Legendre's `k = 2` case. -/
theorem caseI_of_prime_four_mul_add_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : (4 * p + 1).Prime) (a b c : ℤ) (hdvd : ¬ (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p :=
  caseI_of_auxPrime hp (hp.odd_of_ne_two h2) (auxPrime_four_mul_add_one hp hq) a b c hdvd

end FLTElem
