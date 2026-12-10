import FltLean.Main.QuadRec

/-!
# Even exponents: every odd prime factor of the exponent divides `a` or `b`

A corollary of Terjanian's theorem, with no bound on the prime.
-/

namespace FLTElem

/-- Let `n` be even and `p` an odd prime dividing `n`.  Every solution of `aⁿ + bⁿ = cⁿ` in
natural numbers has `2p ∣ a` or `2p ∣ b`. -/
theorem two_mul_dvd_of_even_exponent {n p : ℕ} (hn : Even n) (hp : p.Prime) (hodd : Odd p)
    (hpn : p ∣ n) {a b c : ℕ} (h : a ^ n + b ^ n = c ^ n) : 2 * p ∣ a ∨ 2 * p ∣ b := by
  have h2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  obtain ⟨k, rfl⟩ : 2 * p ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd h2p hn.two_dvd hpn
  have h' : (a ^ k) ^ (2 * p) + (b ^ k) ^ (2 * p) = (c ^ k) ^ (2 * p) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm k]
    exact h
  have key : ∀ t : ℕ, 2 * p ∣ t ^ k → 2 * p ∣ t := by
    intro t ht
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h2p
      (Nat.prime_two.dvd_of_dvd_pow (dvd_trans (Dvd.intro _ rfl) ht))
      (hp.dvd_of_dvd_pow (dvd_trans (Dvd.intro_left _ rfl) ht))
  rcases terjanian_nat hp hodd h' with h1 | h1
  · exact Or.inl (key a h1)
  · exact Or.inr (key b h1)

/-- In particular the odd prime `p` never divides `c` alone: `p ∣ a` or `p ∣ b`. -/
theorem dvd_of_even_exponent {n p : ℕ} (hn : Even n) (hp : p.Prime) (hodd : Odd p)
    (hpn : p ∣ n) {a b c : ℕ} (h : a ^ n + b ^ n = c ^ n) : p ∣ a ∨ p ∣ b := by
  rcases two_mul_dvd_of_even_exponent hn hp hodd hpn h with h1 | h1
  · exact Or.inl (dvd_trans (Dvd.intro_left _ rfl) h1)
  · exact Or.inr (dvd_trans (Dvd.intro_left _ rfl) h1)

end FLTElem
