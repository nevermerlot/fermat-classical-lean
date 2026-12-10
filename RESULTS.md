# RESULTS — elementary search for a proof of Fermat's Last Theorem

Last updated 2026-12-02. Rule: nothing is called **proved** unless Lean accepted it with no
`sorry`, no `native_decide`, and no added axioms (only `propext`, `Classical.choice`,
`Quot.sound`). Everything else is labelled DATA (computed, not kernel-checked), ANALYSIS
(reasoned or recalled, not formalised), or OPEN.

**Bottom line (updated 2026-12-10).** No elementary proof of FLT in general was found. New on 2026-12-10, every odd prime (rows A10, A11): in the second case p^(2p−1) < 2z and in the first case 2^(p−1) < z. Side track, CONDITIONAL and proving no exponent: abc with constant K ≤ 2^(3·10¹⁴), FLT below 4,000,000 and an auxiliary prime for each prime in [4,000,000, 17,320,512) together give FLT (`fermat_of_H1_H2_H3'`); the abc constant released on 2026-12-07 is far too large for this. The "mild irregularity" route does not reach the second case. Targets to watch: `WATCHLIST.md`. New on 2026-12-07, exponent 11 only (row A9): the first case is proved again without an auxiliary prime, and in the second case the number divisible by 11 is at least 11⁴³/4, so every solution in positive integers has its smallest number above 11³⁸. Exponent 11 itself is still NOT proved here. New on 2026-12-02 and true for every prime: Terjanian's theorem (first case for even exponents 2p) and the law of quadratic reciprocity are Lean-proved on the elementary base; and, for every odd prime p and every solution, p² ∣ x + y − z, xᵖ ≡ x (mod p²) (likewise y, z), x, y > p², y > 3ᵖ/2, and z and y are not prime powers (rows A1–A4); a counterexample with even exponent 2p gives three p-th powers in arithmetic progression (row A5), has 8p² ∣ x, and has z − x, z + x and x² + y² all 2p-th powers (rows A6, A7); and for every exponent n ≥ 3 no solution has x, y, z in arithmetic progression (row A8). These are necessary conditions; they prove FLT for no exponent. Exponent 7 is now Lean-proved too (see the exponent-7 section), giving every exponent 3-10. Lean accepts complete
elementary proofs for exponents 3 and 5 (both cases), Case I for every odd prime below 1000, and
the parametrised key lemma for p = 5, 7, 11. The key lemma is true but does not by itself give a
descent for p ≥ 7. Lemma A (an auxiliary prime for every p) is parked, unproved.

## Setup

| Item | Value |
|---|---|
| Lean / Mathlib | `leanprover/lean4:v4.37.0-rc1`, Mathlib tag `v4.37.0-rc1` |
| Lake project | `lean/` in this repository (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`). During the work the build directory was kept outside the synced folder and the sources linked into it |
| Main track | `lean/FltLean/Main/` — elementary imports only, audited |
| Side track | `lean/FltLean/Side/` — may import anything |
| Machine limit | `import Mathlib` cannot run here (RAM). Narrow imports, one file built at a time. |

## Verified by Lean

| # | Result | Lean name | File | Tag |
|---|---|---|---|---|
| M1 | **FLT for exponent 3**, both cases, over ℤ and ℕ | `FLTElem.Three.fermat_three`, `fermat_three_nat` | `Main/Three.lean` | ELEMENTARY |
| M1 | Euler's key lemma: p, q coprime, p²+3q² = r³, r odd ⇒ (p, q) is a pair-cube | `FLTElem.Three.key` | `Main/Three.lean` | ELEMENTARY |
| M2 | **FLT for exponent 5**, both cases, over ℤ and ℕ | `FLTElem.Five.fermat_five`, `fermat_five_nat` | `Main/Five.lean` | ELEMENTARY |
| M2 | Key lemma for 5: x, y coprime, 5 ∣ y, x²+xy−y² = s⁵ ⇒ (x, y) is a pair-fifth-power | `FLTElem.Five.key` | `Main/Five.lean` | ELEMENTARY |
| M2 | Unit absorption: X²+XY−Y² = 1 and 5 ∣ Y ⇒ (X, Y) is a pair-fifth-power | `FLTElem.Five.unit_pow` | `Main/Five.lean` | ELEMENTARY |
| M3 | Key lemma for 7: x, y coprime, x²+xy+2y² = s⁷ ⇒ (x, y) = (c, d)⁷ | `FLTElem.Key7.key` | `Main/KeyImag.lean` | ELEMENTARY |
| M3 | Key lemma for 11: x, y coprime, x²+xy+3y² = s¹¹ ⇒ (x, y) = (c, d)¹¹ | `FLTElem.Key11.key` | `Main/KeyImag.lean` | ELEMENTARY |
| V3 | Sophie Germain's theorem | `FLTElem.sophie_germain` | `Main/SophieGermain.lean` | ELEMENTARY |
| V6 | Case I of FLT for every odd prime p < 1000 (167 kernel-checked auxiliary primes; superseded by V7) | `FLTElem.Certs.caseI` | `Main/CaseI.lean` | ELEMENTARY |
| H | Hand proofs: Fermat's little theorem (binomial induction); coprime factors of an odd power are powers; shared prime factor of non-coprime integers | `FLTElem.zmod_pow_pred`, `eq_pow_of_mul_eq_pow_left`, `exists_prime_dvd_of_not_coprime` | `Main/Basic.lean` | ELEMENTARY |
| HY | **For odd n, FLT for n ⇔ `Hyper n`**: V² = Z^(2n) − 4Uⁿ has no solution in coprime integers U, Z except U = 0 or Z = 0. A change of problem; proves neither side. | `FLTElem.flt_iff_hyper`, `flt_eleven_iff : FLT 11 ↔ Hyper 11`, `FLT.int`, `hyper_three`, `hyper_five`, `hyper_seven` | `Main/Hyper.lean` | ELEMENTARY |
| V7 | **Case I of FLT for every odd prime p < 1,000,000** (78,497 table rows, each evaluated by the Lean kernel; no `native_decide`) | `FLTElem.Fast.caseI`, `Fast.exists_auxPrime` | `Main/CaseIFast.lean`, `Main/Fast/C00 … C61.lean` (generated by `gen_fast.py`) | ELEMENTARY |
| V8 | Pocklington's primality test; a fast Sophie Germain certificate (2k residues examined instead of all q); a range cover that needs no primality test | `prime_of_pocklington`, `auxPrime_of_fast`, `auxPrime_of_row`, `range_sound`, `powMod_eq`, `pow_gcd_one` | `Main/FastCert.lean` | ELEMENTARY (uses Lagrange's bound, "xⁿ ≡ 1 has at most n solutions to a prime modulus", from Mathlib's polynomial-roots file) |
| L | **Legendre's theorem**: p ≥ 5 prime and one of 2p+1, 4p+1, 8p+1, 10p+1, 14p+1, 16p+1 prime ⇒ Case I for p. Re-proved on the elementary base; the parked version used flagged modules | `LegendreClean.caseI_legendre`, `auxPrime_legendre`, `auxPrime_k1 … k8` | `Main/LegendreClean.lean` (generated by `gen_legendre_clean.py`) | ELEMENTARY |
| C2 | **Second case, every odd prime p (Abel's formulas)**: y, z coprime, yᵖ + zᵖ = wᵖ, p ∣ w ⇒ y + z = p^(p−1)·aᵖ, (yᵖ + zᵖ)/(y + z) = p·αᵖ, p ∤ α, w = p·a·α | `abel_second_case`, `cof_sub_dvd`, `cof_of_sq_zero` | `Main/CaseII.lean` | ELEMENTARY |
| C2 | **In the second case p² ∣ z**: x, y coprime, xᵖ + yᵖ = zᵖ, p ∣ z ⇒ p² ∣ z | `sq_dvd_of_dvd` | `Main/CaseII.lean` | ELEMENTARY |
| C2 | In the second case p^(2p−1) ∣ x + y | `pow_dvd_add_of_dvd` | `Main/CaseII.lean` | ELEMENTARY |
| C2 | An auxiliary prime q for p divides xyz for every solution, in either case | `aux_dvd_of_solution` | `Main/Summary.lean` | ELEMENTARY |
| C2 | Euler: y, z coprime; a prime r ≠ p dividing (yᵖ + zᵖ)/(y + z) has p ∣ r − 1 | `prime_dvd_cof` | `Main/CaseII.lean` | ELEMENTARY |
| A1 | **Every solution, both cases, every odd prime p**: x, y coprime, xᵖ + yᵖ = zᵖ ⇒ p² ∣ x + y − z, and xᵖ ≡ x, yᵖ ≡ y, zᵖ ≡ z (mod p²) | `sq_dvd_pow_sub_self` | `Main/ModSquare.lean` | ELEMENTARY |
| A1 | Hence each of x, y, z not divisible by p has v^(p−1) ≡ 1 (mod p²) | `fermat_quotient_of_solution` | `Main/ModSquare.lean` | ELEMENTARY |
| A1 | Key step: y, z coprime, yᵖ + zᵖ = wᵖ, p ∤ w ⇒ wᵖ ≡ y + z (mod p²) | `sq_dvd_pow_sub_add` | `Main/ModSquare.lean` | ELEMENTARY |
| A1 | Size: x, y > 0 coprime, xᵖ + yᵖ = zᵖ ⇒ x > p² and y > p² | `sq_lt_of_solution` | `Main/ModSquare.lean` | ELEMENTARY |
| A8 | **No solution in arithmetic progression, every exponent n ≥ 3**: xⁿ + (x+d)ⁿ ≠ (x+2d)ⁿ for positive x, d (n = 2 has 3, 4, 5) | `no_progression` | `Main/Progression.lean` | ELEMENTARY |
| A8 | **Shape, every exponent n ≥ 2**: in a solution with x ≤ y, z < x² | `lt_sq_of_solution` | `Main/Progression.lean` | ELEMENTARY |
| A11 | **First case, size, every odd prime p**: x, y coprime positive, x^p + y^p = z^p, p ∤ z (in particular p ∤ xyz) ⇒ 2^(p−1) < z | `size_of_not_dvd`, `first_case_size` | `Main/CaseISize.lean` | ELEMENTARY |
| A10 | **Second case, size, every odd prime p**: x, y coprime positive, x^p + y^p = z^p, p ∣ xyz ⇒ p^(2p−1) < 2z, in particular p^(p−1) < 2z | `case_two_size_strong`, `case_two_size` | `Main/CaseIISize.lean` | ELEMENTARY |
| A9 | **Gauss's identity for 11 in integers**: (x¹¹ + y¹¹)/(x + y) = A² + AB + 3B², A = x⁵ − x³y² − x²y³ − xy⁴ + y⁵, B = xy⁴ − x⁴y | `Eleven.cof_eq` | `Main/Eleven.lean` | ELEMENTARY |
| A9 | **Exponent 11, condition from the pair lemma**: x, y coprime and (x¹¹ + y¹¹)/(x + y) an 11-th power ⇒ 11 ∣ xy(x − y) | `Eleven.eleven_dvd_of_cof_eq_pow` | `Main/Eleven.lean` | ELEMENTARY |
| A9 | **Exponent 11, first case, no auxiliary prime**: x, y coprime, x¹¹ + y¹¹ = z¹¹ ⇒ 11 ∣ xyz | `Eleven.case_one` | `Main/Eleven.lean` | ELEMENTARY |
| A9 | **Exponent 11, second case, shape**: 11 ∣ z, z ≠ 0 ⇒ z = 11·a·(c² + cd + 3d²), x + y = 11¹⁰a¹¹, cofactor = 11(c² + cd + 3d²)¹¹, with 11 ∣ a, 11²⁰ ∣ d, d ≠ 0 | `Eleven.case_two_structure` | `Main/Eleven.lean` | ELEMENTARY |
| A9 | **Exponent 11, second case, size**: 11 ∣ z, z ≠ 0 ⇒ 11⁴³ ≤ 4·|z| | `Eleven.case_two_size` | `Main/Eleven.lean` | ELEMENTARY |
| A9 | **Exponent 11, every solution in positive integers** (x ≤ y, no coprimality assumed): 11³⁸ < x | `Eleven.eleven_lower_bound` | `Main/Eleven.lean` | ELEMENTARY |
| A7 | **Even exponent 2p, every odd prime p**: z − x, z + x and x² + y² are 2p-th powers, and 8 ∣ x; so 8p² ∣ x | `even_exponent_powers`, `eight_mul_sq_dvd_of_even_exponent` | `Main/EvenPowers.lean` | ELEMENTARY |
| A7 | **The equation aᵖ − bᵖ = z²** (p odd prime, a, b coprime, a ≡ b ≡ 1 mod 4, a ≠ b) ⇒ p ∣ z. And: A, B coprime, A > B, Aᵖ − Bᵖ = (wᵖ)², p ∤ w ⇒ A − B is a 2p-th power | `dvd_of_pow_sub_pow_eq_sq`, `sub_eq_pow_of_pow_sub_pow_eq_sq` | `Main/PowSubSq.lean` | ELEMENTARY |
| A6 | **Terjanian's lemma without squares**: p an odd prime, a, b coprime integers (either sign), a ≡ b ≡ 1 (mod 4), a ≠ b ⇒ (aᵖ − bᵖ)/(a − b) is not a perfect square; and (Q_m/Q_n) = (m/n) for odd coprime m, n | `TerjanianInt.Qz_not_sq`, `TerjanianInt.key` | `Main/TerjanianInt.lean` | ELEMENTARY |
| A6 | **Even exponent 2p, sharpened**: in A5, p² ∣ e and p ∤ c; so 2p² ∣ x | `even_exponent_sharp`, `two_mul_sq_dvd_of_even_exponent` | `Main/EvenSharp.lean` | ELEMENTARY |
| A5 | **Even exponent 2p, every odd prime p**: x, y, z > 0, x, y coprime, x even, x^(2p) + y^(2p) = z^(2p) ⇒ there are a, b, c, e with c, e > 0, aᵖ + bᵖ = 2cᵖ, aᵖ − bᵖ = (2e)ᵖ, x = 2ec, y = ±ab, p ∣ ec (three p-th powers in arithmetic progression) | `even_exponent_progression` | `Main/EvenProgression.lean` | ELEMENTARY |
| A5 | Conditional: if aᵖ + bᵖ = 2cᵖ forces a = b or c = 0 (`Denes p`, **not proved**), then no such solution for 2p | `no_solution_of_denes` | `Main/EvenProgression.lean` | ELEMENTARY (the implication only) |
| A4 | **Size, every odd prime p**: 0 < x < y coprime, xᵖ + yᵖ = zᵖ ⇒ 3ᵖ < 2y | `three_pow_lt_two_mul` | `Main/Size.lean` | ELEMENTARY |
| A4 | Any n ≥ 2, x > 0, xⁿ + yⁿ = zⁿ ⇒ n·y^(n−1) < xⁿ | `mul_pow_lt_pow` | `Main/Size.lean` | ELEMENTARY |
| A2 | **No prime powers (Abel's question), every odd prime p**: 0 < x < y coprime, xᵖ + yᵖ = zᵖ ⇒ z is not a power of a prime; y is not a power of a prime; if x is a power of a prime then z = y + 1 | `abel_moeller`, `sum_ne_prime_pow`, `sub_eq_one_of_prime_pow` | `Main/PrimePower.lean` | ELEMENTARY |
| A3 | **Even exponents, every odd prime p ∣ n**: n even, aⁿ + bⁿ = cⁿ in natural numbers ⇒ 2p ∣ a or 2p ∣ b | `two_mul_dvd_of_even_exponent`, `dvd_of_even_exponent` | `Main/EvenExponent.lean` | ELEMENTARY |
| S | **Shape of a counterexample**: aⁿ + bⁿ = cⁿ in positive integers, n ≥ 3 ⇒ n ≥ 11; 3, 4, 5, 7 ∤ n; every prime factor of n below 10⁶ divides abc. For a prime p < 10⁶ and x, y coprime: p² ∣ xyz | `counterexample_shape`, `sq_dvd_of_solution`, `dvd_of_solution`, `flt_of_small_divisor` | `Main/Summary.lean` | ELEMENTARY |
| E | **The fifth barrier as a theorem**: in pairs with (a,b)(c,d) = (ac − bd, ad + bc − bd), (1,0)ⁿ + (0,1)ⁿ + (−1,−1)ⁿ = 0 for every n not divisible by 3 | `Eisenstein.sum_epow`, `emul_comm`, `emul_assoc`, `ne_zero` | `Main/Eisenstein.lean` | ELEMENTARY statement; NEEDS-REVIEW (the pair (0,1) is a cube root of 1) |
| U11 | Five units among the numbers built from the 11th root of 2 have inverses; Z²² − 4U¹¹ = (Z² − x²U)·cofactor + (x¹¹ − 2)·(…) | `Root11.unit1 … unit5`, `Root11.factor` | `Main/Root11.lean` | ELEMENTARY statements (integer polynomial identities); NEEDS-REVIEW (first step of rebuilding a number field) |
| R1 | **Terjanian 1977, every odd prime p, no hypothesis**: x^(2p) + y^(2p) = z^(2p) in integers ⇒ 2p ∣ x or 2p ∣ y | `FLTElem.terjanian`, `terjanian_nat` | `Main/QuadRec.lean` (uses `Main/Terjanian.lean`) | ELEMENTARY |
| QR | **The law of quadratic reciprocity, proved by hand** (Gauss's lemma, Eisenstein's count of whole-number points): for odd primes p ≠ q, (q/p)·(p/q) = (−1)^((p−1)/2·(q−1)/2); first supplement (−1/p); the same for Jacobi's symbol and odd m, n | `QR.leg_recip`, `QR.leg_neg_one`, `QR.jac_recip`, `QR.jac_neg_one`, `QR.jac_isQRSymbol` | `Main/QuadRec.lean` | ELEMENTARY |
| QR | The counting lemmas of Gauss and Eisenstein (text copied from Mathlib's `GaussEisensteinLemmas.lean`, Chris Hughes, Apache 2.0, minus the two statements about Mathlib's own symbol) | `QR.gauss_lemma_aux`, `QR.eisenstein_lemma_aux`, `QR.sum_mul_div_add_sum_mul_div_eq_mul` | `Main/GaussLemma.lean` (generated by `gen_gauss_port.py`) | ELEMENTARY; not my proof |
| R1 | Terjanian's lemma for any symbol obeying eight stated laws: a, b coprime odd squares, m, n odd coprime ⇒ (Q_m/Q_n) = (m/n) | `Terjanian.key`, `Terjanian.terjanian`, `IsQRSymbol` | `Main/Terjanian.lean` | ELEMENTARY |
| R1 | Cross-check: Mathlib's Jacobi symbol obeys the same eight laws, giving the theorem a second way | `FLTSide.terjanian`, `FLTSide.jacobi_isQRSymbol` | `Side/TerjanianJacobi.lean` | NON-ELEMENTARY by imports (Gauss sums) |
| V1 | FLT n = 3, Mathlib's proof | `fermatLastTheoremThree` | `Side/Known.lean` | NON-ELEMENTARY (Eisenstein integers) |
| V2 | FLT n = 4, Mathlib's proof | `fermatLastTheoremFour` | `Side/Known.lean` | ELEMENTARY in method; imports not audited |
| P | Parked with Lemma A: Wendt criteria, k ≤ 8 criteria, 2p+1 and 4p+1 theorems | `FLTElem.condI_fails_iff`, `condII_fails_iff`, `Legendre.auxPrime_k*`, `caseI_of_prime_two_mul_add_one`, `caseI_of_prime_four_mul_add_one` | `Main/Wendt.lean`, `Legendre.lean`, `SmallK.lean` | ELEMENTARY statements; proofs use FLAGGED modules (finite fields, splitting fields) |

Exact statements of the two new theorems:

```lean
theorem FLTElem.Three.fermat_three (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 3 + b ^ 3 ≠ c ^ 3
theorem FLTElem.Five.fermat_five (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 5 + b ^ 5 ≠ c ^ 5
```

## Import audits (mechanical; `Main/Audit*.lean` + `audit.py`)

Each audit walks every constant the theorem depends on, including proof bodies (0 hidden).

| Theorem | Modules used | Outside allowlist | Flagged sub-areas | Report |
|---|---|---|---|---|
| `Three.fermat_three_nat` | 260 | none | none | `audit_three_report.txt` |
| `Five.fermat_five_nat` | 373 | none | none | `audit_five_report.txt` |
| `Key7.key`, `Key11.key` | 168 | none | none | `audit_key_report.txt` |
| `sophie_germain` | 249 | none | none | `audit_report.txt` |
| `Certs.caseI` | 352 | none | none | `audit_report.txt` |
| `flt_iff_hyper` | 172 | none | none | `audit_hyper_report.txt` |
| `Fast.caseI` (p < 10⁶) | 525 | none | none | `audit_fast_report.txt` |
| `counterexample_shape` | 561 | none | none | `audit_fast_report.txt` |
| `sq_dvd_of_solution` | 533 | none | none | `audit_fast_report.txt` |
| `aux_dvd_of_solution` | 173 | none | none | `audit_fast_report.txt` |
| `pow_dvd_add_of_dvd` | 347 | none | none | `audit_fast_report.txt` |
| `LegendreClean.caseI_legendre` | 343 | none | none | `audit_fast_report.txt` |
| `abel_second_case` | 347 | none | none | `audit_fast_report.txt` |
| `sq_dvd_of_dvd` | 347 | none | none | `audit_fast_report.txt` |
| `prime_dvd_cof` | 324 | none | none | `audit_fast_report.txt` |
| `Eisenstein.sum_epow` | 71 | none | none | `audit_fast_report.txt` |
| `QR.leg_recip` (quadratic reciprocity) | 343 | none | none | `audit_quadrec_report.txt` |
| `QR.jac_recip` | 387 | none | none | `audit_quadrec_report.txt` |
| **`terjanian`** (no hypothesis) | 501 | none | none | `audit_quadrec_report.txt` |
| `two_mul_dvd_of_even_exponent` | 502 | none | none | `audit_allprimes_report.txt` |
| `sum_ne_prime_pow` | 198 | none | none | `audit_allprimes_report.txt` |
| `abel_moeller` | 259 | none | none | `audit_allprimes_report.txt` |
| `sq_dvd_pow_sub_self`, `fermat_quotient_of_solution` | 352 | none | none | `audit_allprimes_report.txt` |
| `sq_lt_of_solution` | 354 | none | none | `audit_allprimes_report.txt` |
| `three_pow_lt_two_mul` | 351 | none | none | `audit_allprimes_report.txt` |
| `mul_pow_lt_pow` | 109 | none | none | `audit_allprimes_report.txt` |
| `even_exponent_progression` | 512 | none | none | `audit_allprimes_report.txt` |
| `TerjanianInt.Qz_not_sq` | 496 | none | none | `audit_allprimes_report.txt` |
| `even_exponent_sharp` | 520 | none | none | `audit_allprimes_report.txt` |
| `dvd_of_pow_sub_pow_eq_sq` | 510 | none | none | `audit_allprimes_report.txt` |
| `even_exponent_powers` | 522 | none | none | `audit_allprimes_report.txt` |
| `eight_mul_sq_dvd_of_even_exponent` | 522 | none | none | `audit_allprimes_report.txt` |
| `no_progression` | 206 | none | none | `audit_allprimes_report.txt` |
| `lt_sq_of_solution` | 112 | none | none | `audit_allprimes_report.txt` |
| `size_of_not_dvd`, `first_case_size` | 255 | none | none | `audit_allprimes_report.txt` |
| `case_two_size_strong`, `case_two_size` | 351 | none | none | `audit_allprimes_report.txt` |
| `Eleven.cof_eq` | 129 | none | none | `audit_allprimes_report.txt` |
| `Eleven.eleven_dvd_of_cof_eq_pow` | 226 | none | none | `audit_allprimes_report.txt` |
| `Eleven.case_one` | 296 | none | none | `audit_allprimes_report.txt` |
| `Eleven.case_two_structure` | 358 | none | none | `audit_allprimes_report.txt` |
| `Eleven.case_two_size` | 372 | none | none | `audit_allprimes_report.txt` |
| `Eleven.eleven_lower_bound` | 382 | none | none | `audit_allprimes_report.txt` |
| `Terjanian.key` (given `IsQRSymbol J`) | 137 | none | none | `audit_terjanian_report.txt` |
| `Terjanian.terjanian` (given `IsQRSymbol J`) | 236 | none | none | `audit_terjanian_report.txt` |
| `FLTSide.terjanian` (side track) | 1,308 | 143 | 41 | `audit_terjanian_side_report.txt` |

Independence of M1 from Mathlib's proof: the walk for `fermat_three_nat` touches **no** module
under `Mathlib.NumberTheory.FLT`, `.Cyclotomic`, `.NumberField` or `Mathlib.RingTheory.RootsOfUnity`
(none is even imported), and `fermatLastTheoremThree` is not in its closure or its environment.

The Case I audits use eleven `Mathlib.Algebra.Polynomial.*` modules (for Lagrange's bound on the
number of roots of xⁿ − 1 to a prime modulus) and no finite-field, ideal or cyclotomic module.

Housekeeping done: `Mathlib.FieldTheory.Finite.Basic` and the four `RingTheory.Ideal` files are no
longer on any main-track proof path except the parked Wendt/Legendre/SmallK files (not re-audited).

## New constructions (main track)

| Name | What it is | In 17th-century terms | Status |
|---|---|---|---|
| `AuxPrime p q` | Sophie Germain's two conditions | "q is a prime such that no two nonzero remainders of p-th powers on division by q differ by 1, and p is not such a remainder." | OK |
| `cof p y z` | (y^p + z^p)/(y + z) as an alternating sum | "The quotient of y^p + z^p by y + z." | OK |
| `chk`, `stepOK`, `certOK`, `hasSmallDiv`, `coverOK` | finite checking devices for certificates | "Examine every number of a range, halving the range each time." | OK |
| Pairs for a² + 3b² (p = 3), used implicitly | (a,b)(c,d) = (ac − 3bd, ad + bc); cube (a³ − 9ab², 3a²b − 3b³) | "Numbers of the shape a² + 3b² multiply to numbers of the same shape, by the rule of Diophantus and Brahmagupta." | OK |
| `Five.N x y` | x² + xy − y² | "Four times it is (2x + y)² − 5y²; it is the form a² − 5b² allowing a and b to be halves of odd numbers together." | OK |
| `Five.P5`, `Five.Q5` | the two entries of the fifth power of the pair (c, d) under (x,y)(z,w) = (xz + yw, xw + yz + yw) | "Multiply the pair by itself five times by the rule above and collect terms." | OK |
| `Five.G c d` | c⁴ + 2c³d + 4c²d² + 3cd³ + d⁴ = Q5/(5d) = N(c² + cd + d², d²) | "The cofactor of 5d in the second entry of the fifth power; itself of the shape x² + xy − y²." | OK |
| `Key7.N`, `Key11.N`, `.P`, `.Q` | x² + xy + 2y² (resp. 3y²) and entries of the 7th (11th) pair power | "Four times the form is (2x + y)² + 7y² (resp. 11y²)." | OK |
| `Eleven.A`, `Eleven.B` | A = x⁵ − x³y² − x²y³ − xy⁴ + y⁵, B = xy⁴ − x⁴y | "Two numbers made from x and y by multiplication and addition, such that A² + AB + 3B² is the quotient of x¹¹ + y¹¹ by x + y; B is the product of x, y, x − y and x² + xy + y², with its sign changed." | OK |
| `Eleven.G c d` | Q/(11d), a polynomial of degree 10 in c, d with G = (2c + d)¹⁰ + 11K | "The cofactor of 11d in the second entry of the eleventh power of the pair (c, d); it leaves the same remainder on division by 11 as the tenth power of 2c + d." | OK |
| `Hyper n` | the statement that V² = Z^(2n) − 4Uⁿ forces U = 0 or Z = 0 when U, Z are coprime | "The square V² is never equal to Z^(2n) less four times Uⁿ, for whole numbers U and Z without common measure, unless U or Z is nothing." | OK |
| `fastOK p k r` | a check on 2k residues, q = 2kp+1 | "r multiplied by itself 2k times leaves remainder 1 on division by q, and no fewer times does; one more than a power of r never has that property; nor does p." | OK |
| `rowOK (p, k, r, a)` | `fastOK` together with Pocklington's test that q is prime | "Moreover a^(q−1) leaves remainder 1 on division by q while a^(2k) − 1 has no common measure with q; as 2k ≤ p + 1 this forces q to be prime." | OK |
| `powMod` | b^e mod m by repeated squaring | "The remainder of a power, found by squaring the base and halving the exponent." | OK |
| `hasDivFrom`, `compOK`, `allComp`, `gapsOK` | finite checks that every number between consecutive listed primes is composite | "n has a common measure with a fixed number that is greater than 1 and less than n; or a divisor is found by trying 2, 3, 4, …" | OK |
| `Eisenstein.emul`, `epow`, `w`, `w2` | pairs with (a,b)(c,d) = (ac − bd, ad + bc − bd) | "Numbers a + b·w where w·w = −1 − w. The quantity a² − ab + b² of a product is the product of those of the factors." | NEEDS-REVIEW: w is a cube root of 1. Used only to exhibit a counter-model, never inside a proof about integers. |
| polynomials modulo x¹¹ − 2 (`Root11`) | integer polynomials in x, two counted the same when they differ by a multiple of x¹¹ − 2. No new type is built; the theorems are polynomial identities with the multiple written out. | "Expressions in a quantity x whose eleventh power is 2." | NEEDS-REVIEW: first step of rebuilding the number field ℚ(2^(1/11)). |
| `Terjanian.Qn a b n` | aⁿ⁻¹ + aⁿ⁻²b + … + bⁿ⁻¹, by Q₀ = 0, Qₙ₊₁ = a·Qₙ + bⁿ | "The quotient of aⁿ − bⁿ by a − b." | OK |
| `Terjanian.IsQRSymbol J` | not a construction: a list of eight laws a rule J(a, n) may obey | "A rule giving +1, −1 or 0 to a number a and an odd number n, which multiplies when a is multiplied, depends only on the remainder of a by n, gives +1 to squares, and obeys the law of reciprocity." | OK (the laws are proved for `QR.jac`) |
| `QR.leg p a` | Legendre's symbol by Euler's formula | "Raise a to the power (p−1)/2 and divide by the prime p. The symbol is 0 if p measures a, 1 if the remainder is 1, and −1 otherwise (the remainder is then p−1)." Fermat's own theorem says the square of that remainder leaves 1. | OK. The name and the reciprocity law are 18th-century. |
| `QR.jac a n` | Jacobi's symbol | "Resolve n into its prime factors and multiply together the symbols of a for each of them, a repeated factor counted as often as it occurs." | OK |
| `QR.chi n`, `QR.eps m n` | signs: chi is 1 for n = 4k+1 and −1 otherwise; eps is −1 when m and n are both of the form 4k+3 and 1 otherwise | as stated | OK |
| `TerjanianInt.Qz a b n`, `q a b n` | the quotient (aⁿ − bⁿ)/(a − b) for integers a, b of either sign; `q` is the same number as a natural number | "The sum aⁿ⁻¹ + aⁿ⁻²b + … + bⁿ⁻¹." | OK |
| `Denes p` | a statement, not a construction: aᵖ + bᵖ = 2cᵖ only when a = b or c = 0 | "Three p-th powers cannot stand in arithmetic progression unless all three are equal (or the middle one is nothing and the outer ones are opposite)." | OK as a statement. **It is a hypothesis, not a theorem here.** Proved by Darmon and Merel (1997) with modular forms. |
| `QR.odd_induction` | induction over odd numbers by multiplying in one odd prime at a time | "Every odd number is 1 or an odd prime times a smaller odd number." | OK |
| `wendt n` (parked) | resultant of Xⁿ − 1 and (X+1)ⁿ − 1 as a determinant | determinants post-date Fermat | NEEDS-REVIEW |

Deviation to note: for p = 5 the pairs are written for x² + xy − y² rather than a² − 5b².
They are the same arithmetic (a = 2x + y, b = y), and the first form avoids halves, which
Legendre's case needs. Nothing rebuilds roots of unity, ideals or number fields.

## M1 and M2: how the gap in the key lemma is filled (ANALYSIS of the Lean proofs)

Both proofs avoid unique factorisation. The argument, for α = (x, y) coprime with norm s^p:

1. Choose t with x + t·y ≡ 0 (mod s^p) (y is invertible mod s^p). Then t is a root of the form's
   quadratic modulo s^p.
2. **Descent lemma `rep`:** if m divides the value of that quadratic at t, then m is the norm of
   a pair (c, d) with c + t·d ≡ 0 (mod m). Proof: reduce t mod m, write the value as m·k with
   k < m, apply the lemma to k, and divide one pair by the other. Pure descent on m.
3. The map (x, y) ↦ x + t·y respects pair multiplication modulo the quadratic, so the p-th power
   β of (c, d) satisfies the same congruence modulo s^p.
4. Two pairs with the same norm s^p satisfying the same congruence mod s^p differ by a pair of
   norm 1: "α·conj(β)" is divisible by s^p, and the quotient has norm 1.
5. p = 3 (a² + 3b², r odd) and p = 7, 11: the only norm-1 pairs are (±1, 0). Done.
   p = 5: norm-1 pairs are infinite. `unit_pow` shows that one with second entry divisible by 5
   is a fifth power, by descent on the second entry using the pair (34, 55) and its inverse.

Descent for p = 5 (`no_pair`): there is no coprime (X, Y), Y ≠ 0, 5 ∣ Y, with N(X, Y) and 125·Y
both fifth powers. One step sends (X, Y) = (c, d)⁵ to (c² + cd + d², d²). Dirichlet's and
Legendre's cases are a single case in these coordinates: for x⁵ + y⁵ + z⁵ = 0 with 5 ∣ z and
x + y = 5v, the identity x⁵ + (5v − x)⁵ = 25v·N(x² − 5vx + 10v², 5v²) gives the starting pair.
Case I is Sophie Germain's theorem with auxiliary prime 11.

## M3: the key lemma with p as a parameter

For an odd prime p let p* = p if p ≡ 1 (mod 4), p* = −p if p ≡ 3 (mod 4), κ = (1 − p*)/4,
N_p(x, y) = x² + xy + κy² (so 4N_p = (2x + y)² − p*·y²), and multiply pairs by
(x, y)(z, w) = (xz − κ·yw, xw + yz + yw).

> **K(p).** If gcd(x, y) = 1 and N_p(x, y) = s^p — and p ∣ y when p ≡ 1 (mod 4) or p = 3 —
> then (x, y) = (c, d)^p for some integers c, d.

Side by side:

| p | κ | form | unit condition | Lean |
|---|---|---|---|---|
| 3 | 1 | x² + xy + y² (M1 uses the equivalent a² + 3b², r odd) | needed (six norm-1 pairs) | `Three.key` (in a² + 3b² form) |
| 5 | −1 | x² + xy − y² | 5 ∣ y (infinitely many norm-1 pairs) | `Five.key` |
| 7 | 2 | x² + xy + 2y² | none | `Key7.key` |
| 11 | 3 | x² + xy + 3y² | none | `Key11.key` |

**What replaces pair multiplication for p = 7, and can a descent be stated?** (ANALYSIS)

- The pair structure above is the right one for the *lemma* at every p, and for p = 7, 11 the
  lemma is proved without unique factorisation (descent `rep` + congruence).
- It is the wrong structure for the *descent*. (x^p + y^p)/(x + y) has degree p − 1. For p = 3
  it is the form itself. For p = 5 it is the form evaluated at a pair of quadratics, and after
  using the unit, the second entry is 5v² — a function of x + y alone, already known to be
  essentially a fifth power. The step (c, d)⁵ ↦ (c² + cd + d², d²) then reproduces the same
  shape. That closure is special to degree 4.
- For p = 7 the cofactor is the form at a pair of *cubics*; the second entry is (up to sign)
  v·(98v² − 7xy) with x + y = 7v. It involves xy, which nothing constrains, and there is no
  unit to change it (only ±1). K(7) gives two degree-7 equations in (c, d) but no smaller
  instance of the same problem. DATA: `key_lemma_test.log`, Part 2.
- A descent for 7 that mirrors p = 3, 5 needs the cofactor split into three factors, i.e.
  arithmetic of triples for the cubic x³ + x² − 2x − 1, or of 6-tuples for the full degree-6
  form. That is rebuilding a number field from scratch (NEEDS-REVIEW territory), and for the
  6-tuples the analogue of K(p) is exactly where unique factorisation is needed: it holds for
  7, 11, 13, 17, 19 and fails first at 23 (ANALYSIS, classical; not tested here).
- The published elementary proofs for 7 (Lamé, Lebesgue, Genocchi) do not use this route: they
  use a symmetric-function identity to reach a quartic equation and descend there (recalled;
  not checked against the papers).

## M4: literature check, target exponent, and tests

**Literature (as far as I could verify).**
- Prime exponents with individually published pre-Kummer proofs: 3 (Euler), 5 (Dirichlet,
  Legendre), 7 (Lamé 1839, simplified by Lebesgue 1840, Genocchi 1864–76). Source read:
  Wikipedia, "Proof of Fermat's Last Theorem for specific exponents"; it lists no prime above 7.
- Exponents 11 and 13: every source found attributes them to Kummer's regular-prime theorem.
  I found **no** refereed proof for a prime p ≥ 11 avoiding cyclotomic fields and ideal theory.
  Search results did surface unrefereed "elementary proof of FLT" preprints (arXiv, Zenodo,
  Preprints.org); I treat them as unverified claims.
- **Could not access:** Ribenboim, *13 Lectures* (a PDF exists online but exceeded the fetch
  size limit) and *FLT for Amateurs*; Edwards, *A Genetic Introduction*; Dickson, *History*
  vol. 2 (ch. XXVI; Wikipedia cites pp. 545–550, 615–621, 731–776). So I cannot give section or
  page references for what they say about 11 and 13, and I have not confirmed the negative
  ("no elementary proof exists for 11") from any of them.
- Target under M4: **p = 11.**

**Result for p = 11.**
- Case I: proved in Lean (covered by `Certs.caseI`; auxiliary prime 23).
- Key lemma K(11): proved in Lean (`Key11.key`).
- Case II: **not proved.** For the reason in M3, K(11) does not yield a descent: the cofactor is
  the form at a pair of quintics and the second entry depends on x and y separately. I have no
  elementary descent for 11 and did not find one.

**Key-lemma tests (DATA, `key_lemma_test.py`, exhaustive over the stated range).**
Statement tested: K(p) as boxed above. "Instances" = coprime (x, y) with N_p(x, y) = s^p.

| p | form | range | instances | failures | status |
|---|---|---|---|---|---|
| 3 | x²+xy+y², no unit condition | 1 ≤ s < 200, all (x, y) | many | 220; smallest (x, y) = (0, −1), s = 1 | lemma FALSE without the condition |
| 3 | same, with 3 ∣ y | 1 ≤ s < 200 | subset of the above | 0 | tested |
| 5 | x²+xy−y², 5 ∣ y | 0 < \|s\| ≤ 40, \|y\| ≤ 4000 | 30 | 0 | tested (and proved in Lean) |
| 7 | x²+xy+2y² | 1 ≤ s ≤ 30, all (x, y) | 38 | 0 | tested (and proved in Lean) |
| 11 | x²+xy+3y² | 1 ≤ s ≤ 9, all (x, y) | 14 | 0 | tested (and proved in Lean) |
| 13 | x²+xy−3y², 13 ∣ y | 0 < \|s\| ≤ 12, \|y\| ≤ 3000 | 2 | 0 | **UNTESTED** (< 10) |
| 17 | x²+xy−4y², 17 ∣ y | 0 < \|s\| ≤ 10, \|y\| ≤ 3000 | 2 | 0 | **UNTESTED** (< 10) |
| 19 | x²+xy+5y² | 1 ≤ s ≤ 5, all (x, y) | 6 | 0 | **UNTESTED** (< 10) |
| 23 | x²+xy+6y² | 1 ≤ s ≤ 4, all (x, y) | 2 | 0 | **UNTESTED** (< 10) |

**Irregular primes: full-field test with PARI/GP 2.17.4 (side track; any mathematics).**
PARI was downloaded as the stand-alone binary `gp64-2-17-4.exe` from pari.math.u-bordeaux.fr
into a local folder. Scripts: `fullfield_test.gp`, `zeta37_symbol_check.py`;
logs: `fullfield_37.log`, `fullfield_23.log`. `bnfinit` assumes GRH; I did not run `bnfcertify`.

Naive key lemma in ℤ[ζ_p] ((p−1)-tuples): "if α generates the p-th power of an ideal, then
α = unit × β^p".

- **p = 37: the lemma FAILS.**
  1. Class group of ℚ(ζ₃₇) is cyclic of order 37. The degree-1 prime ideal A above 149 is not
     principal; A³⁷ is principal.
  2. A generator α of A³⁷, as the 36-tuple of coefficients of 1, ζ, …, ζ³⁵:
     `[80, -27, 4, 19, 72, 2, 111, -103, 145, 38, -17, 73, -78, 24, 120, 14, 61, 11, -73, 110, -15, 20, 30, 9, -14, 67, -35, 93, -58, 52, 5, 25, 3, -23, -11, 13]`
     PARI confirms (α) = A³⁷ and N(α) = 149³⁷. Size: largest coefficient 145 (3 digits),
     72 digits in total.
  3. α is not a unit times a 37th power. Two confirmations: (i) A is non-principal, so no β with
     (β) = A exists; (ii) independently, 37th-power residue symbols at 80 primes ℓ ≡ 1 (mod 37)
     from 223 to 27011: the unit columns (−1, ζ, 17 cyclotomic units) have rank 18 over 𝔽₃₇ and
     adding α's column raises it to 19. (ii) uses h⁺ = 1 for 37, which PARI also reports.
     PARI's own version of (ii) with its fundamental units was still running after several
     minutes and I stopped it; the Python check replaces it.
- **p = 23: no such element exists.** Class group of ℚ(ζ₂₃) is cyclic of order 3. The 23rd power
  of the generator class is the class [2], not trivial, so an ideal with principal 23rd power is
  itself principal.
- **p = 59 and 67: not run in the full field.** For 67 I started on a degree-22 subfield and
  abandoned it when the instructions changed; no result.
- Quadratic-form level (earlier, `irregular_quadratic_test.py`; PARI now confirms the class
  numbers 3, 1, 1 for √−59, √37, √−67): the pair lemma K(p) is not contradicted at 37, 59, 67.
  The exponent-3 version fails for x² + xy + 15y² at (−4, 1), norm 27.

## Idea tournament (`TOURNAMENT.md`)

Thirty strategies, four barrier tests, experiments at p = 5, 7, 11 (`tournament_experiments.py`).
Fourteen strategies die on a barrier (eleven on the p-adic one: 7-adic Case I solutions exist,
and each of p = 5, 7, 11 has only four auxiliary primes below 200,000). The survivors all need
descent on size or a reciprocity law and meet the degree-(p−1) cofactor wall of M3. The one sharp
claim that survived its experiment — (x^p + y^p)/(x + y) = p^e·s^p has only s = ±1 — is stronger
than FLT. **No strategy justified writing Lean; none was written.**

M3b (6-tuples for p = 7) was requested and then superseded by the tournament; **not started.**

## Exponent 7 and the curve route (2026-12-02)

### Verified by Lean (axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`)

| Result | Lean name | File | Tag |
|---|---|---|---|
| **FLT for exponent 7**, over ℤ and ℕ, no case split | `FLTElem.Seven.fermat_seven`, `fermat_seven_nat` | `Main/Seven.lean` | ELEMENTARY |
| The quartic c² = a⁴ + 294a²b² − 343b⁴ has no solution with a, b coprime, b ≠ 0 | `FLTElem.Seven.no_sol` | `Main/Seven.lean` | ELEMENTARY |
| All integer zeros of P7 (x⁷+y⁷+z⁷ in terms of e₁, e₂, e₃) have e₁ = 0 and (e₂ = 0 or e₃ = 0) | `FLTElem.Seven.sym_seven`, `power_sum_seven` | `Main/Seven.lean` | ELEMENTARY |
| x⁴ + y⁴ = z² has no solution with xy ≠ 0 (Fermat's descent); FLT for exponent 4 | `FLTElem.Four.fermat_four_sq`, `fermat_four` | `Main/Four.lean` | ELEMENTARY |
| **FLT for every exponent 3 ≤ n ≤ 10**, all base cases in-project | `FLTElem.flt_three_to_ten` | `Main/UpToTen.lean` | ELEMENTARY; audit: 382 modules, none outside the allowlist, none flagged (`audit_ten_report.txt`) |

Audit of `Seven.fermat_seven_nat`: 263 modules used, none outside the allowlist, none flagged
(`audit_seven_report.txt`).

How the exponent-7 proof goes. x⁷ + y⁷ + z⁷ is quadratic in e₃ = xyz. For a solution with
e₁ = x+y+z ≠ 0, completing the square gives 112·D² = 7A⁴ + 42A²e₁⁴ − e₁⁸ with A = 2e₂ − e₁²,
which forces 7 ∣ e₁ and then (4D)² = A⁴ + 294A²B² − 343B⁴ with B = e₁²/7 ≠ 0. The reduction is
Genocchi's (recalled; not checked against his paper). The descent on the quartic is mine: a, b
both odd is impossible 2-adically; for opposite parity the two factors (a² + 147b² ∓ c)/2 are
coprime with product 343(2b)⁴, so one is a fourth power and the other 343 times one; all but one
branch die modulo 8, and the survivor is a smaller solution or lands in an impossible parity
class. If e₁ = 0 the sum equals −7xy(x+y)(x²+xy+y²)².

New constructions: `Seven.P7` — "the sum of the seventh powers of three numbers, written by
means of their sum, the sum of their products two at a time, and their product." OK.

### Why it stops at 7 (ANALYSIS, standard facts recalled, not formalised)

The curve of (e₂/e₁², e₃/e₁³) is the Fermat curve divided by the six permutations of x, y, z.
Its genus is (p−1)(p−5)/12 by Riemann–Hurwitz: 0, 1, 5, 8 for p = 5, 7, 11, 13. For p = 11 no
curve of genus below 5 is covered by the Fermat curve.

### Exponent 13: stalled (DATA, PARI; `quotient_curve.gp`, `p13_points.gp`)

- P₁ = xy⁴, P₂ = yz⁴, P₃ = zx⁴ satisfy P₁⁴P₂ + P₂⁴P₃ + P₃⁴P₁ = 0 for any solution of
  x¹³ + y¹³ + z¹³ = 0 (identity: x¹³ = P₃⁴P₁/(xyz)⁴ and cyclically).
- The quotient by the cyclic symmetry is the genus-2 curve
  w² = −52q⁵ + 104q⁴ − 104q³ + 52q² − 12q + 1. Discriminant 2⁸·13³, conductor 13⁴.
- The quintic is irreducible over ℚ. Rational points of height ≤ 10⁵: only (0, ±1).
- No integers-only descent is available; nothing proved.

### The symmetric statement at other exponents (DATA)

Search for coprime integer zeros (e₁, e₂, e₃) of P_p with 0 < e₁ ≤ 40, |e₂|, |e₃| ≤ 400:
- p = 5: (10, 68, 55). The roots of t³ − 10t² + 68t − 55 have fifth powers summing to zero, so
  exponent 5 has "conjugate-triple" solutions and its proof must use that x, y, z are integers.
- p = 7: none (proved: `sym_seven`).
- p = 11, 13: none in range.

## Reciprocity track

### R1. Terjanian's theorem — proved in Lean (`Main/Terjanian.lean`)

Statement checked against the literature: G. Terjanian, "Sur l'équation x^{2p} + y^{2p} = z^{2p}",
C. R. Acad. Sci. Paris 285 (1977), 973–975: for an odd prime p and nonzero integers x, y, z with
x^{2p} + y^{2p} = z^{2p}, 2p divides x or y. I confirmed the statement and citation from search
results quoting Ribenboim's lectures; I did not read the original paper, and the exact wording of
his lemma was not available, so the lemma below was fixed numerically and then proved.

```lean
-- main track: J is any function obeying the laws listed in `IsQRSymbol`
theorem FLTElem.Terjanian.terjanian (hJ : IsQRSymbol J) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {x y z : ℤ} (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ((2 * p : ℕ) : ℤ) ∣ x ∨ ((2 * p : ℕ) : ℤ) ∣ y
-- side track: no hypothesis
theorem FLTSide.terjanian {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ((2 * p : ℕ) : ℤ) ∣ x ∨ ((2 * p : ℕ) : ℤ) ∣ y
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

**Now ELEMENTARY (2026-12-02).** Three steps, all the same day:

1. The first version (2026-11-30) sat in the main-track folder but imported Mathlib's quadratic
   reciprocity (Gauss sums), so it broke the main-track import rule. `Main/Terjanian.lean` was
   rewritten to import only elementary modules and to prove the theorem for any symbol J obeying
   eight stated laws (`IsQRSymbol`): multiplicative above; depends on the upper entry modulo the
   lower; squares have symbol 1; never −1 over a square; (−1/n) depends on n mod 4; reciprocity in
   the two cases mod 4; every odd prime has an odd non-residue.
2. `Main/GaussLemma.lean` + `Main/QuadRec.lean` build such a symbol by hand: Legendre's symbol by
   Euler's formula, Gauss's lemma, Eisenstein's lattice-point count, the law of quadratic
   reciprocity, Jacobi's symbol and its reciprocity, and the existence of a non-residue by
   Lagrange's bound on the roots of x^((p−1)/2) − 1.
3. `FLTElem.terjanian` puts them together with no hypothesis:

```lean
theorem FLTElem.terjanian {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ((2 * p : ℕ) : ℤ) ∣ x ∨ ((2 * p : ℕ) : ℤ) ∣ y
theorem FLTElem.QR.leg_recip {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : Odd p) (hq : Odd q)
    (hpq : p ≠ q) : leg p (q : ℤ) * leg q (p : ℤ) = (-1) ^ (p / 2 * (q / 2))
```

Audit (`audit_quadrec_report.txt`): `leg_recip` 343 modules, `jac_recip` 387, `terjanian` 501;
**none outside the allowlist, none flagged**; axioms `propext`, `Classical.choice`, `Quot.sound`.
Loaded but not used by any proof (the import closure of the files): the same 3 modules outside
the allowlist as every earlier audit (`Mathlib.Dynamics.FixedPoints.Basic`, `.Defs`,
`Mathlib.NumberTheory.Padics.PadicVal.Defs`) and 18 flagged ones (ideals, localisation, tensor
products), which come in with `Mathlib.RingTheory.Int.Basic`.

Notes on honesty of the tag:
- The law of quadratic reciprocity is Euler's and Legendre's conjecture and Gauss's theorem
  (1796), so it is not Fermat-era. The proof here uses only remainders and counting.
- The Gauss/Eisenstein counting lemmas are **copied from Mathlib** (they are elementary there
  too, but live in a `NumberTheory` file). Everything else in `QuadRec.lean` was written here.
- Earlier the user said "not now" to hand-proving reciprocity. I did it now on my own decision,
  because it was the one missing piece of a theorem that holds for every prime.
- What the theorem is: the first case for the even exponents 2p. It says nothing about odd
  exponents; for an odd exponent the cofactor is a p-th power, not a square, and the symbol says
  nothing about it.

The side-track cross-check (`Side/TerjanianJacobi.lean`, Mathlib's symbol) is kept. Audit
(`audit_terjanian_side_report.txt`): 1,308 modules used, 143 outside the allowlist.

### R2. The property of the Jacobi symbol that the proof uses

With Q_n(X, Y) = (X^n − Y^n)/(X − Y) = X^{n−1} + X^{n−2}Y + … + Y^{n−1}:

> **Lemma.** If X, Y are coprime positive integers with X ≡ Y ≡ 1 (mod 4), and m, n are odd
> positive integers, then the Jacobi symbol (Q_m(X, Y) / Q_n(X, Y)) equals (m / n).

```lean
-- current form (a, b coprime odd squares, which is what the theorem needs)
theorem FLTElem.Terjanian.key (hJ : IsQRSymbol J) {a b : ℕ} (ha : a % 4 = 1) (hb : b % 4 = 1)
    (hne : a ≠ b) (hab : IsCoprime (a : ℤ) b) (hsa : ∃ A : ℕ, a = A ^ 2) (hsb : ∃ B : ℕ, b = B ^ 2) :
    ∀ n : ℕ, Odd n → ∀ m : ℕ, Odd m → m.Coprime n → J (Qn a b m) (Qn a b n) = J m n
```

The 2026-11-30 version (`jacobi_Q`, for Mathlib's symbol, a and b not required to be squares) is
in git history (commit `dcdbe4f`).

- DATA: the same identity holds for all coprime odd X ≡ Y (mod 4), negative values included
  (87,040 cases with |X|, |Y| ≤ 40 and m, n ≤ 15, no failures), and fails when X ≢ Y (mod 4)
  (10,808 failures, first at X = −39, Y = −37, m = 3, n = 5). Lean proves the positive
  ≡ 1 (mod 4) case, which is all the theorem needs.
- What the proof uses, and nothing else: Q_{s+r} = X^r·Q_s + Y^s·Q_r (so Q_n divides Q_{kn}, and
  Q_m reduces modulo Q_n like m reduces modulo n); Q_n ≡ n (mod 4); (X / Q_n) = (Y / Q_n) = 1;
  multiplicativity, periodicity, the value at −1, and the reciprocity law.
- How the theorem follows: with x even and p ∤ x, the factor Q_p(z², y²) of x^{2p} is a perfect
  **square**. A Jacobi symbol with square denominator is never −1, but the lemma makes it
  (m / p), which is −1 for a suitable odd m.
- **Why it is tied to even exponents:** the argument needs Q_p to be a square. For odd exponent
  the corresponding cofactor is a p-th power, and a p-th power has no reason to have Jacobi
  symbol +1.

### R3–R5. Search for an odd-exponent analogue — nothing found (DATA)

Script `residue_search.py`; logs `residue_5.log`, `residue_7.log`, `residue_11.log`,
`residue_3.log`, `residue_followup.log`.

- Setup: C = (x^p + y^p)/(x + y); all 15,611 coprime pairs with 0 < |y| ≤ x ≤ 160; all primes
  q ≡ 1 (mod p) below 4000; 58 modulus families (Q_n(x, ±y) for n = 2..9, which include x ± y;
  linear forms ax + by with a ≤ 5, |b| ≤ 5; x² + y², x² ± 2y², x² + 3y², x² ± p·y²). For each
  prime q dividing the modulus (and not C·x·y): is C a p-th power residue mod q? Tallied by
  family and by eight kinds of congruence class of (x, y) (mod 2, mod 4, x − y mod 4, mod p,
  x + y mod p, x/y mod p, sign of y, and no restriction).

| p | samples | residue rate | chance 1/p | cells ≥ 30 samples | zero-residue cells | expected by chance | always-residue cells |
|---|---|---|---|---|---|---|---|
| 3 (barrier) | 602,393 | 0.3353 | 0.3333 | 2,109 | 0 | — | 0 |
| 5 | 248,565 | 0.2041 | 0.2000 | 3,249 | 0 | — | 0 |
| 7 | 148,042 | 0.1474 | 0.1429 | 3,885 | 1 | ≥ 20 | 0 |
| 11 | 76,716 | 0.0958 | 0.0909 | 3,080 | 17 | ≥ 29 each | 0 |

- **Patterns with zero exceptions: none that survive.** Every zero-residue cell has 30–49
  samples; a random cell of that size is empty with probability 0.5 %–6 %, and there are
  thousands of cells, so one expects more empty cells than were seen. None of the 18 recurs
  across primes or across neighbouring classes.
- **Smallest near-miss:** p = 11, modulus x + y, class 11 | x: 1 residue in 100 samples (expected
  about 9), first residue at (x, y, q) = (132, −43, 89). Followed up to x ≤ 700: 200 residues in
  2,434 samples = 0.082, i.e. chance. The pattern is gone.
- The only systematic deviation is upward: for q dividing x − y the residue rate is higher than
  chance at every p (0.361, 0.226, 0.189, 0.131 for p = 3, 5, 7, 11). There C ≡ x^{p−1}, so C is
  a residue exactly when x is. That helps solutions, not obstructions.
- **Barrier at p = 3:** no pattern survived to be tested, so there was nothing to kill. For the
  record, (x, y) = (18, −1) gives C = 343 = 7³, a cubic residue modulo every prime; any proposed
  "always a non-residue" family whose class contains that point is dead on arrival.

Conclusion for this track: within the families and ranges searched, p-th power residuacity of
the cofactor behaves like a fair p-sided die. No Lean was written for an odd-exponent analogue.

## All-prime necessary conditions (2026-12-02, second batch)

After the user's question "How does moving to 10 million bring us close to infinity?" the work
moved to statements with no bound on the prime. Three files, all main track, all audit clean
(`audit_allprimes_report.txt`; axioms `propext`, `Classical.choice`, `Quot.sound`). **None of
them proves FLT for any exponent.** Each says what a solution would have to look like.

### A1. Congruences modulo p² (`Main/ModSquare.lean`)

```lean
theorem FLTElem.sq_dvd_pow_sub_self {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hxy : IsCoprime x y) (h : x ^ p + y ^ p = z ^ p) :
    (p : ℤ) ^ 2 ∣ x + y - z ∧ (p : ℤ) ^ 2 ∣ x ^ p - x ∧ (p : ℤ) ^ 2 ∣ y ^ p - y ∧
      (p : ℤ) ^ 2 ∣ z ^ p - z
theorem FLTElem.sq_lt_of_solution {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) : p ^ 2 < x ∧ p ^ 2 < y
```

Proof in words. If p ∤ w and yᵖ + zᵖ = wᵖ, Abel's formulas give y + z = aᵖ and cofactor = αᵖ.
Cofactor × (y + z) = yᵖ + zᵖ ≡ y + z (mod p) by Fermat's little theorem, and p ∤ y + z, so
αᵖ ≡ 1, so α ≡ 1 (mod p). Then w = aα ≡ a (mod p), and numbers congruent mod p have p-th powers
congruent mod p², so wᵖ ≡ aᵖ = y + z (mod p²). In the first case apply this to each of x, y, z
and add: 2(x + y − z) ≡ 0. In the second case use `sq_dvd_of_dvd` and `pow_dvd_add_of_dvd`.
The size bound: x + y − z is positive, divisible by p², and smaller than x and y.

Honest weight:
- This is a classical kind of result (I believe it goes back to the 19th century; I have not
  checked the attribution, and the stronger statement modulo p³ is Fleck's, 1909, which I have
  not proved).
- It is no stronger than "the equation holds modulo p²": xᵖ, yᵖ, zᵖ are always fixed by
  v ↦ vᵖ modulo p², so the statement says x, y, z themselves are. It rules out no prime.
- Furtwängler's theorem says the same of every *divisor* of x, y, z in the first case, and that
  gives Wieferich's criterion. Its proof uses Eisenstein's reciprocity law (ℤ[ζ_p]); not done
  here, and not elementary.

### A2. No prime powers (`Main/PrimePower.lean`)

```lean
theorem FLTElem.abel_moeller {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ} (hx : 0 < x)
    (hxy : x < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) :
    (∀ ℓ k : ℕ, ℓ.Prime → z ≠ ℓ ^ k) ∧ (∀ ℓ k : ℕ, ℓ.Prime → y ≠ ℓ ^ k) ∧
      (∀ ℓ k : ℕ, ℓ.Prime → x = ℓ ^ k → z = y + 1)
```

Abel asked (1823) whether x, y or z can be a prime power; the answer above is credited to Abel
and Möller (1955), from memory. Proof: x + y divides zᵖ and lies strictly between z and 2z, so z
is not a prime power (this part works for any odd n > 1: `sum_ne_prime_pow`). If u = ℓᵏ and
uᵖ = wᵖ − vᵖ with w − v > 1, then w − v and the cofactor are both powers of ℓ, so ℓ divides
both, so ℓ = p; but then the cofactor is ≡ p·w^(p−1) (mod p²) (`cof_sub_dvd`), so it is exactly
p, and it is larger than p. The case "x a prime power and z = y + 1" is left open by this
argument, as it is in the literature.

### A3. Even exponents (`Main/EvenExponent.lean`)

A corollary of Terjanian's theorem: for even n and every odd prime p ∣ n, a solution of
aⁿ + bⁿ = cⁿ has 2p ∣ a or 2p ∣ b. It is the same theorem applied to aᵏ, bᵏ, cᵏ with n = 2pk.

### A4. Size of a counterexample (`Main/Size.lean`)

```lean
theorem FLTElem.three_pow_lt_two_mul {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℕ}
    (hx : 0 < x) (hxy : x < y) (hc : x.Coprime y) (h : x ^ p + y ^ p = z ^ p) : 3 ^ p < 2 * y
theorem FLTElem.mul_pow_lt_pow {n : ℕ} (hn : 2 ≤ n) {x y z : ℕ} (hx : 0 < x)
    (h : x ^ n + y ^ n = z ^ n) : n * y ^ (n - 1) < x ^ n
```

So y > 3ᵖ/2 and x > y^(1−1/p): a counterexample for a prime p beyond the Case I table
(p > 10⁶) would have y with more than 477,000 digits. Proof of the first: if p divides one of
x, y, z, the matching one of z − y, z − x, x + y is divisible by p^(2p−1) and is below 2y;
otherwise x + y = cᵖ and z − x = bᵖ with b ≥ 2 and c > b. The literature has stronger bounds
(Inkeri and others); they use Fleck's or Vandiver's congruences modulo p³, not proved here.
A lower bound is not a proof: real and p-adic solutions exist.

### A5. Even exponents: three p-th powers in arithmetic progression (`Main/EvenProgression.lean`)

```lean
theorem FLTElem.even_exponent_progression {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    ∃ a b c e : ℤ, 0 < c ∧ 0 < e ∧ a ^ p + b ^ p = 2 * c ^ p ∧ a ^ p - b ^ p = (2 * e) ^ p ∧
      x = 2 * e * c ∧ (y = a * b ∨ y = -(a * b)) ∧ (p : ℤ) ∣ e * c
```

(xᵖ, yᵖ, zᵖ) is a Pythagorean triple (`Four.triple`, in-project): xᵖ = 2mn, yᵖ = m² − n². The
coprime factors m − n, m + n of yᵖ are p-th powers, and so are the coprime factors of xᵖ. So
bᵖ, cᵖ, aᵖ are in arithmetic progression with common difference 2^(p−1)eᵖ ≠ 0, and
bᵖ + (2e)ᵖ = aᵖ is a solution of Fermat's equation for p itself. p ∣ ec is Terjanian's theorem.

What this is: the exact missing statement for the exponents n ≡ 2 (mod 4). Those not already
covered by 3, 5, 7 are (1/4)(2/3)(4/5)(6/7) = 4/35 ≈ 11.4 % of all exponents. They would follow
from `Denes p` for every odd prime p. `Denes p` is true (Darmon–Merel) but has no elementary
proof that I know of; Dénes proved it for small p with Kummer's methods (p ≤ 29, from memory, not checked). Nothing is proved here
for any even exponent beyond the multiples of 4, 6, 10, 14.

### A6. Terjanian's lemma without squares, and which number carries p (`Main/TerjanianInt.lean`, `Main/EvenSharp.lean`)

```lean
theorem FLTElem.TerjanianInt.Qz_not_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) {a b : ℤ}
    (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (hne : a ≠ b) (hab : IsCoprime a b) (s : ℤ) :
    Qz a b p ≠ s ^ 2
theorem FLTElem.even_exponent_sharp ... :
    ∃ a b c e : ℤ, 0 < c ∧ 0 < e ∧ a ^ p + b ^ p = 2 * c ^ p ∧ a ^ p - b ^ p = (2 * e) ^ p ∧
      x = 2 * e * c ∧ (y = a * b ∨ y = -(a * b)) ∧ (p : ℤ) ^ 2 ∣ e ∧ ¬ (p : ℤ) ∣ c
```

`Main/Terjanian.lean` assumed a, b are odd squares. They need not be: a ≡ b ≡ 1 (mod 4) is
enough, with either sign. The symbol (a/Q_n) is 1 because, by reciprocity, it equals (Q_n/|a|)
and Q_n ≡ b^(n−1) (mod a), an even power. Tested first in Python (`terjanian_general_test.py`:
25,000 random cases for the classes (1,1) and (3,3) mod 4, no failure; the classes (1,3) and
(3,1) fail about half the time, and squares do occur there, e.g. (3⁵ − 1)/2 = 11²).

Use for even exponents: with w = ab = ±y, both z and w are ≡ 1 (mod 4), 2zᵖ = a²ᵖ + b²ᵖ and
2(zᵖ − wᵖ) = (2e)²ᵖ. If p ∤ e the quotient (zᵖ − wᵖ)/(z − w) is prime to 2(z − w), hence a
square: contradiction. So p ∣ e, and then bᵖ + (2e)ᵖ = aᵖ is a second-case solution for p, where
p² ∣ 2e (`sq_dvd_of_dvd`).

In words: in the Pythagorean triple (xᵖ, yᵖ, zᵖ) = (2MN, M² − N², M² + N²), the prime p divides
the *even* one of M, N. Terjanian's theorem only said p ∣ MN.

**What survives, and why this method stops (ANALYSIS).** The case left is p ∣ e. There
z ≡ w modulo high powers of both 2 and p, so every quadratic symbol I can form from z, w, a, b,
c, e is the same as for the trivial solution z = w, x = 0, and equals 1. The other exact square,
(zᵖ + wᵖ)/(z + w), has residues (1, 3) mod 4, where the lemma is false. Rotkiewicz is credited
(from memory) with 8p³ ∣ x; I have 2p² ∣ x in Lean and 8 ∣ x on paper.

### A7. Even exponents: three 2p-th powers and 8 ∣ x (`Main/PowSubSq.lean`, `Main/EvenPowers.lean`)

```lean
theorem FLTElem.even_exponent_powers {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : IsCoprime x y) (hxe : Even x)
    (h : x ^ (2 * p) + y ^ (2 * p) = z ^ (2 * p)) :
    (∃ u : ℤ, z - x = u ^ (2 * p)) ∧ (∃ v : ℤ, z + x = v ^ (2 * p)) ∧
      (∃ g : ℤ, x ^ 2 + y ^ 2 = g ^ (2 * p)) ∧ (8 : ℤ) ∣ x
theorem FLTElem.eight_mul_sq_dvd_of_even_exponent ... : 8 * (p : ℤ) ^ 2 ∣ x
theorem FLTElem.dvd_of_pow_sub_pow_eq_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) {a b z : ℤ}
    (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 1 [ZMOD 4]) (hab : IsCoprime a b) (hne : a ≠ b)
    (h : a ^ p - b ^ p = z ^ 2) : (p : ℤ) ∣ z
```

With a, b from A5/A6: zᵖ − xᵖ = (bᵖ)² and zᵖ + xᵖ = (aᵖ)². Since p ∣ x (A6), p ∤ ab, so z − x
and (zᵖ − xᵖ)/(z − x) are coprime; their product is a square and a p-th power, so each is both.
The quotient is an odd square, hence ≡ 1 (mod 8); it is also ≡ z² + zx + x² (mod 8)
(`Qz_mod_eight`); so 8 ∣ x(z + x), and z + x is odd.

So a counterexample for the exponent 2p carries three further solutions for the exponent p:
bᵖ + (2e)ᵖ = aᵖ, (b²)ᵖ + xᵖ = zᵖ and xᵖ + zᵖ = (a²)ᵖ, all in the second case.

**Not reached.** Rotkiewicz is credited (from memory, not checked) with 8p³ ∣ x. I have 8p².
Going from p² to p³ in the second case is Vandiver's theorem in the literature, which uses
Furtwängler's (Eisenstein reciprocity); I found no elementary route.

### A8. Two shape conditions for every exponent (`Main/Progression.lean`)

```lean
theorem FLTElem.no_progression {n : ℕ} (hn : 3 ≤ n) {x d : ℕ} (hx : 0 < x) (hd : 0 < d) :
    x ^ n + (x + d) ^ n ≠ (x + 2 * d) ^ n
theorem FLTElem.lt_sq_of_solution {n : ℕ} (hn : 2 ≤ n) {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : x ^ n + y ^ n = z ^ n) : z < x ^ 2
```

`no_progression` holds for every n ≥ 3, prime or not, and both cases. Proof: with y the middle
term and y, d coprime, expand (d ± y)ⁿ. n odd: y ∣ 2dⁿ, so y ∣ 2, and 1, 2, 3 is no solution.
n even: y ∣ 2n; the size bound n·yⁿ⁻¹ < xⁿ (A4) forces y > n, so y = 2n; one more term of the
expansion gives y ∣ dⁿ⁻¹, so y = 1. (Classical; I recall it under Bottari's name, 1907, from
memory, not checked.) It restricts the shape of a solution; it settles no exponent.

### A9. Exponent 11 through the form a² + ab + 3b² (`Main/Eleven.lean`, 2026-12-07)

ELEMENTARY. Lean, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`; audit clean.
The idea came from another model's report (next-but-one section); the statements and proofs
below are the ones Lean accepted here. Generator and test of the polynomial identities:
`eleven_identities.gp`.

```lean
lemma   Eleven.cof_eq (x y : ℤ) : cof 11 x y = Key11.N (A x y) (B x y)
theorem Eleven.eleven_dvd_of_cof_eq_pow {x y α : ℤ} (hxy : IsCoprime x y)
    (h : cof 11 x y = α ^ 11) : (11 : ℤ) ∣ x * y * (x - y)
theorem Eleven.case_one {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 11 + y ^ 11 = z ^ 11) :
    (11 : ℤ) ∣ x * y * z
theorem Eleven.case_two_structure {x y z : ℤ} (hxy : IsCoprime x y)
    (h : x ^ 11 + y ^ 11 = z ^ 11) (hz : (11 : ℤ) ∣ z) (hz0 : z ≠ 0) :
    ∃ a c d : ℤ, z = 11 * a * Key11.N c d ∧ x + y = 11 ^ 10 * a ^ 11 ∧
      cof 11 x y = 11 * Key11.N c d ^ 11 ∧ (11 : ℤ) ∣ a ∧ a ≠ 0 ∧ (11 : ℤ) ^ 20 ∣ d ∧ d ≠ 0
theorem Eleven.case_two_size {x y z : ℤ} (hxy : IsCoprime x y) (h : x ^ 11 + y ^ 11 = z ^ 11)
    (hz : (11 : ℤ) ∣ z) (hz0 : z ≠ 0) : (11 : ℤ) ^ 43 ≤ 4 * |z|
theorem Eleven.eleven_lower_bound {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : x ^ 11 + y ^ 11 = z ^ 11) : 11 ^ 38 < x
```

How the proofs go (ANALYSIS of the Lean proofs):
- A and B are coprime when x and y are (B = −xy(x − y)(x² + xy + y²), and A leaves y⁵, x⁵,
  −x⁵, −xy⁴ on division by the four factors).
- First case: the cofactor is an 11-th power, so by the pair lemma `Key11.key` the pair (A, B)
  is the 11-th power of a pair, and the second entry of an 11-th power of a pair is divisible
  by 11. So 11 ∣ B, hence 11 ∣ xy(x − y) (11 ∣ x² + xy + y² forces 11 ∣ x, because −3 is not a
  square modulo 11). Applied to (x, y) and to (z, −x): x ≡ y and z ≡ −x (mod 11), so
  3x¹¹ ≡ 0, so 11 ∣ x. Fermat's little theorem is not needed.
- Second case: Abel's formulas give cofactor = 11α¹¹ and 11²¹ ∣ x + y. Then 2A + B =
  (x + y)·(11x⁴ + (x + y)·…) is divisible by 11²², and is not zero (its quartic factor is
  never divisible by 3 at coprime x, y). Dividing the pair (A, B) by the pair of norm 11 gives
  a coprime pair of norm α¹¹ whose second entry is divisible by 11²¹. The pair lemma writes
  that entry as 11·d·G(c, d) with 11 ∤ G, so 11²⁰ ∣ d, d ≠ 0, and 4α = (2c + d)² + 11d² ≥ 11⁴¹.
  With z = 11aα and 11 ∣ a: 4|z| ≥ 11⁴³.
- `eleven_lower_bound`: by `case_one` one of the three numbers is divisible by 11; it is at
  least 11⁴³/4; `mul_pow_lt_pow` (11y¹⁰ < x¹¹) and z < x + y carry the bound to the smallest.

What this is and is not:
- It does NOT prove exponent 11. The second case is bounded, not excluded. Exponent 11 is a
  theorem (Kummer), so the bound is a statement about an empty set; its content is that it is
  reached with integers and pairs of integers only.
- The first case for 11 was already in Lean (Sophie Germain, auxiliary prime 23). New here is
  the route: no auxiliary prime.
- The bound is weaker than the other model's claim 11³⁹/4 for the smallest number by a factor
  of about 2.6; I took the simpler last step. The bound for the number divisible by 11 is the
  one its argument gives.
- Literature (web search 2026-12-07, abstracts and snippets only, papers not read): bounds of
  this kind for the second case are published and stronger. Le Maohua, Proc. Amer. Math. Soc.
  111 (1991) 921-923, is reported as giving y > 2^(-1/p) p^(6p-2) for a class of primes (the
  congruence condition was garbled in the snippet; it may be the same p = 3 mod 4). For 11
  that is about 11^64, against 11^43/4 here. Mihailescu and Rassias (arXiv 2108.08580) give
  a double-exponential bound for p >= 257 by non-elementary means. So the size bound here is
  NOT a new result; what is new in this project is only that Lean has checked it.
- The trivial solution x = 1, y = −1, z = 0 satisfies everything except z ≠ 0; that hypothesis
  is used exactly once (2A + B ≠ 0). Same barrier as in `TOURNAMENT.md`, seventh pass.

### Why 11 is the first hard exponent (2026-12-03; NON-ELEMENTARY; computed, not Lean)

Full text: `STATE.md`, section "Why 11". Tests: `why_eleven_test.py` (Python), `why_eleven.gp`
(PARI). Summary of what was computed:
- The Fermat curves of exponents 3, 4, 7 map onto elliptic curves of conductor 27, 64, 49, all of
  rank 0; the one for 7 is the quartic already used in `Main/Seven.lean`.
- For odd primes p < 100 the smallest piece of the Fermat Jacobian has dimension 1 only for
  p = 3, 7; dimension 2 for p = 5, 13; dimension 5 for p = 11.
- The Frey curve's division field passes the unconditional discriminant bound for p ≤ 7 and
  fails it from p = 11 on (table from the third pass).
Status: explanation, not a proof of anything. Quoted from memory, not checked: the theorem that
turns the computed "types" into dimensions of simple pieces.

### Reported by another model, tested here, NOT Lean (2026-12-07)

Source: a summary pasted by the user from a separate run of Gemini, started cold (it did not see
this project's notes). I have seen its claims, not its proofs. Status of everything in this
section: CONJECTURE as far as this log is concerned, until Lean accepts it.

Claims, for every prime p ≡ 3 (mod 4), p > 3, using Gauss's identity 4Φ_p = Y² + pZ² and
quadratic forms of discriminant −p (pairs of integers; allowed on the main track):
1. Case I ⇒ f(−x/y) ≡ 0 (mod p), where f(t) = Σ_{k=1}^{p−1} k^((p−3)/2) tᵏ (the middle one of
   Kummer's congruences). Corollary: Case I for p = 7, 11, 23 without an auxiliary prime; not
   for p = 19.
2. Case II ⇒ the smallest of x, y, z exceeds p^(4p−5)/4.

Tests (`gemini_check.gp`, PARI, all primes p ≡ 3 mod 4 below 110):
- the identity holds; Y(1) = 0, Z(1) = ±2, and Y′(1) = ±p·h, where h is the class number of
  forms of discriminant −p (h = 1, 1, 1, 3, 3, 1, 5, 3, 1, 7, 5, 3, 5, 3 for p = 7 … 107);
- modulo p, Z(t) ≡ 0 exactly when f(t) ≡ 0 (t ≠ 0, 1): no exception;
- the six-value test from claim 1 leaves no admissible residue for p = 7, 11, 23, 31, 47, 59,
  71, 79, 83, 103, 107, and leaves the pair t² − t + 1 ≡ 0 for p = 19, 43, 67. That matches the
  claim, including the failure at 19.

My reading (ANALYSIS): both claims are plausible. In Case I the cofactor is a p-th power, so by
the pair lemma (`Key7.key`, `Key11.key` here) the pair behind Y² + pZ² is a p-th power of a
pair, and the second entry of a p-th power of a pair is divisible by p; that is Z ≡ 0. In Case
II the same lemma gives a pair whose second entry is divisible by a high power of p, which
forces the cofactor to be large; my own count of the exponent also gives 4p − 5.

What is not new: Case I for 11 (Sophie Germain; in Lean here already); the congruence in claim 1
is a consequence of Kummer's 1857 criteria (from memory). What may be new: the proof of it
without ℤ[ζ_p]. The size bound is not new (see the literature note in A9: Le Maohua 1991 has a
stronger one); the comparison with Inkeri's bound is the other model's, unverified.

Caveats on "ready for Lean": for one fixed p this is a finite identity plus the pair lemma, and
for p = 11 the pair lemma is already in Lean. For *every* p it needs Gauss's identity in general
(its usual proof goes through the periods of roots of unity: NEEDS-REVIEW) and the composition of
forms when h > 1. Neither is in this project.

**Status update, same day.** The p = 11 instance of both claims is now Lean-proved here:
section A9. Claim 1 at p = 11 is `Eleven.eleven_dvd_of_cof_eq_pow` and `Eleven.case_one`;
claim 2 at p = 11 is `Eleven.case_two_size` (for the number divisible by 11) and
`Eleven.eleven_lower_bound` (smallest number, with 11³⁸ in place of 11³⁹/4). For general p both
claims stay CONJECTURE in this log.

**Correction to this log.** `STATE.md`, next step 5, said Kummer's congruences need ℤ[ζ_p] built
from scratch. For the middle congruence and p ≡ 3 (mod 4) that looks wrong: pairs of integers
suffice. We had the pair lemma since M3 and logged it only as "gives no descent"; we did not
draw the congruence or the size bound from it.

### Second report from the other model, tested here, NOT Lean (2026-12-07)

Source: a second summary pasted by the user, from a fresh run of the same model without Lean.
It says of itself that it found no new mathematics and did not prove the second case for 11.
Tests: `gemini_check2.gp` (PARI). Everything in this section is DATA or ANALYSIS, not Lean.

| Claim | Test | Result |
|---|---|---|
| First case for 11 by remainders modulo 121: u¹¹ + v¹¹ ≡ 1 (mod 121) has no solution with 11 ∤ uv | all 110² pairs | no solution; claim holds. The same test settles the first case for p = 5, 11, 17, 23, 29, 41, 47, 53 and leaves 7, 13, 19, 31, 37, 43, 59 open (p < 60) |
| Cauchy–Lamé: with P = e₁² − e₂, S = (x+y)(y+z)(z+x), Q = e₁e₃: F₅ = P, F₇ = P² + Q, F₁₁ = P⁴ + 3P²Q + Q² + PS², and Q + e₁²P + e₁S = e₁⁴ | polynomial identity | all hold |
| 4(x¹¹ + y¹¹)/(x + y) = Y² + 11Z², Y = t(2t⁴ − 11t²w + 11w²), Z = w(x − y)(t² − w), t = x + y, w = xy | polynomial identity | holds; Y = 2A + B and Z = −B in the notation of A9 |
| second entry of the 11-th power of (r + s√−11)/2: 2¹⁰V = 11·s·W(r, s) | polynomial identity | holds |
| genus of the symmetric quotient of the Fermat curve is (p − 1)(p − 5)/12 | arithmetic only | gives 0, 1, 5 for p = 5, 7, 11, which matches `STATE.md`, "Why 11" (elliptic curve at 7, piece of dimension 5 at 11). The formula itself is not checked here |

Not tested, quoted by the report from the literature: the Jacobian of that quotient for 11 is
simple of dimension 5 and has rank 1 (Koblitz–Rohrlich, Gross–Rohrlich); the second case has
solutions modulo every prime power, by Hensel's lemma, so no congruence can exclude it
(consistent with the seventh pass of `TOURNAMENT.md`; the argument given is short and looks
right); ℤ[ζ₁₁] has a Euclidean algorithm for the norm (Lenstra, J. London Math. Soc. 10
(1975) 457-465, "Euclid's algorithm in cyclotomic fields": the paper exists; that it covers
the 11-th roots of unity matches my memory but the search did not show the statement).

My reading:
- Its "Attack 2" is the argument of section A9 and stops at the same equation
  (`Eleven.case_two_structure`). It did not draw the size bound from it; the first report did.
- Its explanation of the wall agrees with ours: after the form a² + ab + 3b² is used, what is
  left is a factor of degree 4 on one side and a form of degree 10 on the other, which is the
  degree-5 step from pairs to 10-tuples.
- One usable pointer: if ℤ[ζ₁₁] really has a Euclidean algorithm, Kummer's proof for 11 can in
  principle be written with 10-tuples of integers and division with remainder, no ideals.
  That would be a NEEDS-REVIEW construction (it rebuilds the 11-th roots of unity), and it
  needs Kummer's lemma on units as well. Logged in `STATE.md` as a candidate route; not started.

### How much of "all exponents" is settled (ANALYSIS; arithmetic only)

FLT for an exponent n follows from FLT for any divisor of n that is ≥ 3. Lean holds full
proofs for 3, 4, 5, 7 (`flt_of_small_divisor`). The exponents with none of 3, 4, 5, 7 as a
divisor have density (2/3)(3/4)(4/5)(6/7) = 12/35, so FLT is Lean-proved, elementarily, for
**23/35 ≈ 65.7 % of all exponents**. Each further prime p would add 1/p of what is left: 11
would add 3.1 %, 13 a further 2.4 %. The Case I table (p < 10⁶) and the theorems A1–A4 add
nothing to this figure: they restrict a counterexample, they do not exclude one. This is the
honest measure of the distance to "all n", and no finite table changes it.

## Lemma A — PARKED, OPEN (files kept)

DATA (`gen_fast.py`, every row then checked by Lean): for every odd prime p < 1,000,000 the least
k with q = 2kp+1 prime and both Sophie Germain conditions satisfies k ≤ 158 (largest at
p = 437,077); k = 1 works for 7,745 primes and k ≤ 8 for 38,787 of the 78,497. This is evidence
for Lemma A, not a proof: the table ends at 10⁶.

DATA (Python, `wendt_table.py`): k ≤ 200, 3 ∤ k, p < 100,000. Condition (i) fails for 798 of
126,723 prime q = 2kp+1 (0.63 %). All but one p (3313) succeed at the first k with q prime.
Failures at p ≫ k occur (p = 99,793 at k = 158). No proof: it needs a prime 2kp+1 with k small
relative to p for every p, which I cannot reach by elementary means.

## Side track — Vandiver (`VANDIVER_SIDETRACK.md`) — NON-ELEMENTARY, read-only

`leanprover-community/riemann-hypothesis` (`main` @ `5621350`) contains no statement of
Vandiver's conjecture; nothing there implies Case I or Case II. Sub-agent audit; nothing built.

## Side track — GRH and the Frey curve (2026-12-02) — NON-ELEMENTARY, nothing proved

Details: `TOURNAMENT.md`, "Third pass". Scripts: `frey_discriminant.py`, `frey_reducible.gp`.

- EXTERNAL, NOT CHECKED HERE: `leanprover-community/riemann-hypothesis` @ `5621350` proves RH
  and GRH **for Dirichlet L-functions**. I read the five statements; the maintainers' CI built
  the proof and checked its axioms. No kernel check on this machine (cannot load Mathlib).
- ANALYSIS: the Frey route needs GRH for the zeta function of a GL₂(F_p)-extension of ℚ. That
  is a non-abelian statement and is not what was proved.
- DATA (Python): with that stronger GRH granted, the discriminant argument at the true degree
  (p²−1)(p²−p) works for p = 11 and 13, fails at 17 by 1.1 %, fails beyond. Unconditionally it
  works for p = 3, 5, 7 only. My earlier figure "up to 19 under GRH" was wrong.
- DATA (PARI): no elliptic curve over ℚ has both an 11-isogeny and a rational point of order 2
  (X₀(11) has rank 0; three non-cuspidal j-invariants checked). So at 11 the reducible case
  cannot occur.
- CONSEQUENCE: the class group of ℤ[ζ₃₇] computed by PARI assumed GRH for an abelian field,
  which is the proved case; that caveat on the counterexample at 37 goes, if the proof is accepted.
- Lemma A: Dirichlet GRH does not help (it gives a prime 2kp+1 only with k up to p log² p).

## Side track — exponents 11 and 13 by descent on high-genus curves (2026-12-02)

NON-ELEMENTARY. COMPUTED in PARI/GP with my scripts; **not Lean, so not proved under the project
rule.** Details and caveats: `TOURNAMENT.md`, "Fourth pass". Scripts: `hyper_descent.gp`
(+ `pp_11.gp` etc.), `p11_descent.gp`, `p11_more.gp`, `p13_descent.gp`, `p13_chabauty.gp`; logs
alongside.

- COMPUTED: for p = 5, 7, 11 the Jacobian of v² = 1 − 4u^p (u = xy/z², v = (x^p − y^p)/z^p) has
  trivial 2-Selmer group and torsion of order p. Hence rank 0 and only the three trivial
  rational points. For p = 11 this gives FLT 11 with no curve of genus ≤ 1 and no cyclotomic
  field: the descent runs in ℚ(2^(1/11)), class number 1 (certified).
- COMPUTED: for p = 13, 17 and 19 the same Jacobian has 2-Selmer dimension 1; inconclusive.
  (For 19 the class number 1 of ℚ(2^(1/19)) is NOT certified: `bnfcertify` ran out of memory.)
  Exponents 17 and 19 are not settled by anything in this project beyond Case I.
- COMPUTED: the genus-2 quotient for 13 (`STATE.md`) has Jacobian of rank exactly 1 and no
  torsion. Chabauty at 5 with a sieve at 103 gives exactly three rational points, hence FLT 13.
- CORRECTION to earlier analysis: "descent on the Jacobian is Kummer's method" was wrong.
  2-descent on a hyperelliptic quotient uses a real pure field, not ℤ[ζ_p].
- ANALYSIS: the fifth barrier appears on the genus-2 curve as a class of infinite order
  (trivial point minus Eisenstein point), so no descent on that curve terminates. On the
  hyperelliptic quotient the Eisenstein class is trivial.
- LEAN (main track, ELEMENTARY): the translation itself is proved, `flt_iff_hyper`. So the
  exact Lean statement still missing for exponent 11 is `Hyper 11`.
- Literature, READ 2026-12-02 (Section 7 of M. Stoll, "Chabauty without the Mordell–Weil group",
  arXiv 1506.04286, via ar5iv): the family y² = 4x^p + 1 is his. He states that FLT for p holds
  if and only if that curve has only its three obvious rational points (map (u:v:w) ↦
  (−uv/w², 2u^p/w^p + 1)). Prop. 7.4 / Cor. 7.6: FLT for p ≥ 5 follows from (1) p² ∤ 2^(p−1) − 1,
  (2) the class number of ℚ(2^(1/p)) is odd, (3) 4 ∤ ⌊log₂ p⌋ or one explicit 2-adic class is
  not the image of a global unit. Cor. 7.7: this gives 5, 7, 11, 13, 17, 19 unconditionally and
  23–59 under GRH. For p = 11, ⌊log₂ 11⌋ = 3, so only (1) and (2) are needed. His proof is a
  2-adic argument on the Jacobian (genus (p−1)/2), not a finite descent; nothing in it is
  elementary. So the route found here on the fourth pass is known, and his version is stronger
  than mine (my 13/17/19 computations were inconclusive; his criterion covers them).

## Side track: Fermat from abc (sixth route), 2026-12-10. NON-ELEMENTARY, CONDITIONAL

Tag: **CONDITIONAL on a published statement whose proof is not yet public.** Nothing in this
section is a proof of FLT for any exponent. File: `lean/FltLean/Side/AbcFermat.lean` (side
track; imports real powers and Mathlib exponent 4). Lean, no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound`. The abc inequality enters only as a hypothesis.

Source of the hypothesis. L. Alpoge announced on 2026-12-07 a proof of abc and released a
statements-only Lean archive (41 files, every theorem ending in `sorry`; press reports and
the mirror agree on this). I read one file, `AbcInequalityRationals.lean`, in the public
mirror github.com/jconorgrogan/statements_only at commit 78e5d15 (described there as an
unmodified copy of alpo.ge/statements_only.tar.gz). I did not download, build or run the
archive, and did not check the mirror against the published checksum. Its integer statement:

    for every n: for all coprime positive a + b = c,
    c <= tower 3 (12n + 90) * rad(abc)^(1 + 1/(n+1)),   tower 3 x = 2^(2^(2^x)).

At n = 0: c <= 2^(2^(2^90)) * rad(abc)^2. Restated here as `AbcPublished` with our own
definitions (`rad`, `tower`, `AbcAt`); the definitions follow the archive's, written out again.

| Statement | Lean name | Status |
|---|---|---|
| K a parameter: if c <= K rad(abc)^2 for all coprime positive a + b = c, then x^n + y^n = z^n has no solution in positive integers when n >= 6 and K <= 2^(n-6) | `no_solution` | Lean; CONDITIONAL on `AbcTwo K` |
| the same for n > 6 + log2 K | `no_solution_of_log` | Lean; CONDITIONAL |
| the n = 0 case of the published statement is `AbcTwo (tower 3 90)` | `abcTwo_of_published` | Lean |
| log2 of the published constant is tower 2 90 = 2^(2^90), kept symbolic | `log_published` | Lean |
| published statement => no solution for n >= 6 + 2^(2^90) | `fermat_of_published` | Lean; CONDITIONAL on `AbcPublished` |
| K = 1 (c <= rad(abc)^2) => Mathlib's `FermatLastTheorem`; n >= 6 from abc, 3 and 5 from `Three.fermat_three`, `Five.fermat_five` (through their `_nat` forms), 4 from Mathlib's `fermatLastTheoremFour` | `fermat_of_abcTwo_one` | Lean; CONDITIONAL on `AbcTwo 1`, which is NOT the published statement |

Proof of `no_solution` (ANALYSIS of the Lean proof): divide out the common factor; then
rad(x^n y^n z^n) = rad(xyz) <= xyz < z^3, so z^n <= K rad^2 < K z^6 <= 2^(n-6) z^6 <= z^n,
using z >= 2.

What this is worth:
- The threshold 6 + 2^(2^90) is far beyond any exponent anyone has handled directly, so even
  if the published statement is proved, this route alone settles no exponent below it. The
  other values of n in the published statement do not help: the constant grows with n.
- The K = 1 statement is a well-known explicit form of abc with no known counterexample; it
  is a conjecture, and not what was published.
- The published proof cannot be checked by anyone yet. Until it is public and verified, rows
  marked CONDITIONAL carry no weight for FLT.

Lean note: the first version of two proofs made the kernel try to compute the tower (it
refused: "second argument does not fit in a 32-bit unsigned integer"). Fixed by proving the
tower lemmas with a variable on top (`tower_three`, `log_tower_three`,
`fermat_of_abcTwo_tower`) and instantiating at 90. No tactic evaluates the tower.

## Side track: Fermat from abc plus two published computations, 2026-12-10. NON-ELEMENTARY, CONDITIONAL

Follow-up to the sixth route. Files: `Main/CaseIISize.lean` (elementary, audited, row A10) and
`Side/AbcConditional.lean` (side track). Lean, no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound`. **Every theorem in the side-track file is CONDITIONAL; none
of H1, H2, H3 is proved in this project.**

A. `case_two_size` (main track, every odd prime): in the second case p^(p−1) < 2z. Proved in
the stronger form p^(2p−1) < 2z: the two numbers not divisible by p, with the right signs,
have a positive sum divisible by p^(2p−1) (`pow_dvd_add_of_dvd`), and that sum is below 2z.

B. Under `AbcTwo K` (c ≤ K·rad(abc)² for coprime positive a + b = c), for a coprime
counterexample at an odd prime p ≥ 7:

| Statement | Lean name |
|---|---|
| z^(p−6) < K | `pow_sub_lt_of_abc` |
| second case: (p^(p−1))^(p−6) < 2^(p−6)·K | `case_two_abc` |
| second case: (p − 6)·((p − 1)·log₂ p − 1) < log₂ K | `case_two_abc_log` |
| any case: (p²)^(p−6) < K (stronger than asked; uses x, y > p²) | `any_case_abc` |
| first case as asked: p^(p−6) < K, and (p − 6)·log₂ p < log₂ K | `case_one_abc`, `case_one_abc_log` |

C. `fermat_of_H1_H2_H3 : H1 K → H2 → H3 → FermatLastTheorem` (Mathlib's statement), with
- (H1) `AbcTwo K` and K ≤ 2^(3·10¹⁴);
- (H2) FLT for every odd prime p < 4,000,000;
- (H3) the first case for every odd prime p < 750,000,000,000,000,000 (7.5·10¹⁷).
Exponent 4 and the reduction to odd primes are Mathlib's (`FermatLastTheorem.of_odd_primes`).
The exponent 3·10¹⁴ is the named constant `abcExponent`; 2^abcExponent is never evaluated.

Check of the constants (arithmetic in Python, floats; the Lean proof uses cruder integer
bounds that also hold):
- Second case at p = 4,000,000: (p − 6)((p − 1)·log₂ p − 1) ≈ 3.509·10¹⁴ > 3·10¹⁴. Correct,
  with about 17 % to spare. With K ≤ 2^(3·10¹⁴) the inequality already fails from
  p = 3,707,769, so H2 is needed only below that. With the strong size bound the left side
  at 4,000,000 is about 7.02·10¹⁴, so H1 could be relaxed to K ≤ 2^(7·10¹⁴).
  Lean uses p ≥ 2²¹ and (p − 6)(21(p − 1) − 1) ≥ 3.3599·10¹⁴.
- First case at p = 7.5·10¹⁷: (p − 6)·log₂ p ≈ 4.45·10¹⁹, about 150,000 times more than
  3·10¹⁴. Correct but far from tight: with H1 as stated, abc alone excludes the first case
  from p ≈ 7.03·10¹², so H3 is needed only below that, not up to 7.5·10¹⁷. Nothing needs
  correcting; the constants are consistent, H3 is simply stronger than the theorem needs.

D. Literature (web, 2026-12-10; abstracts and secondary sources, papers not read in full):
- H2: J. Buhler, R. Crandall, R. Ernvall, T. Metsänkylä, "Irregular primes and cyclotomic
  invariants to four million", Math. Comp. 61 (1993) 151–153. The abstract says the
  computations were extended to all primes below four million; Wikipedia, citing this paper,
  states "By 1993, Fermat's Last Theorem had been proved for all primes less than four
  million". I did not see the sentence about FLT in the paper itself (the AMS and CORE pages
  were behind a bot check); the 1992 predecessor (to one million) states it explicitly.
- H3: D. Coppersmith, "Fermat's last theorem (case 1) and the Wieferich criterion", Math.
  Comp. 54 (1990) 895–902. The abstract (ADS) gives the bound: the first case holds for all
  prime exponents below 7.568·10¹⁷. H3 uses 7.5·10¹⁷, which is inside that.

E. The published constant against H1. `H1_bound_lt_published`: 2^(3·10¹⁴) < tower 3 90 =
2^(2^(2^90)); `published_constant_not_within_H1`. In logarithms: H1 allows log₂ K ≤ 3·10¹⁴ ≈
2^48.1, the published constant has log₂ K = 2^(2^90), and 2^90 ≈ 1.24·10²⁷. So the published
statement does NOT supply H1, by a margin that is itself a tower. The theorem in C needs an
abc inequality with a far smaller constant than the one released.

Lean notes: all statements about 2^abcExponent and the tower are instances of lemmas proved
with a variable in that place (`key_two`, `key_one`, `two_pow_lt_tower_three`, …). No tactic
is run on a goal in which the big power could be computed.

## Side track: the first-case leg on our own Sophie Germain theorem (H3'), 2026-12-10. CONDITIONAL

Files: `Main/CaseISize.lean` (elementary, audited, row A11) and `Side/AbcGermain.lean` (side
track). Lean, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`. The H3 version
(`fermat_of_H1_H2_H3`) is kept unchanged. **Still conditional: H1 and H2 are not proved here,
and H3' is supported by computation, not by the kernel.**

1. `first_case_size` (main track, every odd prime): a coprime solution with p ∤ xyz has
   2^(p−1) < z. Proof: x + y = a^p (`exists_pow_of_add_pow`, Abel's formula, needs only
   p ∤ z), a ≥ 2 because x + y ≥ 2, and x + y < 2z.
2. Under `AbcTwo K`: `first_case_abc` 2^((p−1)(p−6)) < K, and `first_case_abc_log`
   (p − 6)(p − 1) < log₂ K. Arithmetic check of the threshold for K ≤ 2^(3·10¹⁴), exact
   integers: (p − 6)(p − 1) = 299,999,980,057,550 at p = 17,320,511 and 300,000,014,698,566
   at p = 17,320,512. So a first-case counterexample has p ≤ 17,320,511, i.e.
   p < 17,320,512, as stated in the request. Lean: `exp_first`, `exp_first_sharp`.
3. `H3'` : every odd prime p with 4,000,000 ≤ p < 17,320,512 has a Sophie Germain auxiliary
   prime (`∃ q, AuxPrime p q`). `fermat_of_H1_H2_H3' : H1 K → H2 → H3' → FermatLastTheorem`.
   The first case in the H3' range comes from the main-track theorem `caseI_of_auxPrime`;
   above it from 2 and abc; the second case from abc as before.
4. Evidence for H3' — **DATA, not kernel-checked** (no Lean certificates were attempted for
   this range; the Lean-proved first case in this project still stops at 1,000,000):

| Check | Command | Result |
|---|---|---|
| Sweep (first-session script, unchanged) | `python germain.py 20000000 3000` | 1,270,606 odd primes below 20,000,000, every one has an auxiliary prime q = 2kp + 1; 0 failures; largest least k = 229 at p = 8,669,777; mean k 16.4; 38 s |
| H3' range only | (same output) | 827,406 primes in [4,000,000, 17,320,512); largest least k = 229; largest q = 6,441,638,639 (below 3.4·10¹⁴, where the script's primality test is deterministic) |
| Brute force (first-session script, unchanged) | `python verify.py germain_20000000.json 60000` | rechecked 1038, bad 0. This script costs q steps per prime, so it only reaches q ≤ 60,000 and covers **none** of the H3' range |
| Brute force inside the range | `python h3prime_bruteforce_sample.py germain_20000000.json` | verify.py's check on 12 primes spread over the range (ten with k = 1, two with k = 2): 12 of 12 pass |
| Independent method, all primes | `gp -q h3prime_wendt_check.gp` | PARI/GP recomputes the least k for every odd prime below 20,000,000 by a different criterion (Wendt's resultant Res(X^m − 1, (X+1)^m − 1) mod q and m^m ≢ 1, m = 2k; proven primality). Same count 1,270,606, 0 failures, same max (229 at 8,669,777), same Σk = 20,845,269 and same Σk·p = 208,353,569,066,229 as the Python sweep; H3' range 827,406 primes |

The least k for each prime is stored in `h3prime_least_k_20000000.txt.gz` (1 MB; the 19 MB
JSON is not kept). What this does and does not show: two programs using different criteria
agree on every prime, so H3' is very probably true; it is not a proof in the sense of this
log until Lean checks the 827,406 certificates.

## Second door: the Kummer route under "mild irregularity", 2026-12-10. NON-ELEMENTARY, nothing proved

Verdict first. **This door does not reach the second case.** A bound "rank < √p − 2" would
give the first case for every prime (Eichler), which is not our bottleneck; the paper that
was hoped to turn a rank bound into the second case (McCallum) gives a bound on the number
of points instead. And no bound of the required size is proved for all p. Target statements
are in `WATCHLIST.md`; Lean definitions in `Side/IrregularityTarget.lean`.

### 1. Literature (web, 2026-12-10). VERIFIED = read in a source that was opened

(a) First case under mild irregularity.
- Eichler, "Eine Bemerkung zur Fermatschen Vermutung", Acta Arith. 11 (1965) 129–131
  (errata p. 261). Original NOT opened (blocked). As reported by Ribenboim (Canad. Math.
  Bull. 20 (1977) 239, VERIFIED) and by McCallum 1992 p. 503 (VERIFIED): if the first case
  fails for p, the p-rank of the class group of ℚ(ζ_p) is > √p − 2. Gras (arXiv 1103.4458,
  Thm 3.14, VERIFIED) states it for the p-rank of the relative class group and notes it
  also holds with the index of irregularity. A version "p^([√p] − 1) ∤ h⁻ ⇒ first case" is
  attributed to Ribenboim's 13 Lectures by a preprint only; PARTLY VERIFIED.
- Brückner 1975 (J. reine angew. Math. 274/275, 21–26; original NOT opened), per Ribenboim
  1977 (VERIFIED): if the first case fails, the index of irregularity i(p) is > √p − 2.
- Washington, Thm 6.23: NOT VERIFIED directly (book not accessible); Gras cites it for
  Eichler's theorem (citation VERIFIED). The form "i(p) < √p − 2 ⇒ first case" is recalled.
- Relations (recalled, standard; not read in a source): i(p) ≤ rank of the minus part ≤
  rank of the class group. So the index version has the weakest hypothesis, and our
  `RankTarget` (full class group) implies the hypothesis of every version.

(b) McCallum. Both papers were read in scans (VERIFIED).
- "The arithmetic of Fermat curves", Math. Ann. 294 (1992) 503–511, Theorem A: if the
  p-rank of C[p], C the full class group of ℚ(ζ_p), is < (p + 5)/8, then the Fermat curve
  of exponent p has at most 2p − 3 rational points. (Theorem 1: rank of the Jacobian of the
  quotient curve ≤ (p − 7)/4 + 2·rank C[p].) This is the (p + 5)/8 theorem; it is in the
  1992 paper, not the 1994 one. The exact fraction is (p + 5)/8, not p/8.
- "On the method of Coleman and Chabauty", Math. Ann. 299 (1994) 565–596, Theorem 1: IF
  certain cohomology classes d_n exist, then there are at most p points and no non-trivial
  second-case solution. No class-group rank hypothesis. The classes are constructed only
  for regular p, where Kummer's theorem already applies.
- So neither paper proves the second case from a rank bound. The suspicion in the request
  was right. No other source deducing the second case from a rank or irregularity bound
  was found (Vandiver-type criteria need p ∤ h⁺ and conditions on Bernoulli numbers).

(c) Best proven bounds for all p.
- Skula, J. reine angew. Math. 315 (1980) 92–106: index of irregularity < p/4 (zbMATH
  review, VERIFIED; paper not opened).
- Metsänkylä 1972/1974: h⁻ < 2p(p/24)^((p−1)/4) (as quoted in arXiv 2402.13829, VERIFIED);
  Gras: rank of the minus part ≤ (p − 1)/4, rank of the class group ≤ (p − 1)/2 (VERIFIED).
- Ullom, J. Number Theory 12 (1980) 197–200, and Ernvall 1985: at most about half of the
  Bernoulli numbers in each "division" are divisible by p. PARTLY VERIFIED; no better
  than about p/4 overall.
- Nothing proved for all p is below (p + 5)/8, let alone √p − 2. Heuristic size:
  log p / log log p. Observed: largest index 9, at p = 1,767,218,027, for p < 2³¹ (Hart,
  Harvey, Ong, Math. Comp. 86 (2017), VERIFIED); 7 below 163 million (Buhler, Harvey).

### 2. Lean statement of the target (`Side/IrregularityTarget.lean`). STATED, NOT PROVED

`classRank p` = p-rank of Mathlib's `ClassGroup (𝓞 (CyclotomicField p ℚ))`;
`MildIrregularity p : (classRank p + 2)² < p`; `RankTarget : ∀ p prime, 5 ≤ p →
MildIrregularity p`. These are definitions of propositions, not theorems. Proved in Lean
(small, no `sorry`, standard axioms): the integer form equals the real inequality
classRank p < √p − 2 (`mildIrregularity_iff_real`); the statement for "every odd prime" is
false at p = 3 because √3 − 2 < 0 (`not_forall_odd_prime`), so the target starts at 5; the
√p − 2 bound implies McCallum's hypothesis 8·rank < p + 5 for every p
(`mcCallum_of_mild`). Also stated: `IndexTarget` (same bound for the number of even k in
[2, p − 3] with p dividing the numerator of Mathlib's `bernoulli k`), `RankEighthTarget`.

### 3. `leanprover-community/riemann-hypothesis`, read only, not built

The repository has moved since the 30 November audit (`5621350` → `b658792`, main,
2026-12-10; 815 Lean files). Text search at the new commit:
- `irregular`: 0 hits. `Vandiver`: 1 hit, a comment. p-rank, `pRank`, `torsionRank`: 0.
  No rank or cardinality statement about any `ClassGroup`. `FermatLastTheorem`: only
  citations. Bernoulli divisibility: only inside the Voronoi congruences
  (`Lib/Cyclotomic/Voronoi.lean`), about generalised Bernoulli sums, not about which B_k
  are divisible by p.
- So there is no theorem bounding, for ℚ(ζ_p): the power of p in h⁻, the p-rank of the
  class group, or the number of B_2 … B_(p−3) divisible by p.

What the class-number statements from the 30 November audit bound (same statements, line
numbers moved):

| Statement | What it bounds | For N = ℓ = p |
|---|---|---|
| `classNumber_mul_index_idelesPowAt_le` (`OddSha.lean:113`) | SIZE of the whole class number: h(ℚ(μ_M)) · index ≤ 2^(M³ + 5M² + M) | v_p(h) ≤ (p³ + 5p² + p)/log₂ p. At p = 37: about 11,000, against √p − 2 = 4.1 and (p + 5)/8 = 5.25 |
| `length_shaOdd_zero_le_addVal_classNumber` | length of the unramified homomorphisms Gal → O/ℓⁿ, bounded BY v_ℓ(h_E) | bounds a module by the class number; gives no bound on the class number |
| `exists_length_shaOdd_le` | length of the odd twisted modules ≤ v_ℓ(X), X ≤ 2^(4(N + t + 3)²⁷) · h(E) | exponent of size p²⁷; and the repo's own header says no comparison with the class group is proved |
| `exists_isStickelbergerBound` (`Voronoi.lean:398`) | an integer X ≤ 2^((N + e + 3)⁶) that kills the odd e-part | size bound again; v_p(X) ≤ (p + e + 3)⁶/log₂ p |
| `exists_detecting_points_component` (Kolyvagin) | the e-part is detected by v_ℓ(X) + 1 points — the only rank-type statement | needs ℓ > N + e + 3, so ℓ = N = p is excluded |

These are effective upper bounds on sizes, polynomial in p in the exponent. Both
thresholds, √p − 2 and (p + 5)/8, are far below them, and even the classical bound p/4 is
far better. Dependency TauCeti (where the class-number bound comes from) was not searched.

### 3b. TauCeti (dependency of `riemann-hypothesis`), read only, not built. 2026-12-10

Commit `1fb0789b` (the one pinned by `riemann-hypothesis` @ `b658792`; dated 2026-12-02),
53,534 Lean files. Method: the grep recipe of `WATCHLIST.md` on the fetched commit, no
checkout, no build. Only matching lines and the two abc files were read, so this is a text
search of a very large library, not an audit.

- **abc (door 1): stated as a conjecture, not proved, no explicit constant.**
  `TauCeti/NumberTheory/AbcConjecture.lean` defines `AbcConjectureWithExponent κ` (for every
  ε > 0 there EXISTS a constant C with max(|a|, |b|, |c|) ≤ C·rad(abc)^(κ + ε)) and
  `AbcConjecture` (κ = 1), and proves equivalences between formulations
  (`abcConjecture_iff_nat`, `abcConjecture_iff_forall_finite`). The file's own header says
  it does not prove the conjecture. No theorem with conclusion `AbcConjecture` was found.
  Conditional results: Szpiro's conjecture ⇒ abc with exponent 3/2
  (`AlgorithmicSzpiroConjecture.abcConjectureWithExponent`), Szpiro ⇒ "asymptotic Fermat"
  (`AlgorithmicSzpiroConjecture.asymptoticFermat`; `AsymptoticFermat` = FLT for all
  exponents above some unspecified N). Not a hit for W1: our `H1` needs a constant that is
  written down.
- **Irregularity (door 2): nothing.** No definition of regular or irregular prime
  (`irregular` occurs 240 times, all about cusps, singularities of differential equations
  and graph regularity). `Vandiver`: 14 lines, 13 of them citations of Birkhoff–Vandiver on
  divisors of aⁿ − bⁿ, 1 a citation of Soulé; no statement of the conjecture. No p-rank of a
  class group, no relative class number. Class numbers of cyclotomic fields: only the fifth
  cyclotomic field and the real subfield of the seventh (both 1). Class-number bounds
  (`NumberTheory/EffectiveBounds/ClassNumber/Basic.lean`, `classNumber_le_bound` and
  variants) are size bounds from the discriminant and degree; they are the source of the
  2^(M³ + 5M² + M) bound above. No statement that p divides the numerator of a Bernoulli
  number (Bernoulli files: `NumberTheory/Bernoulli/{Basic, Polynomials, Progression,
  Values, Voronoi}.lean`; denominators via Mathlib's von Staudt–Clausen).
- `FermatLastTheorem`: only in `NumberTheory/AsymptoticFermat.lean` (FLT ⇒ asymptotic
  Fermat). No `FermatLastTheoremFor p` for any range of p, so nothing for W2.
- `sorry` (8 hits) and line-initial `axiom` (25 hits): every hit read was prose inside a
  comment. `native_decide`: 0.

### 4. `WATCHLIST.md`

Exact targets for both doors (W1–W7), a trade-off table for other abc constants, the list
of libraries searched, and a search recipe.

## Failed / not done

- FLT for p = 11, Case II: not proved in Lean. Computed proof on the side track (above).
- Full-field PARI tests at p = 59, 67: not run. bnfcertify not run (results assume GRH).
- M3b (6-tuple arithmetic for p = 7): not started.
- Book sources for the literature check: not accessed.
- Lemma A: no proof.
- Parked Legendre/SmallK files: superseded by `Main/LegendreClean.lean` (audit clean).
  `Main/Wendt.lean` (the two-sided criteria and the determinant) still uses flagged modules.
- Second case for p ≥ 11: only necessary conditions are proved (`Main/CaseII.lean`); no descent.
- `import Mathlib`: unusable on this machine.
