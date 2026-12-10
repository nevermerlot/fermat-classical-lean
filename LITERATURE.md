# Literature map — Ribenboim, *13 Lectures on Fermat's Last Theorem* (Springer, 1979)

Source: the PDF found at staff.math.su.se, saved outside the project in
a local folder (the PDF is not included here). The scan's text layer drops most displayed formulas and
two spreads (printed pp. 40–41, 238–239, 284–285) are blank. The summaries below were made by
four reader agents, one per group of lectures; I spot-checked only the Terjanian and Furtwängler
passages against the text. Items marked [R] were reconstructed by a reader because the formula
was missing. Everything is paraphrase.

Tools: INT = integers only; CYC = cyclotomic fields, ideals, Bernoulli numbers; CFT = class field
theory / higher reciprocity; ANA = analytic or transcendence; AG = curves.
Status: ✔ = reproduced in this project (Lean unless noted); ✘ = not tried.

| Lecture | Method | Proves | Tools | Where it stops | Status |
|---|---|---|---|---|---|
| I, III | Fermat's descent | n = 4 | INT | says nothing about odd primes | ✘ (Mathlib's proof used) |
| I, III §3 | Euler, a² + 3b² | n = 3 | INT | his key lemma was unjustified in the *Algebra* | ✔ `Three.fermat_three` |
| III §3 | Gauss, ring of cube roots of unity | n = 3, in that whole ring | pairs / unique factorisation | assumes unique factorisation | ✘ |
| I, III §4 | Dirichlet, Legendre, a² − 5b² | n = 5 | INT | only sketched; the unit (1+√5)/2 is "crucial" | ✔ `Five.fermat_five` |
| I, III §5 | Lamé 1839, Lebesgue 1840, symmetric identity | n = 7 | INT | long; proofs grow with the exponent | ✔ by a different route, `Seven.fermat_seven` |
| I, III §5 | Dirichlet 1832 | n = 14 | INT | special | ✘ (follows from 7) |
| IV §1 | Barlow–Abel relations | necessary conditions only | INT | no contradiction | ✔ used inside Sophie Germain |
| IV §2 | Sophie Germain; Legendre | Case I if 2p+1 (or 4p+1, 8p+1, 10p+1, 14p+1, 16p+1) is prime; Case I for p < 100 | INT | hard for large k; says nothing on Case II | ✔ `sophie_germain`, k ≤ 8, p < 1000 |
| IV §2 | Krasner 1940, Dénes 1951 extensions | Case I under size conditions on h | CFT / CYC | — | ✘ |
| IV §3 | Congruences mod p², p³ (Fleck, Vandiver, Carmichael, …) | necessary conditions; Case I for p ≡ −1 (mod 6), p < 10⁵ | INT | a converse statement is open | ✔ in part (tournament, mod p²) |
| IV §4 | Wendt's determinant | determinant test for Germain's condition | INT | **unknown whether a usable prime exists for every p**; Dickson: finitely many per p | ✔ `condI_fails_iff` |
| IV §5 | Abel's conjecture | x, y, z not prime powers, mostly | INT | open when x is a prime power | ✘ |
| IV §6 | Kummer 1837; Terjanian 1977 | Case I for even exponents 2p | INT (Jacobi symbols) | even exponents only | ✔ `Terjanian.terjanian` |
| IV §7 | Odds and ends (3 ∣ xyz if p ≡ −1 mod 6, …) | curiosities | INT | — | ✘ |
| V | Kummer's theorem | all regular p | CYC | irregular primes: roots of ideals and of units fail | ✘ (PARI test at 37 only) |
| VI | Bernoulli criterion | regular ⇔ p divides no numerator of B₂…B_{p−3} | CYC + ANA | infinitude of regular primes unproved | ✘ |
| VII | Kummer's congruences; Kummer on some irregular primes | Case I criteria; FLT for 37, 59, 67 | CYC | technical | ✘ |
| VIII | Mirimanoff's congruences; Wieferich; base 3, … up to 43 | Case I ⇒ q^(p−1) ≡ 1 (mod p²) for q ≤ 43 | proofs CYC; statements INT | finitely many criteria give a finite bound | ✘ |
| IX | Furtwängler 1912; Hasse; class-number bounds | Case I criteria; p-rank bounds | CFT | p-part of the class number is hard to compute | ✘ |
| X | Wagstaff computation; Euler numbers; elliptic curves; Mordell; logic | all p < 125000 | CYC, AG, LOG | prime by prime | ✘ |
| XI | Size estimates; Thue–Siegel–Roth–Baker | bounds on a counterexample | INT / ANA | bounds, never a contradiction | ✘ |
| XII | Fermat's congruence | solutions mod q exist for all large q (Dickson's explicit bound); all q-adic fields have solutions (Brettler 1974) | INT statements | **congruences alone cannot prove FLT** | ✔ data matches (4 auxiliary primes each for 5, 7) |
| XIII | Other rings: polynomials, entire functions, ordinals, matrices, quadratic fields | varies | — | — | see below |

## The specific questions

- **Largest prime exponent with an integers-only proof in the book: 7** (Lamé 1839, Lebesgue
  1840). The book says nothing about 11 or 13 being proved without Kummer's methods; it notes
  only that they are regular. So the claim "no elementary proof of 11 is known" is not confirmed
  from this source, only not contradicted.
- **Wieferich's criterion (1909):** if Case I fails for p, then 2^(p−1) ≡ 1 (mod p²). Mirimanoff:
  the same with 3. Later: all primes up to 43. Known exceptions for base 2: 1093 and 3511.
- **Furtwängler (1912)**, for coprime x, y, z with x^p + y^p + z^p = 0 and a natural number r:
  1. if r ∣ x and p ∤ x, then r^(p−1) ≡ 1 (mod p²);
  2. if r ∣ x − y and p ∤ x² − y², then r^(p−1) ≡ 1 (mod p²).
  Both come from Eisenstein's reciprocity law. Wieferich follows from 1 with r = 2. The
  divisibility signs are garbled in the scan; this reading is the one the printed proofs use.
- **Terjanian's lemma as printed:** y, z distinct, odd, coprime, z ≡ y (mod 4); m, n odd. This is
  the general form found numerically here; Lean proves the positive ≡ 1 (mod 4) case.
- **FLT in other rings (Lecture XIII):** for polynomials, exponent n > 2 has only constant
  coprime solutions (Liouville, Korkine) and n = 2 has non-constant ones; entire functions: none
  for n ≥ 3; ordinals: FLT is false; matrices: nonsingular n×n solutions exist for exponent n;
  quadratic fields: only exponents 2, 3, 4, 6, 9 are treated, and X⁴ + Y⁴ = Z⁴ is solvable only
  in ℚ(√−7). **The book does not mention the Eisenstein-integer solution 1 + ω^p + ω^(2p) = 0.**
  The same trick does appear in Lecture XII as a solution modulo primes q ≡ 1 (mod 3) and modulo
  p² when p ≡ 1 (mod 3).

## What this changes for us

- Lemma A is confirmed as a known open problem, with Dickson's theorem as the reason auxiliary
  primes are scarce.
- Every Case I criterion after Kummer has an integer statement and a non-elementary proof.
  Hand-proving any of them means rebuilding p-th power reciprocity.
- The book's view of Terjanian: even exponents are far easier; it does not suggest a simple
  general proof exists.
