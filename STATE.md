# STATE — where the elementary FLT project stands

Start here. Updated 2026-12-10. Full log: `RESULTS.md`. Ideas tried and killed: `TOURNAMENT.md`.
Literature map: `LITERATURE.md`.

**FLT is not proved.** What is proved, in Lean 4 with no `sorry` and only the three standard
axioms, by integers-only arguments: exponents 3, 4, 5 and 7 (so every exponent 3–10); Case I
for every odd prime below 1,000,000; for every odd prime p, that in the second case the
number divisible by p is divisible by p²; and, for every odd prime p, Terjanian's theorem
(x^(2p) + y^(2p) = z^(2p) ⇒ 2p ∣ x or 2p ∣ y; `FLTElem.terjanian`), with quadratic reciprocity
proved by hand (`QR.leg_recip`); and, for every odd prime p and every solution with x, y
coprime: p² ∣ x + y − z, xᵖ ≡ x, yᵖ ≡ y, zᵖ ≡ z (mod p²) (`sq_dvd_pow_sub_self`), x, y > p²,
y > 3ᵖ/2 (`three_pow_lt_two_mul`), z and y are not prime powers (`abel_moeller`); for even
exponents 2p: 8p² ∣ x and z − x, z + x, x² + y² are 2p-th powers (`even_exponent_powers`);
for every exponent n ≥ 3: x, y, z are never in arithmetic progression (`no_progression`);
for exponent 11: the first case without an auxiliary prime (`Eleven.case_one`), and every
solution in positive integers has its smallest number above 11³⁸ (`Eleven.eleven_lower_bound`;
the number divisible by 11 is at least 11⁴³/4). Exponent 11 itself is NOT proved.
In terms of exponents: FLT is fully proved here for every n divisible by 3, 4, 5 or 7, which
is 23/35 ≈ 65.7 % of all exponents; nothing else in this file changes that figure. The first open exponent is 11. One-statement summary:
`FLTElem.counterexample_shape` and `FLTElem.sq_dvd_of_solution` in `Main/Summary.lean`.

## How to build

- Lake project: `lean/` in this repository (Lean `v4.37.0-rc1`, Mathlib same tag). Run `lake`
  from that folder; sources are in `lean/FltLean/`.
- This machine cannot run `import Mathlib`. Narrow imports; build one module at a time:
  `lake build FltLean.Main.Seven`.
- Audit a theorem: copy `lean/FltLean/Main/AuditSeven.lean`, change the names, run it with
  `lake env lean`, then `python audit.py <raw output>`.
- Case I tables: `python gen_fast.py 1000000 14` writes `lean/FltLean/Main/Fast/C00 … C61.lean`
  and `CaseIFast.lean`; build the 62 files one at a time (about 25 s each), then `CaseIFast`.
- PARI/GP 2.17.4, stand-alone binary `gp64-2-17-4.exe` (side-track tests only).

## Routes

| Route | Lean-proved (namespace `FLTElem`) | Where it stops | Blocking statement |
|---|---|---|---|
| Exponent 3 | `Three.fermat_three`, key lemma `Three.key` | done | — |
| Exponent 5 | `Five.fermat_five`, key lemma `Five.key`, units `Five.unit_pow` | done | — |
| Exponent 7 | `Seven.fermat_seven`, quartic `Seven.no_sol` | done | — |
| Exponent 4 | `Four.fermat_four`, `Four.fermat_four_sq` (x⁴ + y⁴ = z², Fermat's descent, in-project) | done | — |
| Exponents 3–10 | `flt_three_to_ten` (all in-project; audit clean) | 11 | see "curve" route |
| Change of problem | `flt_iff_hyper`: for odd n, FLT n ⇔ `Hyper n` (V² = Z^(2n) − 4Uⁿ, U, Z coprime ⇒ U = 0 or Z = 0); `flt_eleven_iff` | proves neither side | **`Hyper 11`** is the exact missing Lean statement for exponent 11 |
| Case I, Sophie Germain | `sophie_germain`, `Fast.caseI` (all odd p < 1,000,000), `LegendreClean.caseI_legendre` (2kp+1 prime, k ∈ {1,2,4,5,7,8}) | needs an auxiliary prime per p | **Lemma A:** for every odd prime p there is k with 3 ∤ k, q = 2kp+1 prime, q ∤ W(2k) and q ∤ (2k)^(2k) − 1. Open. Each p has only finitely many such q (Dickson). |
| Even exponents 2p (2026-12-02) | `terjanian` (2p ∣ x), `even_exponent_progression` (a solution gives aᵖ + bᵖ = 2cᵖ with aᵖ − bᵖ = (2e)ᵖ ≠ 0), `even_exponent_sharp` (p² ∣ e, p ∤ c, so 2p² ∣ x), `even_exponent_powers` (z − x, z + x, x² + y² are 2p-th powers; 8 ∣ x; so 8p² ∣ x), `TerjanianInt.Qz_not_sq` ((aᵖ − bᵖ)/(a − b) is never a square for coprime a ≡ b ≡ 1 mod 4), `no_solution_of_denes` | reduced to another equation, not solved | **`Denes p`:** aᵖ + bᵖ = 2cᵖ ⇒ a = b or c = 0. True (Darmon–Merel, modular forms); no elementary proof known. Would settle 4/35 ≈ 11.4 % more of all exponents. |
| Exponent 11 via a² + ab + 3b² (2026-12-07) | `Eleven.cof_eq` (Gauss's identity in integers), `Eleven.case_one`, `Eleven.case_two_structure` (z = 11a(c² + cd + 3d²), 11 ∣ a, 11²⁰ ∣ d ≠ 0), `Eleven.case_two_size`, `Eleven.eleven_lower_bound` | second case bounded, not excluded | what is left is a factor of degree 4 against a form of degree 10: the step from pairs to 10-tuples |
| Shape conditions, every exponent (2026-12-02) | `no_progression` (n ≥ 3: x, y, z are never in arithmetic progression), `lt_sq_of_solution` (z < x²) | necessary conditions only | — |
| Necessary conditions, all odd p, both cases (2026-12-02) | `sq_dvd_pow_sub_self` (p² ∣ x+y−z; vᵖ ≡ v mod p² for v = x, y, z), `sq_lt_of_solution` (x, y > p²), `three_pow_lt_two_mul` (y > 3ᵖ/2), `abel_moeller` (z, y not prime powers; x a prime power ⇒ z = y+1), `two_mul_dvd_of_even_exponent` | necessary conditions only; no stronger than the equation modulo p² | the same statement for every divisor of x, y, z (Furtwängler) gives Wieferich's criterion and needs Eisenstein reciprocity in ℤ[ζ_p] |
| Second case, all odd p | `abel_second_case` (Abel's formulas), `sq_dvd_of_dvd` (p² ∣ z), `prime_dvd_cof` (prime factors of the cofactor are ≡ 1 mod p) | necessary conditions only | a descent: nothing known beyond p = 7 without unique factorisation in a field of degree ≥ 10 |
| Pair lemma K(p) | `Five.key`, `Key7.key`, `Key11.key` | true, but gives no descent for p ≥ 7 | the cofactor (x^p+y^p)/(x+y) has degree p−1; its pair's second entry involves xy |
| Full cyclotomic tuples (Kummer) | nothing | fails at p = 37 | see the element below |
| Reciprocity | `terjanian` (every odd prime p, no hypothesis, audit clean), `QR.leg_recip`, `QR.jac_recip` (quadratic reciprocity by hand) | even exponents 2p, first case only | for odd p the cofactor is a p-th power, which says nothing about its quadratic symbol; a p-th power symbol with a reciprocity law is Eisenstein's and needs ℤ[ζ_p] |
| Curve quotients (new, 2026-12-02) | `Seven.no_sol` | 7 | see below |
| Descent on high-genus quotient curves (side track, NON-ELEMENTARY, **computed in PARI, not Lean**) | nothing | 11 and 13 computed; 17 and 19 inconclusive | 11: 2-descent on v² = 1 − 4u¹¹ over ℚ(2^(1/11)) gives rank 0. 13: genus-2 quotient has rank 1; Chabauty at 5 + sieve at 103. To make 11 a Lean proof: unique factorisation and units of ℤ[2^(1/11)], the group law on 5-point divisors, a height descent. See `TOURNAMENT.md`, fourth pass. |
| Kummer route under mild irregularity (side track, NON-ELEMENTARY; 2026-12-10) | `Side/IrregularityTarget.lean`: target STATED only (`RankTarget`: p-rank of the class group of ℚ(ζ_p) below √p − 2) | nothing | Eichler gives only the first case from it; McCallum 1992 gives ≤ 2p − 3 points from rank < (p + 5)/8, not the second case; best proven bound is about p/4. See `WATCHLIST.md` |
| Fermat from abc + FLT below 4,000,000 + our Sophie Germain theorem (side track, CONDITIONAL; 2026-12-10) | `Side/AbcGermain.lean`: `fermat_of_H1_H2_H3'`; main track `first_case_size` (first case: 2^(p−1) < z, every odd prime) | nothing unconditionally | H1 (abc with K ≤ 2^(3·10¹⁴)) and H2 are unproved here; H3' (auxiliary prime for the 827,406 primes in [4,000,000, 17,320,512)) is computed twice by different methods, not kernel-checked |
| Fermat from abc + published computations (side track, CONDITIONAL; 2026-12-10) | `Side/AbcConditional.lean`: `fermat_of_H1_H2_H3` (abc with K ≤ 2^(3·10¹⁴), FLT below 4,000,000, first case below 7.5·10¹⁷ ⇒ FLT); main track `case_two_size` (second case: p^(2p−1) < 2z, every odd prime) | nothing unconditionally | the published abc constant 2^(2^(2^90)) is far above what H1 allows; H2, H3 are not formalised |
| Fermat from abc (side track, NON-ELEMENTARY, CONDITIONAL; 2026-12-10) | `Side/AbcFermat.lean`: `no_solution` (K a parameter), `fermat_of_published` (n >= 6 + 2^(2^90) under the abc statement released 2026-12-07), `fermat_of_abcTwo_one` (K = 1 gives all of FLT) | no exponent unconditionally | the abc proof is not public; the published constant gives a useless threshold |
| Frey curve + discriminant bounds (side track, NON-ELEMENTARY) | nothing | 7 unconditionally; 13 with a GRH nobody has proved | GRH for the zeta function of a GL₂(F_p)-extension of ℚ unramified outside {2, p}. The Lean-proved GRH (`leanprover-community/riemann-hypothesis`, not checked on this machine) is for Dirichlet L-functions only. See `TOURNAMENT.md`, third pass. |

## Why 11: what the elliptic-curve proof says (2026-12-03; NON-ELEMENTARY, tests only, not Lean)

Question asked: FLT is proved with elliptic curves, so that proof should explain why 11 is the
first hard exponent. It does. Elliptic curves enter in two different ways.

**1. The old way: the Fermat curve maps onto an elliptic curve.** Then Fermat's descent on that
one curve is the whole proof. PARI (`why_eleven.gp`):

| exponent | curve the Fermat curve maps onto | conductor | rank |
|---|---|---|---|
| 3 | Y² = X³ − 432 (the Fermat cubic itself) | 27 | 0 |
| 4 | v² = u⁴ + 1 (Fermat's own descent) | 64 | 0 |
| 7 | c² = a⁴ + 294a²b² − 343b⁴ (the quartic of `Main/Seven.lean`), j = −3375 | 49 | 0 |

For a prime p the Fermat curve maps onto an elliptic curve **only for p = 3 and p = 7**. The
Fermat curve's Jacobian breaks into pieces that carry the multiplications of ℤ[ζ_p];
`why_eleven_test.py` computes, for every odd prime p < 100, the dimension d(p) of the smallest
piece (brute force over all triples a + b + c = p; the step from "type" to "dimension" is the
standard theory of complex multiplication, quoted from memory):

| p | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 31 | 37 |
|---|---|---|---|---|---|---|---|---|---|---|
| d(p) | 1 | 2 | 1 | **5** | 2 | 8 | 3 | 11 | 5 | 6 |

d(p) = (p−1)/2 when p ≡ 2 (mod 3) and (p−1)/6 when p ≡ 1 (mod 3). So:
- 3 and 7: an elliptic curve of rank 0. Elementary descent. Done in Lean here.
- 5: a piece of dimension 2 (the curve v² = 1 − 4u⁵), rank 0 (computed earlier, fourth pass);
  its symmetries are those of ℤ[√5], which is why Dirichlet's proof runs on a² − 5b².
- **11: every piece has dimension 5.** Nothing of dimension 1, 2, 3 or 4 exists. Any curve of
  genus ≥ 1 that the Fermat curve of exponent 11 maps onto has genus ≥ 5, and the field built
  into it is the full ℚ(ζ₁₁) of degree 10. There is no quartic to find.
- 13: a piece of dimension 2 exists (the genus-2 curve in the next section), but its rank is 1,
  so descent does not terminate.

**2. Wiles's way: the elliptic curve is built from the solution.** Y² = X(X − aᵖ)(X + bᵖ) (Frey)
has dimension 1 for every p, so the dimension problem disappears. The proof shows this curve
cannot exist: it would come from a cusp form of weight 2 and level **2**, and there is none
(PARI: dim S₂(Γ₀(N)) = 0 for all N ≤ 10; the level here is 2 whatever p is). Nothing in that
argument depends on p, so in Wiles's proof 11 is not special at all.
The cost is the modularity theorem. Without it one must show directly that the field generated
by the p-division points of the Frey curve (degree 48, 480, 2016, 13200 for p = 3, 5, 7, 11)
cannot exist. Its root discriminant is at most U_p; the unconditional lower bound for a field of
that degree is L_p (third pass, Python):

| p | 3 | 5 | 7 | 11 | 13 |
|---|---|---|---|---|---|
| U_p | 5.72 | 11.08 | 15.99 | **25.13** | 29.54 |
| L_p | 13.71 | 20.00 | 21.42 | **22.09** | 22.18 |

U_p < L_p is a contradiction for p = 3, 5, 7 and stops being one exactly at 11.

**Answer.** 11 is the first prime at which both cheap arguments fail: the Fermat curve no
longer maps onto anything small (smallest piece: dimension 5, against 1, 2, 1 for 3, 5, 7), and
the Frey curve's division field is no longer too small to exist (25.13 > 22.09). Wiles's proof
passes 11 only because modularity replaces both. I do not know a theorem that says the two
thresholds must fall at the same prime; here they do.

**Consequence for this project.** A Fermat-style descent for 11 on one auxiliary curve does not
exist to be found. What remains is listed under "Next steps": descent on a 5-dimensional piece
(needs ℤ[ζ₁₁] or ℤ[2^(1/11)] built from tuples), or the Frey route (needs modularity, or a GRH
nobody has proved).

## Why 7 worked and 11 does not (ANALYSIS, not Lean)

Write x^p + y^p + z^p as a polynomial in e₁ = x+y+z, e₂ = xy+yz+zx, e₃ = xyz. A solution gives a
rational point on the curve this defines after scaling e₁ = 1. That curve is the Fermat curve
divided by the six permutations of x, y, z, and its genus is **(p−1)(p−5)/12**: 0 for p = 5,
**1 for p = 7**, 5 for p = 11, 8 for p = 13. Genus 1 is why exponent 7 reduces to a single
quartic and falls to Fermat's own kind of descent. For p ≥ 11 no curve of genus ≤ 1 is covered by
the Fermat curve at all. When p ≡ 1 (mod 3) there is a smaller quotient of genus (p−1)/6:
genus 2 for p = 13.

**p = 13, tried 2026-12-02, stalled.** With P₁ = xy⁴, P₂ = yz⁴, P₃ = zx⁴ (integers, no roots of
unity) a solution of x¹³ + y¹³ + z¹³ = 0 satisfies P₁⁴P₂ + P₂⁴P₃ + P₃⁴P₁ = 0. Dividing by the
cyclic symmetry gives (PARI, `quotient_curve.gp`) the genus-2 curve

    w² = 1 − 12q − 52q²(q − 1)(q² − q + 1),   q = (P₁P₂ + P₂P₃ + P₃P₁)/(P₁ + P₂ + P₃)².

The quintic is irreducible over ℚ, so there is no rational factorisation to descend on, and a
2-descent would need a quintic number field. **Blocking statement:** the only rational points on
that curve are q = 0, w = ±1 (and the point at infinity). Computed 2026-12-02 (rank 1, Chabauty
at 5, sieve at 103; `p13_chabauty.gp`); not Lean.

**Curve barrier (ANALYSIS, from memory of standard facts on Fermat Jacobians).** For p = 11 every
curve covered by the Fermat curve has genus ≥ 5, so no argument that reduces FLT 11 to rational
points on one auxiliary curve can be a Fermat-style descent on a quartic.

**Corrected 2026-12-02 (fourth pass).** I had added "descent on the Jacobian itself is Kummer's
method". That is wrong. Multiplication-by-2 descent on the genus-5 curve v² = 1 − 4u¹¹
(u = xy/z², v = (x¹¹ − y¹¹)/z¹¹) uses the real field ℚ(2^(1/11)), not ℤ[ζ₁₁], and PARI computes
that it terminates: rank 0, torsion ℤ/11, three rational points, hence FLT 11. The same works
for 5 and 7, and is inconclusive at 13 and 17. For 13 the genus-2 curve below has rank 1 and
Chabauty finishes it. All of this is computed, not Lean-checked, and not elementary.

**Stronger theorem for 7 (Lean, `Seven.sym_seven`).** The integer zeros of the polynomial P7 with
x⁷+y⁷+z⁷ = P7(e₁, e₂, e₃) all have e₁ = 0 and (e₂ = 0 or e₃ = 0). So three roots of one integer
cubic whose seventh powers sum to zero are a trivial solution or ∛c·(1, ω, ω²) — the
Eisenstein-integer solution, and nothing else. For p = 5 the analogous statement is false (the
quotient has genus 0, so there are infinitely many such cubics).

## The counterexample at 37 (PARI; its GRH assumption is the abelian case, now Lean-proved externally)

In ℤ[ζ₃₇] the prime ideal A above 149 is not principal and A³⁷ is principal, generated by
(coefficients of 1, ζ, …, ζ³⁵):

`[80, -27, 4, 19, 72, 2, 111, -103, 145, 38, -17, 73, -78, 24, 120, 14, 61, 11, -73, 110, -15, 20, 30, 9, -14, 67, -35, 93, -58, 52, 5, 25, 3, -23, -11, 13]`

Its norm is 149³⁷ and it is not a unit times a 37th power (checked independently by 37th-power
residue symbols at 80 primes). So "a tuple whose norm is a p-th power is a p-th power up to a
unit" is false at 37. Any descent on tuples must fail there.

## Barriers every new idea must pass

An argument is dead if it would also prove: no solutions for exponent 2; no solutions of
x^p + y^p = 2z^p (it has (1,1,1)); no p-adic solutions (they exist; for p = 7 even with 7 ∤ xyz);
no polynomial solutions for exponent 2; **no solutions in the Eisenstein integers** (for p > 3,
1 + ω^p + ω^(2p) = 0; Lean: `Eisenstein.sum_epow`). The last one means a proof must use something ℤ has and ℤ[ω] lacks:
order/positivity, units ±1 only, or residue fields of prime order.

## Next steps, in order of promise

1. p = 11: turn the computed 2-descent on v² = 1 − 4u¹¹ into Lean. It avoids ℤ[ζ₁₁] but needs
   ℤ[2^(1/11)] built from 11-tuples (NEEDS-REVIEW), its unique factorisation and five units, the
   group law on 5-point divisors, and a height descent. Large; not started.
2. p = 13: the genus-2 curve has rank 1, so only Chabauty (p-adic power series) finishes it.
   Computed; a Lean version would need all of the above for a quintic field plus Strassmann.
   p = 17: both computed routes are inconclusive; nothing known here beyond Case I.
3. Lemma A: parked. No idea.
4. DONE 2026-12-02: quadratic reciprocity by hand (`Main/QuadRec.lean`), Terjanian audit clean.
   Still parked with flagged modules: `Wendt.lean`.
5. The elementary all-prime results I know proofs of are now all in Lean (Abel's formulas,
   Sophie Germain, Terjanian, reciprocity, congruences mod p², prime powers, size). The next
   all-prime statements in the literature (Furtwängler, Wieferich, Mirimanoff, Fleck mod p³)
   need Eisenstein's reciprocity law or Kummer's congruences, i.e. ℤ[ζ_p] built from scratch.
   **Corrected 2026-12-07:** for p ≡ 3 (mod 4) the middle one of Kummer's congruences, and a
   size bound in Case II, appear reachable with pairs of integers only (Gauss's identity plus
   the pair lemma `Key11.key`). Reported by another model, tested in `gemini_check.gp`, not
   Lean; see RESULTS.md, "Reported by another model". DONE 2026-12-07 for p = 11:
   `Main/Eleven.lean` (RESULTS.md, A9). Open: the same for p = 7, 19, 23, … one prime at a
   time (needs the pair lemma per prime; 7 has it), and for every p ≡ 3 (mod 4) at once
   (needs Gauss's identity in general: NEEDS-REVIEW, and composition of forms).
   Candidate route to exponent 11 in full (from the other model's second report, quoted
   from memory there and here): ℤ[ζ₁₁] has a Euclidean algorithm (Lenstra 1975), so
   Kummer's proof could be written with 10-tuples of integers and division with remainder.
   NEEDS-REVIEW (rebuilds roots of unity); also needs Kummer's lemma on units. Very large;
   not started.
6. NOT worth doing: a bigger Case I table. `python gen_fast.py 10000000 15 1000000 7` generates
   the files for 10⁶ ≤ p < 10⁷ (276 files, 586,081 rows, largest k = 229); building them takes
   about nine hours here. Started and stopped on 2026-12-02 after five files: a larger finite
   bound is no closer to all primes. Only statements for every prime count from here.
