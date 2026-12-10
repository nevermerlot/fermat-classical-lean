# Idea tournament — 30 strategies for FLT inside the main-track rules

2026-11-30. Nothing here is proved. "Known" and "why it stalled" are from memory unless a source
is named; I did not check them against the literature in this session. Experiments are DATA
(`tournament_experiments.py`, log in `tournament_experiments.log`).

## The four barriers

An argument is killed if, as stated, it would also prove a false statement:

| Code | Barrier | What survives it |
|---|---|---|
| B2 | exponent 2 has solutions | must use p ≥ 3 in an essential step |
| B2z | x^p + y^p = 2z^p has the solution (1, 1, 1) | must use something (1,1,1) lacks: x ≠ y, parity, or size |
| Bp | x^p + y^p = z^p has p-adic (and real, and mod-m) solutions | must use a global input: size/descent, or a reciprocity law |
| Bpoly | polynomials solve exponent 2 | any transfer to polynomials must break at exponent 2 |

Two facts fixed by experiment and used repeatedly below:
- **7-adic Case I solutions exist** (E1/E2: x⁷ + y⁷ ≡ z⁷ mod 49 with 7 ∤ xyz has solutions;
  in fact 1 + ω = −ω² for a 7-adic cube root of unity ω). For p = 5 and 11 there are none.
  So no purely local argument can prove Case I for p = 7.
- **Auxiliary primes run out** (E2): below 200,000 there are exactly four for each of p = 5
  (11, 41, 71, 101), p = 7 (29, 71, 113, 491), p = 11 (23, 89, 947, 1409).

## The strategies

**1. Fermat quotients as an arithmetic derivative (seed a).** Put δ(x) = (x − x^p)/p and imitate
Mason–Stothers. For a = x^p, b = y^p, c = z^p the rule δ(a+b) = δa + δb + C_p(a, b), with
C_p(a,b) = (a^p + b^p − (a+b)^p)/p, collapses modulo p to C_p(x, y) ≡ 0 (mod p), i.e.
(x+y)^p ≡ x^p + y^p (mod p²). *Known:* Buium's arithmetic differential calculus; the resulting
congruence is the classical first-case criterion mod p². *Stalled because* δ is not additive and
there is no "degree" to bound; what remains is purely p-adic. **Killed by Bp.** E1: the criterion
is empty for p = 5, 11 (so it proves Case I there, nothing more) and satisfiable for p = 7.

**2. Germain obstructions with prime-power and composite moduli (seed b).** Look for moduli m
with no solutions prime to m. *Known:* Sophie Germain's own plan; Libri and later Dickson showed
solutions exist mod q for all large q. Composite moduli add nothing (Chinese remainder); prime
powers q^k add nothing for q ≠ p (Hensel; E2(iii) shows no change from q to q²); powers of p
give criterion 1. *Stalled because* each p has finitely many auxiliary primes. **Killed by Bp** as
a general method; survives only as the Case I tool already formalised.

**3. Computer search for descent maps between A x^p + B y^p = C z^p (seed c).** Look for maps
sending a solution of one twisted equation to a smaller solution of another. *Known* for p = 3, 5
(the classical descents are of this kind; M2's is a descent on pairs). *Stalls* for p ≥ 7 because
the cofactor has degree p − 1 and its "pair" does not reproduce the shape (M3). Passes all four
barriers: it uses size, needs odd p, and fixed points like (1,1,1) are allowed. **Survivor**, but
with no candidate map for p ≥ 7; E3 is its experiment (see 11).

**4. Barlow–Abel relations alone.** x + y = a^p etc. *Known* (Abel 1823). They constrain but do
not contradict. Hold verbatim for exponent 2 analogues with squares. **Killed by B2** as a proof
strategy on their own.

**5. Pure size inequalities.** Bounds like z − x ≥ …, x > p^{…} (Grünert, Inkeri). *Known*; give
lower bounds on a counterexample, never a contradiction. Real solutions exist. **Killed by Bp**
(real place).

**6. Wieferich/Mirimanoff criteria.** Case I implies q^{p−1} ≡ 1 (mod p²) for small primes q.
*Known*; the statement is elementary but every proof uses Kummer's congruences or Eisenstein
reciprocity, and no one can show some small q fails for every p. Case I only. **Not killed by
the barriers** (the proof is global) but not available inside the rules.

**7. Eisenstein reciprocity rebuilt by hand.** Would give Furtwängler's theorems elementarily.
*Known* target; requires p-th power residue symbols, i.e. arithmetic of (p−1)-tuples.
NEEDS-REVIEW territory and no shorter than Kummer. Passes barriers; **stalls on machinery.**

**8. Kummer's argument with (p−1)-tuples of integers.** The M3b plan. *Known.* The key lemma is
true exactly when p does not divide the class number; **fails at p = 37** with the explicit
36-tuple in RESULTS.md. Passes barriers for regular p; cannot be a general proof.

**9. Lamé's symmetric identity.** (X+Y+Z)^p − X^p − Y^p − Z^p = p(X+Y)(Y+Z)(Z+X)·C_p. *Known*;
for p = 7, C₇ is a square of a quadratic plus a product, giving a quartic and a descent. For
p ≥ 11 the cofactor has no such shape. Passes barriers; **stalls at 11.**

**10. Frey curve with elementary 2-descent.** y² = x(x − a^p)(x + b^p). *Known*; the
contradiction comes from modularity, not from descent. 2-descent on the curve is elementary but
yields no contradiction. **Stalls** (nothing elementary to conclude).

**11. Quadratic-subfield pair lemma alone.** K(p) of M3. *New in this project as an elementary
proof; classical as a fact.* True for all tested p, proved in Lean for 5, 7, 11; does not close
a descent for p ≥ 7. Passes barriers. E3 tests whether the cofactor condition by itself is
already contradictory — see strategy 29.

**12. Terjanian-style quadratic reciprocity.** For even exponent 2p, Case I falls to Jacobi
symbols of (a^n − b^n)/(a − b) (Terjanian 1977). *Known.* For odd p the relevant quantity is a
p-th power, not a square, so its Jacobi symbol is unknown. Passes Bp (reciprocity is global) and
B2z (uses parity). **Survivor in principle, no central claim to test for odd p.**

**13. Lemma A (an auxiliary prime for every p).** *Known open problem* as far as I know; parked.
Case I only. Needs primes 2kp+1 with small k. **Stalls on prime distribution.**

**14. p-adic logarithms with size bounds.** Linear forms in logarithms. *Known*, effective for
fixed families, **not elementary.** Outside the rules.

**15. Primitive prime divisors (Bang–Zsigmondy).** x^p + y^p has a prime q ≡ 1 (mod p) not
dividing x + y. *Known*, elementary. Gives existence of a prime, no contradiction; true equally
for 2z^p. **Killed by B2z** as a stand-alone argument.

**16. Catalan-style double relations (Cassels).** *Known*; the endgame (Mihăilescu) is
cyclotomic. **Outside the rules.**

**17. An elementary abc-type inequality.** Would imply FLT for large p. *Known open* (abc).
Mason–Stothers transfers to exponent ≥ 3 only, so Bpoly is passed; **stalls: no integer
analogue of the derivative** (this is strategy 1 again).

**18. Sieve/density arguments.** "Case I for infinitely many p" (Adleman–Heath-Brown, Fouvry).
*Known*, analytic. **Outside the rules**, and never all p.

**19. Rational approximation to (1 + t^p)^{1/p}.** z/y is an extremely good approximation. *Known*
(Thue–Siegel–Roth); ineffective and analytic. **Outside the rules.**

**20. Vieta jumping on the conic A² − p*B² = 4·(cofactor).** Fix the right side, jump along the
conic. *New as far as I know.* The jumps leave the image of (x, y) ↦ (A, B), so nothing forces a
smaller Fermat solution. For p ≡ 3 (mod 4) the conic is an ellipse with finitely many points.
**Stalls**; no falsifiable claim formulated.

**21. Moduli built from the solution (mod x + y, mod z − x, …) with reciprocity between them.**
Folded into 12 and 30.

**22. Perfect powers in Lucas sequences, Cohn's Jacobi-symbol method.** x^p + y^p = V_p(P, Q)
with P = x + y, Q = xy. *Known technique* (Cohn 1964 for Fibonacci squares) in a setting where
the index varies and the parameters are fixed; here it is the reverse. **Stalls: wrong shape.**

**23. A polynomial identity certificate.** Find F with F·(x^p + y^p − z^p) = something visibly
nonzero on integers. Real and p-adic zeros make any such identity impossible. **Killed by Bp.**

**24. Counting p-th powers ("too sparse to add up").** Heuristic only; equally "proves" there
are no solutions to x² + y² = z². **Killed by B2.**

**25. Induction on the exponent.** Derive exponent p from smaller exponents. No map between
different prime exponents is known. **No content to test.**

**26. Lattice/CRT accumulation over many auxiliary primes.** Germain's "grand plan": force x, y, z
to be divisible by infinitely many primes. *Known*; needs infinitely many auxiliary primes.
**Killed by experiment E2** (four each) and by Dickson's theorem; this is Bp in disguise.

**27. Primes q ≢ 1 (mod p), where every residue is a p-th power.** Gives nothing: the equation
is linear modulo such q. **Killed by Bp.**

**28. Circulant matrices and lattices.** x^p + y^p = det(xI + yC) for the cyclic shift C; a
solution makes Z^p/(xI + yC)Z^p cyclic of order z^p. Elementary linear algebra, *equivalent to
Kummer's ideals* (the lattice is the ideal). Same obstruction as 8 at p = 37. Passes barriers;
**NEEDS-REVIEW, fails at irregular p.**

**29. The diagonal Nagell–Ljunggren equation.** Claim: (x^p + y^p)/(x + y) = p^e·s^p with
gcd(x, y) = 1 has only the solutions with s = ±1. This is **stronger than FLT** and uses only
the cofactor. *Known* as an open problem (studied by Mihăilescu with class-number conditions),
not as a route to FLT. Passes all four barriers: p = 2 does not arise, (1,1) is the allowed
trivial solution, and any proof must be global. **Survivor.** E3 did not falsify it.

**30. Legendre's conic.** A solution gives a point on x·X² + y·Y² = z·Z², hence conditions such
as "−xy is a square modulo every odd prime dividing z". *Partly known.* The conditions are local,
so alone they are **killed by Bp**; E4 confirms they hold on every solution of
x⁵ + y⁵ = C·z⁵ found and vacuously on (1,1,1). The global parametrisation of the conic is
self-referential and I could not extract a claim from it.

## Experiments (p = 5, 7, 11)

| Exp. | Tests | Result |
|---|---|---|
| E1 | 1: is C_p(x, y) ≡ 0 (mod p) solvable with p ∤ xy(x+y)? | p = 5: no. p = 7: yes (x/y ≡ 2, 4). p = 11: no. |
| E2(i) | 2: Case-I solutions mod p² | p = 5: 0. p = 7: 2. p = 11: 0. |
| E2(ii) | 2, 26: all auxiliary primes below 200,000 | four for each p (lists above) |
| E2(iii) | 2: does q² obstruct more than q? | no change for (5, 11), (7, 29), (11, 23) |
| E3 | 3, 11, 29: cofactor = p^e·s^p with \|s\| > 1 | none for p = 5 (x ≤ 4000), p = 7 (x ≤ 3000), p = 11 (x ≤ 2000); only (1, 1) has s = 1 |
| E4 | 30: symbol conditions on x^p + y^p = C·z^p | hold in 12 of 12 solutions found for p = 5; no solutions with z > 1 found for 7, 11 in range |

E3's range is small relative to the size any solution would have; it is weak evidence.

## Ranked table

| Rank | Strategy | Known / new | Barriers passed | Experiment | Verdict |
|---|---|---|---|---|---|
| 1 | 29 Diagonal Nagell–Ljunggren (cofactor alone) | known open problem; new as a main-track target | B2, B2z, Bp, Bpoly | E3: not falsified | survives; strictly harder than FLT, no elementary handle found |
| 2 | 3 Descent maps between twisted equations | known for 3, 5; open for ≥ 7 | all four | E3: nothing to descend from in range | survives; no candidate map |
| 3 | 11 Pair lemma K(p) | known fact, new elementary proof | all four | Lean for 5, 7, 11; tests clean | true but insufficient for p ≥ 7 |
| 4 | 12 Terjanian-type reciprocity | known for even exponents | Bp, B2z | none designed | survives barriers; no claim for odd p |
| 5 | 9 Lamé identity | known | all four | not run | stalls at p = 11 |
| 6 | 8 / 28 Tuples or circulant lattices | known (Kummer) | all four, regular p only | PARI: fails at 37 | cannot be general |
| 7 | 6, 7 Wieferich, Eisenstein reciprocity | known | all four | not run | proofs not elementary |
| 8 | 13 Lemma A | known open | Case I only | earlier data | stalls on primes |
| 9 | 20, 22, 25, 10 | mixed | — | none | no testable claim |
| — | 1, 2, 5, 23, 26, 27, 30 | known | **killed by Bp** | E1, E2, E4 agree | dead as general methods |
| — | 4, 24 | known | **killed by B2** | — | dead |
| — | 15 | known | **killed by B2z** | — | dead |
| — | 14, 16, 17, 18, 19 | known | — | — | outside the rules or equivalent to abc |

## What the tournament says

- Fourteen of thirty die on a barrier, eleven of them on the p-adic one. Anything that only
  reads residues is dead, and for p = 7 that already includes Case I.
- Every survivor needs either descent on size or a reciprocity law. The descent survivors (3, 11,
  29) all meet the same wall found in M3: the cofactor of degree p − 1.
- The one sharp, falsifiable claim that survived is 29, and it is harder than FLT, not easier.
- **No strategy survived steps 3–4 in a form that justifies writing Lean.** I have not written any.

## Fifth barrier: the Eisenstein integers (added 2026-12-02)

For every prime p > 3, 1^p + ω^p + (ω²)^p = 0 with ω a primitive cube root of unity, so Fermat's
equation has a solution with all entries nonzero in pairs under a² − ab + b². It is a Case I
solution made of units. An argument is dead if it uses only what ℤ and ℤ[ω] share (unique
factorisation, gcds, descent on a norm). A live argument must use order or positivity, the fact
that the only units are ±1, or residue fields of prime order.

| Survivor | Verdict | Where it uses ℤ |
|---|---|---|
| 29 Cofactor alone | passes, weakened | the claim "s is a unit" holds for (1, ω) too; getting from there to FLT needs size (C = 1 forces \|x\|, \|y\| ≤ 1), which fails in ℤ[ω] |
| 3 Descent maps | passes for Case II only | a descent on norms would run in ℤ[ω]; Case I must be handled by something else |
| 11 Pair lemma | not a proof of FLT; unaffected | — |
| 12 Terjanian reciprocity | passes | Jacobi symbols, mod 4, positivity; and x^(2p) + y^(2p) = z^(2p) has no unit solution in ℤ[ω] |
| 9 Lamé identity | passes only through positivity | with x + y + z = 0 the identity gives 7xyz(x² + xy + y²)² = 0, and x² + xy + y² = 0 at (1, ω) |
| 8 / 28 Kummer tuples | passes | Kummer's Case I uses that x, y, z are fixed by complex conjugation |

Where our own Lean proofs use ℤ: exponent 7 uses "x² + xy + y² = 0 forces x = y = 0" (positivity)
in exactly the branch the Eisenstein solution lives in; exponent 5 uses residues modulo 11, which
is inert in ℤ[ω]. Nothing was killed, but the barrier says any Case I argument must be
ℤ-specific at an identifiable step.

## Follow-up on strategy 12 (Terjanian for odd exponents), 2026-12-02 — killed

Worked through by hand. Suppose x^p + y^p = z^p in Case I with x even, so z ≡ y (mod 4) and
Q_p(z, y) = a^p. Terjanian's lemma then gives (Q_r(z, y) / a) = (r / p) for every odd r. Flipping
with reciprocity (a ≡ p and Q_r ≡ r mod 4) turns this into (a / Q_r) = (p / r), and reducing
a^p = Q_p modulo Q_r by the same Euclidean step that proves the lemma gives exactly (p / r) again.
So every condition obtained this way is a consequence of the lemma itself and holds for any
coprime z ≡ y (mod 4) whatsoever. The method cannot see the difference between "Q_p is a p-th
power" and "Q_p is anything", because a p-th power with p odd carries no quadratic information.

## Where the session ended, 2026-12-02

Strategy 9 (Lamé's route) was pushed to completion for p = 7 in a new form (`Seven.fermat_seven`)
and explained structurally: the symmetric quotient of the Fermat curve has genus (p−1)(p−5)/12.
That same computation is a sixth barrier: for p = 11 nothing of genus below 5 is covered by the
Fermat curve, so no reduction to one quartic exists. For p = 13 the genus-2 quotient was found
explicitly and has an irreducible quintic. Every surviving strategy now ends at either that curve
barrier or the class-number barrier at 37.

## Second pass, 2026-12-02: approaches that avoid both walls

Brief: find something that hits neither the curve barrier (11) nor the class-number barrier (37).
Everything here is ANALYSIS from memory of standard results, not checked against sources, plus
one small table. No Lean was written.

### What avoiding both walls forces

Both walls are walls of *descent*. A descent sends a solution to a smaller one by an algebraic
map. On a curve of genus ≥ 2 there are no such maps from the curve to itself or to another curve
of the same genus (Hurwitz, de Franchis), so every descent lives on a Jacobian or on a quotient
of genus ≤ 1. On the Jacobian the available maps come from ℤ[ζ_p], and the obstruction to
finishing is the class group: that is the wall at 37. The quotients of genus ≤ 1 stop at p = 7:
that is the wall at 11. So an approach avoiding both must not be a descent at all. This also
kills strategy 3 (descent maps between twisted Fermat equations) for p ≥ 5 as a seventh barrier.

### Non-descent candidates

| # | Idea | Result |
|---|---|---|
| N1 | Treat the exponent as the variable: S_n = x^n + y^n − z^n is a ternary recurrence with S_p = 0, so N divides S_(p−m) whenever λ(N) divides m and gcd(N, xyz) = 1. Compare the forced divisor with the size of S_(p−m). | Dead. The forced divisor is at most the product of primes q with (q−1) ∣ m (6, 30, 42, 2730, … , 2328255930 for m = 120), while S_(p−m) is of size z^(p−m). No collision; and the congruences hold for any p-adic solution. Killed by the p-adic barrier. |
| N2 | A derivation with controlled failure of additivity (Fermat quotient δ_q at auxiliary primes q ≠ p, one "derivative" per prime) to imitate Mason–Stothers. | Dead. Each δ_q gives one congruence modulo q², which is Hensel's lemma restated. A Mason–Stothers argument needs a single global object whose q-adic sizes are all controlled; that object is exactly what an abc-type theorem would supply. |
| N3 | Rational approximation: a solution with z − y small makes a ratio approximate an irrational root of p too well (Thue/Padé identities are polynomial identities with binomial coefficients). | Dead as a general method. In Case II with z = y + 1 the relevant approximation to p^((p−1)/p) has error of order 1/denominator, which every rational achieves. Case I with z − y = 1 falls to a size comparison, which is classical. |
| N4 | p-th power residue conditions between the unknowns (y is a p-th power modulo z and z is one modulo y). | Dead inside the rules: turning this into a contradiction needs a reciprocity law for p-th powers, which lives in ℤ[ζ_p] (Furtwängler's route). |
| N5 | The Frey curve Y² = X(X − a^p)(X + b^p), read through an old lens: its p-division field is unramified outside 2 and p with small ramification there, so its root discriminant is below 2^(1−1/p)·p^(1+1/(p−1)); a number field of large degree cannot have root discriminant that small (Minkowski, sharpened by Odlyzko). | **The only eligible road.** It is not a descent, uses no cyclotomic class number and no low-genus quotient. See below. |

### N5 quantified

| p | upper bound on root discriminant | below 22.38 (unconditional) | below 44.76 (GRH) |
|---|---|---|---|
| 3 | 8.25 | yes | yes |
| 5 | 13.02 | yes | yes |
| 7 | 17.54 | yes | yes |
| 11 | 26.25 | no | yes |
| 13 | 30.52 | no | yes |
| 17 | 38.96 | no | yes |
| 19 | 43.15 | no | yes |
| 23 | 51.47 | no | no |
| 37 | 80.29 | no | no |

So this route has its own wall: p ≤ 7 unconditionally, p ≤ 19 if GRH is granted, nothing beyond.
The thresholds 22.38 and 44.76 are limits as the degree grows; whether the bound is already
strong enough at the actual degree was not checked. Two further gaps: the bound only shows the
division field is small, i.e. the curve has a rational p-isogeny, and excluding that is Mazur's
theorem in general; and none of it is integers-only (number fields, discriminants, ramification,
analytic bounds). It is the shadow of the modularity proof, and the full proof is what replaces
the discriminant bound when p is large.

### Verdict

No approach was found that avoids the two walls and has a testable core that survives. The
non-descent routes are either local (dead on the p-adic barrier), equivalent to abc, or the
Frey-curve route, whose elementary form stops at 19 even with GRH.

**Correction (third pass, below):** "19" was read off the limiting constants. At the true
degree the route reaches 13, not 19, and the hypothesis it needs is not the GRH that was proved.

## Third pass, 2026-12-02: the GRH proof checked, and the Frey route at the true degree

### 1. Is GRH proved? What I could and could not check

Repo `leanprover-community/riemann-hypothesis`, commit `5621350` (clone in
a local folder outside this repository; nothing from it was built or run here).

- READ: `src/Statements.lean` and `src/Main.lean`. Five theorems: Mathlib's `RiemannHypothesis`,
  and for every Dirichlet character χ of every modulus, L(χ, s) ≠ 0 for Re s > 1/2 (pole
  excepted) and every zero in the strip has Re s = 1/2. The statements are the standard ones.
- CI (GitHub public API): on that commit the job `lake build` succeeded, and that job includes a
  step that prints the axioms of the five theorems and fails unless they are exactly `propext`,
  `Classical.choice`, `Quot.sound`. The build on the newest `main` commit also succeeded.
- PRESS: several outlets report a joint statement of the Lean FRO and the Mathlib Initiative that
  the library states and proves RH. Secondary sources; I did not find the primary statement.
- NOT DONE: a kernel check on this machine. The proof is about 300,000 lines on top of all of
  Mathlib, and this machine cannot load Mathlib. So by this project's rule I record it as
  "accepted by Lean on the maintainers' CI", not as verified by me.

**What is proved is GRH for Dirichlet L-functions only.** No theorem about Dedekind zeta
functions of non-abelian fields, Artin L-functions or Hecke L-functions on the critical line is
stated (text search: no `ArtinL`; `dedekindZeta` appears once, for a residue). Consequence:
the zeta function of an abelian field (a product of Dirichlet L-functions) satisfies GRH; the
zeta function of a field with Galois group GL₂(F_p) is not covered.

### 2. Nuggets from the proof

- Method (from `GUIDE.md`, `INDEX.md`; ANALYSIS of the documentation, the Lean was not read in
  depth): a one-sided bound for a prime sum gives the zero-free half-plane (Landau's criterion).
  The bound comes from the product formula applied to a Gram determinant of theta lifts on
  unitary groups: an upper bound for sizes, p-adic divisibility of derivatives of theta
  functions, and a lower bound from congruences, Galois representations and Selmer groups.
  It is an interpolation-determinant argument (Bost, Laurent) on automorphic forms.
- Transfer to the main track: none. Every ingredient (CM fields, Galois representations,
  class field theory, p-adic Hodge theory) is on the forbidden list, and FLT is not an
  inequality about primes, so the one-sided criterion has nothing to act on.
- The interpolation-determinant idea applied directly to x^p + y^p = z^p is linear forms in
  logarithms. That is strategy N3 of the second pass: it bounds p only when z − y is small.
- Lemma A: Dirichlet GRH gives a prime q ≡ 1 (mod p) below about p² log² p, i.e. q = 2kp + 1
  with k up to p log² p. The Wendt condition can be forced only for k below about √(log p)
  (so that q exceeds W(2k)), and even heuristically holds only for k well below p. No use.
- One real consequence: PARI's class-group computation in ℤ[ζ₃₇] assumes GRH for an abelian
  field, which is the proved case. So the "assumes GRH" caveat on the counterexample at 37 is
  removed, to the extent the Lean proof is accepted.

### 3. The Frey route, done properly (`frey_discriminant.py`, `frey_reducible.gp`)

Setting (ANALYSIS, standard facts from memory). Case I is already proved in Lean for p < 1000,
so only Case II is needed: p | abc. Then the Frey curve Y² = X(X − a^p)(X + b^p) has
multiplicative reduction at p, at 2 and at every prime dividing abc, and only the Tate curve is
needed for the local analysis, not Fontaine's theorem. K = ℚ(E[p]):

- unramified outside 2 and p; at 2 tame with inertia of order exactly p (since p ∤ 8);
- at p the local field is ℚ_p(ζ_p, u^(1/p)) with u a unit: different exponent (p−2)/(p−1) + 2/p;
- so root discriminant ≤ U_p = 2^(1−1/p) · p^((p−2)/(p−1) + 2/p);
- the image contains an element of order p, so it lies in a Borel subgroup (reducible) or is
  all of GL₂(F_p), degree n_p = (p²−1)(p²−p).

DATA (Python, Poitou's explicit formula with Odlyzko's test function, parameter optimised,
prime-ideal terms dropped; lower bound L for the root discriminant of a totally complex field
of degree n_p):

| p | n_p | U_p | L unconditional | L if GRH for ζ_K | result |
|---|---|---|---|---|---|
| 3 | 48 | 5.72 | 13.71 | 15.23 | contradiction, unconditional |
| 5 | 480 | 11.08 | 20.00 | 26.49 | contradiction, unconditional |
| 7 | 2,016 | 15.99 | 21.42 | 31.19 | contradiction, unconditional |
| 11 | 13,200 | 25.13 | 22.09 | 35.27 | contradiction only with GRH for ζ_K |
| 13 | 26,208 | 29.54 | 22.18 | 36.34 | contradiction only with GRH for ζ_K |
| 17 | 78,336 | 38.16 | 22.23 | 37.74 | **fails**, by 1.1 % |
| 19 | 123,120 | 42.41 | 22.24 | 38.22 | fails |
| 23 | 267,168 | 50.84 | 22.25 | 38.95 | fails (above the limit 44.76) |

At 17 the local terms at 2 and at 17 add between 0.005 and 0.010 to log L against a needed
0.011 (hand estimate), so 17 stays open with this test function; a better test function might
or might not close it. I did not pursue that.

Reducible case, p = 11 (PARI): X₀(11) has rank 0 and 5 rational points, two of them cusps. The
three others are j = −11², −2¹⁵, −11·131³; each has an 11-isogeny and an irreducible 2-division
polynomial, so no curve with an 11-isogeny has a rational point of order 2. The Frey curve has
three. So at 11 the representation is irreducible. (That X₀(11) is this elliptic curve is from
the literature.) For p = 13, X₀(13) has genus 0 and the reducible case needs X₀(52) or X₁(13),
known results (Mazur–Tate, Kenku) that I did not check.

**Conditional statement (ANALYSIS, not Lean).** If the Dedekind zeta function of every
GL₂(F_p)-extension of ℚ unramified outside {2, p} satisfies GRH, then FLT holds for p = 11
(and for p = 13 granting the reducible case). This is non-elementary throughout.

### 4. Why the proved GRH does not supply the hypothesis

ζ_K is a product of Artin L-functions of GL₂(F_p). Only the p − 1 one-dimensional ones (those
through the determinant, i.e. ζ of ℚ(ζ_p)) are Dirichlet L-functions. The largest abelian
subfield of K is ℚ(ζ_p), whose root discriminant is p^((p−2)/(p−1)), far below any bound.
Knowing GRH for those p − 1 factors changes the unconditional bound negligibly. The degree-12
field fixed by a Borel subgroup has discriminant 2¹⁰·11¹¹ (root discriminant 16.05), far above
any bound in degree 12; ruling it out by enumeration is a degree-12 search I cannot run here.
The known proofs that no such field exists are Wiles and Khare–Wintenberger.

### Verdict of the third pass

The Frey route gives FLT 11 only from GRH for non-abelian Artin L-functions, which nobody has
proved; with every such GRH granted it still stops at 13 (17 misses by 1 %). Nothing was proved.

## Fourth pass, 2026-12-02: descent on a curve of high genus, without roots of unity

Status of everything in this section: COMPUTED in PARI/GP 2.17.4 with my own scripts. Not Lean,
so by the project rule not proved. NON-ELEMENTARY (Jacobians, number fields, p-adic integrals).
The method is standard (2-descent on hyperelliptic Jacobians; Chabauty); the curve family
y² = 4x^p + 1 is used for Fermat in M. Stoll, "Chabauty without the Mordell–Weil group"
(arXiv 1506.04286). Read on 2026-12-02 (Section 7): see the note in `RESULTS.md`; his
criterion needs only that ℚ(2^(1/p)) has odd class number, and covers 5 ≤ p ≤ 19.

### What I had wrong

`STATE.md` said: for p = 11 every quotient of the Fermat curve has genus ≥ 5, so no descent on an
auxiliary curve exists, and descent on the Jacobian "is Kummer's method". The first half is
true; the conclusion is false. A descent on the Jacobian of a quotient curve need not use
ℤ[ζ_p]. Multiplication by 2 works too, and it uses a different field.

### The route

From x^p + y^p = z^p put u = xy/z², v = (x^p − y^p)/z^p. Then v² = 1 − 4u^p (a ring identity).
This is a curve of genus (p−1)/2. Trivial solutions go to u = 0 or to infinity. The
Eisenstein-integer solution goes to u = 1, v = ±√−3, a pair of conjugate points whose sum is
trivial in the Jacobian, so the fifth barrier does not create rank here.

2-descent: Z^(2p) − 4U^p is the norm of Z² − θU from L = ℚ(θ), θ^p = 4, which is the real field
ℚ(2^(1/p)). No root of unity appears. The obstruction is the 2-Selmer group, built from the
units and class group of L and a local condition at 2.

DATA (`hyper_descent.gp`; class groups certified by `bnfcertify`; the local image at 2 found by
search and equal in dimension to the theoretical value (p−1)/2; 300 further local divisors did
not enlarge it):

| p | genus | class number of ℚ(2^(1/p)) | 2-Selmer dimension | torsion bound | conclusion |
|---|---|---|---|---|---|
| 5 | 2 | 1 | 0 | 5 | rank 0, J(ℚ) = ℤ/5, three rational points |
| 7 | 3 | 1 | 0 | 7 | rank 0, J(ℚ) = ℤ/7, three rational points |
| 11 | 5 | 1 | 0 | 11 | rank 0, J(ℚ) = ℤ/11, three rational points |
| 13 | 6 | 1 | 1 | 13 | rank ≤ 1; this descent alone is inconclusive |
| 17 | 8 | 1 | 1 | 34 (primes < 60 only) | rank ≤ 1; inconclusive |
| 19 | 9 | 1 (not certified: `bnfcertify` ran out of memory) | 1 | 38 (primes < 60 only) | rank ≤ 1; inconclusive |

"Three rational points" follows without further computation: J(ℚ) is generated by
D = (0, 2^(p−1)) − ∞ of order p, and kD has the reduced form (x^k, ±2^(p−1)), which is a single
point only for k = 0, ±1. Three rational points means u = 0 or ∞, i.e. xyz = 0.

**So exponent 11 has a computed proof that uses neither wall:** no curve of genus ≤ 1 and no
cyclotomic class group. It uses the Mordell–Weil theorem for a genus-5 Jacobian and the
arithmetic of ℚ(2^(1/11)) (class number 1, five fundamental units).

Pattern (DATA, three cases only): Selmer dimension 0 at 5, 7, 11 and exactly 1 at 13, 17, 19.
ANALYSIS, not checked: if the Tate–Shafarevich group is finite, dimension 1 means rank exactly 1,
so for these exponents the Jacobian has a rational class of infinite order and no descent on
this curve terminates; only Chabauty-type arguments remain. That is what Stoll's paper does.

LEAN (main track): `FLTElem.flt_iff_hyper` proves, for odd n, that FLT for n is equivalent to
"V² = Z^(2n) − 4Uⁿ with U, Z coprime forces U = 0 or Z = 0" (`Hyper n`). Integers only.

### Exponent 13 by the genus-2 quotient (`p13_descent.gp`, `p13_chabauty.gp`)

C: w² = −52q⁵ + 104q⁴ − 104q³ + 52q² − 12q + 1 (monic model Y² = h(X), X = −52q).

- The quintic has Galois group F₂₀; its field has class number 1 (certified), signature (1, 2).
- #J(F₃) = 27 and #J(F₅) = 26, so J(ℚ) has no torsion. The known point P = (0, 1) is not ∞, so
  D = P − ∞ has infinite order: **rank ≥ 1**. (P comes from the trivial solutions, ∞ from the
  Eisenstein solution; their difference is the infinite-order class. This is the fifth barrier
  seen inside a Jacobian, and it means no descent on this curve can terminate.)
- 2-Selmer dimension 1 (local images at 2 and 13 have the theoretical dimensions 2 and 1; the
  survivor is the image of D). So **rank = 1**.
- Chabauty at 5: the differential killing J(ℚ) reduces to a nonzero multiple of dx/2y. It does
  not vanish at the two affine known points, so their residue discs hold one rational point
  each. In the disc of ∞ the integral, in the parameter t, has coefficient valuations
  3, 4, 5, … at t, t³, t⁵, …, so t = 0 is its only zero (Strassmann).
- Sieve: mod 5 the classes a·D on the curve are a ≡ 0, ±1, 10, 13, 16 (mod 26). Mod 103 they are
  a ≡ 0, ±1 (mod 104), which leaves only 0, ±1 (mod 26). D is not divisible by 2 or 13 in J(ℚ)
  (its order mod 5 is the full 26), so the sieve is valid without knowing a generator.
- Conclusion: C(ℚ) = {∞, (0, ±1)}.

From a solution of x¹³ + y¹³ + z¹³ = 0 with P₁ = xy⁴, P₂ = yz⁴, P₃ = zx⁴: the point has q = e₂/e₁².
q = ∞ needs e₁ = 0 and q = 0 needs y⁴z³ + z⁴x³ + x⁴y³ = 0; for pairwise coprime nonzero integers
each forces |x| = |y| = |z| = 1, impossible. The curve relation is quadratic in r = e₃/e₁³ with
discriminant 16(q − 1)²·f(q), so q = 1 needs separate (elementary) exclusion: it forces
e₁³ = 2(xyz)⁵, and no prime can divide xyz. So exponent 13 also has a computed proof.

### What this is and is not

- It is a third kind of obstruction, not a general method: for each p separately one needs the
  class group and units of ℚ(2^(1/p)) and a small 2-Selmer group. At 13 the Selmer group is
  already nontrivial. There is no uniform argument.
- It is not elementary as it stands. A Lean version of the exponent-11 case would need, built
  from the integers: 11-tuples with the rule θ¹¹ = 4 (NEEDS-REVIEW: rebuilds a number field),
  unique factorisation and the unit group there, the group law on 5-point divisors of the
  curve, and a height argument to turn "every class is twice another" into finiteness.
  That is a real infinite descent, but on 5-tuples of points, not on solutions.

## Fifth pass, 2026-12-02: what Lean now holds, and where the wall is

No new strategy. This pass turned computed or classical facts into Lean theorems on the
elementary base and pushed the verified frontier as far as it goes cheaply.

- **Case I for every odd prime below 1,000,000** (`Fast.caseI`). The old certificate scanned all
  q residues per prime. The new one scans 2k: the p-th powers mod q = 2kp+1 are the 2k solutions
  of u^(2k) ≡ 1, which are the powers of one element r of exact order 2k (Lagrange's bound).
  Primality of q is proved from primality of p by Pocklington's test, so no trial division.
- **Legendre's theorem** (k ∈ {1,2,4,5,7,8}) re-proved without finite-field modules.
- **Second case, every odd prime**: Abel's formulas, p² ∣ z, and Euler's lemma on the prime
  factors of the cofactor (`Main/CaseII.lean`). These are necessary conditions. They are where
  every classical attack on the second case starts, and where all of them stop.
- **The Eisenstein barrier is now a Lean theorem** (`Eisenstein.sum_epow`).
- **Exponent 11**: `FLT 11 ↔ Hyper 11` (Lean). The five units of ℤ[2^(1/11)] are verified to be
  units. A descent proof of `Hyper 11` needs unique factorisation in a field of degree 11, which
  has no elementary proof that I know of (the standard proof checks all primes up to the
  Minkowski bound, about 8,000, and needs the geometry of numbers), and then the group law on
  5-point divisors. So the hyperelliptic route meets the same kind of wall as Kummer's route,
  one field over.

**Where this leaves the search.** Lean-verified and elementary: every exponent divisible by 3, 4,
5 or 7; for every prime exponent below 10⁶, any solution has p² ∣ xyz. Not proved by anything
elementary, here or in the literature I could check: the second case for any prime p ≥ 11.
The two known ways through (Kummer's and Wiles's) both leave the elementary base, and the five
barriers above explain why each elementary idea tried here fails.

## Sixth pass, 2026-12-02: only statements for every prime

Prompted by the user's question "How does moving to 10 million bring us close to infinity?".
A larger table is not closer. This pass added Lean theorems with no bound on p (RESULTS.md,
rows R1, QR, A1–A4): Terjanian's theorem with reciprocity proved by hand; p² ∣ x + y − z and
vᵖ ≡ v (mod p²) for v = x, y, z; z and y are not prime powers; y > 3ᵖ/2.

Checked against the barriers: every one of A1–A4 is a necessary condition that real, p-adic or
Eisenstein-integer "solutions" can be made to satisfy or that only bounds size, so none can
finish. A1 is exactly as strong as the equation modulo p² (strategy 1, criterion C_p ≡ 0).

**Even exponent 2p, second case (now Lean: `even_exponent_progression`).** After Terjanian, 2p ∣ x. Writing
xᵖ = 2mn, yᵖ = m² − n², zᵖ = m² + n² gives m + n = rᵖ, m − n = tᵖ, and {m, n} = {vᵖ, 2^(p−1)uᵖ},
so tᵖ, vᵖ, rᵖ (or the same with m, n exchanged) are three p-th powers in arithmetic progression
with common difference 2^(p−1)uᵖ: rᵖ + tᵖ = 2vᵖ together with rᵖ − tᵖ = (2u)ᵖ. The first is
Dénes's equation (three p-th powers in progression), settled only by Darmon and Merel with
modular forms; the second is Fermat's equation for p again. No descent: the new solution is not
of exponent 2p. Killed as an elementary route; recorded so it is not tried again.

**Fleck's congruence modulo p³ (ANALYSIS).** A1 uses only: x + y, y + z, z + x are p-th powers
and the equation holds. Those facts constrain x, y, z modulo p² only (a p-adic unit is a p-th
power exactly when its (p−1)-th power is 1 modulo p²), and x modulo p³ can be moved without
breaking any of them. So no argument from Abel's formulas and congruences alone reaches p³;
something about the prime factors of the cofactor is needed (Furtwängler). Not attempted.

## Seventh pass, 2026-12-02: the surviving even-exponent case

After rows A5–A7 a counterexample for the exponent 2p (p an odd prime, x even) has integers
a, b, c, e with aᵖ + bᵖ = 2cᵖ, aᵖ − bᵖ = (2e)ᵖ, x = 2ec, y = ±ab, p² ∣ e, p ∤ c, 4 ∣ e, and
z − x, z + x, x² + y² are 2p-th powers. All of that is Lean. Below: what I tried in order to turn
it into a contradiction. Everything in this section is ANALYSIS or a Python test, not Lean.

| Attempt | What it gives | Why it stops |
|---|---|---|
| A second progression. Abel's formulas for bᵖ + (2e)ᵖ = aᵖ and for aᵖ + bᵖ = 2cᵖ give αᵖ = b + 2e, βᵖ = a − 2e, 2γᵖ = a + b, so αᵖ + βᵖ = 2γᵖ: three smaller p-th powers in progression | a smaller solution of Dénes's equation | the common difference has p-adic valuation exactly v_p(e), not a multiple of p in general, so the new triple does not have the shape of the old one; no descent. (It does re-prove p² ∣ e.) |
| Quadratic symbols on the other square, (z²ᵖ − x²ᵖ)/(z² − x²), residues (1, 0) mod 4 | nothing | the symbol (Q_m/Q_n) is identically 1 in that class (25,000 random cases, no exception), so a square is not excluded |
| Auxiliary primes q = 2kp + 1 for the pair of equations (Sophie Germain's method) | q ∣ e for every q whose p-th power residues contain no three in progression with a residue as doubled difference. For p = 11: q = 23, 67, 89, 199, 353, 397, 419, 463, 617, 661, 683, 859 | finitely many q for each p (the count of residues grows with k); it makes e large, never zero |
| A curve of small genus covered by the pair of equations | none | the pair is a cover of the line branched at four points with group (ℤ/p)³; every quotient I can name has genus ≥ (p−1)/2, which is 5 for p = 11 (from memory of standard facts, not checked) |
| Gaussian pairs: zᵖ = M² + N² gives z = μ² + ν² with μ a p-th power and ν = 2^(p−1)·p^(…)·(p-th power) | one more representation of z | no contradiction; I could not reach p³ ∣ x with it either |

**Common reason.** x = 0, y = z (so e = 0, a = b = c) satisfies every congruence, every
"is a 2p-th power" condition and every symbol condition above, modulo every prime power. A
contradiction has to use that e ≠ 0, which is a statement about size, and none of the size
bounds I have (rows A4, A8) interacts with these divisibility conditions. This is the same
barrier as "an argument is dead if it also proves xᵖ + yᵖ = 2zᵖ has no solution": that equation
has (1, 1, 1). Killed as an elementary route unless a new idea about size appears.

## Eighth pass, 2026-12-03: can the elliptic-curve proof be translated into elementary terms?

Question from the user: take the information in the elliptic-curve proof, turn it into
elementary mathematics, and use it on the old stumbling points. ANALYSIS; one PARI test
(`modularity_example.gp`). Nothing here is Lean.

The elliptic-curve proof has three parts. Each is rated by whether it can be *stated* with
integers only and whether it can be *proved* that way.

| Part | Stated with integers? | Proved with integers? |
|---|---|---|
| Frey: a solution gives the cubic Y² = X(X − aᵖ)(X + bᵖ), whose discriminant is 16(abc)²ᵖ | yes | yes; this is the reformulation `flt_iff_hyper` already in Lean (Kapferer's equation in the literature, from memory) |
| Modularity: the numbers "l minus the count of solutions of the cubic modulo l" are, for all primes l at once, the coefficients of one power series with a symmetry | yes. Example, conductor 11: for y² + y = x³ − x² the series is q∏(1 − qⁿ)²(1 − q¹¹ⁿ)²; tested for the 77 primes l < 400, l ≠ 11, no mismatch | no known elementary proof, even for this one curve |
| Level lowering and "no series of level 2": for the Frey cubic the series would have level 2 modulo p, and none exists | yes | the second half is easy; the first half is Ribet's theorem, not elementary |

What does transfer, and was already taken:
1. A map of where elementary descent can exist (pieces of the Fermat curve: dimension 1 for 3 and
   7, 2 for 5 and 13, 5 for 11). See `STATE.md`, "Why 11".
2. The list of dead arguments. In the modular proof the equation aᵖ + bᵖ = 2cᵖ needs a separate
   and harder argument (Darmon–Merel) because its solution (1, 1, 1) corresponds to a real
   elliptic curve of conductor 32. That is the same obstacle as the "trivial solution satisfies
   every condition" barrier of the seventh pass.
3. True target statements to aim at (Dénes's equation; Ribet's aᵖ + 2^α bᵖ + cᵖ = 0).
4. Reformulations (`Hyper n`).

What does not transfer: the engine. For FLT proper the modular proof produces no intermediate
congruence that could be borrowed, because the space it compares with (level 2) is empty; the
contradiction is all-or-nothing. And modularity itself is elementary to prove only for the
curves with extra symmetry, where the count is given by a two-squares rule (tested: y² = x³ − x,
77 primes, count = l ± 2a with l = a² + b²). Those curves are the ones of conductor 27, 32/64
and 49, which are the ones behind exponents 3, 4 and 7. So the line between elementary and
non-elementary inside the elliptic-curve proof falls at the same place as in the old proofs.

Verdict: the idea is sound and the transferable part has been used. The part that would break
the stumbling points is modularity, and translating its proof is not a matter of rewording: no
elementary proof is known for a single non-symmetric curve.

