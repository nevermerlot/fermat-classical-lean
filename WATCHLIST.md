# WATCHLIST — target statements to search new Lean libraries against

Written 2026-12-10. Nothing in this file is proved unless a Lean name from this project is
given next to it. Purpose: when a new Lean library or statements archive is released, search
it for the exact statements below. Each target says what it would give us and what it would
not.

Our own conditional theorems that these targets feed (Lean, no `sorry`, standard axioms):

| Theorem | File | Needs |
|---|---|---|
| `fermat_of_H1_H2_H3'` | `lean/FltLean/Side/AbcGermain.lean` | W1, W2, W3 |
| `fermat_of_H1_H2_H3` | `lean/FltLean/Side/AbcConditional.lean` | W1, W2, first case below 7.5·10¹⁷ |
| `fermat_of_abcTwo_one` | `lean/FltLean/Side/AbcFermat.lean` | abc with exponent 2 and constant 1, nothing else |

## Door 1: the abc constant

### W1. abc with exponent 2 and a constant K ≤ 2^(3·10¹⁴)   (our `H1 K`)

```lean
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def AbcTwo (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → c ≤ K * rad (a * b * c) ^ 2
def H1 (K : ℕ) : Prop := AbcTwo K ∧ K ≤ 2 ^ (3 * 10 ^ 14)
```

What counts as a hit:
- any explicit inequality c ≤ K·rad(abc)^(1+ε) for all coprime positive a + b = c with
  ε ≤ 1 and log₂ K ≤ 3·10¹⁴ (about 2^48.1). Since rad ≥ 1, it implies `AbcTwo K`;
- in particular c ≤ rad(abc)² or c < rad(abc)² (K = 1): then `fermat_of_abcTwo_one` gives
  FLT with no computation at all;
- a constant up to log₂ K ≈ 7·10¹⁴ would also do, using `case_two_size_strong` (this needs
  `exp_two` re-proved for the larger constant; not done).

What does not count: the statement released on 2026-12-07 (Alpöge's statements-only
archive, every theorem `sorry`): c ≤ tower 3 (12n + 90) · rad(abc)^(1 + 1/(n+1)). At n = 0
its constant is 2^(2^(2^90)), log₂ K = 2^(2^90). Lean: `H1_bound_lt_published`.

Trade-off, if a different constant appears. Write L = log₂ K. The first case is excluded by
abc from P₁ = least p with (p − 1)(p − 6) ≥ L (`first_case_abc_log`); the second case from
P₂ = least p with (p − 6)((2p − 1)·log₂ p − 1) ≥ L (`case_two_size_strong`; the proved
theorem uses the weaker (p − 1) form). One then needs FLT for primes below P₂ and the first
case for primes in [P₂, P₁). Computed in Python, floats:

| L = log₂ K | P₁ | P₂ (weaker form, as proved) | P₂ (strong form) |
|---|---|---|---|
| 3·10¹⁴ | 17,320,512 | 3,707,769 | 2,651,346 |
| 7·10¹⁴ | 26,457,517 | 5,588,427 | 3,995,006 |
| 10¹⁶ | 100,000,004 | 20,296,579 | 14,497,538 |
| 10¹⁸ | 1,000,000,004 | 190,669,981 | 136,033,927 |
| 10²⁰ | 10,000,000,004 | 1,803,395,898 | 1,285,444,317 |

Search terms: `rad`, `radical`, `Nat.radical`, `primeFactors.prod`, `abc`, `ABC`, `Szpiro`,
`tower`, `IsABC`, `MasonStothers` (the polynomial case is in Mathlib and is no use here).

### W2. Fermat for every odd prime below 4,000,000   (our `H2`)

```lean
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → p < 4000000 → FermatLastTheoremFor p
```

Published (Buhler, Crandall, Ernvall, Metsänkylä, Math. Comp. 61 (1993) 151–153), not
formalised anywhere I know of. A hit would be: Kummer's theorem for regular primes together
with a criterion for irregular primes and the table of irregular pairs, or any theorem
`FermatLastTheoremFor p` for a range of p. Lean-proved in this project: exponents 3, 4, 5,
7 only. Search terms: `FermatLastTheoremFor`, `IsRegularPrime`, `irregular`, `Kummer`,
`Vandiver`, `bernoulli`.

### W3. An auxiliary prime for every odd prime in [4,000,000, 17,320,512)   (our `H3'`)

```lean
def H3' : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 4000000 ≤ p → p < 17320512 → ∃ q : ℕ, AuxPrime p q
```

A finite statement: 827,406 primes, least k ≤ 229, q = 2kp + 1 ≤ 6,441,638,639. Computed
here twice by different methods (`RESULTS.md`), not kernel-checked. A hit would be a fast
verified checker for conditions (i) and (ii) of `AuxPrime` (for instance a verified Wendt
resultant criterion), or a proof of the first case for this range by any route. The
unbounded version (an auxiliary prime for every p) is Lemma A, open.

## Door 2: mild irregularity

Definitions, `lean/FltLean/Side/IrregularityTarget.lean` (Mathlib's `ClassGroup`, `𝓞`,
`CyclotomicField p ℚ`, `bernoulli`):

```lean
noncomputable def pRank (p : ℕ) (G : Type*) [CommGroup G] : ℕ :=
  Nat.log p (Nat.card (powMonoidHom p : G →* G).ker)
noncomputable def classRank (p : ℕ) : ℕ := pRank p (ClassGroup (𝓞 (CyclotomicField p ℚ)))
def MildIrregularity (p : ℕ) : Prop := (classRank p + 2) ^ 2 < p     -- rank < √p − 2
def McCallumHypothesis (p : ℕ) : Prop := 8 * classRank p < p + 5     -- rank < (p + 5)/8
```

### W4. `RankTarget`: rank below √p − 2 for every prime p ≥ 5

```lean
def RankTarget : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → MildIrregularity p
```

(False as written at p = 3 because √3 − 2 < 0: `not_mildIrregularity_three`.) Variants
that are also hits: the same bound for the index of irregularity (`IndexTarget`: number of
even k in [2, p − 3] with p ∣ numerator of B_k), for the p-rank of the minus part of the
class group, or p^([√p] − 1) ∤ h⁻.

What it would give: with Eichler's theorem (W5), the FIRST case for every prime. That is
all. The first case is not the bottleneck: it is already known below 7.568·10¹⁷
(Coppersmith) and in our conditional theorem it is covered by W3 and abc.

Where proof stands: best bounds valid for all p are linear, about p/4 (Skula 1980:
index of irregularity < p/4; from h⁻ < 2p(p/24)^((p−1)/4): rank of the minus part ≤
(p − 1)/4). Nothing proved is below (p + 5)/8, let alone √p − 2. Observed: largest index 9
for p < 2³¹ (Hart, Harvey, Ong 2017).

### W5. Eichler's theorem in Lean

`MildIrregularity p → CaseOne p` for odd primes p (Eichler 1965; index-of-irregularity form
Brückner 1975; Washington Thm 6.23). Not in Mathlib, not in `riemann-hypothesis`. Needed
before W4 is of any use.

### W6. `RankEighthTarget`: rank below (p + 5)/8 for every prime p ≥ 5

```lean
def RankEighthTarget : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → McCallumHypothesis p
```

Follows from W4 (`rankEighthTarget_of_rankTarget`). What it would give (McCallum, Math.
Ann. 294 (1992) 503, Theorem A): at most 2p − 3 rational points on the Fermat curve of
exponent p. NOT the second case, not Fermat.

### W7. The missing theorem: the second case from a rank or irregularity bound

No such theorem was found in the literature. McCallum 1994 gets the second case only from
certain cohomology classes, which he constructs only for regular primes. Vandiver-type
criteria need p ∤ h⁺ and a condition on Bernoulli numbers B_(kp) mod p³, not a rank bound.
If a library ever states "rank (or index of irregularity) < f(p) ⇒ second case", that is
new mathematics: read the hypotheses line by line before believing it.

## Libraries searched so far

| Library | Commit | Date searched | Result |
|---|---|---|---|
| `leanprover-community/riemann-hypothesis` | `b658792` (main, 2026-12-10) | 2026-12-10, text only, not built | no abc statement; no `irregular`, no p-rank, no rank or cardinality bound for a `ClassGroup`; Bernoulli divisibility only inside Voronoi congruences. Class-number bounds are size bounds: h(ℚ(μ_M)) ≤ 2^(M³ + 5M² + M). Details in `RESULTS.md` |
| Mathlib (pinned `31ce06ea`) | — | 2026-12-10, `Mathlib/NumberTheory` only | no regular/irregular primes, no class number of a cyclotomic field beyond PID results for small conductors |
| TauCeti (dependency of the above) | `1fb0789b` (pinned by the above; 2026-12-02) | 2026-12-10, text only, not built | abc is stated as a conjecture (`TauCeti.AbcConjecture`, `AbcConjectureWithExponent κ`), existential constant, not proved; Szpiro ⇒ abc with exponent 3/2 and ⇒ asymptotic Fermat, both conditional. No regular/irregular primes, no Vandiver statement, no p-rank or relative class number, no divisibility of Bernoulli numerators. Class-number bounds are size bounds. Details in `RESULTS.md` |
| `leanprover-community/flt-regular`, `ImperialCollegeLondon/FLT` | not cloned | — | NOT searched (relevant to W2) |
| Alpöge statements-only archive | mirror commit `78e5d15` | 2026-12-10, read only | integer abc statement with constant tower 3 (12n + 90); all `sorry` |

## Search recipe for a new library (read only, do not build)

```
git grep -n -i -e "irregular" -e "Vandiver" -e "IsRegularPrime" -- '*.lean'
git grep -n -e "ClassGroup" -e "classNumber" -- '*.lean' | grep -i "rank\|card\|≤\|<\|∣"
git grep -n -i -e "bernoulli" -- '*.lean' | grep "∣\|padicVal"
git grep -n -i -e "radical" -e "rad (" -e "abc" -e "Szpiro" -- '*.lean'
git grep -n -e "FermatLastTheorem" -- '*.lean'
git grep -n -w -e "sorry" -e "axiom" -e "native_decide" -- '*.lean'
```

Then compare any hit with W1–W7 symbol by symbol: which field, which group (full class
group, minus part, an eigenspace, a Selmer module), which prime (is ℓ = p allowed?), and
whether the bound is on the rank, on the valuation, or on the size.
