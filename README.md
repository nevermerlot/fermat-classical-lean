# fermat-classical-lean: this repository contains no proof of Fermat's Last Theorem

It is a record of an attempt to find an elementary (Fermat-era) proof, which did not
succeed. What it does contain is classical results on Fermat's equation, each checked by
the Lean 4 kernel. Read the four points below before anything else.

## 1. Nothing here is new mathematics

Every theorem in this repository is a classical, published result (Euler, Legendre, Sophie
Germain, Abel, Dirichlet, Lamé, Gauss, Terjanian and others), or a routine consequence of
one. The conditional theorem in section 3 is a bookkeeping exercise around the well-known
fact that an explicit abc inequality implies Fermat's Last Theorem for large exponents. The
only contribution is that these statements are formalised and machine-checked, mostly with
proofs that use integers, divisibility and congruences only.

Where the logs call something "proved", it means: Lean accepted it with no `sorry`, no
`native_decide`, and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.

## 2. What is Lean-verified

Lean `v4.37.0-rc1`, Mathlib commit `31ce06ea`. Sources are in `lean/FltLean/`. The "main
track" (`Main/`) is restricted to elementary imports, checked mechanically by an import
audit (`audit.py`, `audit_*_report.txt`); the "side track" (`Side/`) may import anything.

Full exponents (both cases, integers-only proofs):

| Result | Lean name | File |
|---|---|---|
| Exponent 3 | `FLTElem.Three.fermat_three` | `Main/Three.lean` |
| Exponent 5 | `FLTElem.Five.fermat_five` | `Main/Five.lean` |
| Exponent 7 | `FLTElem.Seven.fermat_seven` | `Main/Seven.lean` |
| Exponent 4 | `fermatLastTheoremFour` (Mathlib's proof, not ours) | Mathlib |
| A counterexample has exponent ≥ 11, not divisible by 3, 4, 5, 7 | `FLTElem.counterexample_shape` | `Main/Summary.lean` |

So every exponent from 3 to 10 is covered, and exponent 11 is the first open one.

First case (p does not divide xyz):

| Result | Lean name | File |
|---|---|---|
| Sophie Germain's theorem | `FLTElem.sophie_germain`, `FLTElem.caseI_of_auxPrime` | `Main/SophieGermain.lean` |
| First case for every odd prime p < 1,000,000 (78,497 kernel-checked table rows) | `FLTElem.Fast.caseI` | `Main/CaseIFast.lean`, `Main/Fast/` |
| Legendre's theorem (2p+1, 4p+1, 8p+1, 10p+1, 14p+1 or 16p+1 prime) | `FLTElem.LegendreClean.caseI_legendre` | `Main/LegendreClean.lean` |
| First case for exponent 11 without an auxiliary prime | `FLTElem.Eleven.case_one` | `Main/Eleven.lean` |
| Size: 2^(p−1) < z | `FLTElem.first_case_size` | `Main/CaseISize.lean` |

Every odd prime p, either case:

| Result | Lean name | File |
|---|---|---|
| Abel's formulas in the second case; p² divides z; p^(2p−1) divides x + y | `FLTElem.abel_second_case`, `sq_dvd_of_dvd`, `pow_dvd_add_of_dvd` | `Main/CaseII.lean` |
| Second case, size: p^(2p−1) < 2z | `FLTElem.case_two_size_strong` | `Main/CaseIISize.lean` |
| p² divides x + y − z; x, y > p² | `FLTElem.sq_dvd_pow_sub_self`, `sq_lt_of_solution` | `Main/ModSquare.lean` |
| z is not a prime power (Abel's question) | `FLTElem.abel_moeller` | `Main/PrimePower.lean` |
| Exponent 11, second case: shape and size, 11⁴³ ≤ 4·\|z\| | `FLTElem.Eleven.case_two_structure`, `case_two_size` | `Main/Eleven.lean` |

Even exponents and reciprocity:

| Result | Lean name | File |
|---|---|---|
| Terjanian's theorem (first case for exponent 2p) | `FLTElem.terjanian` | `Main/QuadRec.lean` |
| Quadratic reciprocity, proved by hand (Gauss's lemma, Eisenstein's count) | `FLTElem.QR.leg_recip`, `QR.jac_recip` | `Main/QuadRec.lean` |

The complete list, with exact statements and the import audit for each, is in
`RESULTS.md` ("Verified by Lean"). `Main/GaussLemma.lean` is copied from Mathlib
(see `NOTICE`).

## 3. The conditional theorem

`lean/FltLean/Side/AbcGermain.lean`:

```lean
theorem FLTSide.Abc.fermat_of_H1_H2_H3' {K : ℕ} (h1 : H1 K) (h2 : H2) (h3 : H3') :
    FermatLastTheorem
```

with

```lean
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def AbcTwo (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → c ≤ K * rad (a * b * c) ^ 2
def abcExponent : ℕ := 3 * 10 ^ 14
def H1 (K : ℕ) : Prop := AbcTwo K ∧ K ≤ 2 ^ abcExponent
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → p < 4000000 → FermatLastTheoremFor p
def H3' : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 4000000 ≤ p → p < 17320512 → ∃ q : ℕ, AuxPrime p q
```

The implication is Lean-verified. **The three hypotheses are not:**

- **H1 is open.** It is an explicit form of the abc conjecture (exponent 2, constant at
  most 2^(3·10¹⁴)). No proof is known. The integer abc statement released in December 2026
  as a statements-only Lean archive (no public proof) has constant 2^(2^(2^90)) at this
  exponent, which is far too large; `FLTSide.Abc.H1_bound_lt_published` records the
  comparison.
- **H2 is a cited computation, not formalised.** Fermat's Last Theorem for every prime
  exponent below four million: J. Buhler, R. Crandall, R. Ernvall, T. Metsänkylä,
  "Irregular primes and cyclotomic invariants to four million", Math. Comp. 61 (1993)
  151–153. It rests on Kummer's theory, which is not in this repository.
- **H3' is our own computation, not kernel-checked.** A Sophie Germain auxiliary prime for
  each of the 827,406 primes in [4,000,000, 17,320,512). Computed by `germain.py` and
  recomputed by a different criterion in PARI/GP (`h3prime_wendt_check.gp`); the two agree
  on every prime. Lean has not checked these certificates. (Lean has checked the
  corresponding statement below 1,000,000, see section 2.)

So this theorem proves Fermat's Last Theorem for no exponent. It says what would follow if
H1 were ever proved. A second version, `fermat_of_H1_H2_H3` in `Side/AbcConditional.lean`,
replaces H3' by the first case below 7.5·10¹⁷ (cited: Coppersmith, Math. Comp. 54 (1990)
895–902).

## 4. Who wrote this

The Lean proofs, the scripts, the logs and this README were written by Claude Code
(Anthropic's AI coding agent) under the direction of the repository owner, who set the goal,
the rules (elementary methods only on the main track; nothing counts unless Lean accepts
it) and the order of work. Correctness of the theorems rests on the Lean kernel, not on
human review of the proofs. The prose in the logs (literature summaries, analysis, notes on
other libraries) is not machine-checked and may contain errors; items read only in
abstracts or secondary sources are marked as such.

## Layout

| Path | Contents |
|---|---|
| `lean/` | Lake project: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, sources in `lean/FltLean/` |
| `STATE.md` | Where the project stands; start here |
| `RESULTS.md` | Full log: what is verified, what is data, what failed, import audits |
| `WATCHLIST.md` | Exact target statements to search new Lean libraries against |
| `TOURNAMENT.md`, `LITERATURE.md`, `VANDIVER_SIDETRACK.md` | Ideas tried and dropped; literature notes; notes on another library |
| `*.py`, `*.gp`, `*.log`, `*.csv` | Test scripts (Python, PARI/GP) and their output. Tests may use any mathematics; they prove nothing |
| `gen_*.py` | Generators for the table files under `lean/FltLean/Main/` |
| `h3prime_least_k_20000000.txt.gz` | Evidence for H3': least k with q = 2kp + 1 an auxiliary prime, for each odd prime p < 20,000,000 |

## Building

```
cd lean
lake exe cache get
lake build FltLean.Main.Seven
lake build FltLean.Side.AbcGermain
```

The modules were developed and built one at a time on a machine that cannot load all of
Mathlib at once. `lean/FltLean.lean` lists only some of them, so build the module you want
by name. The 62 table files `Main/Fast/C00` … `C61` take about 25 seconds each. A build
from a fresh clone of this repository has not been tested.

To audit the imports of a theorem: copy `lean/FltLean/Main/AuditSeven.lean`, change the
names, run it with `lake env lean`, and pass the output to `python audit.py`.

## Licence

Apache License 2.0, see `LICENSE` and `NOTICE`.
