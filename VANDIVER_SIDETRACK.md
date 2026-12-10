# Vandiver side-track: audit of `leanprover-community/riemann-hypothesis`

Date of audit: 2026-11-30. Method: `git clone --depth 1`, then text search and reading only.
Nothing from the repo was built, run or executed. "No `sorry`" below means a textual grep, not a
kernel check: I did not compile anything, and I did not inspect the dependencies.

## 1. What was cloned

| Item | Value |
|---|---|
| Repo | https://github.com/leanprover-community/riemann-hypothesis (exists; clone succeeded) |
| Branch / commit | `main`, `56213504fa5f5b758a85fd6d8aa19df1db58ce1b` (merge of PR #12007, 2026-11-30 11:10 UTC) |
| Local path | a clone outside this repository (not included) |
| Toolchain / deps (pinned, NOT examined) | Lean `v4.37.0-rc1`; mathlib4 `31ce06ea...`; TauCeti `2a9233e5be32675476ae438bef6f6dd4ba93eb64` (https://github.com/TauCetiProject/TauCeti) |

The repo describes itself as a clean-up of a Lean formalization of "the 2026 proofs of the Riemann
Hypothesis and of GRH for Dirichlet L-functions" (806 files under `src/`). I report that as the
repo's own claim; I have not verified it.

Other repos: because the requested repo exists, no substitute was used. I only confirmed by
`git ls-remote` that these *different* repos exist (contents NOT examined):
`leanprover-community/flt-regular` (HEAD `e66a0cf8a2a9712c414788a98d1020fd8fa52d32`),
`ImperialCollegeLondon/FLT` (HEAD `9b206551518fab091d7c5170fece4e0f414646cc`).
If Lean material on regular primes / Kummer's lemma is wanted, `flt-regular` is the place to look,
not this repo.

### sorry / axiom grep (whole clone, `*.lean`)

- `sorry`: 5 hits, all in `Challenge.lean` lines 8, 11, 14, 17, 20. That file is the deliberate
  statement-only stub for the Comparator tool (RH/GRH statements); nothing imports it.
  Zero hits under `src/`.
- `axiom` declarations: zero hits. Also zero hits for `sorryAx`, `native_decide`, `ofReduceBool`,
  `implemented_by`, `@[extern`, `opaque`.
- Caveat: the cyclotomic files import `TauCeti.*` modules (Bernoulli group determinant, effective
  class number bound, S-units). TauCeti and Mathlib were not cloned or grepped, so the dependency
  chain is **not** verified sorry/axiom-free by me. Under the stated rule I therefore do not call
  any item below "proved"; I say "no sorry/axiom in this repo's text; depends on unaudited TauCeti".

## 2. Vandiver / regular primes / class numbers of cyclotomic fields: what is in the repo

### 2.1 Headline finding

**There is no statement of Vandiver's conjecture, and no theorem about `p ∤ h^+`, anywhere in the
repo.** Also absent: any definition of regular/irregular prime, Kummer's lemma on units, Kummer's
criterion (`p | h` iff `p | B_j`), the maximal real subfield of `ℚ(ζ_p)` or its class number, and
any statement of Fermat's Last Theorem (the only "Fermat" hits are citations of Darmon–Diamond–Taylor,
Fermat's little theorem, and sums of two squares).

The word "Vandiver" occurs exactly once, in a doc comment that says it is *not* used:

- `src/New/Congruences/FirstOrder/DenominatorBound.lean`, lines 67-69 (comment, not a statement):
  > "The bound counts local losses, class number, level, odd classes and congruences between the
  > characters; the orders of the even classes, where Vandiver's conjecture lives, do not enter."

### 2.2 Nearest related statements (minus/odd side, class number bounds)

All are in `src/Lib/Cyclotomic/` and `src/Lib/General/NumberTheory/`. Status for each: no
`sorry`/`axiom` in the repo text; not compiled by me; dependencies unaudited.

| # | File : line | Lean statement (exact) | Scope |
|---|---|---|---|
| A | `src/Lib/Cyclotomic/OddSha.lean:307` | `lemma New.length_shaOdd_zero_le_addVal_classNumber (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (n : ℕ) : length O (shaOdd l E O 0 n) ≤ addVal O (classNumber E)` | All CM fields `E`, all primes `l`. Unconditional. Bounds everywhere-unramified homs `Gal(Ω/E) → O/lⁿ` by the valuation of the **full** class number `h_E`. Says nothing about whether `l` divides `h_E` or `h^+`. |
| B | `src/Lib/Cyclotomic/OddSha.lean:635` | `lemma New.exists_length_shaOdd_le (N t : ℕ) [NeZero N] (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (h_sub : ∀ x : E, algebraMap E Ω x ∈ cycloField N) : ∃ X : ℕ, X ≠ 0 ∧ X ≤ 2 ^ (4 * (N + t + 3) ^ 27) * classNumber E ∧ ∀ (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l], HasEnoughRootsOfUnity O (Monoid.exponent (ZMod N)ˣ) → ∀ e : ℕ, e < t → ∀ n : ℕ, length O (shaOdd l E O e n) ≤ addVal O X` | All CM `E ⊆ ℚ(μ_N)`, all primes `l`. Hypothesis `h_sub` is just "E is inside ℚ(μ_N)"; no smuggled conclusion. An existential upper bound on a module of **odd** twisted cocycles; `X` is not computed and contains `classNumber E` as a factor. |
| C | `src/Lib/Cyclotomic/OddSha.lean:525` | `lemma New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound ... {e : ℕ} (he : e ≠ 0) (n : ℕ) {X : ℕ} (h_stick : IsStickelbergerBound N e X) : ∀ z ∈ shaOdd l E O e n, (4 * φ N * (4 * X * X)) • z = 0` | Conditional on `IsStickelbergerBound N e X`; that hypothesis is discharged by item E. Odd part only, `e ≠ 0`. |
| D | `src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean:825` and `:1216` | `lemma nsmul_component_eq_zero (h_bound : IsStickelbergerBound N e X) (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0) {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) : (4 * X * X) • z = 0`; `lemma exists_detecting_points_component (h_bound : IsStickelbergerBound N e X) (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0) (hX : X ≠ 0) (hl : N + e + 3 < l) : ∃ γ : Fin (X.factorization l + 1) → Gal(Ω/ℚ), ∀ x ∈ component l e ψ ν, (∀ i : Fin (X.factorization l + 1), x (γ i) = 0) → x = 0` | "Analogue of Stickelberger" and "Kolyvagin–Rubin bound" via Gauss sums. The hypothesis `hc` restricts to **odd** characters `cyc^e ψ`. Second lemma needs `l > N + e + 3`. |
| E | `src/Lib/Cyclotomic/Voronoi.lean:348` (structure at `:133`) | `lemma exists_isStickelbergerBound (he : e ≠ 0) : ∃ X ≠ (0 : ℕ), X ≤ 2 ^ (N + e + 3) ^ 6 ∧ IsStickelbergerBound N e X` | All `N ≥ 1`, `e ≥ 1`. Rests on TauCeti's `bernoulliGroupDet_ne_zero` etc. (unaudited). |
| F | `src/Lib/Cyclotomic/Voronoi.lean:189`, `:89`, `:152` | `theorem voronoi_congruence_bernoulli ...`, `theorem sq_dvd_primorial_mul_sum_pow_sub ...`, `lemma voronoi_congruence ...` | Voronoi-type congruences linking generalized Bernoulli numbers to Stickelberger sums. Not Kummer's congruences and not a statement about `p | B_j`. |
| G | `src/Lib/Cyclotomic/Stickelberger.lean:161` | `lemma stickelberger (hB : B.valuation p < 1) {ψ : AddChar (ZMod p) (𝓞 Ω)} {χ : AddChar (ZMod r) (MulChar (ZMod p) (𝓞 Ω))} (g : ZMod r → DiscreteUnits Ω) (hg : ∀ t : ZMod r, (g t).toMul.val = gaussSum (χ t) ψ) (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive) (h_cop : p.Coprime r) : ∃ S : ZMod r →+ QZ, (⇑S).Injective ∧ ∀ t : ZMod r, (S t).fracRep = ordRat ℚ B (g t)` | The file itself calls this "a weak form of Stickelberger's theorem"; prime fields only. Cites Washington 6.2 and Thm 15.1. |
| H | `src/Lib/Cyclotomic/OddSha.lean:112` | `lemma New.OddPart.classNumber_mul_index_idelesPowAt_le (M l : ℕ) [NeZero M] [ThePrime l] : classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index ≤ 2 ^ (M ^ 3 + 5 * M ^ 2 + M)` | Crude size bound on `h(ℚ(μ_M))` for all `M`. No divisibility information. |
| I | `src/Lib/General/NumberTheory/SUnitsAndClassNumber.lean:195` | `lemma New.classNumber_le (F : Type*) [Field F] [NumberField F] : classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1)` | All number fields. Crude size bound, from TauCeti. |

Definition used above, `src/Lib/GaloisRep/Main/SelmerModules.lean:181`: `shaOdd ℓ E Λ e ν` is the
set of `z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : Λ)` vanishing on `shaLocalSet ℓ E e`, odd under
complex conjugation when `e ≠ 0`, and lying in the Selmer module of `Λ(-e)` unramified outside `ℓ`.
The repo's own header states: "no comparison with `Ш¹` is proved" and "No equality of characteristic
ideals (the main conjecture of Mazur and Wiles) is proved."

Other "Kummer" hits in the repo (`KummerCyclicClasses`, `KummerFiniteness`, `KummerMaps`,
`KummerChart*`) are Kummer theory / Kummer sequence / Kummer cocycles in Galois cohomology and
p-adic Hodge theory. None is Kummer's lemma on cyclotomic units or Kummer's theorem on regular primes.

## 3. Comparison with the classical theory (Washington, *Introduction to Cyclotomic Fields*)

Everything in this section is recalled from memory. I did not have the book open. Items marked
**[unverified]** are ones where I am unsure of the theorem number or the exact hypothesis.

### (a) Kummer, regular primes

- Thm 1.1: if `p` is an odd prime with `p ∤ h(ℚ(ζ_p))`, then `x^p + y^p = z^p` has no solution with
  `p ∤ xyz` (Case I). (Number fairly confident.)
- Thm 5.34 (Kummer's criterion): `p | h(ℚ(ζ_p))` iff `p` divides the numerator of some `B_j`,
  `j = 2, 4, ..., p-3`. Thm 5.36 (Kummer's lemma): for regular `p`, a unit congruent to a rational
  integer mod `p` is a `p`-th power. **[theorem numbers unverified]**
- Ch. 9, Thm 9.3: for regular `p`, Case II also has no solutions, so FLT holds for regular `p`.
  **[number unverified]**

### (b) What Vandiver's conjecture (`p ∤ h^+`) gives

- Vandiver alone is **not** known to imply Case I, nor Case II. I know of no classical theorem
  "`p ∤ h^+` ⇒ FLT for `p`" without extra hypotheses.
- Structural consequences of `p ∤ h^+`: `h^+ = [E^+ : C^+]` (Thm 8.2), so Vandiver says `p` does not
  divide the index of cyclotomic units; and under Vandiver the minus part `A^-` is cyclic over the
  group ring, `A^- ≅ R^-/I^-` with `I^-` the Stickelberger ideal (Thm 10.14 and its corollary).
  **[numbers unverified]**. I cannot confirm what "Cor 8.19" says; I will not guess.
- Case I results in Ch. 6 that I recall do **not** assume Vandiver: Thm 6.23 (Eichler-type) —
  if the index of irregularity satisfies `i(p) < √p − 2`, Case I holds. **[number and exact
  inequality unverified]**
- Case II under Vandiver, Ch. 9: Vandiver's criterion — assume (1) `p ∤ h^+(ℚ(ζ_p))` and (2) none
  of `B_{rp}`, `r = 2, 4, ..., p-3`, is divisible by `p^3`; then Case II has no solutions. I believe
  this is Thm 9.4, with a companion (Thm 9.5?) replacing (2) by a computable condition on an
  auxiliary prime `ℓ ≡ 1 (mod p)`, `ℓ < p^2 − p`, tested at the irregular indices.
  **[which of 9.4/9.5 is which, and the exact form of the auxiliary-prime condition: unverified]**
- Combined numerically: Case I for irregular `p` is handled by separate criteria (Eichler/Brückner
  type, or Wieferich–Mirimanoff–type congruences), Case II by Vandiver + Bernoulli conditions.

### (c) Is anything in the repo strong enough?

No. Precisely:

1. **No Vandiver statement exists**, for any `p`, conditional or not. There is nothing to feed into
   Thm 9.4-type criteria. The repo's own comment says the even classes do not enter.
2. **Wrong eigenspaces.** Items B-E control *odd* components (`cyclotomicPowDirichlet l e ψ cmConj = -1`,
   oddness under `conjGal`), i.e. minus-part / Stickelberger / Gauss-sum Euler-system territory
   (Mazur–Wiles upper bounds). Vandiver is about the plus part `A^+`; the classical tool there is the
   Euler system of cyclotomic units (Thaine, Kolyvagin, Rubin), which bounds `A^+` by units modulo
   cyclotomic units and still does not prove `p ∤ h^+`. No cyclotomic-unit Euler system, and no
   `E^+/C^+`, appears in the repo.
3. **Bounds, not non-divisibility.** Item A (`e = 0`) bounds a length by `v_l(h_E)` for the full
   class number; items H, I bound the size of `h`. None asserts `l ∤ h` or `l ∤ h^+`. Item B's `X`
   is existential, of size up to `2^(4(N+t+3)^27) · h_E`, so it cannot certify non-divisibility by
   any particular prime.
4. **No Bernoulli divisibility conditions.** Nothing about `p | B_j`, `p^3 ∤ B_{rp}`, the index of
   irregularity, or Kummer's congruences. The Bernoulli material (item F) is a Voronoi congruence
   used to produce the integer in item E.
5. **No Kummer's lemma, no regular-prime definition, no FLT statement** in either case.

Conclusion: the material found implies neither Case I of FLT nor Case II with Bernoulli conditions.
The gap is the entire plus-part statement `p ∤ h^+`, plus the Bernoulli hypothesis
`p^3 ∤ B_{rp}`, plus the descent argument of Washington Ch. 9; none of the three is present.
This repo is not a source of Vandiver-related Lean results.
