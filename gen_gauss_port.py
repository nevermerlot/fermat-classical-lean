"""Write lean/FltLean/Main/GaussLemma.lean: the counting lemmas of Gauss and Eisenstein, copied from
Mathlib's NumberTheory/LegendreSymbol/GaussEisensteinLemmas.lean (Chris Hughes, Apache 2.0) with
the two statements about `legendreSym` left out, so that the main track does not import
Mathlib.NumberTheory.  Usage, from the repository root after `lake` has fetched Mathlib:
python gen_gauss_port.py [path to GaussEisensteinLemmas.lean]"""
import sys
src = sys.argv[1] if len(sys.argv) > 1 else (
    'lean/.lake/packages/mathlib/Mathlib/NumberTheory/LegendreSymbol/GaussEisensteinLemmas.lean')
s = open(src, encoding='utf8').read()
a = s.index('/-- The image of the map sending a nonzero natural number')
b = s.index("/-- **Gauss' lemma**.")
c = s.index('private theorem eisenstein_lemma_aux₁')
d = s.index("/-- **Eisenstein's lemma** -/")
body = s[a:b] + s[c:d]
head = '''import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ApplyFun

/-!
# The counting lemmas of Gauss and Eisenstein

Copied from Mathlib, `Mathlib/NumberTheory/LegendreSymbol/GaussEisensteinLemmas.lean`
(Copyright (c) 2018 Chris Hughes, Apache 2.0 license), by `gen_gauss_port.py`.  The statements
about Mathlib's `legendreSym` are left out; what remains mentions only remainders, so the main
track can use it without importing `Mathlib.NumberTheory`.

* `gauss_lemma_aux` : for a prime `p ∤ a`, `a^((p-1)/2) ≡ (-1)^μ (mod p)`, where `μ` counts the
  `x ≤ (p-1)/2` whose multiple `a·x` leaves a remainder above `p/2`.
* `eisenstein_lemma_aux` : for odd `a`, `μ ≡ Σ_{x ≤ (p-1)/2} ⌊a·x/p⌋ (mod 2)`.
* `sum_mul_div_add_sum_mul_div_eq_mul` : the two such sums for `p, q` add up to
  `(p-1)/2 · (q-1)/2` (count the whole-number points of a rectangle on either side of a diagonal).
-/

open Finset Nat

open scoped Nat

namespace FLTElem.QR

open ZMod

'''
tail = '\nend FLTElem.QR\n'
open('lean/FltLean/Main/GaussLemma.lean', 'w', encoding='utf8', newline='\n').write(head + body + tail)
print(len(body.splitlines()), 'lines copied')
