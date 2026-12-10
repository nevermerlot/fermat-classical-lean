"""Classify audit_raw.txt (output of lean/FltLean/Main/Audit.lean) against the elementary allowlist.
USED  = modules containing a declaration the theorem's proof actually depends on (transitively).
IMPORT = every module transitively imported (loaded, not necessarily used)."""
import sys, collections
ALLOW = ['Init', 'Std', 'Lean', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'ImportGraph',
         'LeanSearchClient', 'Cli', 'Lake', 'FltLean.Main', 'Mathlib.Basic',
         'Mathlib.Init', 'Mathlib.Tactic', 'Mathlib.Util', 'Mathlib.Lean', 'Mathlib.Logic', 'Mathlib.Control',
         'Mathlib.Order', 'Mathlib.Data', 'Mathlib.Algebra', 'Mathlib.GroupTheory', 'Mathlib.Combinatorics',
         'Mathlib.SetTheory', 'Mathlib.LinearAlgebra', 'Mathlib.RingTheory', 'Mathlib.Dynamics.PeriodicPts',
         'Mathlib.NumberTheory.Divisors', 'Mathlib.NumberTheory.Real', 'Mathlib.Computability', 'Mathlib.Tactic']
# inside the allowed prefixes, these sub-areas are NOT in the user's elementary base and get flagged
FLAG_SUB = ['Mathlib.RingTheory.DedekindDomain', 'Mathlib.RingTheory.ClassGroup', 'Mathlib.RingTheory.Valuation',
            'Mathlib.RingTheory.Ideal', 'Mathlib.RingTheory.Localization', 'Mathlib.RingTheory.Noetherian',
            'Mathlib.RingTheory.RootsOfUnity', 'Mathlib.RingTheory.Polynomial.Cyclotomic', 'Mathlib.RingTheory.Adjoin',
            'Mathlib.RingTheory.IntegralClosure', 'Mathlib.Algebra.Category', 'Mathlib.Algebra.Homology',
            'Mathlib.Algebra.Lie', 'Mathlib.LinearAlgebra.TensorProduct', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']
def pre(m, ps): return any(m == p or m.startswith(p + '.') for p in ps)
used = collections.defaultdict(set); imports = set()
for line in open(sys.argv[1] if len(sys.argv) > 1 else 'audit_raw.txt', encoding='utf8', errors='replace'):
    t = line.split()
    if t[:1] == ['USED']: used[t[1]].add(t[2])
    elif t[:1] == ['IMPORT']: imports.add(t[1])
def report(name, mods):
    bad = sorted(m for m in mods if not pre(m, ALLOW))
    sub = sorted(m for m in mods if pre(m, ALLOW) and pre(m, FLAG_SUB))
    areas = collections.Counter('.'.join(m.split('.')[:2]) for m in mods)
    print(f'## {name}: {len(mods)} modules')
    print('   areas:', ', '.join(f'{a} ({n})' for a, n in sorted(areas.items())))
    print(f'   OUTSIDE allowlist ({len(bad)}):', ', '.join(bad) or 'none')
    print(f'   allowed prefix but flagged sub-area ({len(sub)}):', ', '.join(sub) or 'none')
for k in used: report('USED by ' + k, used[k])
report('ALL TRANSITIVE IMPORTS', imports)
