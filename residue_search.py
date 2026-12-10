"""Reciprocity track, step 3: search for an odd-exponent analogue of Terjanian's lemma.  DATA only.

For a prime p and coprime (x, y), C = (x^p + y^p)/(x + y).  For each modulus family M(x, y)
(homogeneous form) and each prime q = 1 mod p with q | M(x, y), q not dividing C*x*y, record
whether C is a p-th power residue mod q.  Tally by (family, congruence class of (x, y)).
A cell with many samples and ZERO residues would be an obstruction pattern (in a Fermat solution
C is a p-th power, hence a residue mod every q).  Chance level for a residue is 1/p.

Usage: python residue_search.py p [B=160] [QMAX=4000]
"""
import sys, math
from collections import defaultdict

p = int(sys.argv[1]); B = int(sys.argv[2]) if len(sys.argv) > 2 else 160
QMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 4000

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def Qn(n, x, y): return sum(x ** i * y ** (n - 1 - i) for i in range(n))

# families: name -> function of (x, y)
fam = {}
for n in range(2, 10):
    fam[f'Q{n}(x,y)'] = (lambda n: lambda x, y: Qn(n, x, y))(n)
    fam[f'Q{n}(x,-y)'] = (lambda n: lambda x, y: Qn(n, x, -y))(n)
for a in range(1, 6):
    for b in range(-5, 6):
        if b == 0 or math.gcd(a, abs(b)) != 1: continue
        if (a, b) in ((1, 1), (1, -1)): continue        # x+y = Q2(x,y), x-y = Q2(x,-y)
        fam[f'{a}x{b:+d}y'] = (lambda a, b: lambda x, y: a * x + b * y)(a, b)
fam['x^2+y^2'] = lambda x, y: x * x + y * y
fam['x^2-2y^2'] = lambda x, y: x * x - 2 * y * y
fam['x^2+2y^2'] = lambda x, y: x * x + 2 * y * y
fam['x^2+3y^2'] = lambda x, y: x * x + 3 * y * y
fam['x^2-p y^2'] = lambda x, y: x * x - p * y * y
fam['x^2+p y^2'] = lambda x, y: x * x + p * y * y
names = list(fam)

primes = [q for q in range(p + 1, QMAX, p) if q % p == 1 and is_prime(q)]
# for each q: roots t (= x/y mod q) of each family
roots = {}
for q in primes:
    d = defaultdict(list)
    for name in names:
        f = fam[name]
        for t in range(q):
            if f(t, 1) % q == 0: d[t].append(name)
    roots[q] = d

classes = {
    'all': lambda x, y: 0,
    'mod2': lambda x, y: (x % 2, y % 2),
    'mod4': lambda x, y: (x % 4, y % 4),
    'x-y mod4': lambda x, y: (x - y) % 4,
    'mod p': lambda x, y: (x % p, y % p),
    'x+y mod p': lambda x, y: (x + y) % p,
    'x/y mod p': lambda x, y: (x * pow(y, -1, p)) % p if y % p else 'inf',
    'sign': lambda x, y: y > 0,
}
tally = defaultdict(lambda: [0, 0, None])     # key -> [residue count, non-residue count, first residue example]
npairs = 0
for x in range(1, B + 1):
    for y in range(-B, B + 1):
        if y == 0 or x + y == 0 or math.gcd(x, abs(y)) != 1: continue
        if abs(y) > x: continue                 # C is symmetric in (x, y); take |y| <= x
        npairs += 1
        C = (x ** p + y ** p) // (x + y)
        keys = [(cn, cf(x, y)) for cn, cf in classes.items()]
        for q in primes:
            if y % q == 0 or x % q == 0 or C % q == 0: continue
            t = x * pow(y, -1, q) % q
            fl = roots[q].get(t)
            if not fl: continue
            res = pow(C % q, (q - 1) // p, q) == 1
            for name in fl:
                for k in keys:
                    c = tally[(name, k)]
                    c[0 if res else 1] += 1
                    if res and c[2] is None: c[2] = (x, y, q)

print(f'p={p}: {npairs} coprime pairs with |y| <= x <= {B}; {len(primes)} primes q = 1 mod {p} below {QMAX}; {len(names)} families')
tot_r = sum(v[0] for (n, k), v in tally.items() if k[0] == 'all'); tot_n = sum(v[1] for (n, k), v in tally.items() if k[0] == 'all')
print(f'overall: residues {tot_r}, non-residues {tot_n}, residue rate {tot_r / max(1, tot_r + tot_n):.4f} (chance 1/p = {1 / p:.4f})')
zero_res = []; zero_non = []; near = []
for (name, k), (r, n, ex) in tally.items():
    N = r + n
    if N < 30: continue
    pchance0 = (1 - 1 / p) ** N
    if r == 0: zero_res.append((pchance0, N, name, k))
    elif n == 0: zero_non.append((N, name, k))
    elif r <= 2 and pchance0 * (1 + N / (p - 1)) < 1e-3: near.append((r, N, name, k, ex))
cells = sum(1 for v in tally.values() if v[0] + v[1] >= 30)
print(f'cells with >= 30 samples: {cells}')
print(f'cells with ZERO residues (candidate obstruction patterns): {len(zero_res)}')
for pc, N, name, k in sorted(zero_res)[:25]:
    print(f'   {name:12s} class {k}: {N} samples, 0 residues; chance of that if random = {pc:.2e}; expected by chance among {cells} cells = {pc * cells:.2e}')
print(f'cells with ZERO non-residues (C always a residue): {len(zero_non)}')
for N, name, k in sorted(zero_non, reverse=True)[:25]:
    print(f'   {name:12s} class {k}: {N} samples, all residues')
print(f'near-misses (1-2 residues, strongly below chance): {len(near)}')
for r, N, name, k, ex in sorted(near, key=lambda z: -z[1])[:15]:
    print(f'   {name:12s} class {k}: {N} samples, {r} residue(s); first residue at (x, y, q) = {ex}')
# per-family overall rates
print('per-family residue rate (class all), families with >= 200 samples:')
for name in names:
    r, n, _ = tally.get((name, ('all', 0)), [0, 0, None])
    if r + n >= 200: print(f'   {name:12s} {r:6d}/{r + n:6d} = {r / (r + n):.3f}')
