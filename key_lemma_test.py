"""M3/M4: computational test of the parametrised key lemma K(p).

Pairs (x, y) of integers, multiplication (x,y)(z,w) = (xz - k*yw, xw + yz + yw), where
k = (1 - p*)/4 and p* = +p if p = 1 mod 4, -p if p = 3 mod 4.  Norm form N(x,y) = x^2 + xy + k*y^2
(so 4N = (2x+y)^2 - p* y^2).

K(p):  gcd(x,y) = 1, N(x,y) = s^p  (and p | y when p = 1 mod 4)  ==>  (x,y) = (c,d)^p for some pair.

Part 1 tests K(p) by exhaustive search over all coprime representations of s^p for small s.
Part 2 checks whether the descent can close: writes Phi_p(x,y) = (x^p+y^p)/(x+y) as a norm of a
pair (A, B) and tests whether the second entry B depends only on x + y (true for p = 5).
NOT a proof of anything."""
import math, cmath, sys
def setup(p):
    ps = p if p % 4 == 1 else -p
    return ps, (1 - ps) // 4
def mul(a, b, k): return (a[0]*b[0] - k*a[1]*b[1], a[0]*b[1] + a[1]*b[0] + a[1]*b[1])
def pw(a, n, k):
    r = (1, 0)
    for _ in range(n): r = mul(r, a, k)
    return r
def N(x, y, k): return x*x + x*y + k*y*y
def reps(m, k, ps, ybound=None):
    """all (x,y) with N(x,y) = m (for ps>0 only |y| <= ybound)"""
    out = []
    if ps < 0:
        Y = math.isqrt(4*abs(m)//(-ps)) + 1
    else:
        Y = ybound
    for y in range(-Y, Y + 1):
        D = y*y - 4*(k*y*y - m)            # discriminant of x^2 + xy + (k y^2 - m)
        if D < 0: continue
        r = math.isqrt(D)
        if r*r != D or (r - y) % 2: continue
        for x in {(-y + r)//2, (-y - r)//2}: out.append((x, y))
    return out
def test_K(p, smax):
    ps, k = setup(p)
    tested = bad = 0; first_bad = None
    for s in range(1, smax + 1):
        if ps > 0: continue                # real case tested separately (infinitely many reps)
        target = s**p
        base = reps(s, k, ps)
        powers = {pw(g, p, k) for g in base}
        for (x, y) in reps(target, k, ps):
            if math.gcd(x, y) != 1: continue
            tested += 1
            if (x, y) not in powers:
                bad += 1
                if first_bad is None: first_bad = (s, x, y)
    return tested, bad, first_bad
print('Part 1: key lemma K(p), imaginary case (p = 3 mod 4)')
for p, smax in ((7, 30), (11, 9), (19, 5), (23, 4)):
    t, b, fb = test_K(p, smax)
    print(f'  p={p:2d}  form x^2+xy+{setup(p)[1]}y^2  s<= {smax}:  coprime reps of s^p tested = {t}, failures = {b}, first failure = {fb}')
# p = 3: units of order 6 -> expect failures without an extra condition
p = 3; ps, k = setup(p)
fails = []
for s in range(1, 200):
    powers = {pw(g, 3, k) for g in reps(s, k, ps)}
    for (x, y) in reps(s**3, k, ps):
        if math.gcd(x, y) == 1 and (x, y) not in powers: fails.append((s, x, y))
print(f'  p= 3  form x^2+xy+1y^2: failures without a unit condition = {len(fails)}, smallest = {fails[0] if fails else None}')
f3 = [f for f in fails if f[2] % 3 == 0]
print(f'        with the condition 3 | y: failures = {len(f3)}')
print('Part 1b: real case (p = 1 mod 4), condition p | y; search |y| <= bound')
for p, smax, yb in ((5, 40, 4000), (13, 12, 3000), (17, 10, 3000)):
    ps, k = setup(p); tested = bad = 0; fb = None
    for s in range(-smax, smax + 1):
        if s == 0: continue
        base = reps(s, k, ps, 400)
        powers = set()
        for g in base: powers.add(pw(g, p, k))
        for (x, y) in reps(s**p, k, ps, yb):
            if math.gcd(x, y) != 1 or y % p: continue
            tested += 1
            if (x, y) not in powers:
                bad += 1; fb = fb or (s, x, y)
    print(f'  p={p:2d}  form x^2+xy{setup(p)[1]}y^2: tested = {tested}, not found among p-th powers of small pairs = {bad} {fb or ""}')
print('Part 2: Phi_p(x,y) = (x^p + y^p)/(x+y) as a norm N(A,B); is B a function of x+y alone?')
def AB(p, x, y):
    ps, k = setup(p)
    z = cmath.exp(2j*cmath.pi/p)
    qr = sorted({(a*a) % p for a in range(1, p)})
    prod = 1
    for a in qr: prod *= (x + y*z**a)
    # prod = A + B*w, w = (1 + sqrt(ps))/2 ; solve from prod and its conjugate
    prodc = 1
    for a in range(1, p):
        if a not in qr: prodc *= (x + y*z**a)
    sq = cmath.sqrt(ps)
    # Gauss sum sign: sum over QR of z^a = (-1 + sqrt(ps))/2
    B = (prod - prodc)/sq
    A = (prod + prodc - B)/2
    A, B = round(A.real), round(B.real)
    assert N(A, B, k) == (x**p + y**p)//(x + y), (p, x, y, A, B)
    return A, B
for p in (3, 5, 7, 11, 13):
    rows = []
    for (x, y) in ((1, 2*p - 1), (2, 2*p - 2), (3, 2*p - 3), (4, 2*p - 4)):   # all have x + y = 2p
        A, B = AB(p, x, y); rows.append(B)
    same = len(set(abs(b) for b in rows)) == 1
    div = all(b % ((x*y) if True else 1) == 0 for b, (x, y) in zip(rows, ((1, 2*p-1), (2, 2*p-2), (3, 2*p-3), (4, 2*p-4))))
    print(f'  p={p:2d}: B at four points with x+y={2*p}: {rows}  -> depends only on x+y: {same};  xy | B at all four: {div}')
