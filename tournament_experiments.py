"""Idea tournament: falsification experiments for p = 5, 7, 11.  DATA only, proves nothing.

E1 (strategy 1, Fermat quotients): the arithmetic-derivative argument reduces to the congruence
    C_p(x,y) = ((x+y)^p - x^p - y^p)/p == 0 (mod p) with p not dividing xy(x+y).
    Count its solutions: if any exist, the method cannot even settle Case I for that p.
E2 (strategy 2, Germain-type moduli): (i) Case-I solutions of x^p+y^p==z^p modulo p^2;
    (ii) every auxiliary prime q = 2kp+1 below a bound, to see whether the supply stops;
    (iii) does passing from q to q^2 change the set of obstructed residues?
E3 (strategies 3 and 11, descent maps / pair lemma alone): the 'relaxed' equation
    Phi_p(x,y) = (x^p+y^p)/(x+y) = p^e * s^p, gcd(x,y)=1  (e = 1 if p | x+y else 0).
    Central claim to falsify: it has no solutions with xy(x+y) != 0 other than tiny ones.
    If solutions are plentiful, the cofactor condition alone cannot carry a descent.
E4 (strategies 12/21/30, reciprocity): Legendre's conic x*X^2 + y*Y^2 = z*Z^2 forced by a Fermat
    solution gives the conditions: -x*y is a square mod z-part, etc.  Test them on the trivial
    solution of x^p + y^p = 2 z^p and on solutions of x^p + y^p = C z^p (small C) to see whether
    symbol conditions alone can ever distinguish C = 1.
"""
import math, sys
from itertools import product

def is_prime(n):
    if n < 2: return False
    for s in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % s == 0: return n == s
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def iroot(n, k):
    if n < 0: return -iroot(-n, k) if k % 2 else None
    r = round(n ** (1.0 / k))
    for c in (r - 1, r, r + 1):
        if c >= 0 and c ** k == n: return c
    return None

P = (5, 7, 11)
print('E1: solutions of C_p(x,y) == 0 mod p with p not dividing x*y*(x+y)  (projective count, y = 1)')
for p in P:
    sols = [x for x in range(1, p) if (x + 1) % p and (((x + 1) ** p - x ** p - 1) // p) % p == 0]
    print(f'  p={p}: x in {sols}  -> {"criterion EMPTY: Case I follows mod p^2" if not sols else "criterion satisfiable: method gives nothing for Case I"}')

print('E2(i): Case-I solutions of x^p + y^p == z^p (mod p^2), p not dividing xyz (count with z = 1)')
for p in P:
    m = p * p
    pw = {pow(a, p, m) for a in range(1, m) if a % p}
    cnt = sum(1 for u in pw for v in pw if (u + v) % m == 1)
    print(f'  p={p}: p-th power residues mod p^2: {len(pw)}; pairs (u,v) of them with u+v == 1: {cnt}')

print('E2(ii): all auxiliary primes q = 2kp+1 with q < 200000 (both Germain conditions, brute force)')
for p in P:
    aux = []
    k = 1
    while 2 * k * p + 1 < 200000:
        q = 2 * k * p + 1
        if is_prime(q):
            n = 2 * k
            # p-th power residues = n-th roots of unity
            g = 2
            while True:
                h = pow(g, p, q)
                if all(pow(h, n // r, q) != 1 for r in range(2, n + 1) if n % r == 0 and is_prime(r)): break
                g += 1
            S = set(); x = 1
            for _ in range(n): S.add(x); x = x * h % q
            if not any((s + 1) % q in S for s in S) and p % q not in S: aux.append(q)
        k += 1
    print(f'  p={p}: {len(aux)} auxiliary primes; largest = {max(aux)};  list = {aux}')

print('E2(iii): modulus q^2 versus q for the first auxiliary prime (does the prime power add anything?)')
for p, q in ((5, 11), (7, 29), (11, 23)):
    m = q * q
    pw = {pow(a, p, m) for a in range(1, m) if a % q}
    c2 = sum(1 for u in pw if (u + 1) % m in pw)
    print(f'  p={p}, q={q}: consecutive nonzero p-th power residues mod q: 0 (aux prime); mod q^2: {c2}')

print('E3: relaxed equation Phi_p(x,y) = p^e * s^p, gcd(x,y) = 1, 0 < |y| <= x <= B')
for p, B in ((5, 4000), (7, 3000), (11, 2000)):
    hits = []
    for x in range(1, B + 1):
        for y in list(range(-x + 1, 0)) + list(range(1, x + 1)):
            if math.gcd(x, y) != 1: continue
            num = x ** p + y ** p
            phi = num // (x + y)
            if (x + y) % p == 0:
                if phi % p: continue
                phi //= p
            s = iroot(phi, p)
            if s is not None and abs(s) > 1: hits.append((x, y, s))
            elif s is not None and len(hits) < 0: pass
    triv = []
    for x, y in ((1, 1), (1, -0 + 1), (2, -1), (1, 0)):
        pass
    print(f'  p={p}, B={B}: solutions with |s| > 1: {hits[:10]}  (count {len(hits)})')
# also list the s = 1 solutions for the record
for p in P:
    ones = []
    for x in range(1, 60):
        for y in range(-x + 1, x + 1):
            if y == 0 or math.gcd(x, y) != 1: continue
            phi = (x ** p + y ** p) // (x + y)
            if (x + y) % p == 0 and phi % p == 0: phi //= p
            if phi == 1: ones.append((x, y))
    print(f'  p={p}: solutions with s = 1 (x < 60): {ones}')

print('E4: Legendre-conic symbol conditions on solutions of x^p + y^p = C z^p')
def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
for p in P:
    rows = 0; ok = 0; byC = {}
    for x in range(1, 40):
        for y in range(1, x + 1):
            if math.gcd(x, y) != 1: continue
            n = x ** p + y ** p
            # write n = C * z^p with z maximal
            z = 1
            for zz in range(2, 60):
                if n % zz ** p == 0: z = zz
            if z == 1: continue
            C = n // z ** p
            # conic x X^2 + y Y^2 = (C z) Z^2 has the point (x^h, y^h, z^h), h = (p-1)/2;
            # necessary symbol conditions: for odd prime r | z: (-x*y | r) = 1
            rows += 1
            zz = z; good = True
            while zz % 2 == 0: zz //= 2
            if zz > 1 and jacobi(-x * y, zz) != 1: good = False
            ok += good
            byC.setdefault(C, []).append((x, y, z))
    small = sorted(byC)[:6]
    print(f'  p={p}: {rows} solutions of x^p+y^p = C z^p with z > 1 found; Jacobi(-xy | odd part of z) = 1 in {ok} of them; smallest C: {small}')
print('  trivial solution of x^p + y^p = 2 z^p is (1,1,1): every symbol condition holds vacuously (z = 1).')
