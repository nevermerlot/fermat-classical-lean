"""Test (any mathematics allowed in tests): Terjanian's lemma for integers a = b = 1 (mod 4),
not necessarily squares, b possibly negative.

Claim L: a, b coprime, a != b, a = b = 1 (mod 4); m, n odd positive coprime.  Then
         Jacobi(Q_m(a,b), Q_n(a,b)) = Jacobi(m, n),  Q_n(a,b) = (a^n - b^n)/(a - b).
Claim S: for an odd prime p, Q_p(a,b) is then never a perfect square.
Also prints what happens for the other residue classes, to see which are trivial.
Usage: python terjanian_general_test.py
"""
from math import gcd, isqrt
import random


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def Q(n, a, b):
    return (a ** n - b ** n) // (a - b)


random.seed(1)
for (ra, rb) in [(1, 1), (1, 3), (3, 3), (3, 1)]:
    bad = tot = 0
    vals = set()
    for _ in range(20000):
        a = random.randrange(-400, 400) * 4 + ra
        b = random.randrange(-400, 400) * 4 + rb
        if a == b or gcd(a, b) != 1:
            continue
        m = random.randrange(0, 20) * 2 + 1
        n = random.randrange(1, 20) * 2 + 1
        if gcd(m, n) != 1:
            continue
        qm, qn = Q(m, a, b), Q(n, a, b)
        assert qn > 0 and qm > 0
        j = jacobi(qm, qn)
        tot += 1
        vals.add(j * jacobi(m, n))
        if j != jacobi(m, n):
            bad += 1
    print(f"a={ra}, b={rb} mod 4: {tot} cases, Jacobi(Q_m,Q_n) != Jacobi(m,n) in {bad}; ratio values {sorted(vals)}")

# Claim S by search
for p in [3, 5, 7, 11, 13, 17]:
    found = []
    for a in range(-399, 400, 4):
        for b in range(-399, 400, 4):
            if a == b or gcd(a, b) != 1:
                continue
            q = Q(p, a, b)
            s = isqrt(q)
            if s * s == q:
                found.append((a, b))
    print(f"p={p}: squares Q_p(a,b) with a=b=1 mod 4, |a|,|b|<400: {found[:5]}")

# control: squares do occur in other classes
for p in [3, 5]:
    found = []
    for a in range(-60, 61):
        for b in range(-60, a):
            if gcd(a, b) != 1 or (a % 4 == 1 and b % 4 == 1):
                continue
            q = Q(p, a, b)
            s = isqrt(q)
            if s * s == q and q > 1:
                found.append((a, b, s))
    print(f"control p={p}: squares in other classes, first few: {found[:6]}")
