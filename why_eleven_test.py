"""Why is 11 the first hard exponent?  Test (any mathematics allowed in tests; not Lean).

The Fermat curve x^p + y^p = z^p maps onto the curves  C(a,b,c): v^p = u^a (1-u)^b,
a + b + c = p, a, b, c >= 1.  Each has genus (p-1)/2 and its Jacobian carries the
multiplications of Z[zeta_p] with the "type"

    Phi(a,b,c) = { k in (Z/p)^* : <ka> + <kb> + <kc> = p }     (<n> = n mod p in 1..p-1).

Standard theory of complex multiplication (Shimura-Taniyama; quoted from memory, not proved
here): the Jacobian of C(a,b,c) is a power B^m of a simple abelian variety B, where
m = |W|, W = { w : w * Phi = Phi } and dim B = (p-1)/(2m).

So the smallest abelian variety the Fermat curve of exponent p maps onto has dimension

    d(p) = min over (a,b,c) of (p-1) / (2 |W(a,b,c)|).

d(p) = 1 means: the Fermat curve maps onto an elliptic curve.
This script computes d(p) for every odd prime p < 100 by brute force.
Usage: python why_eleven_test.py
"""


def r(n, p):
    return n % p


def phi(a, b, c, p):
    return frozenset(k for k in range(1, p) if r(k * a, p) + r(k * b, p) + r(k * c, p) == p)


def stab(P, p):
    return [w for w in range(1, p) if frozenset(r(w * k, p) for k in P) == P]


def primes(n):
    return [q for q in range(3, n) if all(q % t for t in range(2, int(q ** 0.5) + 1))]


print(" p | genus of Fermat curve | pieces (dimension x multiplicity, how many triples) | smallest piece d(p)")
for p in primes(100):
    kinds = {}
    for a in range(1, p):
        for b in range(1, p - a):
            c = p - a - b
            P = phi(a, b, c, p)
            assert len(P) == (p - 1) // 2          # a CM type: half of the units
            assert all((p - k) not in P for k in P)  # never k and -k together
            m = len(stab(P, p))
            kinds.setdefault(((p - 1) // (2 * m), m), []).append((a, b, c))
    d = min(k[0] for k in kinds)
    desc = ", ".join(f"dim {dim} x{m} ({len(v)} triples, e.g. {v[0]})" for (dim, m), v in sorted(kinds.items()))
    g = (p - 1) * (p - 2) // 2
    print(f"{p:2d} | {g:5d} | {desc} | d = {d}")

print()
print("primes p < 100 with d(p) = 1 (Fermat curve maps onto an elliptic curve):",
      [p for p in primes(100) if min((p - 1) // (2 * len(stab(phi(a, b, p - a - b, p), p)))
                                       for a in range(1, p) for b in range(1, p - a)) == 1])
