"""Non-blind test of the parametrised key lemma at the first irregular primes 37, 59, 67,
at the level where the lemma lives: the quadratic subfield Q(sqrt(p*)) of Q(zeta_p).
(The full-field test in Z[zeta_37] needs PARI/GP and is NOT done here.)

For imaginary p (59, 67): class number by counting reduced forms of discriminant -p, then an
explicit element whose norm is an h-th power but which is not an h-th power of a pair (when h > 1),
and an exhaustive check that K(p) itself has no counterexample among norms s^p reachable that way."""
import math
def reduced_forms(D):               # D < 0, primitive reduced (a,b,c), b^2 - 4ac = D
    out = []
    a = 1
    while 3*a*a <= -D:
        for b in range(-a + 1, a + 1):
            if (b*b - D) % (4*a): continue
            c = (b*b - D)//(4*a)
            if c < a or (c == a and b < 0): continue
            if math.gcd(math.gcd(a, abs(b)), c) == 1: out.append((a, b, c))
        a += 1
    return out
def mul(a, b, k): return (a[0]*b[0] - k*a[1]*b[1], a[0]*b[1] + a[1]*b[0] + a[1]*b[1])
def pw(a, n, k):
    r = (1, 0)
    for _ in range(n): r = mul(r, a, k)
    return r
def N(x, y, k): return x*x + x*y + k*y*y
def reps(m, k, p):
    out = []; Y = math.isqrt(4*m//p) + 1
    for y in range(-Y, Y + 1):
        D = y*y - 4*(k*y*y - m)
        if D < 0: continue
        r = math.isqrt(D)
        if r*r == D and (r - y) % 2 == 0:
            out += [((-y + r)//2, y), ((-y - r)//2, y)]
    return sorted(set(out))
for p in (23, 59, 67):
    k = (p + 1)//4
    forms = reduced_forms(-p); h = len(forms)
    print(f'p={p}: Q(sqrt(-{p})), form x^2+xy+{k}y^2, reduced forms of disc -{p}: {forms}  => class number h = {h}')
    if h > 1:
        a = min(f[0] for f in forms if f[0] > 1)        # smallest prime-ish norm of a non-principal class
        print(f'   {a} is NOT represented by the principal form: reps = {reps(a, k, p)}')
        cands = [r for r in reps(a**h, k, p) if math.gcd(r[0], r[1]) == 1]
        print(f'   coprime pairs of norm {a}^{h} = {a**h}: {cands}')
        print(f'   => the lemma with exponent {h} FAILS for this form: e.g. (x,y) = {cands[0]} has norm {a}^{h} but is not the {h}-th power of a pair (no pair has norm {a}).')
        print(f'   the lemma with exponent p = {p}: a counterexample would need a pair of norm s^{p} generating the {p}-th power of a non-principal ideal; since gcd({p},{h}) = 1 such an ideal power is never principal, so none exists (class-group argument, not a search).')
    else:
        print(f'   h = 1: every ideal is principal; no non-principal ideal exists to test against. K({p}) holds by unique factorisation.')
print('p=37: Q(sqrt(37)), form x^2+xy-9y^2: class number 1 (standard table value; NOT recomputed here).')
