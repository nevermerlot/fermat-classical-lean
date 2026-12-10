"""Generate lean/FltLean/Main/KeyImag.lean: the parametrised key lemma K(p) for p = 7, 11
(imaginary case, form x^2 + xy + k y^2 with k = (p+1)/4).  All polynomial identities are
computed here and re-verified by Lean's `ring`."""
import sys
from collections import defaultdict


def pmul(a, b):
    r = defaultdict(int)
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            r[tuple(i + j for i, j in zip(m1, m2))] += c1 * c2
    return {m: c for m, c in r.items() if c}


def padd(a, b, s=1):
    r = defaultdict(int, a)
    for m, c in b.items():
        r[m] += s * c
    return {m: c for m, c in r.items() if c}


V = ['c', 'd', 't']


def lean(poly):
    if not poly:
        return '0'
    out = []
    for m, c in sorted(poly.items(), reverse=True):
        f = [f'({c})'] + [f'{v} ^ {e}' for v, e in zip(V, m) if e]
        out.append(' * '.join(f))
    return ' + '.join(out)


TEMPLATE = open('key_template.lean.txt', encoding='utf8').read()


def gen(p):
    k = (p + 1) // 4
    C, D, T = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}
    # pair power (c, d)^p under (x,y)(z,w) = (xz - k yw, xw + yz + yw)
    X, Y = {(0, 0, 0): 1}, {}
    for _ in range(p):
        X, Y = (padd(pmul(X, C), {m: -k * c for m, c in pmul(Y, D).items()}),
                padd(padd(pmul(X, D), pmul(Y, C)), pmul(Y, D)))
    # R with (c + t d)^p = P + t Q + (t^2 - t + k) R : divide by t^2 - t + k in t
    lin = padd(C, pmul(T, D))
    E = {(0, 0, 0): 1}
    for _ in range(p):
        E = pmul(E, lin)
    rem = padd(E, padd(X, pmul(T, Y)), -1)
    R = {}
    while rem:
        m = max(rem, key=lambda m: m[2])
        assert m[2] >= 2, 'not divisible'
        q = {(m[0], m[1], m[2] - 2): rem[m]}
        R = padd(R, q)
        rem = padd(rem, pmul(q, {(0, 0, 2): 1, (0, 0, 1): -1, (0, 0, 0): k}), -1)
    return (TEMPLATE.replace('@P@', lean(X)).replace('@Q@', lean(Y)).replace('@R@', lean(R))
            .replace('@p@', str(p)).replace('@k@', str(k)))


HEAD = open('key_head.lean.txt', encoding='utf8').read()
ps = [int(a) for a in sys.argv[1:]] or [7, 11]
open('lean/FltLean/Main/KeyImag.lean', 'w', encoding='utf8', newline='\n').write(
    HEAD + ''.join(gen(p) for p in ps))
print('written for', ps)
