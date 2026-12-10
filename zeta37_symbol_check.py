"""Independent check that alpha (generator of A^37 in Z[zeta_37]) is not unit * beta^37.
37th-power residue symbols at degree-1 primes (ell = 1 mod 37, zeta -> r of order 37 mod ell):
if alpha = u * beta^37 then log(alpha) is in the F_37-span of the unit logs at every such prime.
Units used: -1, zeta, and the cyclotomic units (1 - zeta^a)/(1 - zeta), a = 2..18.  These span
E/E^37 provided 37 does not divide h+ (class number of the real subfield; checked with PARI)."""
p = 37
alpha = [80, -27, 4, 19, 72, 2, 111, -103, 145, 38, -17, 73, -78, 24, 120, 14, 61, 11, -73, 110, -15, 20, 30, 9, -14, 67, -35, 93, -58, 52, 5, 25, 3, -23, -11, 13]
def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True
def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
rows = []; ell = 149; used = []
while len(rows) < 80:
    ell += 74
    if not is_prime(ell): continue
    g = next(g for g in range(2, ell) if pow(g, (ell - 1) // 2, ell) != 1 and all(pow(g, (ell - 1) // f, ell) != 1 for f in range(3, 200) if (ell - 1) % f == 0 and is_prime(f)))
    # g need not be a primitive root; only need w = g^((ell-1)/37) of exact order 37 and a log base
    e = (ell - 1) // p
    w = pow(g, e, ell)
    if w == 1: continue
    table = {pow(w, k, ell): k for k in range(p)}
    def lg(v):
        return table[pow(v % ell, e, ell)]
    r = w                                 # zeta -> r, a root of Phi_37 mod ell
    av = sum(c * pow(r, i, ell) for i, c in enumerate(alpha)) % ell
    if av == 0: continue
    row = [lg(ell - 1), lg(r)]
    for a in range(2, 19):
        row.append(lg((1 - pow(r, a, ell)) * pow(1 - r, -1, ell)))
    row.append(lg(av))
    rows.append(row); used.append(ell)
ru = rank_mod([r[:-1] for r in rows], p); ra = rank_mod(rows, p)
print('primes used:', len(used), 'from', used[0], 'to', used[-1])
print('rank over F_37 of unit columns:', ru, ' (expected 18 = 17 cyclotomic units + zeta)')
print('rank with alpha column added:', ra)
print('=> alpha is NOT unit * 37th power' if ra > ru else '=> inconclusive')
