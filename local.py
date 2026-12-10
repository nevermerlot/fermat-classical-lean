# Case II (p | z) has solutions modulo every power of p: x=1, z=p, y^p = p^p - 1.
# Hensel-style lift, checked exactly mod p^n.
for p in (5,7,11,13):
    n = 4*p
    M = p**n; target = (p**p - 1) % M
    y = -1 % M
    for j in range(2, n+1):           # lift solution of y^p = target from mod p^j to mod p^(j+1)
        mod = p**(j+1)
        for t in range(p):
            c = (y + t*p**(j-1)) % mod
            if pow(c,p,mod) == target % mod: y = c; break
        else: raise SystemExit(f"lift failed p={p} j={j}")
    assert (1 + pow(y,p,M) - pow(p,p,M)) % M == 0 and y % p != 0
    print(f"p={p}: 1 + y^p = p^p (mod p^{n}) with p∤y  -> Case II solvable mod p^{n}")
