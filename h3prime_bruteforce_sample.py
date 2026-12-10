# Evidence for H3' (TEST, not Lean). verify.py's brute force costs q steps per prime, so it
# cannot cover the range 4,000,000 <= p < 17,320,512 in full (q >= 8,000,001 there).
# This applies exactly verify.py's check (enumerate ALL p-th powers mod q) to a spread
# sample of that range: ten primes with k = 1 and two with k = 2.
import json, sys
res = {int(p): k for p, k in json.load(open(sys.argv[1])).items()}
H = sorted(p for p in res if 4000000 <= p < 17320512)
k1 = [p for p in H if res[p] == 1]; k2 = [p for p in H if res[p] == 2]
sample = [k1[i * (len(k1) - 1) // 9] for i in range(10)] + [k2[0], k2[len(k2) // 2]]
bad = 0
for p in sample:
    k = res[p]; q = 2 * k * p + 1
    assert all(q % d for d in range(2, int(q ** .5) + 1)), (p, q)
    R = {pow(x, p, q) for x in range(1, q)}
    ok = (p % q not in R) and not any(((r + 1) % q) in R for r in R)
    ok2 = not any(((-a - 1) % q) in R for a in R)
    bad += not (ok and ok2)
    print("p", p, "k", k, "q", q, "p-th powers", len(R), "ok", ok and ok2, flush=True)
print("sample", len(sample), "bad", bad)
