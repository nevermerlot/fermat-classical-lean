"""Empirical data for Lemma A (NOT a proof of anything).

For q = 2kp+1 prime, let H = {x in F_q : x^(2k) = 1} (the p-th power residues).
  cond (i)  fails  <=>  exists x with x, x+1 both in H   <=>  q | W(2k)
  cond (ii) fails  <=>  p in H                            <=>  q | (2k)^(2k) - 1
This script tests the left-hand sides directly (brute force over H), so it does
not depend on the equivalences; they are checked separately in Lean.

Usage: python wendt_table.py [K=200] [P=100000]
Writes wendt_bad.csv (every (k,p,q) with q prime, 3 !| k, cond (i) failing),
wendt_summary.csv (per k) and least_k.csv (per p).
"""
import sys, csv
from collections import Counter

K = int(sys.argv[1]) if len(sys.argv) > 1 else 200
P = int(sys.argv[2]) if len(sys.argv) > 2 else 100000

def is_prime(n):
    if n < 2: return False
    for s in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % s == 0: return n == s
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):  # deterministic < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def prime_factors(n):
    fs, d = [], 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: fs.append(n)
    return fs

def subgroup(q, p, n, nf):
    """the n-th roots of unity in F_q, q = n*p+1"""
    a = 2
    while True:
        h = pow(a, p, q)
        if all(pow(h, n // r, q) != 1 for r in nf):
            break
        a += 1
    S, x = [], 1
    for _ in range(n):
        S.append(x); x = x * h % q
    return S

def conds(k, p):
    """returns (fail_i, fail_ii) for q = 2kp+1 assumed prime"""
    n = 2 * k; q = n * p + 1
    S = set(subgroup(q, p, n, prime_factors(n)))
    fail_i = any((x + 1) % q in S for x in S)
    fail_ii = (p % q) in S
    assert fail_ii == (pow(n, n, q) == 1)      # equivalence (ii), sanity
    return fail_i, fail_ii

sieve = bytearray([1]) * (P + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(P ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
primes = [i for i in range(3, P + 1) if sieve[i]]

bad, summary = [], []
least = {}          # p -> (least good k, least k with q prime and 3!|k)
firstprime = {}
for k in range(1, K + 1):
    if k % 3 == 0:
        continue    # then cube roots of unity give w, w+1 = -w^2 in H: (i) always fails
    nq = nb = nb2 = 0; maxbad = 0
    for p in primes:
        q = 2 * k * p + 1
        if not is_prime(q): continue
        nq += 1
        firstprime.setdefault(p, k)
        f1, f2 = conds(k, p)
        if f1:
            nb += 1; maxbad = max(maxbad, p); bad.append((k, p, q, int(f2)))
        if f2: nb2 += 1
        if not f1 and not f2: least.setdefault(p, k)
    summary.append((k, nq, nb, nb2, maxbad, round(maxbad / (2 * k), 2) if maxbad else 0))
    print(k, nq, nb, nb2, maxbad, flush=True)

with open('wendt_bad.csv', 'w', newline='') as f:
    w = csv.writer(f); w.writerow(['k', 'p', 'q=2kp+1', 'cond_ii_also_fails']); w.writerows(bad)
with open('wendt_summary.csv', 'w', newline='') as f:
    w = csv.writer(f)
    w.writerow(['k', 'primes_q_with_p<P', 'cond_i_fails', 'cond_ii_fails', 'largest_p_failing_i', 'that_p/(2k)'])
    w.writerows(summary)
with open('least_k.csv', 'w', newline='') as f:
    w = csv.writer(f); w.writerow(['p', 'least_good_k', 'least_k_with_q_prime_3notdiv'])
    for p in primes: w.writerow([p, least.get(p, ''), firstprime.get(p, '')])

none = [p for p in primes if p not in least]
same = sum(1 for p in primes if p in least and least[p] == firstprime[p])
print('primes p tested:', len(primes), ' no good k<=%d:' % K, none[:20], len(none))
print('least good k == least k with q prime (3!|k):', same)
print('distribution of least good k:', sorted(Counter(least.values()).items())[:25])
print('max least good k:', max(least.values()), 'at p =', max(least, key=least.get))
