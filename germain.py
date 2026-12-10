# Sophie Germain's theorem (congruences + Fermat's little theorem only):
# if q = 2kp+1 is prime, (i) no two consecutive nonzero p-th power residues mod q,
# (ii) p is not a p-th power residue mod q, then x^p+y^p=z^p has no solution with p ∤ xyz.
import sys, json, time
def is_prime(n):
    if n < 2: return False
    for s in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % s == 0: return n == s
    d, r = n-1, 0
    while d % 2 == 0: d//=2; r+=1
    for a in (2,3,5,7,11,13,17):          # deterministic below 3.4e14
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(r-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def pfactors(n):
    f=set(); d=2
    while d*d<=n:
        while n%d==0: f.add(d); n//=d
        d+=1
    if n>1: f.add(n)
    return f
def aux_ok(p,k):
    q = 2*k*p+1
    if not is_prime(q): return False
    m = 2*k
    if pow(p,m,q) == 1: return False           # (ii) fails
    fs = pfactors(m); a = 2
    while True:
        h = pow(a,p,q)
        if all(pow(h,m//r,q)!=1 for r in fs): break
        a += 1
    H=set(); x=1
    for _ in range(m): H.add(x); x = x*h % q
    return not any(((e+1)%q) in H for e in H)   # (i)
def sweep(N,K):
    sieve = bytearray([1])*(N+1); sieve[0:2]=b'\0\0'
    for i in range(2,int(N**.5)+1):
        if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
    res={}; fails=[]
    for p in range(3,N+1):
        if not sieve[p]: continue
        for k in range(1,K+1):
            if k%3==0: continue
            if aux_ok(p,k): res[p]=k; break
        else: fails.append(p)
    return res,fails
if __name__=="__main__":
    N=int(sys.argv[1]); K=int(sys.argv[2]); t=time.time()
    res,fails = sweep(N,K)
    ks = sorted(res.values()); mx = max(res.items(), key=lambda t:t[1])
    print("primes covered:",len(res),"failures:",fails[:20],len(fails))
    print("max least-k:",mx,"mean k:",sum(ks)/len(ks),"time",round(time.time()-t,1))
    from collections import Counter
    print("k distribution (top):",Counter(ks).most_common(8))
    json.dump(res,open(f"germain_{N}.json","w"))
