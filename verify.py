# Independent brute-force re-check of the certificates (different method: enumerate all p-th powers).
import json,sys
res=json.load(open(sys.argv[1])); lim=int(sys.argv[2]); bad=0; n=0
for p,k in res.items():
    p=int(p); q=2*k*p+1
    if q>lim: continue
    assert all(q%d for d in range(2,int(q**.5)+1)), (p,q)
    R={pow(x,p,q) for x in range(1,q)}
    ok = (p%q not in R) and not any(((r+1)%q) in R for r in R)
    # direct statement of (i): no x,y,z nonzero mod q with x^p+y^p+z^p=0  <=> no a,b in R with a+b+1=0
    ok2 = not any(((-a-1)%q) in R for a in R)
    n+=1; bad += not (ok and ok2)
print("rechecked",n,"bad",bad)
