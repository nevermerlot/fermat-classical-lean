/* Test (not Lean): one modularity statement written in elementary terms.
   Curve of conductor 11:  y^2 + y = x^3 - x^2.   N(l) = number of solutions modulo l.
   Claim (Eichler): for every prime l other than 11,  l - N(l) = coefficient of q^l in
       q * prod_{n>=1} (1 - q^n)^2 (1 - q^(11 n))^2.
   Second check: y^2 = x^3 - x (the curve behind exponent 4); there the count is given by
   writing l = a^2 + b^2 (Gauss), which is elementary to prove. */
B = 400;
f = q * prod(n = 1, B, (1 - q^n + O(q^(B+1)))^2) * prod(n = 1, B \ 11, (1 - q^(11*n) + O(q^(B+1)))^2);
bad = 0; cnt = 0;
forprime(l = 2, B, if(l != 11, my(N = sum(x = 0, l-1, sum(y = 0, l-1, (y^2 + y - x^3 + x^2) % l == 0))); cnt++; if(l - N != polcoef(f, l), bad++)));
print("conductor 11: primes tested ", cnt, ", mismatches ", bad);
bad = 0; cnt = 0;
forprime(l = 3, B, my(N = sum(x = 0, l-1, sum(y = 0, l-1, (y^2 - x^3 + x) % l == 0))); cnt++; if(l % 4 == 3, if(N != l, bad++), my(v = qfbsolve(Qfb(1,0,1), l), a = if(v[1] % 2, v[1], v[2])); if(abs(l - N) != 2*abs(a), bad++)));
print("y^2 = x^3 - x: primes tested ", cnt, ", mismatches with the two-squares rule ", bad);
quit
