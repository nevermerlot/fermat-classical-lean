/* Evidence for H3' (TEST, not Lean; any mathematics allowed in tests).
   Independent re-derivation of the least Sophie Germain auxiliary prime q = 2kp+1
   for every odd prime p < 20,000,000, by a different criterion from germain.py:
   (i)  no two consecutive nonzero p-th power residues mod q
        <=>  q does not divide Res(X^m - 1, (X+1)^m - 1), m = 2k   (Wendt);
   (ii) p is not a p-th power residue mod q  <=>  m^m != 1 mod q   (since m*p = -1 mod q).
   Primality of q by PARI's isprime (proven below 2^64). */
{
N = 20000000; cnt = 0; fails = 0; mx = 0; mxp = 0; sk = 0; chk = 0; M = 2^61 - 1;
cH = 0; mH = 0; mHp = 0;
forprime(p = 3, N,
  k = 0; found = 0;
  while(!found && k < 3000,
    k++;
    q = 2*k*p + 1;
    if(isprime(q),
      m = 2*k;
      if(Mod(m, q)^m != 1,
        r = polresultant(Mod(1, q)*(x^m - 1), Mod(1, q)*((x + 1)^m - 1));
        if(r != 0, found = 1))));
  if(found,
    cnt++; sk += k; chk = (chk + k*p) % M;
    if(k > mx, mx = k; mxp = p);
    if(p >= 4000000 && p < 17320512, cH++; if(k > mH, mH = k; mHp = p)),
    fails++; print("FAIL ", p)));
print("odd primes below ", N, " with an auxiliary prime: ", cnt, "  failures: ", fails);
print("max least k: ", mx, " at p = ", mxp, "  sum of k: ", sk, "  checksum sum(k*p) mod 2^61-1: ", chk);
print("H3' range [4000000, 17320512): primes ", cH, "  max least k: ", mH, " at p = ", mHp);
}
