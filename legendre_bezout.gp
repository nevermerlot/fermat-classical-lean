/* For n = 2k, k in {1,2,4,5,7,8}: integer polynomials A, B with
     A(x)*(x^n - 1) + B(x)*((x+1)^n - 1) = R,   R = resultant = Wendt's number W(n),
   and the prime factorisations of R and of n^n - 1.  Input for gen_legendre_clean.py.
   Side-track tool: Lean re-checks every identity. */
{
forstep(i = 1, 6, 1,
  my(k = [1, 2, 4, 5, 7, 8][i], n = 2*k, f = x^n - 1, g = (x + 1)^n - 1, R, bz, A, B);
  R = polresultant(f, g);
  bz = bezout(f, g);
  A = bz[1]*R/bz[3]; B = bz[2]*R/bz[3];
  if(A*f + B*g != R, error("bezout"));
  if(denominator(content(A)) != 1 || denominator(content(B)) != 1, error("not integral"));
  print("K ", k);
  print("R ", R);
  print("A ", Vecrev(A));
  print("B ", Vecrev(B));
  print("FR ", factor(abs(R))~);
  print("FN ", factor(n^n - 1)~));
}
