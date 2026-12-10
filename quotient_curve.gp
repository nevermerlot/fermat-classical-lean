/* Quotient of X^k Y + Y^k Z + Z^k X = 0 by the cyclic permutation (k = 3: p = 7; k = 4: p = 13).
   Phi = S + (1/2) delta R, S symmetric, delta = (X-Y)(Y-Z)(Z-X); on the curve 4 S^2 = Disc R^2.
   With e1 = X+Y+Z = 1, q = e2, r = e3.  Side track: any mathematics. */

symexpr(F, deg) = {
  /* write the symmetric form F of degree deg as a polynomial in q = e2, r = e3 at e1 = 1 */
  my(mons = List(), n, M, v, a, b, c, s1, s2, s3, sol);
  for(i = 0, deg\2, for(j = 0, deg\3, if(2*i + 3*j <= deg, listput(mons, [i, j]))));
  n = #mons; M = matrix(n + 4, n); v = vector(n + 4)~;
  for(t = 1, n + 4,
    a = t + 1; b = 2*t + 3; c = 7 - 3*t;
    s1 = a + b + c; s2 = a*b + b*c + c*a; s3 = a*b*c;
    for(jj = 1, n, M[t, jj] = s1^(deg - 2*mons[jj][1] - 3*mons[jj][2]) * s2^mons[jj][1] * s3^mons[jj][2]);
    v[t] = subst(subst(subst(F, 'X, a), 'Y, b), 'Z, c));
  sol = matsolve(M~ * M, M~ * v);
  if(M*sol != v, error("fit failed"));
  sum(jj = 1, n, sol[jj] * 'q^mons[jj][1] * 'r^mons[jj][2])
}

quot(k) = {
  my(Phi, PhiT, del, R, S, Ss, Rs, Disc, eq, Dq);
  Phi = 'X^k*'Y + 'Y^k*'Z + 'Z^k*'X;
  PhiT = 'X^k*'Z + 'Z^k*'Y + 'Y^k*'X;
  del = ('X - 'Y)*('Y - 'Z)*('Z - 'X);
  R = (Phi - PhiT)/del;
  S = (Phi + PhiT)/2;
  Ss = symexpr(S, k + 1); Rs = symexpr(R, k - 2);
  print("k = ", k, "  (p = ", k^2 - k + 1, ")");
  print("  S(1,q,r) = ", Ss);
  print("  R(1,q,r) = ", Rs);
  Disc = 'q^2 - 4*'q^3 - 4*'r + 18*'q*'r - 27*'r^2;
  eq = 4*Ss^2 - Disc*Rs^2;
  print("  curve F(q,r) = ", eq);
  print("  degree in r: ", poldegree(eq, 'r), ", degree in q: ", poldegree(eq, 'q));
  if(poldegree(eq, 'r) == 2,
    Dq = poldisc(eq, 'r);
    print("  discriminant with respect to r: ", Dq);
    print("  factored: ", factor(Dq)));
  eq
}

E7 = quot(3);
E13 = quot(4);
