/* Chabauty + Mordell-Weil sieve for C: Y^2 = h(X), the genus-2 curve of exponent 13.
   Known points: infinity, P+ = (0, 2704), P- = (0, -2704).  D = [P+ - infinity].
   Side track: any mathematics.  Output is DATA. */

f = -52*x^5 + 104*x^4 - 104*x^3 + 52*x^2 - 12*x + 1;
h = 52^4*subst(f, x, -x/52);

/* ---- Cantor arithmetic on Mumford pairs [u, v]; zero = [1, 0] ---- */
cadd(D1, D2, hh) = {
  my(u1 = D1[1], v1 = D1[2], u2 = D2[1], v2 = D2[2], b1, d1, b2, d, s1, s2, s3, u, v);
  b1 = bezout(u1, u2); d1 = b1[3];
  b2 = bezout(d1, v1 + v2); d = b2[3];
  s1 = b2[1]*b1[1]; s2 = b2[1]*b1[2]; s3 = b2[2];
  u = (u1*u2) \ (d^2);
  v = ((s1*u1*v2 + s2*u2*v1 + s3*(v1*v2 + hh)) \ d) % u;
  while(poldegree(u) > 2, u = (hh - v^2) \ u; v = (-v) % u);
  u = u/pollead(u); v = v % u;
  [u, v]
}
cmul(n, D, hh) = {
  my(R = [hh^0, 0*hh], Q = D);
  if(n < 0, n = -n; Q = [D[1], -D[2]]);
  while(n > 0, if(n % 2, R = cadd(R, Q, hh)); Q = cadd(Q, Q, hh); n \= 2);
  R
}
iszero(D) = { poldegree(D[1]) == 0 }

/* ---- reduction data at a good prime q ---- */
redinfo(q) = {
  my(hq = h*Mod(1, q), Dq = [x*Mod(1, q), 2704*Mod(1, q) + 0*x], N, m, fa, B, E);
  N = subst(hyperellcharpoly(hq), x, 1);
  m = N; fa = factor(N);
  for(i = 1, #fa~, while(m % fa[i, 1] == 0 && iszero(cmul(m/fa[i, 1], Dq, hq)), m /= fa[i, 1]));
  B = List(); E = [hq^0, 0*hq];
  for(a = 0, m - 1, if(poldegree(E[1]) <= 1, listput(B, a)); E = cadd(E, Dq, hq));
  [N, m, Vec(B)]
}

print("q, #J(F_q), order m of D mod q, residues a mod m with a*D on the curve");
info = List();
{ forprime(q = 3, 110, if(q != 13,
  my(r = redinfo(q));
  listput(info, [q, r[1], r[2], r[3]]);
  print(q, "  ", factor(r[1])~, "  m = ", r[2], "  B = ", if(#r[3] <= 14, r[3], Str(#r[3], " classes"))))); }

/* ---- D is not divisible by l in J(Q): l-part of the order of D mod q is the whole l-part of #J(F_q) ---- */
print("primes l with a witness q that D is not in l*J(Q):");
{ forprime(l = 2, 60,
  my(w = 0);
  for(i = 1, #info, if(w == 0 && info[i][2] % l == 0 && valuation(info[i][3], l) == valuation(info[i][2], l), w = info[i][1]));
  if(w, print1(" ", l, " (q=", w, ")"))); print(); }

/* ---- Chabauty at p ---- */
chab(p, prec) = {
  my(r = redinfo(p), m = r[2], E, uE, vE, zeta, s, n, NN = 40, a, H, w0, w1, I0, I1, P, J0, J1, k);
  E = cmul(m, [x, 2704 + 0*x], h);
  uE = E[1]; vE = E[2];
  print("p = ", p, ": m = ", m, ", deg u(mD) = ", poldegree(uE), ", valuations of its coefficients: ",
        apply(cf -> valuation(cf, p), Vec(uE)));
  zeta = Mod(x^2, uE)/Mod(vE, uE);
  s = trace(zeta) + O(p^prec); n = norm(zeta) + O(p^prec);
  print("   trace and norm of the parameter z = x^2/y on mD: valuations ", valuation(s, p), ", ", valuation(n, p));
  H = 1 + polcoef(h, 4)*'A + polcoef(h, 3)*'A^2 + polcoef(h, 2)*'A^3 + polcoef(h, 1)*'A^4 + polcoef(h, 0)*'A^5;
  a = 'z^2 + O('z^(NN + 4));
  for(i = 1, NN, a = 'z^2*subst(H, 'A, a));
  w0 = -'z*deriv(a, 'z)/2; w1 = -'z*deriv(a, 'z)/(2*a);
  I0 = intformal(w0, 'z); I1 = intformal(w1, 'z);
  P = vector(NN + 1); P[1] = s; P[2] = s^2 - 2*n;
  for(i = 3, NN + 1, P[i] = s*P[i - 1] - n*P[i - 2]);
  J0 = sum(i = 1, NN, polcoef(I0, i, 'z)*P[i]); J1 = sum(i = 1, NN, polcoef(I1, i, 'z)*P[i]);
  print("   J0 = int over mD of dx/2y:  valuation ", valuation(J0, p), "   J1 = int of x dx/2y: valuation ", valuation(J1, p));
  k = min(valuation(J0, p), valuation(J1, p));
  print("   annihilating differential mod p: (", lift(Mod(J1/p^k, p)), " + ", lift(Mod(-J0/p^k, p)), "*x) dx/2y");
  /* lambda(z) = J1*I0(z) - J0*I1(z) on the disc of infinity, z = p*t */
  my(lam = J1*I0 - J0*I1, vals = vector(9, i, valuation(polcoef(lam, i, 'z)*p^i, p)));
  print("   disc of infinity: valuations of the coefficients of lambda(p*t), t^1..t^9: ", vals);
  my(c1 = polcoef(lam, 1, 'z)*p, c3 = polcoef(lam, 3, 'z)*p^3);
  if(valuation(c1, p) == valuation(c3, p),
    print("   tie between t and t^3: -c1/c3 mod p = ", lift(Mod(-c1/c3, p)), ", kronecker = ", kronecker(lift(Mod(-c1/c3, p)), p)));
  [m, r[3]]
}
c5 = chab(5, 60);
c7 = chab(7, 60);
c11 = chab(11, 60);
