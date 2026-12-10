/* Run after p11_descent.gp (same gp session: pass both files on the command line).
   Complete the local image at 2 with divisors P + P' - 2*infinity, P, P' conjugate over a
   quadratic or cubic extension of Q_2: the class of such a divisor is u(theta) (degree 2) or
   -u(theta) (degree 3), u the polynomial whose roots are the x-coordinates. */

locsq(K, a, p) = {
  my(prs = idealprimedec(K, p), pr, v, bid, pi0, fa, u, lg, cyc);
  for(i = 1, #prs,
    pr = prs[i];
    v = nfeltval(K, a, pr);
    if(v % 2, return(0));
    fa = matrix(#prs, 2, s, t, if(t == 1, prs[s], if(s == i, 1, 0)));
    pi0 = idealappr(K, fa);
    u = nfeltdiv(K, a, nfeltpow(K, pi0, v));
    bid = idealstar(K, idealpow(K, pr, 2*(pr.e) + 1), 1);
    lg = ideallog(K, u, bid); cyc = bid.cyc;
    for(j = 1, #cyc, if(cyc[j] % 2 == 0 && lg[j] % 2, return(0))));
  1
}

H2full = List(H2); r2 = f2rank(H2); tried = 0; found = 0;
tryu(u) = {
  my(K, cl, rr);
  if(r2 >= 5 || !polisirreducible(u), return);
  if(!sqp(polresultant(u, h), 2), return);
  tried++;
  my(d = denominator(content(u)), U = d^poldegree(u)*subst(u, x, x/d));
  K = nfinit(U);
  if(!locsq(K, subst(h, x, Mod(x, U)/d), 2), return);
  found++;
  cl = locclass((-1)^poldegree(u)*subst(u, x, th), D2);
  listput(H2full, cl);
  rr = f2rank(Vec(H2full));
  if(rr > r2, r2 = rr; print("   new class from u = ", u, "   rank now ", r2), listpop(H2full));
}
vals = List();
{ for(i = -2, 9, forstep(s = -7, 7, 2, listput(vals, s*2^i))); listput(vals, 0); }
vals = Vec(vals);
{ for(i = 1, #vals, for(j = 1, #vals, tryu(x^2 + vals[i]*x + vals[j]))); }
print("after quadratics: rank ", r2, "  (tested ", tried, ", locally solvable ", found, ")");
{ if(r2 < 5, for(i = 1, #vals, for(j = 1, #vals, for(k = 1, #vals, if(r2 < 5 && (i + j + k) % 3 == 0, tryu(x^3 + vals[i]*x^2 + vals[j]*x + vals[k])))))); }
print("after cubics: rank ", r2, "  (tested ", tried, ", locally solvable ", found, ")");
H2 = Vec(H2full);
print("all classes found lie in a space of dimension ", f2rank(H2), " (the local image has dimension 5)");

sel = List();
{ for(m = 0, 2^ng - 1,
  my(e = binary(m), ee);
  ee = concat(vector(ng - #e), e);
  if(vecmax(xorsum(nrm, ee)) == 0 && inspan(xorsum(G11, ee), H11) && inspan(xorsum(G2, ee), H2), listput(sel, ee))); }
print("Selmer group: ", #sel, " element(s), dimension ", logint(#sel, 2), if(r2 == 5, "  (local image at 2 complete: bound is valid)", "  (LOCAL IMAGE INCOMPLETE: not a valid bound)"));
if(#sel > 1, print("nontrivial survivors: ", Vec(sel)));
