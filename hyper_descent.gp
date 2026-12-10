/* 2-descent on the hyperelliptic quotient of the Fermat curve of prime exponent pp.
   Usage: gp -q pp_NN.gp hyper_descent.gp   (the first file sets pp).
   x^p + y^p = z^p gives v^2 = 1 - 4u^p, u = xy/z^2, v = (x^p - y^p)/z^p.
   Monic model C: Y^2 = h(X) = X^p + 2^(2(p-1)), X = -4u, Y = (-4)^((p-1)/2) v.
   L = Q(a), a^p = 2; theta = -2a^(p-2) is a root of h.  No roots of unity are used.
   D = (0, 2^(p-1)) - infinity has order p.
   If the 2-Selmer group is trivial and the torsion has order p, then J(Q) = <D>, and the only
   multiples of D of the form P - infinity are 0, D, -D (Mumford pairs (x^k, +-2^(p-1))).
   Side track: any mathematics.  Output is DATA, not a proof. */

g = (pp - 1)/2;
h = x^pp + 2^(2*(pp - 1));
bnf = bnfinit(x^pp - 2, 1);
nf = bnf.nf;
th = Mod(-2*x^(pp - 2), x^pp - 2);
print("p = ", pp, ", genus ", g, ";  theta is a root of h: ", subst(h, x, th) == 0);
print("signature ", nf.sign, "   class group ", bnf.cyc);
nf2 = #factorpadic(h, 2, 4*pp)[,1]; nfp = #factorpadic(h, pp, 30)[,1];
print("number of factors of h over Q_2: ", nf2, ", over Q_p: ", nfp);
want2 = nf2 - 1 + g; wantp = nfp - 1;

S = concat(idealprimedec(nf, 2), idealprimedec(nf, pp));
toalg(e) = { if(type(e) == "t_MAT", nfbasistoalg(nf, nffactorback(nf, e)), nfbasistoalg(nf, e)) }
su = bnfsunit(bnf, S);
gens = concat([toalg(bnf.tu[2])], concat(apply(toalg, bnf.fu), apply(toalg, su[1])));
ng = #gens;
print("generators of L(S,2): ", ng, "   class number ", bnf.no);
if(bnf.no % 2 == 0, print("WARNING: even class number, L(S,2) is larger than the S-units; bound below is NOT valid"));

mkloc(p) = {
  my(prs = idealprimedec(nf, p), out = List(), pr, k, bid, pi0, fa);
  for(i = 1, #prs,
    pr = prs[i];
    k = if(p == 2, 2*(pr.e) + 1, 1);
    bid = idealstar(nf, idealpow(nf, pr, k), 1);
    fa = matrix(#prs, 2, a, b, if(b == 1, prs[a], if(a == i, 1, 0)));
    pi0 = idealappr(nf, fa);
    if(nfeltval(nf, pi0, pr) != 1, error("uniformizer"));
    listput(out, [pr, bid, pi0]));
  Vec(out)
}
loc1(a, dat) = {
  my(pr = dat[1], bid = dat[2], pi0 = dat[3], v, u, lg, cyc, out);
  v = nfeltval(nf, a, pr);
  u = nfeltdiv(nf, a, nfeltpow(nf, pi0, v));
  lg = ideallog(nf, u, bid);
  cyc = bid.cyc;
  out = [v % 2];
  for(j = 1, #cyc, if(cyc[j] % 2 == 0, out = concat(out, [lg[j] % 2])));
  out
}
locclass(a, D) = { my(out = []); for(i = 1, #D, out = concat(out, loc1(a, D[i]))); out }
f2rank(M) = { if(#M == 0, 0, matrank(Mod(matconcat(M~), 2))) }
sqp(r, p) = {
  my(v, u);
  if(r == 0, return(0));
  v = valuation(r, p);
  if(v % 2, return(0));
  u = r/p^v;
  if(p == 2, (numerator(u)*denominator(u)) % 8 == 1, kronecker(numerator(u)*denominator(u), p) == 1)
}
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

D2 = mkloc(2); Dp = mkloc(pp);
H2 = List(); r2 = 0; Hp = List(); rp = 0; overflow = 0;
addclass(cl) = {
  my(rr);
  listput(H2, cl); rr = f2rank(Vec(H2));
  if(rr > r2, r2 = rr, listpop(H2));
  if(r2 > want2, overflow = 1);
}
/* points of C(Q_2) and C(Q_p) */
{ for(k = -8, 2*pp + 2, forstep(a = -199, 199, 2, if(sqp(subst(h, x, a*2^k), 2), addclass(locclass(a*2^k - th, D2))))); }
print("local image at 2 from points: rank ", r2, " of ", want2);
{ for(k = -4, 6, for(a = -60, 60, if(a % pp != 0 && sqp(subst(h, x, a*pp^k), pp),
    my(cl = locclass(a*pp^k - th, Dp), rr); listput(Hp, cl); rr = f2rank(Vec(Hp)); if(rr > rp, rp = rr, listpop(Hp))))); }
print("local image at p from points: rank ", rp, " of ", wantp);
/* divisors of degree 2, 3, 4 over Q_2 */
tryu(u) = {
  my(K, d, U);
  if(!polisirreducible(u) || !sqp(polresultant(u, h), 2), return);
  d = denominator(content(u)); U = d^poldegree(u)*subst(u, x, x/d);
  K = nfinit(U);
  if(!locsq(K, subst(h, x, Mod(x, U)/d), 2), return);
  addclass(locclass((-1)^poldegree(u)*subst(u, x, th), D2));
}
vals = List();
{ for(i = -2, 9, forstep(s = -7, 7, 2, listput(vals, s*2^i))); listput(vals, 0); }
vals = Vec(vals); nv = #vals;
{ for(i = 1, nv, for(j = 1, nv, if(r2 < want2, tryu(x^2 + vals[i]*x + vals[j])))); }
print("after degree 2: rank ", r2);
{ for(i = 1, nv, for(j = 1, nv, for(k = 1, nv, if(r2 < want2 && (i + j + k) % 3 == 0, tryu(x^3 + vals[i]*x^2 + vals[j]*x + vals[k]))))); }
print("after degree 3: rank ", r2);
{ for(n = 1, 60000, if(r2 < want2, tryu(x^4 + vals[random(nv) + 1]*x^3 + vals[random(nv) + 1]*x^2 + vals[random(nv) + 1]*x + vals[random(nv) + 1]))); }
print("after degree 4: rank ", r2);
{ for(n = 1, 60000, if(r2 < want2, tryu(x^5 + vals[random(nv) + 1]*x^4 + vals[random(nv) + 1]*x^3 + vals[random(nv) + 1]*x^2 + vals[random(nv) + 1]*x + vals[random(nv) + 1]))); }
print("after degree 5: rank ", r2, " of ", want2, if(overflow, "  OVERFLOW: BUG", ""));
/* extra consistency: 300 more random divisors must not enlarge the space once it is full */
{ if(r2 == want2, my(r0 = r2); for(n = 1, 300, tryu(x^2 + vals[random(nv) + 1]*x + vals[random(nv) + 1])); print("consistency: 300 further divisors keep the rank at ", r2, if(r2 == r0, " (ok)", " (BUG)"))); }
H2 = Vec(H2); Hp = Vec(Hp);

G2 = vector(ng, i, locclass(gens[i], D2));
Gp = vector(ng, i, locclass(gens[i], Dp));
nrm = vector(ng, i, my(N = nfeltnorm(nf, gens[i])); [N < 0, valuation(N, 2) % 2, valuation(N, pp) % 2]);
inspan(v, H) = { if(#H == 0, return(vecmax(v) == 0)); f2rank(concat(H, [v])) == f2rank(H) }
xorsum(V, e) = { my(s = vector(#V[1])); for(i = 1, #V, if(e[i], s = (s + V[i]) % 2)); s }
sel = List(); cntnorm = 0;
{ for(m = 0, 2^ng - 1,
  my(e = binary(m), ee);
  ee = concat(vector(ng - #e), e);
  if(vecmax(xorsum(nrm, ee)) == 0,
    cntnorm++;
    if(inspan(xorsum(Gp, ee), Hp) && inspan(xorsum(G2, ee), H2), listput(sel, ee)))); }
valid = (r2 == want2 && rp == wantp && bnf.no % 2);
print("square-norm classes: ", cntnorm, ";  Selmer group: ", #sel, " element(s), dimension ", logint(#sel, 2), if(valid, "  (VALID BOUND)", "  (NOT A VALID BOUND)"));

g0 = 0;
{ forprime(l = 3, 60, if(l != pp, g0 = gcd(g0, subst(hyperellcharpoly(Mod(1, l)*h), x, 1)))); }
print("gcd of #J(F_l), l < 60 good: ", g0);
print("RESULT p = ", pp, ": ", if(#sel == 1 && g0 == pp && valid, "rank 0, J(Q) = Z/p generated by D; only the three trivial points", "inconclusive"));
print("bnfcertify: ", bnfcertify(bnf));
