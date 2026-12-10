/* Exponent 11: the hyperelliptic quotient of the Fermat curve.
   x^11 + y^11 = z^11  gives  v^2 = 1 - 4u^11  with u = xy/z^2, v = (x^11 - y^11)/z^11.
   Monic model: Y^2 = X^11 + 2^20  (X = -4u, Y = -1024 v).
   2-descent on its Jacobian over L = Q(a), a^11 = 2; theta = -2a^9 is a root of X^11 + 2^20.
   Side track: any mathematics.  Output is DATA, not a proof. */

h = x^11 + 2^20;
bnf = bnfinit(x^11 - 2, 1);
nf = bnf.nf;
th = Mod(-2*x^9, x^11 - 2);
print("theta is a root of h: ", subst(h, x, th) == 0);
print("signature ", nf.sign, "   field disc ", factor(nf.disc), "   class group ", bnf.cyc);
print("factor degrees of h over Q_2:  ", apply(poldegree, factorpadic(h, 2, 60)[,1]~));
print("factor degrees of h over Q_11: ", apply(poldegree, factorpadic(h, 11, 30)[,1]~));

S = concat(idealprimedec(nf, 2), idealprimedec(nf, 11));
print("primes above 2: ", apply(P -> [P.e, P.f], idealprimedec(nf, 2)), "   above 11: ", apply(P -> [P.e, P.f], idealprimedec(nf, 11)));
toalg(g) = { if(type(g) == "t_MAT", nfbasistoalg(nf, nffactorback(nf, g)), nfbasistoalg(nf, g)) }
su = bnfsunit(bnf, S);
gens = concat([toalg(bnf.tu[2])], concat(apply(toalg, bnf.fu), apply(toalg, su[1])));
ng = #gens;
print("number of generators of L(S,2): ", ng, "   (class number ", bnf.no, ")");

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
localimage(p, D, want) = {
  my(H = List(), r = 0, x0, cl, rr);
  for(k = -8, 24, for(a = -200, 200,
    if(r < want && a != 0 && a % p != 0,
      x0 = a*p^k;
      if(sqp(subst(h, x, x0), p),
        cl = locclass(x0 - th, D);
        listput(H, cl);
        rr = f2rank(Vec(H));
        if(rr > r, r = rr, listpop(H))))));
  print("  p = ", p, ": local image rank found from points of C(Q_p): ", r, " (expected ", want, ")");
  Vec(H)
}

D2 = mkloc(2); D11 = mkloc(11);
print("length of local class vectors: at 2: ", #locclass(th + 3, D2), " (want 2 + 11 = 13),  at 11: ", #locclass(th + 3, D11), " (want 2)");
H2 = localimage(2, D2, 5);
H11 = localimage(11, D11, 0);

G2 = vector(ng, i, locclass(gens[i], D2));
G11 = vector(ng, i, locclass(gens[i], D11));
nrm = vector(ng, i, my(N = nfeltnorm(nf, gens[i])); [N < 0, valuation(N, 2) % 2, valuation(N, 11) % 2]);
inspan(v, H) = { if(#H == 0, return(vecmax(v) == 0)); f2rank(concat(H, [v])) == f2rank(H) }
xorsum(V, e) = { my(s = vector(#V[1])); for(i = 1, #V, if(e[i], s = (s + V[i]) % 2)); s }

sel = List(); cntnorm = 0; cnt11 = 0;
{ for(m = 0, 2^ng - 1,
  my(e = binary(m), ee);
  ee = concat(vector(ng - #e), e);
  if(vecmax(xorsum(nrm, ee)) == 0,
    cntnorm++;
    if(inspan(xorsum(G11, ee), H11),
      cnt11++;
      if(inspan(xorsum(G2, ee), H2), listput(sel, ee))))); }
print("elements with square norm: ", cntnorm, ";  also locally in the image at 11: ", cnt11, ";  also at 2: ", #sel);
print("Selmer dimension at most ", logint(#sel, 2));
if(#sel > 1, print("nontrivial survivors: ", Vec(sel)));

g0 = 0;
{ forprime(l = 3, 50, if(l != 11,
  my(n = subst(hyperellcharpoly(Mod(1, l)*h), x, 1));
  g0 = gcd(g0, n);
  print("  #J(F_", l, ") = ", n, "   running gcd ", g0))); }
print("bnfcertify: ", bnfcertify(bnf));
