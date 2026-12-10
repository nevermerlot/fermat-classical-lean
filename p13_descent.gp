/* 2-descent on the Jacobian of the genus-2 curve for exponent 13.
   C: w^2 = f(q) = -52q^5 + 104q^4 - 104q^3 + 52q^2 - 12q + 1.
   Monic model: Y^2 = h(X), X = -52 q, Y = 52^2 w.
   Side track: any mathematics.  Output is DATA, not a proof. */

f = -52*x^5 + 104*x^4 - 104*x^3 + 52*x^2 - 12*x + 1;
c = -52;
h = c^4*subst(f, x, x/c);
print("h = ", h);
print("disc h = ", factor(poldisc(h)));
print("h irreducible over Q: ", polisirreducible(h));
print("Galois group of h: ", polgalois(h));

bnf = bnfinit(h, 1);
nf = bnf.nf;
print("signature ", nf.sign, "   field disc ", factor(nf.disc), "   class group ", bnf.cyc);
print("bnfcertify: ", bnfcertify(bnf));
th = Mod(x, h);

print("factor degrees over Q_2:  ", apply(poldegree, factorpadic(h, 2, 30)[,1]~));
print("factor degrees over Q_13: ", apply(poldegree, factorpadic(h, 13, 30)[,1]~));

/* ---------- global candidates: S-units modulo squares ---------- */
S = concat(idealprimedec(nf, 2), idealprimedec(nf, 13));
print("primes above 2: ", apply(P -> [P.e, P.f], idealprimedec(nf, 2)), "   above 13: ", apply(P -> [P.e, P.f], idealprimedec(nf, 13)));
toalg(g) = { if(type(g) == "t_MAT", nfbasistoalg(nf, nffactorback(nf, g)), nfbasistoalg(nf, g)) }
su = bnfsunit(bnf, S);
gens = concat([toalg(bnf.tu[2])], concat(apply(toalg, bnf.fu), apply(toalg, su[1])));
ng = #gens;
print("number of generators of L(S,2): ", ng, "   (class number ", bnf.no, ")");

/* ---------- local classes ---------- */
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
  for(k = -6, 8, for(a = -60, 60,
    if(a % p != 0 || a == 0,
      x0 = a*p^k;
      if(a != 0 && sqp(subst(h, x, x0), p),
        cl = locclass(x0 - th, D);
        listput(H, cl);
        rr = f2rank(Vec(H));
        if(rr > r, r = rr, listpop(H))))));
  print("  p = ", p, ": dimension of local classes space checked on points: image rank ", r, " (expected ", want, ")");
  Vec(H)
}

D2 = mkloc(2); D13 = mkloc(13);
nfac2 = #factorpadic(h, 2, 30)[,1]; nfac13 = #factorpadic(h, 13, 30)[,1];
print("local images from points of C(Q_p):");
H2 = localimage(2, D2, nfac2 - 1 + 2);
H13 = localimage(13, D13, nfac13 - 1);

/* ---------- Selmer group by brute force over F_2^ng ---------- */
G2 = vector(ng, i, locclass(gens[i], D2));
G13 = vector(ng, i, locclass(gens[i], D13));
nrm = vector(ng, i, my(N = nfeltnorm(nf, gens[i])); [N < 0, valuation(N, 2) % 2, valuation(N, 13) % 2]);
real1 = vector(ng, i, my(rt = polroots(h), s = []); for(j = 1, #rt, if(abs(imag(rt[j])) < 1e-20, s = concat(s, [subst(lift(gens[i]), x, real(rt[j])) < 0]))); s);
print("signs at real places of the generators: ", real1);

inspan(v, H) = { my(L = List(H)); if(#H == 0, return(vecmax(v) == 0)); f2rank(concat(H, [v])) == f2rank(H) }
xorsum(V, e) = { my(s = vector(#V[1])); for(i = 1, #V, if(e[i], s = (s + V[i]) % 2)); s }

sel = List(); cntnorm = 0;
{ for(m = 0, 2^ng - 1,
  my(e = binary(m), ee);
  ee = concat(vector(ng - #e), e);
  if(vecmax(xorsum(nrm, ee)) == 0,
    cntnorm++;
    if(inspan(xorsum(G2, ee), H2) && inspan(xorsum(G13, ee), H13) && vecmax(xorsum(real1, ee)) == 0,
      listput(sel, ee)))); }
print("elements with square norm: ", cntnorm, " (dimension ", logint(cntnorm, 2), ")");
print("elements passing the local tests at 2, 13 and infinity: ", #sel, "  -> Selmer dimension at most ", logint(#sel, 2));
if(#sel > 1, print("nontrivial survivors (exponent vectors): ", Vec(sel)));

/* ---------- torsion bound ---------- */
g0 = 0;
{ forprime(l = 3, 60, if(l != 13,
  my(n = subst(hyperellcharpoly(Mod(1, l)*h), x, 1));
  g0 = gcd(g0, n);
  print("  #J(F_", l, ") = ", n, "   running gcd ", g0))); }

/* ---------- consistency checks ---------- */
print("length of local class vectors: at 2: ", #locclass(th + 3, D2), " (want 2 + 5 = 7),  at 13: ", #locclass(th + 3, D13), " (want 2 + 2 = 4)");
{ my(ok = 1, r); for(i = 1, 20, r = Mod(random(50)*x^3 + random(50)*x + 1 + random(50), h); if(vecmax(locclass(r^2, D2)) || vecmax(locclass(r^2, D13)), ok = 0)); print("squares have trivial local class: ", ok); }
print("rank of local classes of the global generators: at 2: ", f2rank(G2), ", at 13: ", f2rank(G13));
{ my(e = [1, 1, 0, 0, 1, 1], d = prod(i = 1, ng, gens[i]^e[i])); print("image of D = (0,2704) - infinity is the survivor: -theta * survivor is a square in L: ", nfeltispower(nf, lift(-th*d), 2)); }
print("-theta itself a square in L: ", nfeltispower(nf, lift(-th), 2));
