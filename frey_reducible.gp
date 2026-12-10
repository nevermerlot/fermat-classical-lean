/* Reducible case of the Frey route at p = 11.  Side track: any mathematics.
   If the mod-11 representation of the Frey curve is reducible, the curve has a rational
   11-isogeny and all three points of order 2 rational.
   X_0(11) is the elliptic curve [0,-1,1,-10,-20].  Check its rank and torsion, then check
   the three non-cuspidal j-invariants (taken from the literature, from memory):
   -11^2, -2^15, -11*131^3.  */

E0 = ellinit([0,-1,1,-10,-20]);
print("X_0(11): conductor ", ellglobalred(E0)[1], ", torsion ", elltors(E0)[2], ", rank bounds ", ellrank(E0)[1..2]);

chk(j) = {
  my(E, iso, f, degs);
  E = ellinit(ellfromj(j));
  iso = ellisomat(E);
  degs = iso[2][1,];
  f = elldivpol(E, 2);
  print("j = ", j, "  isogeny degrees from this curve: ", degs,
        "  2-division polynomial factors by degree: ", apply(poldegree, factor(f)[,1]~));
}

chk(-11^2);
chk(-2^15);
chk(-11*131^3);
