/* Test (not Lean) of claims reported by another model, 2026-12-07.
   For p = 3 mod 4:  4*Phi_p(X) = Y(X)^2 + p*Z(X)^2  (Gauss).
   Claims to test:
   (a) Y(1) = 0 and Y'(1) = +-p;   Z(1) = +-2.
   (b) modulo p, Z(t) = 0  <=>  f(t) = 0 for t != 0, 1, where f(t) = sum_{k=1}^{p-1} k^((p-3)/2) t^k.
   (c) Case I would need f(t) = 0 mod p for a whole orbit {t, 1/t, 1-t, 1/(1-t), t/(t-1), (t-1)/t}
       with t != 0, 1.  For which p is there no such orbit?  (claimed: none for 7, 11, 23; one for 19) */
gauss(p) = {
  my(F = nffactor(nfinit(y^2 + p), polcyclo(p, x))[, 1], A = lift(F[1]), B = lift(F[2]), Y = A + B, Z = (A - B) / y);
  Y = simplify(Y); Z = simplify(Z);
  if(4 * polcyclo(p, x) != Y^2 + p * Z^2, error("identity fails"));
  [Y, Z]
};
{forprime(p = 7, 110, if(p % 4 == 3,
  my(v = gauss(p), Y = v[1], Z = v[2], e = (p - 3) / 2, f = sum(k = 1, p - 1, Mod(k, p)^e * T^k), agree = 1, orbits = 0, zroots = 0);
  for(t = 2, p - 1,
    my(fz = (subst(f, T, Mod(t, p)) == 0), zz = (subst(Z, x, Mod(t, p)) == 0));
    if(fz != zz, agree = 0);
    if(zz, zroots++);
    my(tt = Mod(t, p), orb = [tt, 1/tt, 1 - tt, 1/(1 - tt), tt/(tt - 1), (tt - 1)/tt], all = 1);
    for(i = 1, 6, if(subst(f, T, orb[i]) != 0, all = 0));
    if(all, orbits++));
  print("p=", p, "  Y(1)=", subst(Y, x, 1), "  Y'(1)=", subst(deriv(Y, x), x, 1), "  Z(1)=", subst(Z, x, 1),
        "  Z=0 <=> f=0 mod p: ", agree, "  roots of Z mod p (t != 0,1): ", zroots, "  t with whole orbit vanishing: ", orbits,
        if(orbits == 0, "  => Case I impossible by this test", ""))))}
quit
