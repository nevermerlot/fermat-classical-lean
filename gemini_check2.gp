/* Test (not Lean) of the second report from another model, 2026-12-07. */
/* (1) Case I for 11 modulo 121: no u, v with 11 not dividing u v, u^11 + v^11 = 1 (mod 121). */
{cnt = 0; for(u = 1, 120, for(v = 1, 120, if(u % 11 && v % 11 && (Mod(u, 121)^11 + Mod(v, 121)^11 == 1), cnt++)));
print("(1) solutions of u^11 + v^11 = 1 mod 121 with 11 not dividing uv: ", cnt);}
/* same test for other primes: for which p < 60 does the mod p^2 test alone settle Case I? */
{forprime(p = 5, 60, my(c = 0); for(u = 2, p - 1, my(v = p + 1 - u); if(Mod(u, p^2)^p + Mod(v, p^2)^p == 1, c++)); print1("p=", p, ":", if(c == 0, "settled", "open"), "  "));
print();}
/* (2) Cauchy-Lame polynomials. */
e1 = x + y + z; e2 = x*y + y*z + z*x; e3 = x*y*z;
P = e1^2 - e2; S = (x + y)*(y + z)*(z + x); Q = e1*e3;
F(p) = (e1^p - (x^p + y^p + z^p)) / (p * S);
print("(2) F5 = P: ", F(5) == P, "   F7 = P^2 + Q: ", F(7) == P^2 + Q, "   F11 = P^4 + 3P^2Q + Q^2 + PS^2: ", F(11) == P^4 + 3*P^2*Q + Q^2 + P*S^2);
print("    Q + e1^2 P + e1 S = e1^4: ", Q + e1^2*P + e1*S == e1^4);
/* (3) Gauss identity in t0 = x + y, w = x y. */
t0 = x + y; w = x*y;
Y = t0*(2*t0^4 - 11*t0^2*w + 11*w^2); Z = w*(x - y)*(t0^2 - w);
print("(3) 4 (x^11+y^11)/(x+y) = Y^2 + 11 Z^2: ", 4*(x^11 + y^11)/(x + y) == Y^2 + 11*Z^2);
/* (4) second entry of the 11th power of (r + s sqrt(-11))/2:  2^10 V = 11 s W(r, s). */
pw = lift(Mod((r + s*T)/2, T^2 + 11)^11);
V = polcoef(pw, 1, T) * 2;
W = r^10 - 165*r^8*s^2 + 462*11*r^6*s^4 - 330*121*r^4*s^6 + 55*1331*r^2*s^8 - 11^4*s^10;
print("(4) 2^10 V = 11 s W: ", 2^10 * V == 11*s*W);
/* (5) genus of F_p / S_3 claimed (p-1)(p-5)/12 */
print("(5) claimed genus of the symmetric quotient: p=5: ", 4*0/12, "  p=7: ", 6*2/12, "  p=11: ", 10*6/12, "  p=13: ", 12*8/12);
quit
