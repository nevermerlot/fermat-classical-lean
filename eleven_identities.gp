/* Generates and checks the polynomial identities used in lean/FltLean/Main/Eleven.lean.
   (Test / generator; the identities are re-proved in Lean by `ring`.) */
x; y; c; d;
cofx = (x^11 + y^11) / (x + y);
/* Gauss: Phi_11(X) = N(X^5 - X^3 + X^2 - X - 1, X^4 + X),  N(a,b) = a^2 + a b + 3 b^2 */
N(a, b) = a^2 + a*b + 3*b^2;
A0 = X^5 - X^3 + X^2 - X - 1; B0 = X^4 + X;
if(N(A0, B0) != polcyclo(11, X), error("Gauss"));
/* homogenise for (x^11 + y^11)/(x + y) = y^10 * Phi_11(-x/y) */
A = -y^5 * subst(A0, X, -x/y); B = y^5 * subst(B0, X, -x/y) * (-1);
if(N(A, B) != cofx, A = y^5 * subst(A0, X, -x/y); B = y^5 * subst(B0, X, -x/y));
if(N(A, B) != cofx, error("homog"));
print("A = ", A); print("B = ", B);
print("B factored: ", factor(B));
Yh = 2*A + B; print("2A+B = (x+y) * (", Yh / (x + y), ")");
Y1 = Yh / (x + y);
print("Y1 at y=-x: ", subst(Y1, y, -x));
k = polcoef(subst(Y1, y, -x), 4, x);
print("Y1 - k*x^4 = (x+y) * (", (Y1 - k * x^4) / (x + y), ")");
/* remainders of A */
print("A mod x: ", subst(A, x, 0), "   A mod y: ", subst(A, y, 0), "   A at y=x: ", subst(A, y, x));
q2 = x^2 + x*y + y^2; q2m = x^2 - x*y + y^2;
print("A = (x^2+xy+y^2)*(", divrem(A, q2, x)[1], ") + (", divrem(A, q2, x)[2], ")");
print("A = (x^2-xy+y^2)*(", divrem(A, q2m, x)[1], ") + (", divrem(A, q2m, x)[2], ")");
/* the 11th power of the pair (c, d):  w^2 = w - 3 */
pw = lift(Mod(c + d*w, w^2 - w + 3)^11);
P11 = polcoef(pw, 0, w); Q11 = polcoef(pw, 1, w);
print("Q/(11 d) = G = ", Q11 / (11*d));
G = Q11 / (11*d);
print("(G - (2c+d)^10)/11 = K = ", (G - (2*c + d)^10) / 11);
print("4N(c,d) - (2c+d)^2 - 11 d^2 = ", 4*N(c, d) - (2*c + d)^2 - 11*d^2);
print("Q = ", Q11);
quit
