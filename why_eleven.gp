\\ Why 3, 4, 7 are easy: the elliptic curves the Fermat curves map onto.  (Test; not Lean.)
\\ Jacobian of a quartic  y^2 = a x^4 + b x^3 + c x^2 + d x + e :  Y^2 = X^3 - 27 I X - 27 J.
jac(a,b,c,d,e) = { my(I = 12*a*e - 3*b*d + c^2, J = 72*a*c*e + 9*b*c*d - 27*a*d^2 - 27*e*b^2 - 2*c^3); ellinit([-27*I, -27*J]) };
show(name, E) = { my(M = ellminimalmodel(E), r = ellrank(M)); print(name, ": conductor ", ellglobalred(M)[1], ", j = ", M.j, ", rank between ", r[1], " and ", r[2], ", torsion ", elltors(M)[2]); };

\\ exponent 3: the Fermat cubic x^3 + y^3 = z^3 is itself the curve Y^2 = X^3 - 432
show("exponent 3, Y^2 = X^3 - 432", ellinit([0, -432]));
\\ exponent 4: Fermat's own descent is on v^2 = u^4 + 1
show("exponent 4, v^2 = u^4 + 1", jac(1, 0, 0, 0, 1));
\\ exponent 7: the quartic of Main/Seven.lean, c^2 = a^4 + 294 a^2 b^2 - 343 b^4
show("exponent 7, c^2 = a^4 + 294 a^2 - 343", jac(1, 0, 294, 0, -343));

\\ the first cusp forms of weight 2: none below level 11
print("dim S_2(Gamma_0(N)) for N = 1..12: ", vector(12, N, mfdim([N, 2], 1)));
quit
