/* Fundamental units of Z[a], a^11 = 2, with inverses, as coefficient lists (a^0 .. a^10). */
bnf = bnfinit(x^11 - 2, 1);
print("CERT ", bnfcertify(bnf));
print("INDEX ", bnf.nf.index);
{ for(i = 1, #bnf.fu,
  my(u = lift(bnf.fu[i]), w = lift(1/bnf.fu[i]));
  print("U ", Vecrev(u, 11));
  print("W ", Vecrev(w, 11));
  print("N ", norm(bnf.fu[i]))); }
print("REG ", bnf.reg);
