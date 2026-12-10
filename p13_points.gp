f = 1 - 12*x - 52*x^2*(x-1)*(x^2-x+1);
print("f = ", f, "   irreducible: ", polisirreducible(f), "   disc = ", factor(poldisc(f)));
print("rational points with height <= 10^5: ", hyperellratpoints(f, 100000));
print("genus2red conductor: ", genus2red(f)[1]);
