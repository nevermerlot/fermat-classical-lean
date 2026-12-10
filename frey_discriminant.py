"""Frey-curve division field: root discriminant upper bound against Odlyzko lower bounds
at the TRUE degree.  Side track: any mathematics.  Nothing here is a proof.

Setting.  A primitive solution of a^p + b^p = c^p gives E: Y^2 = X(X - a^p)(X + b^p).
K = Q(E[p]).  If the mod-p representation is irreducible its image contains an element of
order p (inertia at 2), hence contains SL2(F_p), hence is GL2(F_p):
    n = [K:Q] = (p^2 - 1)(p^2 - p),  K totally complex.
Root discriminant of K:
    at 2: tame, e = p                     -> 2^(1 - 1/p)
    at p, ordinary or multiplicative      -> p^((p-2)/(p-1) + 2/p)   (worst case)
    at p, good supersingular (tame)       -> p^(1 - 1/(p^2-1))
    Fontaine's general bound              -> p^(1 + 1/(p-1))

Lower bounds (Poitou's form of the explicit formula, r1 = 0, prime-ideal terms dropped):
    (1/n) log d >= gamma + log(8 pi) - I1(F) - (4/n) I2(F)
    I1 = int_0^inf (1 - F(x)) / (2 sinh(x/2)) dx,   I2 = int_0^inf F(x) cosh(x/2) dx
  GRH for zeta_K:   F(x) = g(x/b)
  unconditional:    F(x) = g(x/b) / cosh(x/2)
  g(t) = (1 - t) cos(pi t) + sin(pi t)/pi on [0,1], 0 beyond (Odlyzko's function).
b is optimised numerically for each n.
"""
import math

GAMMA = 0.5772156649015329


def g(t):
    if t >= 1.0:
        return 0.0
    return (1.0 - t) * math.cos(math.pi * t) + math.sin(math.pi * t) / math.pi


def simpson(f, a, b, m=4000):
    if m % 2:
        m += 1
    h = (b - a) / m
    s = f(a) + f(b)
    for i in range(1, m):
        s += f(a + i * h) * (4 if i % 2 else 2)
    return s * h / 3.0


def log_rd_lower(n, b, grh):
    """lower bound for (1/n) log |d_K| with parameter b"""
    if grh:
        def F(x):
            return g(x / b)
    else:
        def F(x):
            return g(x / b) / math.cosh(x / 2.0)

    def i1(x):
        if x < 1e-9:
            return 0.0
        return (1.0 - F(x)) / (2.0 * math.sinh(x / 2.0))

    def i2(x):
        return F(x) * math.cosh(x / 2.0)

    I1 = simpson(i1, 0.0, b)
    if grh:
        I1 += math.log(1.0 / math.tanh(b / 4.0))          # tail: F = 0 beyond b
    else:
        I1 += math.log(1.0 / math.tanh(b / 4.0))          # same tail, F = 0 beyond b
    I2 = simpson(i2, 0.0, b)
    return GAMMA + math.log(8.0 * math.pi) - I1 - 4.0 * I2 / n


def best(n, grh):
    lo, hi = 0.5, 60.0
    phi = (math.sqrt(5) - 1) / 2
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = log_rd_lower(n, c, grh), log_rd_lower(n, d, grh)
    for _ in range(60):
        if fc < fd:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = log_rd_lower(n, d, grh)
        else:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = log_rd_lower(n, c, grh)
    b = (lo + hi) / 2
    return math.exp(log_rd_lower(n, b, grh)), b


def main():
    print("sanity: limits  GRH %.3f   unconditional %.3f" %
          (8 * math.pi * math.exp(GAMMA), 4 * math.pi * math.exp(GAMMA)))
    print("sanity: bounds at a few degrees (compare with Odlyzko's published tables)")
    for n in (10, 20, 50, 100, 1000, 10000, 10 ** 5, 10 ** 6):
        lg, bg = best(n, True)
        lu, bu = best(n, False)
        print("   n = %8d   GRH >= %7.3f (b = %5.2f)   unconditional >= %7.3f (b = %5.2f)"
              % (n, lg, bg, lu, bu))
    print()
    hdr = ("p", "degree n", "U ordinary", "U supersing", "U Fontaine", "L uncond", "L GRH",
           "uncond?", "GRH?")
    print("%3s %10s %11s %12s %11s %9s %8s %8s %6s" % hdr)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        n = (p * p - 1) * (p * p - p)
        two = 2.0 ** (1.0 - 1.0 / p)
        u_ord = two * p ** ((p - 2.0) / (p - 1.0) + 2.0 / p)
        u_ss = two * p ** (1.0 - 1.0 / (p * p - 1.0))
        u_font = two * p ** (1.0 + 1.0 / (p - 1.0))
        lu, _ = best(n, False)
        lg, _ = best(n, True)
        print("%3d %10d %11.3f %12.3f %11.3f %9.3f %8.3f %8s %6s"
              % (p, n, u_ord, u_ss, u_font, lu, lg,
                 "yes" if lu > u_ord else ("ss only" if lu > u_ss else "no"),
                 "yes" if lg > u_ord else ("ss only" if lg > u_ss else "no")))


if __name__ == "__main__":
    main()
