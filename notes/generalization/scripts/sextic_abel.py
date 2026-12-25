"""Exact polynomial and genus-two reduction checks for SEXTIC-ABEL.md."""
import sympy as s

x, a, b, t = s.symbols("x a b t")
A = 4096*a**4 - 3840*a**3 + 4000*a**2 - 5250*a - 625
B = (512*a**3 - 400*a**2 + 700*a)/125
h = 1 + x*x
q = s.integrate(h*(a*x**2 + b*x + s.Rational(3, 2) + a/5), x) + b/4
Q = s.integrate(q, x)
f, rem = s.div(q**2+1, h**2, x)
assert rem == 0
R = s.div(Q*h, q, x)[0]


def reduce_coefficient(c):
    num, den = s.cancel(c).as_numer_denom()
    assert b not in den.free_symbols
    r = s.rem(num, b**2-B, b)
    return s.rem(s.expand(r*s.invert(den, A, a)), A, a)


def identity():
    assert s.Poly(A, a).is_irreducible
    assert s.Poly(s.resultant(A, b*b-B, a), b).is_irreducible
    assert s.Poly(A, a).count_roots(1, s.Rational(6, 5)) == 1
    assert A.subs(a, 1) < 0 < A.subs(a, s.Rational(6, 5))
    assert s.discriminant(s.cancel(B/a), a) < 0
    omega = s.Poly(s.expand(h*f - s.diff(R, x)*f - R*s.diff(f, x)/2), x)
    reduced = [reduce_coefficient(omega.nth(j)) for j in range(omega.degree()+1)]
    print("omega coefficients", reduced)
    assert reduced == [512*a**3/1875 - 16*a**2/75 + 23*a/75 - s.Rational(1, 12),
                       4*a*b/75 - b/60, 0, 0, 0]
    remainder = s.rem(Q*h, q, x)
    assert s.cancel(7680*a**3*remainder.coeff(x, 4)) == (
        256*a**4+2880*a**3-320*a**2*b**2-800*a**2+900*a*b**2-125*b**4)
    assert s.expand(s.cancel(3840*a**3*remainder.coeff(x, 3))
                    - b*(512*a**3-400*a**2+700*a-125*b**2)) == 0
    depressed = s.Poly(q.subs(x, x-b/(4*a)), x)
    assert depressed.nth(4) == 0
    top = s.Poly(reduce_coefficient(depressed.nth(1)*depressed.nth(5)), a)
    bot = s.Poly(reduce_coefficient(depressed.nth(3)**2), a)
    minor = top.nth(0)*bot.nth(1) - top.nth(1)*bot.nth(0)
    print("affine invariant independence minor", minor)
    assert minor != 0


def counts(p, av, bv):
    assert int(A.subs(a, av)) % p == 0
    assert int(((b*b-B)*125).subs({a: av, b: bv})) % p == 0
    def fp(v):
        num, den = v.as_numer_denom()
        return int(num)*pow(int(den), -1, p) % p
    coeff = list(map(fp, s.Poly(f.subs({a: av, b: bv}), x).all_coeffs()))
    poly = s.Poly.from_list(coeff, x, modulus=p)
    assert poly.degree() == 6 and poly.is_sqf
    def leg(u):
        r = pow(u, (p-1)//2, p)
        return -1 if r == p-1 else r
    assert leg(coeff[0]) == 1
    d = next(u for u in range(2, p) if leg(u) == -1)
    # In F_p[sqrt(d)], an element is square iff its norm is square.
    n1 = n2 = 2  # both points at infinity
    for u in range(p):
        for v in range(p):
            m = n = 0
            for c in coeff:
                m, n = (m*u+n*v*d+c) % p, (m*v+n*u) % p
            if v == 0:
                n1 += 1+leg(m)
            n2 += 1+leg(m*m-d*n*n)
    u = p+1-n1
    v = s.Rational(u*u-(p*p+1-n2), 2)
    F = x**4-u*x**3+v*x*x-p*u*x+p*p
    print(p, av, bv, coeff, n1, n2, s.factor(F))
    return F


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    identity()
    assert int(s.diff(A, a).subs(a, 4)) % 53 != 0
    F = counts(53, 4, 26)
    assert F == x**4+x**3-14*x**2+53*x+2809
    assert s.Poly(F, x, modulus=7).is_irreducible
    # Nontrivial ratios of roots cannot be roots of unity. Every
    # irreducible cyclotomic polynomial over Q is monic and integral.
    ratios = s.resultant(F, F.subs(x, x*t), x)
    print("ratio resultant", s.factor(ratios))
    fac = s.factor_list(ratios, t)[1]
    assert (t-1, 4) in fac
    assert all(g == t-1 or abs(s.LC(g, t)) > 1 for g, _ in fac)
