"""Exact tests for LEGENDRE-TREES.md. Run from the repository root."""

import mpmath as mp
import sympy as sp
from flint import nmod_poly
from power_inversion import c, polynomial, reduction, factor_pattern


def shear_data(n):
    h = polynomial(n)
    y = sp.Symbol("y")
    assert h.is_irreducible
    H = sp.Poly.from_list(h.all_coeffs()[::2], y, domain=sp.QQ)
    assert H.as_expr().subs(y, c*c).expand() == h.as_expr()
    b = [sp.S.Zero]*(n+1)
    for j in range(n-1, 0, -1):
        b[j-1] = sp.expand((sp.Integer(j == n-1)-(2*j+3)*c*b[j]-(j+1)*b[j+1])/(j+2))
    b0 = sp.Poly.from_list(sp.Poly(b[0], c).all_coeffs()[::2], y, domain=sp.QQ)
    assert b0.as_expr().subs(y, c*c).expand() == b[0]
    critical = (b0*b0) % H
    return h, H, critical


def modpoly(H, p):
    return nmod_poly([int(a.p)*pow(int(a.q), -1, p) % p
                      for a in reversed(H.all_coeffs())], p)


def check_shears(h, H, critical):
    assert H.count_roots(sp.Rational(1, 100), 1) == 10
    assert H.is_irreducible and critical.degree() == 9
    print("[exact] all 10 shear squares in (1/100,1), critical polynomial degree 9")
    for p, small, large in [
            (83, [1, 1, 1, 7], [1, 1, 1, 1, 2, 7, 7]),
            (97, [1, 2, 7], [2, 4, 14]),
            (139, [10], [20])]:
        assert sp.isprime(p)
        assert factor_pattern(modpoly(H, p)) == small
        assert factor_pattern(modpoly(h, p)) == large
        print("[exact mod p] shear squares and shears", p, small, large)
    p = 3847
    assert sp.isprime(p) and factor_pattern(modpoly(h, p))
    divisor = modpoly(H, p).gcd(modpoly(critical-1, p))
    assert divisor.degree() == 1 and divisor(385) == 0
    norm = H.resultant(critical-1)
    assert norm.p % (p*p) == 4608706 == 1198*p and norm.q % p == 1034
    assert norm.p % 47 and norm.q % 47
    print("[exact] prime 3847, unique critical square 385, norm valuation 1")


def check_denominator(h):
    p = 47
    assert sp.isprime(p)
    d = modpoly(h, p)
    assert d.degree() == 20 and factor_pattern(d) and d(0) and d(1) and d(-1)
    x = nmod_poly([0, 1], p)
    v = (17*x).xgcd(d)[1]
    assert (v*x*17) % d == 1
    b = [x*0]*23
    for j in range(21, 0, -1):
        b[j-1] = (int(j == 21)-(2*j+3)*x*b[j]-(j+1)*b[j+1])*pow(j+2, -1, p) % d
    B = x*0
    for a in reversed(b):
        B = (B*v+a) % d
    test = (((1+2*x*v+v**2) % d)**3*B**2-1) % d
    assert int(d.resultant(test)) == 6
    print("[exact mod p] norm of F_c(1/(17c))-1 at 47 is 6")


def check_fibres(h):
    for p, a, pattern in [
            (227, 151, [46]), (281, 153, [17, 29]),
            (53, 28, [1, 8, 37]), (67, 39, [1, 1, 2, 19, 23])]:
        H = modpoly(h, p)
        assert sp.isprime(p) and factor_pattern(H) and H(a) == 0
        poly = reduction(22, p, a)
        assert factor_pattern(poly) == pattern
        print("[exact mod p] fibre", p, a, pattern)
        if p == 53:
            assert poly(52) == 0 and 17*a*52 % p == 1
        if p == 67:
            for r, u, pat in [(49, 59, [1, 5, 6, 34]),
                              (8, 11, [1, 1, 2, 5, 8, 13, 16])]:
                assert poly(r) == 0 and 17*a*r % p == u
                child = poly-((u-1)*48*pow(47, -1, p) % p)
                assert factor_pattern(child) == pat
                print("[exact mod p] children at 67", u, pat)


def next_shears():
    for n, checks in [
            (23, [(67, [11]), (101, [1, 1, 1, 2, 3, 3]), (97, [2, 2, 7])]),
            (24, [(127, [11]), (79, [2, 9]), (67, [1, 3, 7])])]:
        h = polynomial(n)
        H = sp.Poly.from_list(h.all_coeffs()[::2], c, domain=sp.QQ)
        assert H.as_expr().subs(c, c*c).expand() == h.as_expr()
        assert H.is_irreducible and H.count_roots(0, 1) == 11
        for p, pat in checks:
            assert sp.isprime(p) and factor_pattern(modpoly(H, p)) == pat
            print("[exact mod p] n", n, "squared shear", p, pat)


def check_iterated_drawing(h):
    """Use the affine graph speed first, and only then test (4)."""
    mp.mp.dps = 75
    interval, multiplicity = h.intervals(eps=sp.Rational(1, 10**82))[-1]
    assert multiplicity == 1
    mid = sum(interval)/2
    a = mp.mpf(int(mid.p))/int(mid.q)
    b = [mp.mpf(0)]*23
    for j in range(21, 0, -1):
        b[j-1] = (int(j == 21)-(2*j+3)*a*b[j]-(j+1)*b[j+1])/(j+2)
    D = (1+a)/mp.sqrt(1-a*a)
    def arc(x):
        return mp.quad(lambda u: mp.sqrt((1+a)**2+D**2*(a+mp.root(u, 22))**2), [0, x])
    parent = mp.mpf(1)
    for depth in range(1, 4):
        target = 1+48*(parent-1)/47
        length = 22*D*(mp.sqrt(target)-b[0])
        x = mp.findroot(lambda x: arc(x)-length, (5, 60))
        width = (1+a)*x
        t = mp.root(width/(1+a), 22)
        value = (1+2*a*t+t*t)**3*mp.polyval(b[::-1], t)**2
        assert abs((1+47*(value-1)/48)-parent) < mp.mpf("1e-60")
        parent = 17*a*t
        assert parent > 1
        print("[numerical] mark", depth, "length", mp.nstr(length, 17),
              "width", mp.nstr(width, 17), "x", mp.nstr(parent, 17))


if __name__ == "__main__":
    h, H, critical = shear_data(22)
    check_shears(h, H, critical)
    check_denominator(h)
    check_fibres(h)
    next_shears()
    check_iterated_drawing(h)

