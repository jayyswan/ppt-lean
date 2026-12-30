"""Produce rational data for infinite towers on a single unsheared graph.

Usage: python notes/generalization/scripts/legendre_zero.py [odd_degree ...]
The prime search is unbounded by design. See LEGENDRE-TREES.md.
"""

import math
import sys
from fractions import Fraction as Q

import mpmath as mp
import sympy as sp
from flint import nmod_poly
from sympy.ntheory.modular import crt


def coefficients(d):
    assert d >= 5 and d % 2
    m = (d-1)//2
    a = [Q(0)]*(d+1)
    for j in range(m):
        i = 2*j+3
        a[i] = Q((-1)**(m-1-j)*math.comb(m-1, j), i)
    w = sp.Symbol("w")
    g = sum(c*w**i for i, c in enumerate(a))
    assert sp.expand(sp.diff(g, w) - w**2*(w*w-1)**(m-1)) == 0
    assert sp.Rational(sum(a)) == (-1)**(m-1)*2**(m-1)*sp.factorial(m-1)/sp.factorial2(d)
    assert sp.diff(sp.legendre(2*m, w), w).subs(w, 0) == 0
    return a


def residue(x, n):
    return x.numerator*pow(x.denominator, -1, n) % n


def choose_place(a, critical, lower):
    p = lower
    while True:
        p = int(sp.nextprime(p))
        poly = nmod_poly([residue(c, p) for c in a], p)
        roots = (poly-poly(critical)).roots()
        simple = sorted(int(r) for r, e in roots if e == 1)
        if simple:
            assert dict((int(r), e) for r, e in roots)[critical] == (
                3 if critical == 0 else (len(a)-2)//2)
            break
    r = simple[0]
    delta = sum(residue(c, p*p)*(pow(r, i, p*p)-critical**i)
                for i, c in enumerate(a)) % (p*p)
    assert delta % p == 0 and poly.derivative()(r)
    h = r+p*((1-delta//p)*pow(int(poly.derivative()(r)), -1, p) % p)
    b = (h-p-residue(sum(a) if critical else Q(0), p*p)) % (p*p)
    return p, h, b


def data(d):
    a = coefficients(d)
    q = int(sp.nextprime(d))
    places = [choose_place(a, 0, q)]
    places.append(choose_place(a, 1, places[0][0]))
    moduli = [p*p for p, _, _ in places]
    M = math.prod(moduli)
    # Representatives with b in [0,1/4), h in (1,2).
    def small_fraction(column, lo, multiple):
        v = int(crt(moduli, [s[column] for s in places])[0])
        den = (4*M+1)*multiple
        num = (v-lo)*den % M
        if column == 1 and num % q == 0:
            num += M
        return lo + Q(num, den)
    b = small_fraction(2, 0, 1)
    h = small_fraction(1, 1, q)
    assert 1 < h < 2 and 0 <= b < Q(1, 4)
    assert b.denominator % q and h.denominator % q == 0 and h.denominator % (q*q)
    for i, (p, _, _) in enumerate(places):
        x = residue(h, p*p)
        g = nmod_poly([residue(c, p*p) for c in a], p*p)
        assert int(g.derivative()(x)) % p != 0
        assert (x-residue(b, p*p)-int(g(i))) % (p*p) == p
        assert (x-residue(b, p*p)-int(g(x))) % (p*p) == 0
    print("[exact] d", d, "q", q, "places (p,h,b) mod p^2", places, "h", h, "b", b)
    return a, h, b


def check_drawing(a, h, b):
    """Invert the polynomial on w>1, independently integrate speed in x."""
    mp.mp.dps = 85
    m = (len(a)-2)//2
    n = 2*m
    def real(x):
        return mp.mpf(x.numerator)/x.denominator
    g = [real(c) for c in reversed(a)]
    x, shift = real(h), real(b)
    previous = None
    for j in range(1, 4):
        target = x-shift
        length = n*(target-real(sum(a)))
        x = mp.findroot(lambda u: mp.polyval(g, u)-target, (1, 3),
                        solver="bisect", maxsteps=290, tol=mp.mpf("1e-70"))
        width = (x*x-1)**m
        measured = mp.quad(lambda u: mp.sqrt(1+u**(mp.mpf(2)/n)), [0, width])
        assert width > 0 and abs(measured-length) < mp.mpf("1e-50")
        assert previous != width
        previous = width
        print("[numerical]", j, "length", mp.nstr(length, 16), "width", mp.nstr(width, 16))


def irreducible(f):
    if f.gcd(f.derivative()).degree():
        return False
    lead, factors = f.factor()
    return len(factors) == 1 and factors[0][1] == 1 and lead*factors[0][0] == f


def check_width(a, h, b):
    """Independent two-mark test by interpolation on the *width*."""
    assert len(a) == 12
    seen = 0
    for p in sp.primerange(127, 20000):
        if h.denominator % p == 0 or b.denominator % p == 0:
            continue
        x = nmod_poly([0, 1], p)
        f = nmod_poly([residue(v, p) for v in a], p)+residue(b, p)
        equation = f(f)-residue(h, p)
        assert equation.degree() == 121
        equation *= pow(int(equation[121]), -1, p)
        if not irreducible(equation):
            continue
        # Characteristic polynomial on the monic degree-121 parameter algebra.
        width = (x*x-1)**5
        charpoly, basis = 0*x, 0*x+1
        for i in range(122):
            value = int(equation.resultant(i-width))
            charpoly += basis*((value-int(charpoly(i)))*pow(int(basis(i)), -1, p) % p)
            basis *= x-i
        assert charpoly.degree() == 121 and charpoly[121] == 1
        assert charpoly(123) == equation.resultant(123-width)
        assert charpoly(width) % equation == 0
        assert irreducible(charpoly)
        print("[exact mod p] degree 121, squarefree irreducible parameter and width",
              p, "trace", -int(charpoly[120]) % p, "constant", int(charpoly[0]))
        seen += 1
        if seen == 2:
            return
    raise AssertionError("two witnesses not found")


if __name__ == "__main__":
    for degree in (list(map(int, sys.argv[1:])) or [5, 9, 11, 47]):
        settings = data(degree)
        check_drawing(*settings)
        if degree == 11:
            check_width(*settings)
