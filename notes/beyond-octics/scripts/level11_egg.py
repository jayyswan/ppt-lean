"""Level-11 modular equations against the egg and odd-trace tests.

Inputs: level11_inputs.txt from level11_export.gp (PARI polmodular). Each line is
a degree-12 polynomial in x, the level-11 modular polynomial of one invariant
specialized at a rational parameter, or a degree-12 factor of the Legendre-lambda
level-11 relation. Question: does the one-parameter family lie on either
hypersurface of Sextic-interactions.md section 2 / Odd-traces-11-12.md section 1?

A trivial pole gcd modulo p, with the input of degree 12 and squarefree modulo p,
proves that no pole in the algebraic closure (finite, or infinity via a second
chart) gives an egg presentation: a common factor over Q would be primitive and
divide C7, whose leading coefficient survives reduction (pole_gcd asserts degree 70).
"""
from fractions import Fraction
from math import lcm

from flint import nmod_poly
import sympy as s

from odd_traces import forms, macaulay, rref
from sextic_interactions import pole_gcd

PRIMES = (10007, 10009, 20011)
Q_RANK = 1000003


def read_inputs(path="level11_inputs.txt"):
    rows = []
    with open(path) as fh:
        for line in fh:
            tag, y0, coeffs = line.strip().split(";")
            rows.append((tag, y0, [int(c) for c in coeffs.split(",")]))
    return rows


def egg_gcd(coeffs, p, z0=5):
    """Degrees of the pole gcd in the given chart and in a Mobius chart."""
    g = nmod_poly([c % p for c in coeffs], p)
    if g.degree() != 12 or g.gcd(g.derivative()).degree() != 0:
        return None
    # Second chart Y = 1/(X - z0): infinity of X becomes the finite pole Y = 0.
    shifted = g.compose(nmod_poly([z0, 1], p))
    if shifted[0] == 0:
        return None
    rev = nmod_poly([shifted[12-i] for i in range(13)], p)
    return pole_gcd(g, p).degree(), pole_gcd(rev, p).degree()


def odd_rank(coeffs):
    q = Q_RANK
    desc = coeffs[::-1]
    inv = pow(desc[0] % q, -1, q)
    monic = [c*inv % q for c in desc]
    return len(rref(macaulay(forms(monic), 13), q)[1])


def control():
    """The hidden-pole egg example of Sextic-interactions.md section 2.3."""
    x = s.Symbol("x")
    h = 12*s.prod([x-i for i in range(-3, 3)])+x+19
    F = s.Poly(h*h-(x+5)**2*(16-x*x), x)
    f = F.transform(s.Poly(1, x), s.Poly(x-1, x))
    coeffs = [int(c) for c in f.all_coeffs()[::-1]]
    res = egg_gcd(coeffs, PRIMES[0])
    assert res is not None and res[0] >= 1
    print("control: egg input, pole gcd degrees", res, "odd rank", odd_rank(coeffs))
    # Odd traces already zero (support 12,10,8,6,4,3,2,1,0): the identity change works.
    odd = [9, -4, 1, 7, 5, 0, 2, 0, -1, 0, 3, 0, 1]
    rank = odd_rank(odd)
    assert rank == 104
    print("control: odd-trace input, odd rank", rank)


def real_roots(coeffs):
    return int(s.Poly(coeffs[::-1], s.Symbol("x")).count_roots(-s.oo, s.oo))


def main():
    control()
    families = {}
    for tag, y0, coeffs in read_inputs():
        results = [egg_gcd(coeffs, p) for p in PRIMES]
        good = [r for r in results if r is not None]
        assert good, (tag, y0)
        rank = odd_rank(coeffs)
        nreal = real_roots(coeffs)
        egg_free = all(r == (0, 0) for r in good)
        families.setdefault(tag, []).append(egg_free and rank == 105)
        print(f"{tag:7s} y0={y0:5s} real roots {nreal:2d}  pole gcd {good}  odd rank {rank}")
    print()
    for tag, flags in families.items():
        print(tag, "off both hypersurfaces at", sum(flags), "of", len(flags), "specializations")
    assert all(any(flags) for flags in families.values())
    print("No family lies identically on the egg or the odd-trace hypersurface.")


if __name__ == "__main__":
    main()
