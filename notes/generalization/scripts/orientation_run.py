"""Run the rational filter and cross-check all ten tests at finite primes.

See ORIENTATION-SEARCH.md §9. Run with Python and SymPy, from any directory.
This program does not search over the axis ratio or over target coordinates.
"""
from itertools import combinations
from sympy import Poly, Rational, legendre, primerange, symbols

from orientation_filter import orientation_graph, x

c = symbols("c")
turns = [(1, 0), (0, 1), (-1, 0), (0, -1)]
labels = ("0", "45", "90", "135", "circle")
# Positive integer multiples of the four Q_i and the circular form.
forms = [4+x**2, 5*(1+x**2)-6*x, 1+4*x**2, 5*(1+x**2)+6*x, 1+x**2]


def critical_square(n):
    derivative = Poly(legendre(n, c).diff(c), c)
    parity = (n-1) % 2
    assert all(j % 2 == parity for (j,) in derivative.monoms())
    expr = sum(a*x**(j//2) for (j,), a in derivative.terms())
    f = Poly(expr, x).clear_denoms(convert=True)[1].primitive()[1]
    assert f.degree() == 11 and f.count_roots(0, 1) == 11
    assert (c**parity*f.monic().as_expr().subs(x, c**2)).expand() == derivative.monic().as_expr()
    return f


def character(h, form, p):
    # Reduce before taking the resultant to keep h the first argument.
    value = Poly(form, x, modulus=p) % h
    if value.is_zero:
        return 0
    norm = int(h.resultant(value)) % p
    return {1: 1, p-1: -1}[pow(norm, (p-1)//2, p)]


def local_test(f, p):
    reduced = Poly(f.as_expr(), x, modulus=p)
    if reduced.degree() != f.degree() or not reduced.is_sqf:
        return None
    factors = [h for h, _ in reduced.factor_list()[1]]
    degrees = [h.degree() for h in factors]
    if len(factors) < 4:
        return None  # at most four possible classes for three factors
    rows = [tuple(character(h, form, p) for h in factors) for form in forms]
    if any(0 in row for row in rows):
        return None
    # Rational scalars give either the all-plus vector or (-1)^degree.
    flip = tuple((-1)**d for d in degrees)
    for i, j in combinations(range(len(rows)), 2):
        chars = tuple(a*b for a, b in zip(rows[i], rows[j]))
        if chars in ((1,)*len(degrees), flip):
            return None
        # Recompute the ten product characters from scratch as a check.
        assert chars == tuple(character(h, forms[i]*forms[j], p) for h in factors)
    return degrees, rows


def run(n):
    f = critical_square(n)
    marks, edges = orientation_graph(f.as_expr(), Rational(1, 2), turns)
    print(f"P{n}: degree {f.degree()}, marks {marks}, edges {edges}", flush=True)
    for p in primerange(7, 2000):
        certificate = local_test(f, p)
        if certificate is not None:
            assert not marks and not edges, "the two tests disagree"
            degrees, rows = certificate
            print(f"  p={p} degrees={degrees}")
            for label, row in zip(labels, rows):
                print(f"  {label:6}", "".join("+" if a == 1 else "-" for a in row))
            print("  all 4 singles and 6 pairs excluded locally")
            return
    print("  no single-prime certificate found below 2000")


if __name__ == "__main__":
    for n in (23, 24):
        run(n)
