"""Exact checks for Wall-Reciprocal-Sections.md. Python 3.10+ and SymPy."""
from math import comb, isqrt
from itertools import product
from pathlib import Path
import json
from fractions import Fraction as Q
import sympy as sp
from sympy.polys.galoistools import gf_ddf_zassenhaus
from sympy.polys.domains import ZZ

X = sp.Symbol("X")


def norm_polynomial(shifts, weights, constant, diff=None):
    """Clear the full sign product, keeping a weight derivative if requested.

    diff=0 for c, diff=1,...,k for the coefficients of the radicals.
    The dictionary keys are powers of the current constant in the sign product.
    """
    pol = lambda a: sp.Poly(a, X, domain=ZZ)
    terms = list(zip(shifts, weights, strict=True))
    if diff:
        # Move the differentiated weight to the last norm. Keep powers of
        # that weight separate instead of expanding a bivariate product.
        terms.append(terms.pop(diff-1))
    coeff = {1: pol(1)}
    for index, (b, a) in enumerate(terms, 1):
        # Given P(C), write P(C+z) as even(C)+z*odd(C) where z^2=a^2/(X+b).
        # Multiply each part by (X+b)^floor(deg(P)/2) to stay integral.
        n = max(coeff)
        hi = n // 2
        B, A = pol(X+b), pol(a)
        if diff and index == len(terms):
            # P(c+z) = sum T_s z^s. In P(c+z)P(c-z) only even powers
            # survive. Differentiate z^(2h) = a^(2h)/B^h and clear B^n.
            terms_z = [sum((v * (comb(p,s)*constant**(p-s))
                            for p,v in coeff.items() if p >= s), pol(0))
                       for s in range(n+1)]
            result = pol(0)
            for h in range(1,n+1):
                value = sum(((-1)**i * terms_z[i] * terms_z[2*h-i]
                             for i in range(max(0,2*h-n), min(n,2*h)+1)), pol(0))
                result += value * (2*h*a**(2*h-1)) * B**(n-h)
            return result
        acc = [{}, {}]
        for p, value in coeff.items():
            for s in range(p+1):
                row = acc[s % 2]
                term = value * comb(p, s) * A**(s//2*2) * B**(hi-s//2)
                row[p-s] = row.get(p-s, pol(0)) + term
        coeff = {}
        for row, scale in zip(acc, (pol(1), -A**2), strict=True):
            if n == 1:
                scale = B if row is acc[0] else scale
            for i, u in row.items():
                for j, v in row.items():
                    value = u * v * scale
                    if n > 1 and row is acc[1]:
                        value = value.exquo(B)
                    coeff[i+j] = coeff.get(i+j, pol(0)) + value
    if diff == 0:
        return sum((v * (j*constant**(j-1)) for j,v in coeff.items() if j), pol(0))
    return sum((v * constant**j for j,v in coeff.items()), pol(0))


def witness_check(f, shifts, weights, constant, start):
    """Use cross-multiplication in Q[X]/f. Avoid huge inverse coefficients."""
    dc = norm_polynomial(shifts, weights, constant, diff=0)
    residual = constant * dc
    horizontal = sp.Poly(0, X, domain=sp.QQ)
    derivatives = [dc]
    # Called only after the modular irreducibility check. Every nonzero
    # remainder is therefore a unit, including over Q.
    assert not dc.rem(f).is_zero
    for i, (b, a) in enumerate(zip(shifts, weights, strict=True), 1):
        da = norm_polynomial(shifts, weights, constant, diff=i)
        assert not da.rem(f).is_zero
        assert (dc*dc - sp.Poly(X+b, X)*da*da).rem(f).is_zero
        residual += a * da
        horizontal += da.mul_ground(a).set_domain(sp.QQ).mul_ground(1/(b+start))
        derivatives.append(da)
    assert residual.rem(f).is_zero
    # D_x^2=(X-start)*horizontal^2/dc^2. Test nonconstancy by a minor.
    u = (sp.Poly(X-start, X, domain=sp.QQ)*horizontal**2).rem(f)
    v = (dc*dc).rem(f)
    pivot = next(i for i in range(f.degree()) if v.nth(i))
    contrast = next(i for i in range(f.degree())
                    if u.nth(i)*v.nth(pivot) != u.nth(pivot)*v.nth(i))
    return derivatives, [pivot, contrast]


def symmetric_test(f, primes=None):
    """Record Frobenius partitions proving transitivity, primitivity and a swap."""
    certificates = {}
    n = f.degree()
    for p in (sp.primerange(3, 2500) if primes is None else primes):
        assert sp.isprime(p)
        if f.LC() % p == 0:
            continue
        g = sp.Poly(f, X, modulus=p).monic()
        if not g.is_sqf:
            continue
        parts = []
        blocks = gf_ddf_zassenhaus([int(c) % p for c in g.all_coeffs()], p, ZZ)
        for block, degree in blocks:
            parts.extend([degree] * ((len(block)-1)//degree))
        assert sum(parts) == n
        if parts == [n]:
            certificates.setdefault('irreducible', (p, parts))
        if sorted(parts) == [1, n-1]:
            certificates.setdefault('two-transitive', (p, parts))
        if [i for i in parts if i % 2 == 0] == [2]:
            certificates.setdefault('swap', (p, parts))
        if len(certificates) == 3:
            break
    return certificates



def magnitude_bounds(value):
    """Bounds for sqrt(value) using integer arithmetic only."""
    scale = 10**14
    floor_value = isqrt(value.numerator * scale**2 // value.denominator)
    return Q(floor_value, scale), Q(floor_value + 1, scale)


def build(shifts, weights, knots, primes=None):
    k, c = len(shifts), 1
    N = k * 2**(k-1)
    f = norm_polynomial(shifts, weights, c)
    assert f.degree() == N and f.LC() == 1
    assert all(f.eval(-b) != 0 for b in shifts)
    # For each knot check strict dominance against every sign choice.
    assert len(knots) == k + 1 and all(s < t for s, t in zip(knots, knots[1:]))
    for i, x in enumerate(knots):
        bounds = [magnitude_bounds(Q(a*a)/(x+b))
                  for a, b in zip(weights, shifts, strict=True)]
        bounds.append((Q(1), Q(1)))
        assert bounds[i][0] > sum(hi for j, (_, hi) in enumerate(bounds) if j != i)
    start = knots[0]
    branches = []
    for signs in product((-1, 1), repeat=k):
        for i in range(k):
            if signs[i] != (signs[i+1] if i+1 < k else 1):
                branches.append(dict(signs=list(signs), interval=i))
    # Since f is squarefree each crossing produces a different positive root.
    assert len(branches) == N
    cert = symmetric_test(f, primes)
    assert len(cert) == 3 and cert['irreducible'][1] == [N]
    derivs, minor = witness_check(f, shifts, weights, c, start)
    q2 = [b + start for b in shifts]
    # For all t >= 0, the ratio of a summand's first derivative to
    # (1+t^2)^(-3/2) is bounded by a*max(1,q^(-3)).
    guard = 1 + sum(a * max(1, (1/q)**2) for a, q in zip(weights, q2, strict=True))
    guard = guard.numerator // guard.denominator + 1
    assert all(Q(b).denominator == 1 for b in shifts)
    print(f"N={N}, all {len(branches)} real roots isolated by branch. S_{N}: {cert}")
    print(f"  {k} squares and signed equation passed. Horizontal minor {minor}.")
    return dict(degree=N, b=shifts, a=weights, constant=c,
                polynomial_descending=[int(t) for t in f.all_coeffs()],
                weight_derivatives_descending=[[int(t) for t in p.all_coeffs()] for p in derivs],
                derivative_order="c followed by the entries of a",
                frobenius=cert, nonproportional_minor_ascending=minor,
                x_knots=[str(x) for x in knots], shift=str(start),
                q_squared=[str(v) for v in q2], guard_radius=guard,
                crossing_line_y=-c, drawings=branches)


def geometry():
    t, q, l = sp.symbols("t q l", positive=True)
    A, B, a, b = sp.symbols("A B a b")
    x = (A + B*t*t)/(1+t*t)
    assert sp.cancel((1+t*t)*(a*x+b) - ((a*A+b)+(a*B+b)*t*t)) == 0
    normal = sp.Matrix([-t, q])/sp.sqrt(t*t+q*q)
    H = sp.Matrix([t, -q*q])/sp.sqrt(t*t+q*q)
    assert sp.simplify(normal.dot(sp.Matrix([1, t/q]))) == 0
    assert sp.simplify(normal.dot(normal) - 1) == 0
    assert sp.simplify(sp.diag(1,q)*normal + H) == sp.zeros(2,1)
    assert sp.simplify(H.diff(t) - sp.Matrix([1,t])*q*q/(t*t+q*q)**sp.Rational(3,2)) == sp.zeros(2,1)
    assert sp.simplify(-l/q**2 * H[1] - l/sp.sqrt(t*t+q*q)) == 0
    # Tangency of the signed equation and a mixed real/imaginary zero.
    tangent = 3 + 1/sp.sqrt(X+1) - 8/sp.sqrt(X+4)
    assert tangent.subs(X, 0) == tangent.diff(X).subs(X, 0) == 0
    assert tangent.diff(X, 2).subs(X, 0) != 0
    mixed = norm_polynomial([3,1,-2], [1,1,2], 1)
    assert mixed.eval(-2) == mixed.diff().eval(-2) == 0
    assert sp.simplify(1 - 1/sp.sqrt(1) + 1/sp.sqrt(-1) - 2/sp.sqrt(-4)) == 0
    # Independent direct sign product at a nonsingular test point.
    roots = [2,3,5,7]
    a = [2,5,9,14]
    actual = sp.prod(3 + sum(sp.Rational(s*u, r) for s,u,r in zip(e,a,roots))
                     for e in product((-1,1), repeat=4))
    test = norm_polynomial([r*r for r in roots], a, 3)
    assert test.eval(0) == actual * sp.prod(roots)**16
    print("Affine substitution, offset, tangency, mixed root and sign product passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    geometry()
    a = [24, 60, 120]
    small = build([0,1,100], a, [Q(1,100), Q(1), Q(400), Q((2*sum(a))**2)])
    b = [6**(4*i) for i in range(4)]
    a = [6**(4+i) for i in range(4)]
    large = build(b, a, list(map(Q, b))+[Q((2*sum(a))**2)])
    b = [6**(4*i) for i in range(5)]
    a = [6**(5+i) for i in range(5)]
    high = build(b, a, list(map(Q, b))+[Q((2*sum(a))**2)], [1153,53,173])
    data = dict(guide="Wall-Reciprocal-Sections.md, section 5. Interval indices start at 0.",
                examples=[small, large, high])
    output = Path(__file__).with_name("WALL_reciprocal_sections_out.json")
    output.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8", newline="\n")
    assert [len(e["drawings"]) for e in json.loads(
        output.read_text(encoding="utf-8"))["examples"]] == [12,32,80]
    print("All checks passed. Wrote", output.name)
