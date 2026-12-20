"""Exact controls for Wall-Offset-Gonality.md. Run with Python 3 and SymPy.

All tests concern the argument, not number-field searches. Assertions required.
"""
from itertools import product
import sympy as sp

u, z = sp.symbols("u z")


def sylvester(f, g, c):
    """Matrix for a pair of binary c-ics in the affine z chart.

    Keep leading zeros when taking the derivative or reducing a coefficient.
    """
    cols = []
    for h in (f, g):
        a = sp.Poly(h, z)
        for j in range(c):
            cols.append([a.nth(i-j) if i >= j else 0 for i in range(2*c)])
    return sp.Matrix(cols).T


def resultant_controls():
    for c in range(1, 5):
        # All c slots vanish together, with different prescribed orders.
        knots = list(range(c))
        r = sp.prod(z-j for j in knots)
        for i in knots:
            r += u**(2*(i+1)) * sp.prod((z-j)/sp.Integer(i-j) for j in knots if j != i)
        dr = sp.diff(r, u)
        mat = sylvester(r, dr, c)
        for i in knots:
            assert sp.expand(r.subs(z, i)) == u**(2*(i+1))
            row = sp.Matrix([[i**j for j in range(2*c)]]) * mat
            assert all(sp.rem(entry, u**(2*i+1), u) == 0 for entry in row)
        det = sp.Poly(mat.det(method="domain-ge"), u)
        assert not det.is_zero and min(m[0] for m in det.monoms()) == c*c
        # A local change of frame L -> a L changes the section by a^(4c).
        a = 1 + u
        scaled = a**2*r
        ds = sylvester(scaled, sp.diff(scaled, u), c).det(method="domain-ge")
        assert sp.Poly(ds, u) == det * sp.Poly(a**(4*c), u)
        # The two hypotheses on R both matter.
        for bad in ((z+7)*r, (z-u)**2*r):
            badmat = sylvester(bad, sp.diff(bad, u), sp.degree(bad, z))
            assert badmat.det(method="domain-ge") == 0
    print("Sylvester rows, vanishing orders, frame changes and both degeneracies passed.")


def separator_controls():
    # Nonreduced isolated points (0,0,0,0/1) coexist with lines at y=1.
    x, y, t, v = xs = sp.symbols("x y t v")
    ys = sp.symbols("X Y T V")
    polys = sp.Matrix([x**2, y*(y-1), (1-y)*t, v*(v-1)])
    # Mix the equations. The separator must not depend on diagonal form.
    mix = sp.Matrix([[1, 2, 0, 1], [0, 1, -1, 0], [2, 0, 1, 3], [1, 1, 0, 0]])
    assert mix.det() != 0
    eqs = mix*polys
    cols = []
    previous = eqs
    for i in range(4):
        new = previous.subs(xs[i], ys[i])
        cols.append((previous-new).applyfunc(lambda h: sp.cancel(h/(xs[i]-ys[i]))))
        previous = new
    mat = sp.Matrix.hstack(*cols)
    diff = mat*(sp.Matrix(xs)-sp.Matrix(ys)) - eqs + previous
    assert all(sp.expand(f) == 0 for f in diff)
    eps = sp.Symbol("eps")
    for j in (0, 1):
        # The local ring is Q[eps]/eps^2. Evaluation at eps=0 alone fails.
        b = sp.expand(mat.subs(dict(zip(ys, (eps, 0, 0, j)))).det())
        at_p = b.subs(dict(zip(xs, (0, 0, 0, j))))
        assert at_p.subs(eps, 0) == 0 and at_p.coeff(eps, 1) != 0
        sep = sp.expand(b.coeff(eps, 1)/at_p.coeff(eps, 1))
        assert sp.Poly(sep, *xs).total_degree() <= 4
        assert [sep.subs(dict(zip(xs, (0, 0, 0, k)))) for k in (0, 1)] == [1-j, j]
        for k in (0, 1):
            assert sep.subs({x: 0, y: 1, v: k}) == 0
    print("Divided differences and both nonreduced separators with excess lines passed.")


def field_control():
    # E = Q[t]/(t^12-2), irreducible by Eisenstein. Products of monomials
    # have exponents mod 12 up to units. To preserve a monomial subspace,
    # every supporting monomial of a multiplier must preserve the set.
    v = {0, 1, 6, 7}
    w = {(i+j) % 12 for i, j in product(v, repeat=2)}
    h = {i for i in range(12) if {(i+j) % 12 for j in w} <= w}
    assert h == {0, 6} and len(w) < 12
    assert len(w) < 2*len(v)-1
    assert len(w)//len(h) == 2*(len(v)//len(h))-1
    print("Proper intermediate stabilizer and rank comparison passed.")


def quartic_control():
    p, q, r = sp.symbols("p q r")
    f = (u**2-1-2*p*u)**2+4*q**2*u**2
    assert sp.expand(f.subs({p: 0, q: 1})-(u**2+1)**2) == 0
    expected = 4096*q**4*(p**2+(q-1)**2)*(p**2+(q+1)**2)
    assert sp.expand(sp.discriminant(f, u)-expected) == 0
    a, b = (z+r)**2-1, 2*(z+r)
    assert sp.expand(b*sp.diff(a, z)-a*sp.diff(b, z)-2*((z+r)**2+1)) == 0
    print("Quadratic substitution, discriminant and critical pair passed.")


def deletion_control():
    # Use slots independent over Q, deleting one at a time. Recover a
    # projective form up to the common scalar using the surviving evaluations.
    for b in (1, 2, 4):
        slots = sp.symbols(f"z0:{b+2}")
        matrix = sp.Matrix([[a**j for j in range(b+1)] for a in slots])
        for i in range(len(slots)):
            others = [v for j, v in enumerate(slots) if i != j]
            minor = matrix.copy()
            minor.row_del(i)
            vandermonde = sp.prod(x-y for j, x in enumerate(others) for y in others[:j])
            assert sp.expand(minor.det(method="domain-ge")-vandermonde) == 0
        # Evaluate orders for the ratios at a fixed finite simple root 3.
        q = (z-3)*(z**(b-1)+1)
        ratios = [q.subs(z, v)/q.subs(z, slots[-1]) for v in slots[:-1]]
        orders = sp.Matrix([[int(r.subs(v, 3) == 0) for v in slots[:-1]] for r in ratios])
        assert orders == sp.eye(b+1)
        assert all(sp.diff(r, v).subs(v, 3) != 0 for r, v in zip(ratios, slots))
    print("Coordinate deletions and independent simple-root valuations passed.")


def four_slot_control():
    # The finite part of the hyperplane divisor in Theorem 6.2.
    w = sp.symbols("w0:4")
    slots = sp.symbols("z0:4")
    signs = [(1,) + e for e in product((-1, 1), repeat=3)]
    balanced = [e for e in signs if sum(e) == 0]
    assert len(balanced) == 3
    def signed_sum(e, v):
        return sum(i*j for i, j in zip(e, v))
    poly = sp.Poly(sp.prod(signed_sum(e, w) for e in signs), *w)
    assert all(all(d % 2 == 0 for d in powers) for powers in poly.monoms())
    t = sp.Symbol("t")
    reduced = sum(coeff*sp.prod((v-t)**(d//2) for d, v in zip(powers, slots))
                  for powers, coeff in poly.terms())
    affine = sp.Poly(reduced, t)
    assert affine.degree() == 1
    # At infinity each balanced sum contributes its first derivative.
    leading = sp.prod(-signed_sum(e, slots)/2 if sum(e) == 0 else sum(e) for e in signs)
    assert sp.expand(affine.LC()-leading) == 0
    assert all(sp.expand(affine.eval(v)) != 0 for v in slots)
    print("Four-slot plane, three simple infinity signs and linear finite residual passed.")


def ranges():
    # Certificates for all integer m above the indicated starts.
    j = sp.Symbol("j")
    for b, factor, start in [(2, 1, 5), (4, 1, 10), (2, 2, 10)]:
        m = start+j
        max_d = 2*b*(m+3)-1
        bound = m*(m+1)+2
        delta = sp.Poly(bound-(max_d if factor == 1 else 2*(max_d-1)), j)
        assert all(c > 0 for c in delta.all_coeffs())
        print(f"b={b}, m={start}+j, D >= {2*b*(start+2)}, gap {delta.as_expr()}")
    # The preceding blocks cannot use these comparisons uniformly.
    for b, last, factor in [(2, 27, 1), (4, 95, 1), (2, 47, 2)]:
        m = last//(2*b)-2
        assert m*(m+1)+2 <= factor*(last-1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    resultant_controls()
    separator_controls()
    field_control()
    quartic_control()
    deletion_control()
    four_slot_control()
    ranges()
    print("Exact proof controls passed.")
