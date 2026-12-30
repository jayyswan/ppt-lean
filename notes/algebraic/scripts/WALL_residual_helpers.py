"""Exact truncated-series controls for Wall-Residual-Helpers.md."""
from fractions import Fraction as F
from math import comb


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def divmod_poly(f, g):
    r = f.copy()
    q = [0]*max(0, len(f)-len(g)+1)
    while len(r) >= len(g):
        i = len(r)-len(g)
        q[i] = F(r[-1], g[-1])
        for j, x in enumerate(g):
            r[i+j] -= q[i]*x
        trim(r)
    return q, r


def put(a, deg, x):
    a[deg] = a.get(deg, 0)+x


def product(f, g, n, r):
    # z order < n and perturbation order <= r
    h = {}
    for (i, j), a in f.items():
        for (s, t), b in g.items():
            if i+s < n and j+t <= r:
                put(h, (i+s, j+t), a*b)
    return {ij: x for ij, x in h.items() if x}


def sqrt_series(f, n, r):
    assert f[0, 0] == 1
    one = {(0, 0): F(1)}
    z = f.copy()
    del z[0, 0]
    assert all(i for i, j in z)
    out, term, binom = one.copy(), one, F(1)
    for m in range(1, n):
        term = product(term, z, n, r)
        binom *= (F(3, 2)-m)/m
        for ij, x in term.items():
            put(out, ij, binom*x)
    out = {ij: x for ij, x in out.items() if x}
    assert product(out, out, n, r) == f
    return out


def repeated():
    # L=(T-1)^2(T+2), W has no common factor with L.
    L = mul([1, -2, 1], [2, 1])
    W = [3, 1]+[0]*12+[1]
    G, R = divmod_poly(mul(W, W), L)
    a, b, H, j = len(W)-1, len(L)-1, len(R)-1, 2
    q = (a-H-1-j)//b
    A = a+q*b
    assert (a, b, H, q, A) == (14, 3, 2, 3, 23)
    n, r = 2*a-H, q+1
    g = {(i, 0): x for i, x in enumerate(reversed(G)) if x and i < n}
    next_terms = []
    for slope in range(q+2):
        # Perturb the two roots by (slope*epsilon,epsilon).
        # q+2 directions determine every binary homogeneous part through q+1.
        l = {(0, 0): 1}
        for x, v in ((1, slope), (1, slope), (-2, 1)):
            l = product(l, {(0, 0): 1, (1, 0): -x, (1, 1): -v}, n, r)
        series = sqrt_series(product(g, l, n, r), n, r)
        for _ in range(q):
            series = product(series, l, n, r)
        exact = W
        for _ in range(q):
            exact = mul(exact, L)
        assert [series.get((i, 0), 0) for i in range(A+1)] == exact[::-1]
        for i in range(A+1, A+j+1):
            assert not any(series.get((i, u), 0) for u in range(q+1))
            next_terms.append(series.get((i, q+1), 0))
    assert any(next_terms)
    print("Repeated residual, two equations, exact vanishing order", q+1)


def gap():
    # A linear residual with no gap. G=T^5-1, L=T+x, d=3.
    # W is the polynomial part at infinity. R has degree 2=d-1.
    # Four leading coefficient evaluations plus one extra check.
    for x in (1, 2, 3, 4, 5):
        W = [F(x**3, 16), -F(x*x, 8), F(x, 2), 1]
        G = [-1, 0, 0, 0, 0, 1]
        R = [v-w for v, w in zip(mul(W, W), mul(G, [x, 1]))]
        assert trim(R) == [F(x**6, 256)+x, 1-F(x**5, 64), F(5*x**4, 64)]
    # In (4), ell=1 has q=d-h-2 and A+1=2d-h-1.
    # Check the multiplicity lower bound by the finite length inequality.
    j, m = 2, 4
    for r in (1, 5, 50):
        assert comb(m*r+j-1, j) <= m**j*comb(r+j-1, j)
    print("Linear residual without gap and length checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    repeated()
    gap()
