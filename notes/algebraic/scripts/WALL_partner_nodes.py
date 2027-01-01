"""Exact mixed-slope nodes in Wall-Partner-Nodes.md. Python 3, standard library."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def solve(cols, y):
    n = len(y)
    assert len(cols) == n and all(len(col) == n for col in cols)
    rows = [list(map(F, row)) for row in zip(*cols, y)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[k], rows[i] = rows[i], rows[k]
        rows[i] = scale(1 / rows[i][i], rows[i])
        for j in range(n):
            if i != j:
                rows[j] = add(rows[j], scale(-rows[j][i], rows[i]))
    return tuple(row[-1] for row in rows)


def interpolate(xs, ys, target_x, target_y):
    """Two simultaneous coordinate conditions and all axis tests."""
    co = solve([x + y for x, y in zip(xs, ys)], target_x + target_y)
    full = (1 << len(co)) - 1
    for cols, target in [(xs, target_x), (ys, target_y)]:
        for mask in range(1, full + 1):
            z = tuple(sum(c * a for i, (c, a) in enumerate(zip(co, row)) if mask >> i & 1)
                      for row in zip(*cols))
            assert any(z)
            if mask == full:
                assert z == target
    print("Both coordinates exact. Nonempty subsets with both coordinates nonzero:", full)
    return co


def root_count(bs, squares, linear=lambda t: (t, 1), count=2):
    """Certify deg gcd(H,H') <= 2 over Q(sqrt(2)) by good reduction.

    H(z) = product over signs of B + A*z + sum eps_j sqrt(squares_j*(z^2+b_j)).
    Evaluate at n+1 points using the quadratic extension of F_p, then interpolate.
    """
    n = 1 << len(bs)
    assert len(set(bs)) == len(bs) and min(bs) > 0
    p = 1009
    assert n < p and all(p % i for i in range(2, isqrt(p)+1))

    def red(a):
        return (a.numerator * pow(a.denominator, -1, p)) % p

    sqrts = {x*x % p: x for x in range(p)}
    t = sqrts[2]
    g = next(i for i in range(2, p) if i not in sqrts)
    gi = pow(g, -1, p)

    aa, bb = map(red, linear(t))

    def evaluate(z):
        values = [((bb+aa*z) % p, 0)]
        for b, k in zip(bs, squares):
            d = red(k) * (z*z + red(b)) % p
            u, v = (sqrts[d], 0) if d in sqrts else (0, sqrts[d*gi % p])
            values = [((x + e*u) % p, (y + e*v) % p)
                      for x, y in values for e in (1, -1)]
        a, c = 1, 0
        for x, y in values:
            a, c = (a*x + g*c*y) % p, (c*x + a*y) % p
        assert c == 0
        return a

    vals = [evaluate(z) for z in range(n+1)]
    poly = [0] * (n+1)
    basis = [1]
    for i in range(n+1):
        for j, v in enumerate(basis):
            poly[j] = (poly[j] + vals[0]*v) % p
        vals = [(y-x) % p for x, y in zip(vals, vals[1:])]
        inv = pow(i+1, -1, p)
        basis = [(x-i*y)*inv % p for x, y in zip([0]+basis, basis+[0])]
    assert poly[-1]
    a, b = poly, [i*c % p for i, c in enumerate(poly) if i]
    while b:
        while len(a) >= len(b):
            q = a[-1] * pow(b[-1], -1, p) % p
            for i, v in enumerate(reversed(b)):
                a[-i-1] = (a[-i-1] - q*v) % p
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    print("p, sqrt(2), deg H, deg gcd(H,H'):", p, t, n, len(a)-1)
    assert len(a) == count + 1


def mixed():
    # s=t(1+sqrt(5)), gamma=sqrt(3)(a+q sqrt(5)/a).
    print("v = 5")
    xs, ys, bs = [], [], []
    q = F(2, 3)
    for a in (2, 3, 4, 5):
        u = q/a
        b = 3*(a*a+5*u*u)-12
        assert 6*a*u == 4 and 3*(a*a+5*u*u) == 12+b
        den = a*a-5*u*u
        xs.append(scale(1/den, (a-5*u, a-u)))
        ys.append(scale(b/den, (a, -u)))
        bs.append(b)
    weights = interpolate(xs, ys, (1, 0), (1, 0))
    print("beta:", *bs)
    print("k:", *weights)
    root_count(bs, [3*k*k for k in weights])


# Coordinates in Q[r]/(r^4-2).
ONE, R, T, CUBE = [tuple(int(k == i) for i in range(4)) for k in range(4)]
S = add(ONE, R)


def mul(a, b):
    return tuple(sum((1 if i <= k else 2)*x*b[(k-i) % 4] for i, x in enumerate(a))
                 for k in range(4))


def inverse(a):
    v = solve([mul(a, x) for x in (ONE, R, T, CUBE)], ONE)
    assert mul(a, v) == ONE
    return v


def tangent_point(p, q):
    """Fourth intersection with the plane through q and the tangent at p."""
    def project(v):
        # Quotient by the span of 1 and S^2.
        return (v[1]-2*v[2], v[3])

    u = inverse(p)
    cols = [scale(2, project(mul(z, q))) for z in (p, u)]
    xy, y = solve(cols, scale(-1, project(mul(u, u))))
    assert y
    w = add(add(scale(xy/y, p), scale(y, q)), u)
    denom = lcm(*(x.denominator for x in w))
    v = tuple(int(x * denom) for x in w)
    factor = gcd(*v) * (1 if v[0] > 0 else -1)
    w = tuple(x // factor for x in v)
    assert not any(project(mul(w, w)))
    return w


def quartic():
    print("Four branches, v = sqrt(2)")
    points = [ONE, S, T, mul(T, S)]
    for i, j in [(1, 0), (1, 2), (1, 3), (3, 1), (4, 0), (4, 5), (6, 4), (6, 7),
                 (1, 8), (1, 9), (1, 10), (1, 11)]:
        points.append(tangent_point(points[i], points[j]))
    ws = points[8:]
    es, bs, products = [], [], [1]
    for w in ws:
        sq = mul(w, w)
        e = sq[2]
        b = F(sq[0], e) - 1
        assert sq == scale(e, add(mul(S, S), scale(b, ONE)))
        # 1 < r < 6/5.
        assert sum(x * (1 if x >= 0 else F(6, 5)**i) for i, x in enumerate(w)) > 0
        assert e > 0 and b > 0
        products += [3*e*d for d in products]
        es.append(e)
        bs.append(b)
    assert all(isqrt(g*d)**2 != g*d for d in (2, 3, 6) for g in products)
    print("Products of 3e tested against 2, 3, 6:", len(products))
    xs = [mul(S, inverse(w)) for w in ws]
    ys = [scale(b, inverse(w)) for w, b in zip(ws, bs)]
    weights = interpolate(xs, ys, T, ONE)  # lambda = k*sqrt(3e)
    root_count(bs, [k*k/e for k, e in zip(weights, es)], count=4)

    print("Two branches, v = 5 sqrt(2)")
    # Replace each square class 3e by 15e. Product indices encode subsets.
    enlarged = [g * (5 if i.bit_count() % 2 else 1) for i, g in enumerate(products)]
    assert all(isqrt(g*d)**2 != g*d for d in (2, 3, 5, 6, 10, 15, 30) for g in enlarged)
    print("Products of 15e tested against 2, 3, 5, 6, 10, 15, 30:", len(enlarged))
    a, b1, b2 = 5, 43, 91

    def linear(t):
        return 1+t, F(b1+b2*t, a)

    target_y = scale(F(1, a), add(scale(b1, ONE), scale(b2, T)))
    weights = interpolate(xs, ys, add(ONE, T), target_y)  # lambda = k*sqrt(3e/5)
    for mask in range(1, 256):
        x = tuple(sum(c*v for i, (c, v) in enumerate(zip(weights, row)) if mask >> i & 1)
                  for row in zip(*xs))
        assert x not in (ONE, T)
    print("No partner subset matches either first-term abscissa.")
    root_count(bs, [k*k/e for k, e in zip(weights, es)], linear)
    # Z = 4 V_43 + 8 V_91. Here z is the slope divided by sqrt(5).
    root_count([F(b1, a), F(b2, a)], [F(48, a), F(192, a)], linear, 1)


if __name__ == "__main__":
    mixed()
    quartic()
