"""Exact checks for Wall-Hidden-Crossings §§2, 4–6. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, lcm, prod


# Low coefficient first. Retain zeros so a column of degree <= D has D+1 rows.
def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def polyprod(factors):
    a = [1]
    for b in factors:
        a = mul(a, b)
    return a


def value(a, x):
    y = 0
    for z in reversed(a):
        y = y*x + z
    return y


def support(a):
    return [i for i, x in enumerate(a) if x]


def four_cycle():
    # X is formal. Character masks record odd powers of the four radicals.
    shifts, weights = [1, 3, 5, 8], [1, -2, 3, 7]
    pol = {0: [1]}
    for e, d in product([1, -1], repeat=2):
        signs = [1, e, 1, d]
        out = {}
        for i, j in product([0, 1], [2, 3]):
            m = 15 ^ (1 << i) ^ (1 << j)
            w = weights[i]*weights[j]*signs[i]*signs[j]
            for mask, a in pol.items():
                term = mul(a, [w*shifts[i]*shifts[j], 2*w])
                for k in range(4):
                    if (mask & m) >> k & 1:
                        term = mul(term, [shifts[k], 1])
                row = out.setdefault(mask ^ m, [])
                row.extend([0]*(len(term)-len(row)))
                for k, x in enumerate(term):
                    row[k] += x
        pol = {m: a for m, a in out.items() if any(a)}
    assert list(pol) == [0] and max(support(pol[0])) == 8
    print("Four-cycle sign product, mask 0 only, degrees", support(pol[0]))


def degree_eleven():
    f = polyprod(([-4*j, 1] for j in range(1, 12)))
    f[0] -= 2
    assert f[-1] == 1 and f[0] % 4 == 2 and all(c % 2 == 0 for c in f[:-1])
    center = -Q(f[-2], 11)
    centered = [sum(c*comb(i, j)*center**(i-j)
                    for i, c in enumerate(f) if i >= j) for j in range(12)]
    assert centered[0] == -2 and not any(centered[2::2])
    G = centered[1::2]
    assert G == polyprod(([-16*j*j, 1] for j in range(1, 6)))
    squared = [-4] + mul(G, G)
    print("Centered degrees", support(centered), "squared degrees", support(squared))
    for j in range(1, 12):
        lo, hi = 4*j-1, 4*j+1
        assert value(f, lo)*value(f, hi) < 0
        if j == 6:
            hi = center - Q(1, 10**12)
        eps = -1 if j <= 6 else 1
        assert value(f, lo)*value(f, hi) < 0
        for T in [lo, hi]:
            u = T-center
            assert eps*u > 0 and value(f, T) == u*value(G, u*u)-2
        L, H = sorted(((lo-center)**2, (hi-center)**2))
        print(f"  j={j:2}, sign {eps:+}, s in ({L}, {H})")


def inertia_check(f, r):
    assert f[0] % r == 0 and f[0] % (r*r) != 0
    assert f[1] % r == 0 and f[2] % r != 0
    assert f[-1] % r == 0 and f[-2] % r != 0  # simple at infinity
    a = [x % r for x in f[2:-1]]
    b = [i*a[i] % r for i in range(1, len(a))]
    while b:
        while len(a) >= len(b):
            c = a[-1]*pow(b[-1], -1, r) % r
            for i, x in enumerate(b):
                a[len(a)-len(b)+i] = (a[len(a)-len(b)+i]-c*x) % r
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    assert len(a) == 1
    print("At", r, "double zero, simple infinity, squarefree remainder")


def planted_input(ell, r=None):
    assert ell > 82 and all(ell % j for j in range(2, ell) if j*j <= ell)
    A, B, C = 1, ell, 0
    if r:
        assert r > 2*ell and all(r % j for j in range(2, r) if j*j <= r)
        A, B, C = r, ell*(r+ell-1), ell*(ell+1)
        assert (B-C)**2 > 8*r*r
    # Expand F independently of the recovery basis, using (-i sqrt(2))^2=-2.
    f0 = [0]*(ell+1)
    for k in range(0, ell+1, 2):
        f0[ell-k] += 2*A*comb(ell, k)*(-2)**(k//2)
        f0[ell-k-1] -= ((B-C)*comb(ell+1, k+1)+2*C*comb(ell, k+1))*(-2)**(k//2)
    assert f0[-1] == 2*A and f0[0] % (ell*ell) != 0
    assert all(x % ell == 0 for x in f0[:-1])
    if r:
        inertia_check(f0, r)
    f, den = [f0[-1]], [1]
    for c in reversed(f0[:-1]):
        den = mul(den, [-2, 1])
        f = [x+c*y for x, y in zip(mul(f, [-1, 2]), den)]
    assert f[-1] and value(f, 2)
    return f


def kernel(cols):
    """Return a primitive vector for a one-dimensional rational kernel."""
    k = len(cols)
    basis = {}
    for row in zip(*cols):
        v = list(row)
        for j in range(k):
            if v[j]:
                if j not in basis:
                    g = gcd(*v)
                    basis[j] = [a//g for a in v]
                    break
                w = basis[j]
                v = [w[j]*a-v[j]*b for a, b in zip(v, w)]
        if len(basis) == k:
            return None
    assert len(basis) == k-1
    a = [Q(1)]*k
    for i in sorted(basis, reverse=True):
        v = basis[i]
        a[i] = -sum(x*y for x, y in zip(v[i+1:], a[i+1:]))/v[i]
    d = lcm(*(c.denominator for c in a))
    return [int(x*d) for x in a]


def recover(f):
    # For this one-factor test D=n+1. No chart, frequency or cofactor supplied.
    D = len(f)
    assert D % 2 == 0 and D-1 > 10+72
    p = D//2
    trials = 0
    for a, k in product([0, -1, 1], [4, 1, 2]):
        # U = 2(T-a)-i sqrt(k), W = U conjugate(U).
        t, W = [-2*a, 2], [4*a*a+k, -8*a, 4]
        re, im, powers = [[1]], [[0]], [[1]]
        for _ in range(D):
            x, y = re[-1], im[-1]
            re.append([b+k*c for b, c in zip(mul(x, t), y+[0])])
            im.append([b-c for b, c in zip(mul(y, t), x+[0])])
            if len(powers) <= p:
                powers.append(mul(powers[-1], W))
        for q in range(1, p):
            trials += 1
            cols = [re[D], im[D], mul(re[2*q], powers[p-q]),
                    mul(im[2*q], powers[p-q]), powers[p], f+[0], [0]+f]
            v = kernel(cols)
            if v is None or not any(v[:2]):
                continue
            h = [-v[5], -v[6]]
            assert h[1] and all(sum(x*y for x, y in zip(v, row)) == 0
                                for row in zip(*cols))
            F = [sum(x*y for x, y in zip(v[:5], row)) for row in zip(*cols[:5])]
            assert mul(h, f) == F
            print("Trials", trials, "poles a, d^2", a, Q(k, 4), "p, q", p, q)
            print("  Re, Im/sqrt(k) weights for both frequencies + constant:", v[:5])
            print("  cofactor", h, "support", [0, p-q, p+q, D] if not v[4]
                  else [0, p-q, p, p+q, D])
            return a, k, p, q, h, v
    raise AssertionError("trial quadratics exhausted")


def inverse_check(f, recovered):
    a, k, p, q, h, weights = recovered
    assert (a, k, p, q) == (1, 2, 42, 41) and 2*h[0] == -h[1]
    assert any(weights[2:4]) and not weights[4]
    # Independent check using pairs r+i sqrt(k) w, no trigonometric approximation.
    def times(u, v):
        return u[0]*v[0]-k*u[1]*v[1], u[0]*v[1]+u[1]*v[0]

    def power(z, n):
        w = (1, 0)
        for _ in range(n):
            w = times(w, z)
        return w

    for T in [Q(0), Q(1, 2), Q(1), Q(2), Q(13, 7)]:
        u = 2*(T-a)
        W = u*u+k
        z = ((u*u-k)/W, -2*u/W)
        assert z[0]**2+k*z[1]**2 == 1
        assert a-k*z[1]/(2*(1-z[0])) == T
        vals = (*power(z, p), *power(z, q), 1)
        assert sum(c*y for c, y in zip(weights, vals))*W**p == value(f, T)*value(h, T)

    # A complete rational isolation certificate, using only endpoint signs.
    def sign(poly, x, y):
        acc, den = poly[-1], 1
        for c in reversed(poly[:-1]):
            den *= y
            acc = x*acc + c*den
        return (acc > 0)-(acc < 0)

    for bits in range(7, 16):
        size = 2**bits
        intervals = []
        prev = None
        for x in range(1-size, size):
            y = size-abs(x)
            sf, sh = sign(f, x, y), sign(h, x, y)
            if prev and sf*prev[0] < 0 and sh*prev[1] > 0:
                intervals.append((prev[2], Q(x, y)))
            prev = sf, sh, Q(x, y)
        if len(intervals) == len(f)-1:
            print("  Disjoint sign brackets excluding cofactor:", len(intervals))
            print("  Example bracket", *map(str, intervals[len(f)//2]))
            return
    raise AssertionError("insufficient brackets")


if __name__ == "__main__":
    four_cycle()
    degree_eleven()
    for r in [None, 167]:
        polynomial = planted_input(83, r)
        print("Input degree", len(polynomial)-1, "support size", len(support(polynomial)))
        inverse_check(polynomial, recover(polynomial))
