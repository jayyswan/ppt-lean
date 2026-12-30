"""Exact proof-step controls for Wall-Helper-Comparison.md, standard library.

Check the necessity of the stabilizer hypothesis on a central extension
and the partition obstruction for an entire reduced parameter line.
"""
from itertools import permutations, product, combinations


def sign(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2


def obstruction(k):
    # Central extension with product z+z'+sign(y) sign(x').
    # Characters nonzero on the central involution cannot kill
    # a mixed commutator that equals that involution.
    s = list(permutations(range(k)))
    one = s[0]

    def mul(g, h):
        x, y, z = g
        a, b, c = h
        return (tuple(x[i] for i in a), tuple(y[i] for i in b),
                z ^ c ^ (sign(y) & sign(a)))

    A = [(x, one, 0) for x in s]
    B = [(one, y, 0) for y in s]
    for a, b in product(A, B):
        left, right = mul(a, b), mul(b, a)
        assert left[:2] == right[:2]
        assert left[2] ^ right[2] == sign(a[0])*sign(b[1])
    assert any(mul(a, b) != mul(b, a) for a, b in product(A, B))
    has_obstruction = any(mul(a, b) != mul(b, a)
                          for a, b in product(A, B) if a[0][0] == 0)
    assert has_obstruction == (k >= 3)
    if k == 2:
        # The central coordinate is a character on both stabilizers,
        # agrees on their intersection, but not on the full group.
        elts = list(product(s, s, range(2)))
        for j in (0, 1):
            H = [g for g in elts if g[j][0] == 0]
            assert all(mul(g, h)[2] == g[2] ^ h[2] for g, h in product(H, H))
    print("Mixed commutator seen on a point stabilizer:", k, has_obstruction)


def poly(roots, p):
    f = [1]
    for x in roots:
        f = [(a-b*x) % p for a, b in zip([0]+f, f+[0])]
    return f


def square(a, p):
    out = [0]*(2*len(a)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            out[i+j] = (out[i+j]+x*y) % p
    return out


def monic_sqrt_top(f, p):
    k = len(f)//2
    assert len(f) == 2*k+1 and f[-1] == 1
    r = [0]*k+[1]
    for i in reversed(range(k)):
        r[i] = (f[k+i]-square(r, p)[k+i])*pow(2, -1, p) % p
    return r


def geometric_square(f, p):
    f = f.copy()
    while f and not f[-1]:
        f.pop()
    if not f:
        return True
    if len(f) % 2 == 0:
        return False
    normalized = [c*pow(f[-1], -1, p) % p for c in f]
    return square(monic_sqrt_top(normalized, p), p) == normalized


def partition():
    # A proof control over a finite field, with two equal roots from h^2.
    # The odd number of odd slots distinguishes the two sums over Z.
    # Their difference stays nonzero modulo p by the size bound.
    p = 211
    slots = [0, 1, 1]+list(range(3, 20, 2))
    k = len(slots)//2
    assert k == 6 and sum(slots) < p
    assert all((2*sum(I)-sum(slots)) % p for I in combinations(slots, k))
    f = poly(slots, p)
    r = monic_sqrt_top(f, p)
    for a in range(p):
        R = r.copy()
        R[0] = (R[0]+a*pow(2, -1, p)) % p
        g = [(x-y) % p for x, y in zip(square(R, p), f)]
        assert not any(g[k+1:]) and g[k] == a
        assert not geometric_square(g, p)
    # Drop the partition hypothesis by planting two factors R +/- W.
    R, W = [8, 0, 2, 4, 3, 1, 1], [1, 4, 0, 5, 0, 0, 0]
    f = [(x-y) % p for x, y in zip(square(R, p), square(W, p))]
    assert monic_sqrt_top(f, p)[1:] == R[1:]
    assert geometric_square([(x-y) % p for x, y in zip(square(R, p), f)], p)
    assert geometric_square([2*x % p for x in square(W, p)], p)
    assert pow(2, (p-1)//2, p) == p-1  # a nonsquare leading coefficient
    print("Partition exclusion including a=0, planted square and scalar twist passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    obstruction(2)
    obstruction(3)
    partition()
