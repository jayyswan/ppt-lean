"""Exact arithmetic checks for the five-prime argument. Python 3.9+, no packages."""
from itertools import product
from math import comb, isqrt

F = [-52890, 105780, 52890, -6880, -215, 1]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def eisenstein(a, p):
    return a[-1] == 1 and all(x % p == 0 for x in a[:-1]) and a[0] % (p*p) != 0


def lift_factor(left, right, p):
    """Find the unique monic factors modulo p^2 lifting two specified factors."""
    hits = []
    for digits in product(range(p), repeat=5):
        k = len(left) - 1
        a = [x+p*d for x, d in zip(left, digits[:k])] + [1]
        b = [x+p*d for x, d in zip(right, digits[k:])] + [1]
        if all((x-y) % (p*p) == 0 for x, y in zip(mul(a, b), F)):
            hits.append((a, b))
    assert len(hits) == 1
    return hits[0]


def v2(a):
    return (a & -a).bit_length() - 1


def check_quaternion():
    """Check the order-eight inverse images in SL(2,5) and their orbits."""
    def times(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return tuple(n % 5 for n in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))

    def neg(x):
        return tuple(-n % 5 for n in x)

    one = (1, 0, 0, 1)
    group = {m for m in product(range(5), repeat=4) if (m[0]*m[3]-m[1]*m[2]) % 5 == 1}
    assert len(group) == 120
    assert {x for x in group if times(x, x) == one} == {one, neg(one)}
    lifts = {x for x in group if times(x, x) == neg(one)}
    subgroups = set()
    for x, y in product(lifts, repeat=2):
        if times(x, y) == neg(times(y, x)):
            s = {one, x, y, times(x, y)}
            subgroups.add(frozenset(s | {neg(z) for z in s}))
    assert len(subgroups) == 5
    for s in subgroups:
        assert len(s) == 8 and all(times(x, y) in s for x, y in product(s, repeat=2))
        for i, j in product(range(5), repeat=2):
            if i or j:
                assert len({((a*i+b*j) % 5, (c*i+d*j) % 5) for a, b, c, d in s}) == 8
    print("Verified five quaternion subgroups, all free on the 24 nonzero vectors.")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    for p in [2, 3, 5, 41, 43]:
        assert all(p % d for d in range(2, isqrt(p)+1))
    signs = [sum(a*x**i for i, a in enumerate(F)) for x in [-110, -10, 0, 1, 30, 300]]
    assert all(x*y < 0 for x, y in zip(signs, signs[1:]))
    print("Alternating values:", signs)
    a2, b2 = lift_factor([0, 0, 0, 0, 1], [1, 1], 2)
    a3, b3 = lift_factor([0, 0, 0, 1], [2, 1, 1], 3)
    for p, a in [(2, a2), (3, a3), (5, F)]:
        assert eisenstein(a, p) and a[1] % (p*p) != 0
    print("Monic factors, constant term first:", (a2, b2), (a3, b3))
    assert [x % 41 for x in F] == [0, 0, 0, 8, 31, 1]
    assert (31**2-4*8) % 41
    assert F[0] % 41**2 and eisenstein(F, 43)
    assert 41 % 3 == 2 and 43 % 5 == 3
    print("Verified the local data at 2, 3, 5, 41, 43.")
    classes = [n for n in range(60) if n*(n-1) % 15 == 0
               and ((n-n%2) % 4 == 0 or (n-n%2) % 6 == 0)]
    assert classes == [0, 1, 6, 16, 21, 25, 30, 31, 36, 40, 45, 55]
    print("Residue classes modulo 60:", classes)
    ns = [n for n in range(10, 36) if n*(n-1) % 15 == 0]
    rs = [r for r in range(10, 36) if r % 3 <= 1 and r % 5 <= 1]
    assert ns == rs == [10, 15, 16, 21, 25, 30, 31]
    print("Initial candidates for n and r:", ns)
    left = []
    for n in ns:
        N = n-n%2
        for r in rs:
            if r > n or (N % 4 == 2 and (N % 3 or r % 12)):
                continue
            if r in (10, 15, 16, 21, 31):  # proved in the note
                continue
            left.append((n, r))
    assert left == [(25, 25)]
    print("After applying the group lemmas:", left)
    # Coefficient valuations in the small-root calculation.
    for j in range(1, 25):
        b = v2(comb(24, j))
        assert b >= max(0, 3-v2(j))
        if j in [1, 2, 4, 8]:
            assert b == 3-v2(j)
    assert {j for j in range(1,25) if 4*v2(comb(24,j))+j == 8} == {4,8}
    assert all(4*v2(comb(24,j))+j >= 8 for j in range(1,25))
    print("Verified the binomial coefficients and the tie at h = 1/4.")
    check_quaternion()


if __name__ == "__main__":
    main()
