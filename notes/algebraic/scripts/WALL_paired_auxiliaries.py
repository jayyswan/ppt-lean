"""Exact proof-step checks for Wall-Paired-Auxiliaries.md (standard library)."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


def v2(a):
    assert a
    return (a & -a).bit_length() - 1


def check_classes():
    # Q_2-vector space with basis 1, pi, ..., pi^(D-1), pi^D = 2.
    # Use one coordinate per basis element. Each jump has dimension one.
    for d in range(1, 8):
        classes = set()
        for c in product(range(4), repeat=d):
            pivot = next((i for i, a in enumerate(c) if a % 2), None)
            if pivot is None:
                continue
            # Same valuation pivot/d. Difference has valuation >= 1+pivot/d
            # iff coordinates before pivot agree mod 4, the rest mod 2.
            classes.add((pivot, tuple(a % (4 if i < pivot else 2)
                                      for i, a in enumerate(c))))
        assert len(classes) == d * 2 ** (d - 1)
    print("A-C: 7 lattice filtrations attain the class bound")


def check_tree():
    # Work in Q_2(pi), pi^4=2. Valuations below are scaled by 4.
    # Put zeros and poles at different fractional depths above binary paths.
    def value(x):
        return min((4*v2(a)+j for j, a in enumerate(x) if a), default=10**6)

    def mul(x, y):
        c = [0]*4
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[(i+j) % 4] += a*b*(2 if i+j >= 4 else 1)
        return tuple(c)

    def diff(x, y):
        return tuple(a-b for a, b in zip(x, y))

    def offset(y, root):
        return diff((y, 0, 0, 0), root)

    def evaluate(y, roots):
        ans = (1, 0, 0, 0)
        for root in roots:
            ans = mul(ans, offset(y, root))
        return ans

    def tree(points, roots, last=frozenset(), length=0):
        if len(points) <= 1:
            return length
        h = min(v2(y - points[0]) for y in points[1:])
        active = frozenset(j for j, a in enumerate(roots)
                           if value(offset(points[0], a)) > 4*(h-1))
        assert active
        length = length+1 if active == last else 1
        assert length <= 3
        return max(tree([y for y in points if (y >> h) & 1 == bit],
                        roots, active, length) for bit in (0, 1))

    longest = 0
    for m in range(1, 8):
        for level in range(5):
            zeros = [(j, 1 << level, 0, 0) for j in range(m)]
            poles = [(j, 0, 1 << level, 0) for j in range(m)]
            reps = []
            for y in range(128):
                num, den = evaluate(y, zeros), evaluate(y, poles)
                if value(num) != value(den):
                    continue
                if all(value(diff(mul(num, b), mul(den, a))) < value(den)+value(b)+4
                       for _, a, b in reps):
                    reps.append((y, num, den))
            assert len(reps) <= 12*m-2
            longest = max(longest, tree([p[0] for p in reps], zeros+poles))
    # A sharp chain. For f=(Y-pi^6)/(Y-pi^6-pi^7) all four
    # arguments 1, 2, 4, 0 have separated unit values.
    roots = [(0, 0, 2, 0), (0, 0, 2, 2)]
    points = [1, 2, 4, 0]
    for y, z in combinations(points, 2):
        a, b = (offset(y, root) for root in roots)
        c, d = (offset(z, root) for root in roots)
        assert value(a) == value(b) and value(c) == value(d)
        assert value(diff(mul(a, d), mul(b, c))) < value(b)+value(d)+4
    assert tree(points, roots) == 3 and longest <= 3
    print("E: 36 maps over Q_2(2^(1/4)), sharp chain of length 3")


def check_depth():
    # Interpolate binomial(X,j) at five nodes. In the binomial basis
    # every coefficient must meet the loss estimate, including close nodes.
    for nodes in [(0, 1, 2, 3, 4), (0, 7, 32, 64, 71),
                  (13, 13 + 2**12, 13 + 2**20, 13 + 2**24, 13 + 2**30)]:
        for j in range(80):
            values = []
            for u in range(5):
                value = Fraction()
                for a in nodes:
                    term = Fraction(comb(a, j))
                    for b in nodes:
                        if b != a:
                            term *= Fraction(u - b, a - b)
                    value += term
                values.append(value)
            loss = sum(min(4, j >> k) for k in range(1, j.bit_length()))
            while values:
                assert v2(values[0].denominator) <= loss
                values = [y - x for x, y in zip(values, values[1:])]
    # At beta=1 take S(w)=(w^(2^k)-1)^4. Independently use binomials
    # and the orders of its roots. Include the root at the center.
    for k in range(1, 11):
        m = 1 << k
        delta = Fraction(1, m)

        def gauss(b):
            return 4 * min(v2(comb(m, j)) + j*b for j in range(1, m+1))

        depth = 1 - delta
        for j in range(1, k+1):
            count = 1 << (j-1)
            depth += count * (Fraction(1, count) - delta)
        assert gauss(1) - gauss(delta) == 4 * depth == 4 * k
    print("A-C: 240 interpolations and 10 exact sums of truncated distances")


def check_binary():
    # At a translated nonzero root even arbitrary cancellation is allowed.
    # Check that every forbidden column is in the span of earlier ones.
    tested = 0
    for s in range(2, 6):
        for exponents in combinations(range(16), s):
            permitted = {v2(i-j) for i, j in combinations(exponents, 2)}
            assert len(permitted) < s
            basis = {}
            for j in range(max(exponents) + 1):
                col = sum((comb(i, j) % 2) << k for k, i in enumerate(exponents))
                if insert_binary(basis, col):
                    assert all(j >> k & 1 == 0 or k in permitted for k in range(4))
            assert len(basis) == s
            tested += 1
    for j in range(12):
        n = (2**17 - 1) << j
        assert min(w.bit_count() for w in range(2*n, 2**(18+j) - 1)) == 17
    for m in range(2, 35):
        costs = []
        for h in range(1, m+1):
            remaining = 2 * (2**m - 1)
            cost = 0
            for coin in (2**(h+1), 2**h, 2, 1):
                count, remaining = divmod(remaining, coin)
                cost += count
            assert cost == 2**(m-h) + 2**(h-1) - 1
            costs.append(cost)
        assert (min(costs) > 60) == (m >= 11)
    print(f"§3: {tested} exponent supports, binary gaps and Mersenne costs")


def insert_binary(basis, x):
    while x:
        j = x.bit_length() - 1
        if j not in basis:
            basis[j] = x
            return True
        x ^= basis[j]
    return False


def check_shallow():
    # All eight slope orders, and the iterated squaring formula at the
    # midpoints of every shallow linearity interval for these h.
    for h in range(2, 24):
        for k in range(2, h+1):
            lower = Fraction(1, 2**k) if k < h else 0
            upper = Fraction(1, 2**(k-1))
            delta = (lower + upper)/2
            dist = delta
            for _ in range(h):
                assert dist != 1
                dist = min(2*dist, 1+dist)
            assert dist == min(2**j*delta + h-j for j in range(h+1))
            assert dist == 2**k*delta + h-k
            slopes = [i + j*2**k for j in range(3) for i in range(3) if i+j]
            assert all(x < y for x, y in zip(slopes, slopes[1:]))
    print("§4: shallow distances and strict slope orders through h=23")


def check_lifts():
    n = 27
    # Carryless arithmetic mod 1 + T^n + T^(2n). T has order 3n.
    modulus = 1 | (1 << n) | (1 << (2*n))

    def mul(x, y):
        ans = 0
        while y:
            if y & 1:
                ans ^= x
            y >>= 1
            x <<= 1
            if x >> (2*n):
                x ^= modulus
        return ans

    powers = [1]
    for _ in range(3*n):
        powers.append(mul(powers[-1], 2))
    assert powers[-1] == 1 and len(set(powers)) == 3*n
    assert next(k for k in range(1, 2*n+1) if pow(2, k, 3*n) == 1) == 2*n
    labels = set()
    basis = {}
    for j in range(1, 3*n):
        if gcd(j, 3*n) > 1:
            continue
        x = powers[j] ^ powers[-1-j]
        labels.add(x)
        insert_binary(basis, x)
        a, b = 0, x
        for _ in range(1, n):
            a, b = b, mul(b, x) ^ a
        assert b == 1  # C_n(x)+1=0
    assert len(labels) == n and len(basis) == 2*n//3
    assert (3**19).bit_count() == 17
    print(f"§6: {n} labels in F_2^{2*n}, binary rank {len(basis)}, s2(3^19)=17")


def check_quadratic_place():
    # Check §§6-7 endpoint valuations at an auxiliary odd prime.
    for n in range(5, 40):
        ell = 83
        a = ell-1
        c, d = [2], [0, 1]
        for _ in range(1, n):
            e = [0] + d
            for i, b in enumerate(c):
                e[i] -= b
            c, d = d, e
        h = d.copy()
        for i, b in enumerate(c):
            h[i] += a*b
        assert h[-1] == 1 and h[-2] == a
        assert sum(b*2**i for i, b in enumerate(h)) == 2*ell
        deriv = sum(i*b*2**(i-1) for i, b in enumerate(h) if i)
        assert deriv % ell == (2*n-1) % ell != 0
        shift = -2 * pow(deriv, -1, ell) % ell
        x = 2 + ell*shift
        assert sum(b * x**i for i, b in enumerate(h)) % ell**2 == 0
        assert shift != 0 and (2+x) % ell
    print("§7: simple endpoint and nonsquare lift congruences for 35 recurrences")


if __name__ == "__main__":
    check_classes()
    check_tree()
    check_depth()
    check_binary()
    check_shallow()
    check_lifts()
    check_quadratic_place()
