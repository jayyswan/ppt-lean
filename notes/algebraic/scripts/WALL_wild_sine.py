"""Finite proof checks for Wall-Wild-Sine. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

p = 29
B = Q(1, p-1)


def rank_mod(cols):
    pivots = {}
    for col in cols:
        u = list(col)
        for i in range(len(u)):
            a = u[i]
            if a % p:
                if i not in pivots:
                    pivots[i] = [(x*pow(a, -1, p)) % p for x in u]
                    break
                u = [(x-a*y) % p for x, y in zip(u, pivots[i])]
    return len(pivots)


def leading_line():
    # Scale both coordinates by their nonzero leading residues, which
    # only rescales each monomial column. Check every reduced support.
    ij = [v for v in product(range(3), repeat=2) if sum(v)]
    cols = [[pow(a, i+j, p) for a in range(p)] for i, j in ij]
    for mask in range(1, 1 << len(ij)):
        indices = [i for i in range(len(ij)) if mask >> i & 1]
        assert rank_mod([cols[i] for i in indices]) == len({sum(ij[i]) for i in indices})
    assert len(ij)-rank_mod(cols) == 4
    # Corner maximum attained for a formal 2 x 2 bidegree support.
    # Give x^i y^j valuation j^2 + 10*(i+j)*j. Successive differences
    # in j increase strictly and the four breaks are disjoint.
    corners = []
    for level in range(1, 5):
        h = [j*j+10*level*j for i, j in reversed(ij) if i+j == level]
        slopes = [x-y for x, y in zip(h, h[1:])]
        assert all(x > y for x, y in zip(slopes, slopes[1:]))
        corners += slopes
    assert len(set(corners)) == 4
    print("Line tests", mask, "supports, bidegree (2,2) corner maximum", len(corners))


def coordinates():
    d = 3
    cases = 0
    for u, v in product(range(-d, d+1), repeat=2):
        if gcd(u, v) != 1:
            continue
        i, j = next((i, j) for i, j in product(range(-d, d+1), repeat=2)
                    if i*v-j*u == 1)
        for e, f in [(1, 0), (0, 1), (1, 1), (3, -1)]:
            # If c is the p-divisible coordinate and b is a unit, undo
            # the matrix on frequencies and transform a test exponent.
            b, c = 7, 41**17
            m, n = v*b-j*c, -u*b+i*c
            assert (e*v-f*u)*b+(-e*j+f*i)*c == e*m+f*n
        for L in [(v, -u), (-j, i)]:
            powers = [e*L[0]+f*L[1] for e, f in product(range(d+1), repeat=2)]
            assert max(powers)-min(powers) <= 2*d*d
        cases += 1
    print("Unimodular coordinate changes", cases)


def psi(x, q):
    return min(p**j*x+q-j for j in range(q+1))


def inverse(y, q):
    return max((y-q+j)/p**j for j in range(q+1))


def radii():
    count = 0
    for q in [1, 3, 31]:
        breaks = [B/p**i for i in range(q)]
        for x in [h*f for h in breaks for f in [Q(1, 2), Q(1), Q(101, 100)]]:
            factored = x+sum(p**j*(p-1)*min(x, h) for j, h in enumerate(breaks))
            assert factored == psi(x, q)
            assert inverse(factored, q) == x
            if x > B:
                continue
            a = psi(x, q)-x
            for delta in [x]+[h for h in breaks if h < x]:
                lower = inverse(delta+a, q)
                assert lower > (1-Q(1, p))*x and lower >= delta
                assert sum(lower <= h < x for h in breaks) <= 1
                count += 1
    print("Nearest root and next radius checks", count)


def digit_sum(j):
    s = 0
    while j:
        j, r = divmod(j, p)
        s += r
    return s


def moments(roots):
    # Monic recurrence, including when a residue occurs many times.
    poly = [1]
    for a in roots:
        poly = [(x-a*y) % p for x, y in zip([0]+poly, poly+[0])]
    s = len(roots)
    powers = [[1]+[0]*(s-1)]
    checks = 0
    for j in range(1, p**3+1):
        x = powers[-1]
        powers.append([(a-x[-1]*b) % p for a, b in zip([0]+x[:-1], poly)])
        a, b = divmod(j, p)
        k = p*digit_sum(a)+b
        assert powers[j] == powers[k]
        if j > (s-1)*p and digit_sum(j) < s-1:
            assert k < j and k <= (s-1)*p and digit_sum(k) == digit_sum(j)
            checks += 1
    print("Moment residues", roots, "last exponent", j, "strict comparisons", checks)


if __name__ == "__main__":
    leading_line()
    coordinates()
    radii()
    for roots in [[0, 0, 0, 1, -1], [0, 1, 1, -1, -1], [4]*7+[11]*4+[26]*2]:
        moments(roots)
