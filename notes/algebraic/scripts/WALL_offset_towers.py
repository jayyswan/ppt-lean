"""Exact proof controls for Wall-Offset-Towers.md. Python 3, standard library."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, prod

if not __debug__:
    raise RuntimeError("These checks require assertions.")


def rank_mod_two(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def centralizer(n, symmetric):
    """On the even vectors on n odd letters, use basis e_i+e_last."""
    k = n - 1
    equations = []
    generators = ([(i, i + 1) for i in range(n - 1)] if symmetric
                  else [(0, 1, i) for i in range(2, n)])
    for cycle in generators:
        g = list(range(n))
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            g[a] = b
        col = [((1 << g[i]) ^ (1 << g[k])) & ((1 << k) - 1)
               for i in range(k)]
        for i in range(k):
            for j in range(k):
                # Coefficients of (AM-MA)[i,j] with unknown A.
                row = col[j] << (k * i)
                for t in range(k):
                    if col[t] & (1 << i):
                        row ^= 1 << (k * t + j)
                equations.append(row)
    return k * k - rank_mod_two(equations)


def representative(subset, letters):
    return min(subset, letters ^ subset)


def exchange(subset, letters, new_letters):
    # Choose the even representative on the common odd set.
    if subset & (letters & ~new_letters):
        subset ^= letters
    assert subset & ~new_letters == 0 and subset.bit_count() % 2 == 0
    return representative(subset, new_letters)


def triangle(r):
    universe = (1 << (r + 1)) - 1
    sets = [universe ^ (1 << i) for i in (0, 1, 2, 0)]
    moved = 0
    for i, j in combinations(range(1, r + 1), 2):
        original = (1 << i) | (1 << j)
        v = representative(original, sets[0])
        for a, b in zip(sets, sets[1:]):
            v = exchange(v, a, b)
        expected = original ^ (6 if (original & 6) in (2, 4) else 0)
        assert v == representative(expected, sets[0])
        moved += (v != representative(original, sets[0]))
    assert moved == 2 * (r - 2)


def check_neighbor_move(r, common):
    # Swap an intersection letter with one in J minus I. Choose a second
    # swap preserving membership in both sets. Check even parity explicitly.
    I = set(range(r))
    J = set(range(r-common, 2*r-common))
    a, b = min(I & J), min(J - I)
    pool = I - J if len(I - J) >= 2 else (I & J) - {a}
    c, d = sorted(pool)[:2]
    assert len({a, b, c, d}) == 4
    permutation = {a: b, b: a, c: d, d: c}
    assert {permutation.get(i, i) for i in J} == J
    assert {permutation.get(i, i) for i in I} == I ^ {a, b}


def check_subsets():
    # Negative control: A3 alone has a two-dimensional centralizer here.
    assert centralizer(3, False) == 2
    for r in range(4, 23, 2):
        assert centralizer(r - 1, r == 4) == 1
        triangle(r)
        for common in range(1, r):
            check_neighbor_move(r, common)
    print("2-torsion: centralizers and triangle passed, including the A3 exception.")


def check_characters():
    for D in range(7, 49):
        for b in range(1, (D - 2) // 2 + 1):
            n = D - 2 * b - 2
            # Koszul series vs. tensor wedges vs. monomials modulo quadrics:
            # w_i^2 are linear combinations of b+1 independent squares.
            pg = sum((-1)**s * comb(D - b - 1, s) * comb(D - 1 + n - 2*s, D-1)
                     for s in range(n // 2 + 1))
            wedges = sum(comb(D, r) * comb(r // 2 - 1, b)
                         for r in range(2*b+2, D+1, 2))
            by_parity = 0
            for odd in range(n % 2, n + 1, 2):
                r = D - odd
                assert r % 2 == 0 and r >= 2*b+2
                dim = comb((n - odd) // 2 + b, b)
                assert dim == comb(r // 2 - 1, b)
                by_parity += comb(D, odd) * dim
            assert pg == wedges == by_parity
    print("Canonical forms: Koszul, character parity and wedge dimensions agree.")


def rational_basis(vectors):
    rows = {}
    for v in vectors:
        w = list(map(Fraction, v))
        for i in range(len(w)):
            if w[i] == 0:
                continue
            if i not in rows:
                rows[i] = [x / w[i] for x in w]
                break
            w = [x - w[i] * y for x, y in zip(w, rows[i])]
    return list(rows.values())


def check_interpolation():
    # X_2, D=14, j=6, M=19. Two forms XZ and (X+Z)Z share infinity.
    D = 14
    t = [Fraction(k) for k in range(2, D + 2)]
    a = [(x - 1/x) / 2 for x in t]
    b = [(x + 1/x) / 2 for x in t]
    slots = [x*x for x in a]
    assert len(set(slots)) == D
    assert [x + 1 for x in slots] == [x*x for x in b]
    # Many points on a small linear space. A general-position test would fail.
    points = [[(-1 if mask >> i & 1 else 1) * v for i, v in enumerate(row)]
              for row, count in ((a, 8), (b, 11)) for mask in range(count)]
    assert len(points) == 19
    assert len(rational_basis(points[:8])) == 4
    assert len(rational_basis(points)) < 19
    columns = list(zip(*points))
    evaluations = [[1] * len(points)]
    for _ in range(6):
        evaluations = rational_basis(
            [x * y for x, y in zip(u, v)] for u in evaluations for v in columns)
    assert len(evaluations) == 19
    minor = [a[1]**2 * w[0]**2 - a[0]**2 * w[1]**2 for w in points]
    assert minor[:8] == [0] * 8 and all(minor[8:])
    filtered = rational_basis([x*y for x, y in zip(minor, v)] for v in evaluations)
    assert len(filtered) == 11
    print("Exact interpolation: rank 19, minor filter rank 11, eight sign translates retained.")


def check_trace_boundary():
    # At D=9: n=3, R=3, so simple dimension counting cannot replace
    # the rank argument. Check all allowed Hilbert-function cases up to
    # D=160 in check_bounds. Here check complementary characters explicitly.
    for D in range(9, 19):
        n = D - 6
        for s in range(1, n + 1):
            if (s-n) % 2:
                continue
            common = set(range(2, s+1))
            for i in (0, 1):
                exponent = [int(k in common) + int(k == i) for k in range(D)]
                exponent[-1] += n - s
                assert sum(exponent) == n
                assert sum(v % 2 == 0 for v in exponent) == D - s
    assert [2 + (D-6)*max(3, D//4) for D in range(9, 13)] == [11, 14, 17, 20]
    print("Direct trace: complementary characters and initial bounds passed.")


def check_bounds():
    for D in range(7, 161):
        weights = range(D // 2 + 1)
        N = [comb(D, w) // (2 if 2*w == D else 1) for w in weights]
        assert sum(N) == 2**(D-1)
        assert sum(N[w] * ((D-2*w)**2 - D) for w in weights) == 0
        four_W = min(N[w] for w in weights if (D-2*w)**2 <= D)
        four_L = min(2**(D-2), four_W)
        assert four_L > 4*(D-2)
        for b in range(2, (D-1)//4 + 1):
            R = max(3, D//(2*b))
            n = D - 2*b - 2
            j = n-2
            M = 1 + j * min(j+1, R)
            assert n >= R >= 3 and D > 4*b
            assert M + 1 <= 2 + n*R <= D**2 + 2 < 2**(D-2)
            assert 2 + n*R >= 2 + 3*n > D
            for ell in (j, n):
                for rank in range(min(ell+1, R)):
                    assert rank <= ell and rank < R
                assert 2 + ell*min(ell+1, R) == (M+1 if ell == j else 2+n*R)
            if b == 2 and D == 14:
                assert M == 19
    print("Degree windows and sign weights passed.")


def check_substitution():
    # Plug c_i = g_i - t*g_{i-1} into a generic homogeneous relation.
    # Highest t-coefficients are distinct monomials in g_1,...,g_{D-1}
    # in each fixed degree (g_0=1). Check including the constant input term.
    for D in (4, 7, 9):
        for height in (1, 3, 5):
            lead = set()
            for indices in combinations_with_replacement(range(1, D+1), height):
                top = tuple(i - 1 for i in indices if i > 1)
                assert top not in lead
                lead.add(top)
                g = [1] + [2*i + 1 for i in range(1, D)] + [0]
                values = [prod(g[i] - t*g[i-1] for i in indices)
                          for t in range(height+2)]
                for _ in range(height):
                    values = [b - a for a, b in zip(values, values[1:])]
                assert values[0] == values[1] != 0
            assert len(lead) == comb(D + height - 1, height)
    print("Deletion: coefficient substitution preserves top degree in the moving root.")


def check_sign_descent():
    # Each nonzero projective sign gives a pair flip on adding some
    # 3-cycle translate. Verify orbit span modulo the global sign.
    for D in range(7, 15):
        all_ones = (1 << D) - 1
        pairs = [(1 << i) | (1 << j) for i, j in combinations(range(D), 2)]
        dimension = rank_mod_two(pairs + [all_ones]) - 1
        assert dimension == D - 1 - (D % 2 == 0)
        for s in range(1, 1 << (D-1)):
            a, b = (s & -s).bit_length() - 1, D-1
            c = int(a == 0)
            v = s
            for i, j in ((a, b), (b, c), (c, a)):
                if ((s >> i) ^ (s >> j)) & 1:
                    v ^= 1 << j
            assert (s ^ v).bit_count() == 2 and v != (all_ones ^ s)
    print("Sign torsor: mixed 3-cycles and the two parity ranks passed.")


if __name__ == "__main__":
    check_subsets()
    check_characters()
    check_interpolation()
    check_trace_boundary()
    check_bounds()
    check_substitution()
    check_sign_descent()
