"""Tests for pptlib: python3 -m pytest pptlib (or python3 pptlib/test_pptlib.py) from the scripts folder.

Each helper is checked against python-flint / sympy on random input.
"""
import os
import random
import sys
from fractions import Fraction
from itertools import permutations

import numpy as np
import sympy
import sympy.combinatorics
from flint import fmpq, fmpq_mat, fmpq_poly, fmpz_poly, nmod_mat

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pptlib import galois, linalg, numeric, perms  # noqa: E402


def low_rank(rng, m, n, r, p):
    L = [[rng.randrange(p) for _ in range(r)] for _ in range(m)]
    R = [[rng.randrange(p) for _ in range(n)] for _ in range(r)]
    return [[sum(L[i][k] * R[k][j] for k in range(r)) % p for j in range(n)] for i in range(m)]


def test_mod_p_rank_and_kernel():
    rng = random.Random(1)
    for _ in range(300):
        m, n, r = rng.randint(1, 8), rng.randint(1, 8), rng.randint(0, 5)
        for p in (2, 7, 32003):
            M = low_rank(rng, m, n, r, p)
            flint_M = nmod_mat(M, p)
            assert linalg.rank_mod(M, p) == flint_M.rank()
            K = linalg.kernel_mod(M, n, p)
            X, nullity = flint_M.nullspace()
            assert K == [[int(X[i, j]) for i in range(n)] for j in range(nullity)]
            assert all(sum(a * b for a, b in zip(row, v)) % p == 0 for row in M for v in K)


def test_rational_rank_and_kernel():
    rng = random.Random(2)
    for _ in range(300):
        m, n = rng.randint(1, 7), rng.randint(1, 7)
        M = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(m)]
        rank = fmpq_mat(m, n, [fmpq(x) for row in M for x in row]).rank()
        assert linalg.rank_q(M) == rank
        K = linalg.kernel_q(M, n)
        assert len(K) == n - rank
        assert all(sum(a * b for a, b in zip(row, v)) == 0 for row in M for v in K)
        for v in K:
            w = linalg.clear_denominators(v)
            assert all(isinstance(x, int) for x in w)
            assert all(Fraction(x) * v[0].denominator == x * v[0].denominator for x in w)


def test_gf2_rank():
    rng = random.Random(3)
    for _ in range(300):
        M = low_rank(rng, rng.randint(1, 8), rng.randint(1, 8), rng.randint(0, 5), 2)
        bits = [sum(x << j for j, x in enumerate(row)) for row in M]
        assert linalg.gf2_rank(bits) == nmod_mat(M, 2).rank()


def test_ragged_rows_rejected():
    try:
        linalg.rank_mod([[1, 2], [3]], 7)
    except ValueError:
        return
    raise AssertionError("ragged rows were accepted")


def test_primes():
    for n in range(0, 500):
        assert galois.primes_upto(n) == list(sympy.primerange(0, n + 1))


def test_permutations():
    rng = random.Random(4)
    for _ in range(300):
        n = rng.randint(1, 9)
        g = list(range(n)); rng.shuffle(g); g = tuple(g)
        h = list(range(n)); rng.shuffle(h); h = tuple(h)
        k = rng.randint(-12, 12)
        sg, sh = sympy.combinatorics.Permutation(list(g)), sympy.combinatorics.Permutation(list(h))
        # sympy composes left to right: (sh*sg)(i) = sg(sh(i)) = (g h)(i)
        assert perms.compose(g, h) == tuple((sh * sg).array_form)
        assert perms.inverse(g) == tuple((~sg).array_form)
        assert perms.power(g, k) == tuple((sg ** k).array_form)
        assert perms.order(g) == sg.order()
        assert perms.cycle_type(g) == tuple(sorted(len(c) for c in sg.full_cyclic_form))
        assert sum(map(len, perms.cycles(g))) == n


def test_closure_and_centralizer():
    e = tuple(range(5))
    S5 = perms.closure([(1, 0, 2, 3, 4), (1, 2, 3, 4, 0)], e)
    assert S5 == set(permutations(range(5)))
    for g in S5:
        ct = perms.cycle_type(g)
        cls = sum(1 for h in S5 if perms.cycle_type(h) == ct)
        assert cls * perms.centralizer_order(ct) == 120


def test_union_find():
    uf = perms.UnionFind(6)
    uf.union(0, 1); uf.union(2, 3); uf.union(1, 3)
    assert uf.class_sizes() == [4, 1, 1]
    assert uf.find(0) == uf.find(2)


def test_symmetric_certificate():
    x = sympy.Symbol("x")
    primes = galois.primes_upto(3000)
    rng = random.Random(5)
    proved = 0
    for _ in range(60):
        n = rng.randint(3, 6)          # sympy's galois_group stops at degree 6
        coeffs = [rng.randint(-9, 9) for _ in range(n)] + [1]
        f = fmpz_poly(coeffs)
        if not sympy.Poly(list(reversed(coeffs)), x).is_irreducible:
            continue
        cert = galois.symmetric_certificate(f, primes)
        if len(cert) == 3:
            proved += 1
            assert sympy.Poly(list(reversed(coeffs)), x).galois_group(by_name=True)[0].name == "S%d" % n
    assert proved > 10
    a5 = fmpz_poly([12, 15, 0, 0, 0, 1])          # x^5 + 15x + 12: Galois group F_20, not S_5
    assert "tr" not in galois.symmetric_certificate(a5, primes)


def test_sturm_count():
    rng = random.Random(6)
    x = sympy.Symbol("x")
    for _ in range(100):
        coeffs = [rng.randint(-9, 9) for _ in range(rng.randint(2, 8))]
        if coeffs[-1] == 0:
            continue
        f = fmpq_poly(coeffs)
        lo, hi = Fraction(rng.randint(-20, 0), 3), Fraction(rng.randint(1, 20), 7)
        P = sympy.Poly(list(reversed(coeffs)), x)
        sqf = sympy.Poly(sympy.sqf_part(P.as_expr()), x)
        expected = sqf.count_roots(sympy.Rational(lo.numerator, lo.denominator),
                                   sympy.Rational(hi.numerator, hi.denominator))
        expected -= int(sqf.eval(sympy.Rational(lo.numerator, lo.denominator)) == 0)
        assert galois.sturm_count(f, lo, hi) == expected


def test_rational_reconstruction():
    rng = random.Random(7)
    m = 2 ** 61 - 1
    for _ in range(3000):
        a, b = rng.randint(-10 ** 9, 10 ** 9), rng.randint(1, 10 ** 9)
        assert galois.rational_reconstruction(a * pow(b, -1, m) % m, m) == Fraction(a, b)
    bound = (m // 2) ** 0.5
    for _ in range(3000):
        v = rng.randrange(m)
        r = galois.rational_reconstruction(v, m)
        if r is not None:
            assert (r.numerator - v * r.denominator) % m == 0
            assert abs(r.numerator) <= bound and r.denominator <= bound


def test_inverse_mod_poly():
    g = fmpq_poly([1, 0, 0, 1, 1])
    u = fmpq_poly([3, 1, 2])
    assert (galois.inverse_mod_poly(u, g) * u) % g == 1


def test_fd_jacobian():
    A = np.array([[1, 2j], [3, -1]])
    J = numeric.fd_jacobian(lambda z: A @ z + z ** 2, np.array([0.5, 1j]))
    assert np.allclose(J, A + np.diag([1.0, 2j]), atol=1e-5)


def test_elementary_symmetric():
    rng = random.Random(8)
    for _ in range(100):
        v = [Fraction(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(rng.randint(0, 6))]
        x = sympy.Symbol("x")
        poly = sympy.Poly(sympy.prod([x + sympy.Rational(c.numerator, c.denominator) for c in v]), x)
        for k in range(-1, len(v) + 2):
            want = poly.coeff_monomial(x ** (len(v) - k)) if 0 <= k <= len(v) else 0
            assert numeric.elementary_symmetric(v, k) == want


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print("ok", t.__name__)
