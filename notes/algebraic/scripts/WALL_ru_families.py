#!/usr/bin/env python3
"""Checks for notes/algebraic/Wall-RU-Families.md (2026-12-23, Claude Code, subagent RU families).

Exact (SymPy / integer) checks of the bookkeeping used in the note:
  [1] the quartic model of the Legendre surface used in Section 3;
  [2] arithmetic genera of bidegree (k,e) curves on P^1 x P^1 and E x P^1 (adjunction);
  [3] flat bookkeeping for the projective-column variants X_{n,3}/N of Joint Families Lemma 1
      (Lemma 4 of the note): every flat whose branching changes needs no order, and the t=1
      certificate D = ((n-4)/6) sum (z_j - z_l) still meets every positive requirement;
  [4] the fixed-generator threshold of Lemma 2 against Helper Gonality Cor. A3;
  [5] the ranges of Joint Families Theorems U and E at the open-step parameters (Theorem H).
Runs in well under a second.  Usage: python3 WALL_ru_families.py
"""
from fractions import Fraction
from itertools import combinations
import sympy as sp


def check_quartic():
    u, t = sp.symbols('u t')
    s = (u - 1 / u) / 2
    lhs = sp.expand(4 * u**2 * (s**2 + t))
    rhs = u**4 + (4 * t - 2) * u**2 + 1
    assert sp.simplify(lhs - rhs) == 0
    # r^2 = s^2 + 1 for r = (u + 1/u)/2: column 1 honest for free
    r = (u + 1 / u) / 2
    assert sp.simplify(r**2 - s**2 - 1) == 0
    print("[1] 4u^2 (s^2+t) = u^4+(4t-2)u^2+1 and r^2 = s^2+1 for s,r = (u -+ 1/u)/2: ok")


def check_genera():
    k, e = sp.symbols('k e', positive=True)
    # P^1 x P^1: classes F_R (fibre over R), F_t; C = e F_R + k F_t, K = -2F_R - 2F_t
    C2 = 2 * k * e
    KC = -2 * k - 2 * e
    pa = sp.expand(1 + (C2 + KC) / 2)
    assert sp.simplify(pa - (k - 1) * (e - 1)) == 0
    # E x P^1: f1 = pt x P^1, f2 = E x pt; C = e f1 + k f2 (deg k over E, deg e over P^1); K = -2 f2
    C2E = 2 * k * e
    KCE = -2 * e
    paE = sp.expand(1 + (C2E + KCE) / 2)
    assert sp.simplify(paE - (1 + e * (k - 1))) == 0
    print("[2] p_a(bidegree (k,e) on P1xP1) = (k-1)(e-1); on ExP1 = 1+e(k-1): ok")


def flat_check(n, proj_cols):
    """X_{n,3} with columns 0,1,2 (column 0 = the zero column); proj_cols = columns taken up to
    scalar (subset of {1,2}).  Return True if the t=1 certificate works."""
    m = 3
    # span of the all-ones vector and the full columns c_j (j in proj_cols), as sets of entries
    def in_span(A, B):
        # 1_{A x B} must equal either sum_{j in S} c_j or 1 + sum_{j in S} c_j with S subset proj_cols
        if len(A) != n:
            return False
        Bset = set(B)
        for r in range(len(proj_cols) + 1):
            for S in combinations(proj_cols, r):
                if Bset == set(S):
                    return True
                if Bset == set(range(m)) - set(S):
                    return True
        return False

    coeff = Fraction(n - 4, 6)
    for a in range(1, n + 1):
        A = tuple(range(a))  # only |A| matters for orders; branching needs A = all rows
        for b in range(1, m + 1):
            for B in combinations(range(m), b):
                if (a, b) == (1, 1):
                    continue
                if a == n and b == m:
                    continue  # empty flat (the shift direction)
                branched = not in_span(A, B)
                req = (a - 2) * (b - 2) - 1 if branched else (a - 2) * (b - 2)
                if req <= 0:
                    continue
                if not branched:
                    return False  # a changed flat with a positive requirement: not covered
                order = coeff * 2 * (b * (b - 1) // 2)  # z_j - z_l has order 2 for j,l in B
                if order < req:
                    return False
    return True


def check_flats():
    for n in range(5, 41):
        for proj in ((), (2,), (1, 2)):
            assert flat_check(n, proj), (n, proj)
    print("[3] t=1 certificate for X_{n,3}, X_{n,3}/<c_2>, X_{n,3}/<c_1,c_2>, 5<=n<=40: ok")


def B(m):
    return m * (m + 1) + 2


def check_thresholds():
    # Lemma 2 (fixed generator): (T2) at the generic point of the helper curve forces
    # 2^(n-3) <= k_t * gamma (projective) and 2^(n-2) <= k_t * gamma (honest).
    # Helper Gonality Cor. A3: n >= 28 and k_t < B(floor(n/4)-2)/gamma.
    for n in range(9, 61):
        for gamma in (1, 2):
            # open-step helper degrees n-4 (r_0=2) and n-3 (r_0=1) are excluded at fixed generators
            assert (n - 3) * gamma < 2 ** (n - 3)
        if n >= 28:
            assert B(n // 4 - 2) < 2 ** (n - 3)   # Lemma 2 range strictly contains the A3 range
    print("[4]  n | Lemma 2: excluded k_t*gamma < 2^(n-3) | HG Cor. A3: k_t*gamma < B(floor(n/4)-2), n>=28 only")
    for n in (9, 12, 20, 27, 28, 32, 40):
        hg = B(n // 4 - 2) if n >= 28 else 'n/a'
        print(f"    {n:3d} | {2 ** (n - 3):>14d}                     | {hg}")
    print("    open-step degrees n-4, n-3 lie in the Lemma 2 range for gamma <= 2, 9<=n<=60: ok")


def check_UE_ranges():
    for n in range(9, 61):
        gD = 1 + 2 ** (n - 3) * (n - 4)
        gC = 1 + 2 ** (n - 2) * (n - 3)
        kp = n - 5  # helpers left after distinguishing (r_0=2: k=n-4 -> n-5; r_0=1: k=n-3 -> n-5)
        assert 1 <= kp <= gD and kp <= min(gD - 1, 2 ** (n - 2) - n)          # projective U, E
        assert kp <= gC and kp <= min(gC - 1, 2 ** (n - 1) - n - 1)            # honest U, E
    print("[5] open step: k' = n-5 lies in the ranges of Joint Families U and E (both versions), 9<=n<=60: ok")


if __name__ == "__main__":
    check_quartic()
    check_genera()
    check_flats()
    check_thresholds()
    check_UE_ranges()
    print("all checks passed")
