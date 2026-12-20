"""Exact window check for Wall-Offset-Certificate.md section 4 (Theorem L).

A V-free curve Gamma on S_f (other than the lines) of degree d that spans P^r must satisfy
  * r >= 3 (plane sections of S_f contain only lines and conics; conics are excluded by the
    Pluecker bound for D >= 9),
  * r <= d <= 2^(r-1)          (nondegenerate; refined Bezout for r-1 general quadrics in P^r),
  * g >= 1 + d(D-8)/4          (Pluecker bound, Lemma 4.2),
  * g <= pi(d, r)              (Castelnuovo).
List every (d, r) with d <= dmax that survives, for each D. Uses only integer arithmetic.
"""
from fractions import Fraction
import math
import sys


def castelnuovo(d, r):
    m, eps = divmod(d - 1, r - 1)
    return m * (m - 1) * (r - 1) // 2 + m * eps


def survivors(D, dmax):
    out = []
    for d in range(3, dmax + 1):
        gmin = math.ceil(1 + Fraction(d * (D - 8), 4))
        for r in range(3, min(d, D - 1) + 1):
            if d > 2 ** (r - 1):
                continue
            if castelnuovo(d, r) >= gmin:
                out.append((d, r, gmin, castelnuovo(d, r)))
    return out


def main():
    Dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    print("D  survivors (d, r, g_min, pi) with d <= D-1")
    first_clean = None
    for D in range(9, Dmax + 1):
        s = survivors(D, D - 1)
        print(D, s if s else "none")
        if s:
            first_clean = None
        elif first_clean is None:
            first_clean = D
    print("degree < D window empty for every D in [%s, %d]" % (first_clean, Dmax))
    # The text closes D >= 21 by hand: for r >= 4, pi(d, r) <= pi(d, 4) <= d(d-1)/6, and
    # d(d-1)/6 < 1 + d(D-8)/4 whenever d <= D-1 and D >= 21. Check the two inequalities used.
    for d in range(3, 400):
        assert 6 * castelnuovo(d, 4) <= d * (d - 1)
        for r in range(4, d + 1):
            assert castelnuovo(d, r) <= castelnuovo(d, 4)
    for D in range(21, 400):
        for d in range(3, D):
            assert Fraction(d * (d - 1), 6) < 1 + Fraction(d * (D - 8), 4)
    print("hand inequalities for D >= 21 checked up to D, d < 400")


if __name__ == "__main__":
    main()
