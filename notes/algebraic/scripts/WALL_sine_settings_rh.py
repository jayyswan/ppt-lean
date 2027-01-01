"""Riemann-Hurwitz check of the canonical class of the normalized sine
settings variety W~_N(p,q) on a general curve section (pullback of a
general line in P^4).  [exact] integer arithmetic.

Claimed formula (Wall-Sine-Settings-Variety.md §3):
  K = (N-5)H + (2p-N-1) sum_i E_i
      - sum_{I, |I|=c>=2} cond(c) (D0_I + Dinf_I),
  cond(c) = (c-1)(2k-c-2)/2,  k = p-q,
with H^4 = D = (2p)_N, E_i.H^3 = (2p-1)_{N-1},
D0_I.H^3 = (k-1)_{c-1} (2p-k)_{N-c}  (number of sheet points over b=0).
Riemann-Hurwitz for C = preimage of a general line:
  2g-2 = -2D + (2p+2q)*((2p)_N-(2p-2)_N)/2
         + 2*(k-1)/k*((2p)_N-(2p-k)_N)
  and 2g-2 = (K+3H).H^3.
Also checks deg of the reduced discriminant Delta* = 2p+2q by
computing the discriminant of F restricted to a random line (sympy).
"""
from fractions import Fraction
from math import comb
import random, sys

def ff(n, r):
    out = 1
    for i in range(r):
        out *= (n - i)
    return out if r >= 0 else 0

def lhs_rh(p, q, N):
    k = p - q
    D = ff(2 * p, N)
    val = -2 * D + Fraction((2 * p + 2 * q) * (D - ff(2 * p - 2, N)), 2)
    val += 2 * Fraction(k - 1, k) * (D - ff(2 * p - k, N))
    return val

def rhs_formula(p, q, N):
    k = p - q
    D = ff(2 * p, N)
    EH = ff(2 * p - 1, N - 1)
    KH = (N - 5) * D + (2 * p - N - 1) * N * EH
    for c in range(2, min(N, k) + 1):
        cond = Fraction((c - 1) * (2 * k - c - 2), 2)
        nI = comb(N, c)
        DH = ff(k - 1, c - 1) * ff(2 * p - k, N - c)
        KH -= 2 * cond * nI * DH
    return KH + 3 * D

def disc_degree(p, q, trials=1):
    import sympy as sp
    z, t = sp.symbols('z t')
    random.seed(1)
    S0 = [random.randint(-9, 9) for _ in range(5)]
    S1 = [random.randint(-9, 9) for _ in range(5)]
    a, b, c, d, e = [S0[i] + t * S1[i] for i in range(5)]
    F = a * z**(2 * p) + c * z**(p + q) + e * z**p + d * z**(p - q) + b
    disc = sp.discriminant(sp.Poly(F, z))
    disc = sp.Poly(sp.expand(disc), t)
    # remove a^? b^? factors along the line: count roots of disc not roots of a*b
    g = sp.Poly(sp.expand(a * b), t)
    red = disc
    while True:
        qq, r = sp.div(red, g)
        if r.is_zero:
            red = qq
        else:
            break
    # strip remaining powers of a and b separately
    for h in (sp.Poly(a, t), sp.Poly(b, t)):
        while True:
            qq, r = sp.div(red, h)
            if r.is_zero:
                red = qq
            else:
                break
    sqf = sp.sqf_part(red)
    return red.degree(), sqf.degree()

if __name__ == "__main__":
    bad = 0
    for p in range(3, 13):
        for q in range(1, p):
            from math import gcd
            if gcd(p, q) != 1:
                continue
            for N in range(1, 2 * p + 1):
                if lhs_rh(p, q, N) != rhs_formula(p, q, N):
                    bad += 1
                    print("MISMATCH", p, q, N, lhs_rh(p, q, N), rhs_formula(p, q, N))
    print("RH vs formula mismatches:", bad)
    if "--disc" in sys.argv:
        for (p, q) in [(3, 1), (3, 2), (4, 1), (4, 3), (5, 2), (5, 3)]:
            print("p,q", p, q, "deg Delta* (with mult, sqfree):", disc_degree(p, q), "predicted", 2 * p + 2 * q)


def block_coefficients_ok(pmax=120):
    """Exact check of the effective decomposition in §4 (block readouts).

    For N blocks of size b (M = N b <= 2p listed roots) the pulled-back
    canonical class is (2p-5-b) SigmaE + (M-5) Q - sum_I [cond(c) - pairs(I)] (D0_I + Dinf_I).
    Writing SigmaE = sum_I c D0_I = sum_I c Dinf_I, bigness follows if
    2p-5-b > 0 and, for every cluster size 1 <= c <= min(M, k), k <= p-1,
    (2p-5-b)/2 * c - cond(c) + pairs_min(c) > 0,
    pairs_min(c) = fewest within-block pairs among c roots spread over N blocks of size b.
    Returns list of failures (p, N, b, c) with N >= 4.
    """
    fails = []
    for p in range(4, pmax + 1):
        k = p - 1  # worst case
        for N in range(4, 2 * p + 1):
            for b in range(1, 2 * p // N + 1):
                M = N * b
                if 2 * p - 5 - b <= 0:
                    fails.append((p, N, b, 0))
                    continue
                for c in range(1, min(M, k) + 1):
                    base, extra = divmod(c, N)
                    pairs = (N - extra) * base * (base - 1) // 2 + extra * (base + 1) * base // 2
                    val = Fraction(2 * p - 5 - b, 2) * c - Fraction((c - 1) * (2 * k - c - 2), 2) + pairs
                    if val <= 0:
                        fails.append((p, N, b, c))
    return fails


if __name__ == "__main__" and "--blocks" in sys.argv:
    f = block_coefficients_ok(int(sys.argv[sys.argv.index("--blocks") + 1]) if len(sys.argv) > sys.argv.index("--blocks") + 1 else 60)
    print("block decomposition failures (p,N,b,c):", len(f), f[:20])
