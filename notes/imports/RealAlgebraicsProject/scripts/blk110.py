# blk110.py (session 110): genus of the block curves of the trinomial cover.
# Gamma_n -> P^1_w is Galois with group S_n and branch cycles (n-cycle, (n-1)-cycle + fixed point, transposition)
# (S109.1). For n = p*m:
#   Y_lab = Gamma_n / (S_m)^p   : trinomials with a labelled partition of the roots into p blocks of size m
#   Y_cyc = Gamma_n / (S_m wr C_p): the same up to cyclic relabelling (p prime); its points over F with
#           block field cyclic of degree p are the trinomial steps that can carry a C_p layer (S110.3).
# The twist Z_{K,m} of Y_lab by a C_p-field K has the genus of Y_lab.
# Usage: python3 blk110.py            (prints the table)
from math import factorial, gcd
from functools import lru_cache
import sys


def fix_lab(cycles, p, m):
    """Number of labelled partitions of the points into p blocks of size m that are unions of the given cycles."""
    cycles = sorted(cycles, reverse=True)

    @lru_cache(maxsize=None)
    def go(i, state):
        if i == len(cycles):
            return 1 if state[m] == p else 0
        L = cycles[i]
        tot = 0
        for lvl in range(m + 1 - L):
            c = state[lvl]
            if c:
                s = list(state)
                s[lvl] -= 1
                s[lvl + L] += 1
                tot += c * go(i + 1, tuple(s))
        return tot
    st = [0] * (m + 1)
    st[0] = p
    return go(0, tuple(st))


def fix_cyc(cycles, p, m):
    lab = fix_lab(cycles, p, m)
    if all(L % p == 0 for L in cycles):
        rot = (p - 1) * p ** len(cycles)
    else:
        rot = 0
    tot = lab + rot
    assert tot % p == 0
    return tot // p


def ncycles(power_types, fixfun, p, m):
    """power_types: list of cycle types of sigma^k, k = 0..ord-1. Returns number of <sigma>-orbits."""
    s = sum(fixfun(t, p, m) for t in power_types)
    assert s % len(power_types) == 0
    return s // len(power_types)


def branch_types(n):
    s0 = [[n // gcd(k, n)] * gcd(k, n) for k in range(n)]
    s1 = [[(n - 1) // gcd(k, n - 1)] * gcd(k, n - 1) + [1] for k in range(n - 1)]
    s2 = [[1] * n, [2] + [1] * (n - 2)]
    return [s0, s1, s2]


def genus(p, m, fixfun):
    n = p * m
    N = fixfun([1] * n, p, m)
    cs = [ncycles(t, fixfun, p, m) for t in branch_types(n)]
    two_g_minus_2 = -2 * N + sum(N - c for c in cs)
    assert two_g_minus_2 % 2 == 0
    return N, cs, two_g_minus_2 // 2 + 1


if __name__ == '__main__':
    # sanity: p = n, m = 1 gives Gamma_n itself (labelled) and genus (n-2)!(n^2-5n+2)/4 + 1
    for n in (5, 6, 7, 8):
        N, cs, g = genus(n, 1, fix_lab)
        print('check Gamma_%d: degree %d genus %d formula %d' % (n, N, g, factorial(n - 2) * (n * n - 5 * n + 2) // 4 + 1))
    # sanity: p = 1 gives P^1 (one block)
    print('check p=1:', genus(1, 6, fix_lab))
    pairs = [(2, 2), (3, 2), (2, 4), (5, 2), (3, 4), (7, 2), (11, 2), (13, 2), (5, 4), (11, 4), (3, 3), (5, 3)]
    for (p, m) in pairs:
        N, cs, g = genus(p, m, fix_lab)
        Nc, csc, gc = genus(p, m, fix_cyc) if p > 2 else (None, None, None)
        print('p=%d m=%d n=%d  Y_lab: deg %d cycles %s genus %d   |   Y_cyc: deg %s cycles %s genus %s' % (
            p, m, p * m, N, cs, g, Nc, csc, gc))
        sys.stdout.flush()
