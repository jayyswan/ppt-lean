#!/usr/bin/env python3
"""[exact mod p] Wall-Joint-No-Rational-Columns.md §2: WALL_canonical_map_rank_det.py run at r0 = 0 (all columns helpers).
Usage: python3 WALL_joint_r0zero_rank.py NMIN NMAX"""
"""[exact mod p] Fast version of WALL_canonical_map_rank_modp.py (Wall-Canonical-Forms.md §9).
The alternating sum over helper permutations is a determinant:
   P_G = w^{S cap rational cols} * det M,   M[a][l] = prod_{i in R_a} w_{i,h_l},
where R_a is the set of rows of S in helper column a.  So P_G and its gradient cost O(k^3) instead of O(k!).
Same F_p point and rank test as the k!-version; circuits come from the D-move (WALL_circuit_induction.py)
applied to random n = 6 seeds, plus random graphs, all re-verified by the pebble game."""
import random, sys
sys.path.insert(0, '.')
import WALL_monomial_forms as mf
import WALL_circuit_forms as cf
from WALL_canonical_map_rank_modp import point, rank_modp, p
from WALL_circuit_induction import moveD

def inv_det(M):
    k = len(M); A = [row[:] + [int(i == j) for j in range(k)] for i, row in enumerate(M)]; det = 1
    for c in range(k):
        piv = next((r for r in range(c, k) if A[r][c] % p), None)
        if piv is None: return 0, None
        if piv != c: A[c], A[piv] = A[piv], A[c]; det = -det
        det = det * A[c][c] % p; iv = pow(A[c][c], p - 2, p)
        A[c] = [x * iv % p for x in A[c]]
        for r in range(k):
            if r != c and A[r][c]:
                f = A[r][c]; A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return det % p, [row[k:] for row in A]

def gradient(n, m, r0, S, W):
    k = m - r0; S = set(S)
    R = [[i for i in range(n) if (i, r0 + a) in S] for a in range(k)]
    M = [[1] * k for _ in range(k)]
    for a in range(k):
        for l in range(k):
            for i in R[a]: M[a][l] = M[a][l] * W[i][r0 + l] % p
    det, Minv = inv_det(M)
    if det == 0: return None
    rat = 1
    for (i, j) in S:
        if j < r0: rat = rat * W[i][j] % p
    P = rat * det % p
    g = [0] * (n + m - 1)
    def add(i, j, dPdw):                      # dw_ij = (dY_i + dz_j) / (2 w_ij)
        t = dPdw * pow(2 * W[i][j], p - 2, p) % p
        g[i] = (g[i] + t) % p
        if j > 0: g[n + j - 1] = (g[n + j - 1] + t) % p
    for (i, j) in S:
        if j < r0: add(i, j, P * pow(W[i][j], p - 2, p) % p)
    for l in range(k):
        for i in range(n):
            s = 0
            for a in range(k):                # d det / d M[a][l] = det * Minv[l][a]
                if i in R[a]: s += Minv[l][a] * M[a][l]
            if s % p: add(i, r0 + l, rat * det % p * (s % p) % p * pow(W[i][r0 + l], p - 2, p) % p)
    return g

def circuits(n, r0, count, rng):
    k = n - 2 - r0; out = set()
    while len(out) < count:
        if rng.random() < 0.5 and n > 6:     # D-move chain from a random n=6 seed
            nn, mm = 6, 4
            while True:
                G = mf.random_graph(6, r0, 4 - r0, rng)
                if G and cf.conditions(6, r0, 4 - r0, G): break
            while nn < n: nn, mm, G = moveD(nn, mm, G, rng)
        else:
            G = mf.random_graph(n, r0, k, rng)
            if G is None: continue
        if cf.conditions(n, r0, k, G):
            out.add(tuple(sorted((i, j) for i in range(n) for j in range(n - 2) if (i, j) not in set(G))))
    return list(out)

if __name__ == "__main__":
    Nmin, Nmax = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(17)
    for n in range(Nmin, Nmax + 1):
        for r0 in (0,):
            m = n - 2
            Sl = circuits(n, r0, n + m + 4, rng)
            rows = []
            while len(rows) < n + m - 1:      # redraw the point if the forms vanish there
                Y, z, W = point(n, m, rng)
                rows = [g for g in (gradient(n, m, r0, S, W) for S in Sl) if g]
            rk = rank_modp(rows)
            print(f"n={n} r0={r0}: {len(rows)} forms nonzero at the point, gradient rank {rk} of {n+m-1}: "
                  f"{'FULL' if rk == n+m-1 else 'deficient'}", flush=True)
