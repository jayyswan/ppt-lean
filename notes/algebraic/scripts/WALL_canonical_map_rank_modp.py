#!/usr/bin/env python3
"""[exact mod p] The alternating monomial canonical forms of circuit graphs give a generically finite
canonical map on the open-step helper variety X^pr_{r0,n-2-r0} (Wall-Canonical-Forms.md §4).
A point of X over F_p: Y_i = s_i^2, z_1 = 0, each z_j chosen so that every s_i^2 + z_j is a square.
Gradient of P_S in (Y, z_2..z_m) uses dw_ij = 1/(2 w_ij).  Full column rank n+m-1 of the gradient
matrix at this point gives map rank n+m-2 = dim X over F_p, hence generically over Q."""
import itertools, random, sys
sys.path.insert(0, '.')
import WALL_monomial_forms as mf
import WALL_circuit_forms as cfm
p = 1000000007

def sqrt_mod(a):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    return pow(a, (p + 1) // 4, p) if p % 4 == 3 else tonelli(a)

def tonelli(a):
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    zz = 2
    while pow(zz, (p - 1) // 2, p) != p - 1: zz += 1
    M, c, t, R = s, pow(zz, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1: tt = tt * tt % p; i += 1
        b = pow(c, 1 << (M - i - 1), p)
        M, c, t, R = i, b * b % p, t * b * b % p, R * b % p
    return R

def point(n, m, rng):
    s = [rng.randrange(1, p) for _ in range(n)]
    Y = [x * x % p for x in s]
    z = [0]; W = [[s[i]] for i in range(n)]
    for j in range(1, m):
        while True:
            zj = rng.randrange(1, p)
            roots = [sqrt_mod(Y[i] + zj) for i in range(n)]
            if all(r for r in roots): break
        z.append(zj)
        for i in range(n): W[i].append(roots[i])
    return Y, z, W

def perm_sign(q):
    sg, seen = 1, set()
    for i in range(len(q)):
        if i in seen: continue
        j, L = i, 0
        while j not in seen: seen.add(j); j = q[j]; L += 1
        if L % 2 == 0: sg = -sg
    return sg

def rank_modp(M):
    M = [row[:] for row in M]; rk = 0; cols = len(M[0])
    for c in range(cols):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]; M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk

if __name__ == "__main__":
    rng = random.Random(11)
    Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    Nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    for n in range(Nmin, Nmax + 1):
        for r0 in (1, 2, 3):
            k = n - 2 - r0; m = r0 + k
            Sl = []
            while len(Sl) < (n + m) + 4:
                G = mf.random_graph(n, r0, k, rng)
                if G is None or not cfm.conditions(n, r0, k, G): continue
                Sl.append(tuple((i, j) for i in range(n) for j in range(m) if (i, j) not in set(G)))
            Y, z, W = point(n, m, rng)
            inv2w = [[pow(2 * W[i][j], p - 2, p) for j in range(m)] for i in range(n)]
            perms = list(itertools.permutations(range(k))); sgs = [perm_sign(q) for q in perms]
            rows = []
            for S in Sl:
                g = [0] * (n + m - 1)
                for q, sg in zip(perms, sgs):
                    cells = [(i, j if j < r0 else r0 + q[j - r0]) for (i, j) in S]
                    prod = 1
                    for i, j in cells: prod = prod * W[i][j] % p
                    for i, j in cells:
                        t = sg * prod * inv2w[i][j] * pow(W[i][j], p - 2, p) % p  # d/dY of w = 1/(2w); prod/w
                        g[i] = (g[i] + t) % p
                        if j > 0: g[n + j - 1] = (g[n + j - 1] + t) % p
                rows.append(g)
            rk = rank_modp(rows)
            print(f"n={n} r0={r0} k={k}: {len(Sl)} forms, gradient rank mod p = {rk} of {n+m-1} "
                  f"-> canonical-map rank {rk-1} vs dim X = {n+m-2}: {'FULL' if rk == n+m-1 else 'deficient'}", flush=True)
