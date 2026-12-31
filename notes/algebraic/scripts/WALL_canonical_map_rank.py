#!/usr/bin/env python3
"""[numerical] Rank of the map given by alternating monomial canonical forms on the open-step
helper variety X^pr_{r0,k}, m = n-2 (Wall-Canonical-Forms.md §4).  Analytic gradients:
map rank = rank(grad P_i) - 1 (Euler relation).  Full rank n+m-2 means K is big on the cover level
(general type of the quotient needs canonical singularities, Joint Variety Lemma 4.1)."""
import itertools, random, sys
import numpy as np
sys.path.insert(0, '.')
import WALL_monomial_forms as mf
import WALL_circuit_forms as cfm

def perm_sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen: continue
        j, L = i, 0
        while j not in seen: seen.add(j); j = p[j]; L += 1
        if L % 2 == 0: s = -s
    return s

def grads(n, r0, k, Slist, Y, z):
    m = r0 + k
    W = np.sqrt(Y[:, None] + z[None, :] + 0j)
    perms = list(itertools.permutations(range(k)))
    sg = [perm_sign(p) for p in perms]
    nv = n + m - 1
    G = np.zeros((len(Slist), nv), dtype=complex)
    for a, S in enumerate(Slist):
        for p, s in zip(perms, sg):
            cells = [(i, j if j < r0 else r0 + p[j - r0]) for (i, j) in S]
            prod = np.prod([W[i, j] for i, j in cells])
            for i, j in cells:
                g = s * prod / (2 * W[i, j] ** 2)
                G[a, i] += g
                if j > 0: G[a, n + j - 1] += g
    return G

def map_rank(n, r0, k, Slist, rng):
    m = r0 + k
    Y = np.array([rng.uniform(1, 3) + 1j * rng.uniform(-1, 1) for _ in range(n)])
    z = np.array([0] + [rng.uniform(1, 3) + 1j * rng.uniform(-1, 1) for _ in range(m - 1)])
    Gm = grads(n, r0, k, Slist, Y, z)
    sv = np.linalg.svd(Gm, compute_uv=False)
    rk = int(np.sum(sv > 1e-9 * sv[0]))
    return rk - 1, n + m - 2, sv[rk - 1] / sv[0], (sv[rk] / sv[0] if rk < len(sv) else 0.0)

if __name__ == "__main__":
    rng = random.Random(7)
    for n in range(6, 11):
        for r0 in (1, 2, 3):
            k = n - 2 - r0
            if k > 7: continue
            m = r0 + k; Sl = []
            while len(Sl) < 3 * (n + m):
                G = mf.random_graph(n, r0, k, rng)
                if G is None or not cfm.conditions(n, r0, k, G): continue
                Sl.append(tuple((i, j) for i in range(n) for j in range(m) if (i, j) not in set(G)))
            rk, dim, last, gap = map_rank(n, r0, k, Sl, rng)
            print(f"n={n} r0={r0} k={k}: {len(Sl)} forms, canonical-map rank {rk} of dim X = {dim}"
                  f"  (smallest kept s.v. {last:.1e}, next {gap:.1e})", flush=True)
