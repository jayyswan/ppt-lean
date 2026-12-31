#!/usr/bin/env python3
"""Lemma D of Wall-Canonical-Forms.md §8: the move D (delete x1y1, x2y2; new row v ~ y1, y2, u;
new helper column u ~ v, x1, x2, x3), with x1, x2, x3 in N(y1) and y2 ~ x2, y2 != y1, keeps
bipartite rigidity circuits and all column degrees.  Starting from verified n = 6 graphs, apply D
repeatedly and re-verify every graph exactly (pebble game) up to n = N."""
import random, sys
sys.path.insert(0, '.')
import WALL_monomial_forms as mf
import WALL_circuit_forms as cf

def moveD(n, m, G, rng):
    G = set(G)
    cols = list(range(m)); rng.shuffle(cols)
    for y1 in cols:
        N1 = sorted(i for i, j in G if j == y1)
        if len(N1) < 3: continue
        x1, x2, x3 = rng.sample(N1, 3)
        Y2 = [j for i, j in G if i == x2 and j != y1]
        if not Y2: continue
        y2 = rng.choice(Y2)
        v, u = n, m
        H = set(G) - {(x1, y1), (x2, y2)}
        H |= {(v, y1), (v, y2), (v, u), (x1, u), (x2, u), (x3, u)}
        return n + 1, m + 1, sorted(H)
    return None

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(5)
    for r0 in (1, 2, 3):
        n = 6; m = 4; k = m - r0
        while True:
            G = mf.random_graph(n, r0, k, rng)
            if G and cf.conditions(n, r0, k, G): break
        print(f"r0={r0} base n=6 complement graph: {G}")
        okall = True
        while n < N:
            n, m, G = moveD(n, m, G, rng)
            k = m - r0
            ok = cf.conditions(n, r0, k, G)
            okall &= bool(ok)
            if not ok: print(f"  FAIL at n={n}"); break
        print(f"r0={r0}: D-induction verified exactly for every 6<=n<={N}: {okall}", flush=True)
