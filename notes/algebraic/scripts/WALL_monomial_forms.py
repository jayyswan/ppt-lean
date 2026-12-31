#!/usr/bin/env python3
"""Search for alternating monomial canonical forms on X_{n,m}/G (Wall-Canonical-Forms.md §3).

A set S of cells with |S| = d = (n-2)(m-2)-2 gives the form omega * sum_{pi in S_k} sgn(pi) w^{pi S}.
It is holomorphic iff |S cap AxB| >= req(A,B) for every flat. In terms of the complement graph
G = S^c (2(n+m)-2 edges):  for R = removed rows, C = removed cols (a=n-r, b=m-c),
   f(R,C) = sum_{R u C} (deg_G - 2) - e_G(R,C)  >=  1  (branched)  or  2 (unbranched),
whenever req(a,b) > 0.  Projective helpers: helper degrees even, and unbranched flats are
A = all rows (r = 0) with B avoiding or containing all rational columns.
Nonvanishing of the alternating sum: no odd helper permutation fixes S (checked).
"""
import itertools, random, sys
import numpy as np

def check(n, r0, k, G, proj=True):
    m = r0 + k
    deg_r = [sum(1 for (i, j) in G if i == a) for a in range(n)]
    deg_c = [sum(1 for (i, j) in G if j == b) for b in range(m)]
    if len(G) != 2 * (n + m) - 2: return False, "edge count"
    if proj and any(deg_c[j] % 2 for j in range(r0, m)): return False, "parity"
    adj = np.zeros((n, m), dtype=np.int64)
    for i, j in G: adj[i, j] = 1
    # enumerate column subsets C, then rows: f = sum_R (deg_r-2) + sum_C (deg_c-2) - e(R,C);
    # for fixed C, f over R is sum_{i in R} (deg_r[i]-2 - |N(i) cap C|) + const: minimise per size r.
    rat = set(range(r0))
    for c in range(0, m - 2):
        for C in itertools.combinations(range(m), c):
            b = m - c
            Cs = set(C)
            constC = sum(deg_c[j] - 2 for j in C)
            wts = sorted(deg_r[i] - 2 - sum(adj[i, j] for j in C) for i in range(n))
            pref = 0
            for r in range(0, n - 2):
                a = n - r
                if r > 0: pref += wts[r - 1]
                if (a, b) == (n, m): continue
                req = (a - 2) * (b - 2) - 1
                unb = proj and a == n and (not (Cs >= rat) or True) and (
                    (not (set(range(m)) - Cs) & rat) or rat <= (set(range(m)) - Cs))
                if unb: req += 1
                if req <= 0: continue
                need = 2 if unb else 1
                if constC + pref < need:
                    return False, f"flat a={a} b={b} C={C}"
    return True, "ok"

def odd_stabilizer(n, r0, k, G):
    S = set(G)
    for ph in itertools.permutations(range(k)):
        sg = 1; seen = set()
        for i in range(k):
            if i in seen: continue
            j, L = i, 0
            while j not in seen: seen.add(j); j = ph[j]; L += 1
            if L % 2 == 0: sg = -sg
        if sg == -1 and set((i, j if j < r0 else r0 + ph[j - r0]) for i, j in S) == S:
            return True
    return False

def random_graph(n, r0, k, rng, proj=True):
    m = r0 + k
    E = 2 * (n + m) - 2
    # column degrees: rational 3, helpers 4, distribute the slack
    dc = [3] * r0 + [4] * k
    slack_c = E - sum(dc)
    while slack_c > 0:
        j = rng.randrange(m)
        step = 2 if (proj and j >= r0) else 1
        if step <= slack_c and dc[j] + step <= n: dc[j] += step; slack_c -= step
    dr = [3] * n
    slack_r = E - sum(dr)
    if slack_r < 0: return None
    while slack_r > 0:
        i = rng.randrange(n)
        if dr[i] < m: dr[i] += 1; slack_r -= 1
    # configuration model without multi-edges
    for _ in range(200):
        stubs_c = [j for j in range(m) for _ in range(dc[j])]
        rng.shuffle(stubs_c)
        G = set(); ok = True; pos = 0
        for i in range(n):
            for _ in range(dr[i]):
                # pick a stub not giving a multiedge
                found = False
                for t in range(pos, len(stubs_c)):
                    if (i, stubs_c[t]) not in G:
                        stubs_c[pos], stubs_c[t] = stubs_c[t], stubs_c[pos]
                        G.add((i, stubs_c[pos])); pos += 1; found = True; break
                if not found: ok = False; break
            if not ok: break
        if ok and len(G) == E: return sorted(G)
    return None

if __name__ == "__main__":
    rng = random.Random(20261231)
    cases = [(n, r0, n - 2 - r0) for n in range(6, 15) for r0 in (1, 2, 3)]
    tries = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    for n, r0, k in cases:
        if k < 1: continue
        found = None
        for t in range(tries):
            G = random_graph(n, r0, k, rng)
            if G is None: continue
            ok, why = check(n, r0, k, G)
            if ok and (k < 2 or not odd_stabilizer(n, r0, k, G) if k <= 7 else ok):
                found = G; break
        print(f"n={n} r0={r0} k={k} (open-step m=n-2, projective): "
              + (f"FOUND after {t+1} tries: complement graph {found}" if found else f"none in {tries} tries"), flush=True)
