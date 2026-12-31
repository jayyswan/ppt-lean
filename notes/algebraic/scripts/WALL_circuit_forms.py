#!/usr/bin/env python3
"""Criterion of Wall-Canonical-Forms.md §3: an alternating monomial canonical form on the open-step
helper variety exists iff the complement graph G (2(n+m)-2 edges, rows x columns) is a bipartite
2-dimensional rigidity circuit with helper column degrees even >= 4 (rational column degree >= 4 if r0 = 1)
and no odd helper-column automorphism.  Independence is tested with the (2,3) pebble game.
Cross-checked against the flat-by-flat test of WALL_monomial_forms.py for n <= 9.
"""
import random, sys, itertools

def pebble_independent(nv, edges):
    """(2,3)-pebble game: True iff edge set is (2,3)-sparse (Laman independent)."""
    peb = [2] * nv
    out = [[] for _ in range(nv)]   # directed edges u->v stored at u
    def find_pebble(start, forbid):
        # DFS from start along directed edges to a vertex (not in forbid) with a free pebble; reverse path
        stack = [start]; parent = {start: None}
        while stack:
            u = stack.pop()
            if u not in forbid and peb[u] > 0 and u != start:
                # reverse path
                v = u
                peb[u] -= 1
                while parent[v] is not None:
                    p = parent[v]
                    out[p].remove(v); out[v].append(p)
                    v = p
                peb[start] += 1
                return True
            for v in out[u]:
                if v not in parent:
                    parent[v] = u; stack.append(v)
        return False
    for (u, v) in edges:
        # gather 4 pebbles on u, v
        while peb[u] + peb[v] < 4:
            if peb[u] < 2:
                if not find_pebble(u, {v}): break
            elif peb[v] < 2:
                if not find_pebble(v, {u}): break
        if peb[u] + peb[v] < 4:
            return False
        if peb[u] > 0:
            peb[u] -= 1; out[u].append(v)
        else:
            peb[v] -= 1; out[v].append(u)
    return True

def is_circuit(nv, edges):
    if len(edges) != 2 * nv - 2: return False
    for t in range(len(edges)):
        if not pebble_independent(nv, edges[:t] + edges[t + 1:]): return False
    return True

def conditions(n, r0, k, G):
    m = r0 + k
    degc = [0] * m
    for i, j in G: degc[j] += 1
    if any(degc[j] % 2 or degc[j] < 4 for j in range(r0, m)): return False
    if r0 == 1 and degc[0] < 4: return False
    if r0 >= 2 and any(degc[j] < 3 for j in range(r0)): return False
    # no odd automorphism: helper columns with pairwise distinct neighbourhoods suffice
    nb = [frozenset(i for i, jj in G if jj == j) for j in range(r0, m)]
    if len(set(nb)) < k: return None   # undecided (would need finer test)
    edges = [(i, n + j) for i, j in G]
    return is_circuit(n + m, edges)

def random_graph(n, r0, k, rng):
    sys.path.insert(0, '.')
    import WALL_monomial_forms as mf
    return mf.random_graph(n, r0, k, rng)

if __name__ == "__main__":
    rng = random.Random(20261231)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    # cross-check with the flat test for small n
    import WALL_monomial_forms as mf
    agree = 0; tot = 0
    for n in range(6, 10):
        for r0 in (1, 2, 3):
            k = n - 2 - r0
            for _ in range(15):
                G = mf.random_graph(n, r0, k, rng)
                if G is None: continue
                c1 = conditions(n, r0, k, G)
                if c1 is None: continue
                c2 = mf.check(n, r0, k, G)[0]
                tot += 1; agree += (c1 == c2)
    print(f"cross-check circuit criterion vs flat test, 6<=n<=9: {agree}/{tot} agree")
    for n in range(6, N + 1):
        row = []
        for r0 in (1, 2, 3):
            k = n - 2 - r0
            ok = False
            for t in range(60):
                G = mf.random_graph(n, r0, k, rng)
                if G is not None and conditions(n, r0, k, G):
                    ok = True; break
            row.append(f"r0={r0}:{'yes' if ok else 'no'}({t+1})")
        print(f"n={n}: " + "  ".join(row), flush=True)
