#!/usr/bin/env python3
"""Wall-Canonical-Forms.md §9 (Theorem C2 at r0 = 3).  Base case and end-to-end check of the anchored induction.
Columns 0,1,2 are the rational columns R1,R2,R3; columns >= 3 are helpers.  Anchor rows (p,q,s,s2), rich row w.
Step (n -> n+1, new row v = n, new helper u = m):
   D_s(G)   = D-move with x1=q, x2=p, x3=s, y1=R1, y2=R2            (for every G in the family)
   D_s2(G*) = same with x3 = s2                                      (one member)
   G''      = D_s(G_rich) with rows v and w swapped                  (one member; v ~ R1,R2,R3 only)
New anchor (v, p, s, s2), same rich row w.
Base: all valid anchored circuits at n = 6 (exhaustive); rank tested exactly mod p with the determinant gradients."""
import itertools, random, sys
sys.path.insert(0, '.')
import WALL_circuit_forms as cf
from WALL_canonical_map_rank_modp import point, rank_modp
from WALL_canonical_map_rank_det import gradient
R1, R2, R3 = 0, 1, 2

def Dmove(n, m, G, q, p, x3):
    G = set(G); v, u = n, m
    assert {(q, R1), (p, R1), (x3, R1), (p, R2)} <= G and len({q, p, x3}) == 3
    return sorted((G - {(q, R1), (p, R2)}) | {(v, R1), (v, R2), (v, u), (q, u), (p, u), (x3, u)})

def swap_rows(G, a, b):
    f = lambda i: b if i == a else a if i == b else i
    return sorted((f(i), j) for i, j in G)

def anchored(G, anc):
    p, q, s, s2 = anc; G = set(G)
    return all((x, R1) in G for x in (p, q, s, s2)) and (p, R2) in G

def rank_family(n, fam, rng, r0=3):
    m = n - 2
    rows = []
    while len(rows) < min(len(fam), n + m - 1):
        Y, z, W = point(n, m, rng)
        rows = []
        for G in fam:
            S = [(i, j) for i in range(n) for j in range(m) if (i, j) not in set(G)]
            g = gradient(n, m, r0, S, W)
            if g: rows.append(g)
    return rank_modp(rows)

def base_family():
    n, m = 6, 4; cells = [(i, j) for i in range(n) for j in range(m)]
    anc = (0, 1, 2, 3); w = 4
    fam, rich = [], None
    for Sc in itertools.combinations(cells, 6):
        G = sorted(set(cells) - set(Sc))
        if not anchored(G, anc): continue
        if not cf.conditions(n, 3, 1, G): continue
        fam.append(G)
        if rich is None and {j for i, j in G if i == w} == {R1, R2, R3}: rich = G
    return fam, rich, anc, w

if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rng = random.Random(23)
    fam, rich, anc, w = base_family()
    print(f"n=6: {len(fam)} valid anchored circuits (anchor p,q,s,s2 = {anc}), rich member found: {rich is not None}")
    n = 6
    # keep a moderate family: rank-generating subset
    while True:
        m = n - 2
        sub = fam if len(fam) <= 3 * (n + m) else [rich] + rng.sample([G for G in fam if G != rich], 3 * (n + m))
        rk = rank_family(n, sub, rng)
        print(f"n={n}: family {len(sub)}, all valid+anchored: "
              f"{all(cf.conditions(n, 3, n - 5, G) and anchored(G, anc) for G in sub)}, "
              f"rank {rk} of {n + m - 1} -> {'FULL' if rk == n + m - 1 else 'deficient'}", flush=True)
        if n == NMAX: break
        p, q, s, s2 = anc
        new = [Dmove(n, m, G, q, p, s) for G in sub]
        Gstar = sub[0]; new.append(Dmove(n, m, Gstar, q, p, s2))
        Dr = Dmove(n, m, rich, q, p, s)
        Gpp = swap_rows(Dr, n, w); new.append(Gpp)
        assert {j for i, j in Gpp if i == n} == {R1, R2, R3}
        rich = Dr; anc = (n, p, s, s2); fam = new; n += 1
