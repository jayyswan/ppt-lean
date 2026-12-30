"""Session 104: treewidth bounds for the dual graph of the a -> 0 stable limit of X_{PGammaL(2,8)}
(fact-7 pencil).  Input: graph104.txt from deg104.g (first line V, then 'u v len' per edge,
one line per node of the admissible cover).  Prints the simple-graph size, degeneracy-type lower
bounds (MMD+: minor-min-degree with min-d contraction; contraction degeneracy) and heuristic upper
bounds (networkx min-degree, min-fill-in).  Usage: python3 tw104.py [graph104.txt]"""
import sys, itertools, random
import networkx as nx
from networkx.algorithms.approximation import treewidth_min_degree, treewidth_min_fill_in

fn = sys.argv[1] if len(sys.argv) > 1 else "graph104.txt"
lines = open(fn).read().split("\n")
V = int(lines[0])
Gm = nx.MultiGraph(); Gm.add_nodes_from(range(1, V + 1))
for ln in lines[1:]:
    if ln.strip():
        u, v, l = map(int, ln.split()); Gm.add_edge(u, v, length=l)
G = nx.Graph(Gm)
print("multigraph V,E:", Gm.number_of_nodes(), Gm.number_of_edges(), " simple E:", G.number_of_edges(),
      " connected:", nx.is_connected(G), " bipartite:", nx.is_bipartite(G))
print("degree sequence (simple):", sorted((d for _, d in G.degree()), reverse=True))

def mmd_plus(G0, rule, seed=0):
    """Minor-min-width lower bound: repeatedly take a min-degree vertex v, record its degree,
    contract it into a neighbour chosen by `rule`.  The max recorded degree is a lower bound for tw
    (every minor has tw <= tw(G) and tw >= min degree)."""
    rng = random.Random(seed)
    H = nx.Graph(G0); best = 0
    while H.number_of_nodes() > 1:
        dmin = min(d for _, d in H.degree())
        cands = [v for v, d in H.degree() if d == dmin]
        v = rng.choice(cands)
        best = max(best, dmin)
        nb = list(H.neighbors(v))
        if not nb:
            H.remove_node(v); continue
        if rule == "min-d":
            u = min(nb, key=lambda w: (H.degree(w), rng.random()))
        elif rule == "least-c":
            u = min(nb, key=lambda w: (len(set(H.neighbors(w)) & set(nb)), rng.random()))
        else:
            u = rng.choice(nb)
        H = nx.contracted_nodes(H, u, v, self_loops=False)
    return best

lbs = {}
for rule in ["min-d", "least-c", "rand"]:
    lbs[rule] = max(mmd_plus(G, rule, s) for s in range(200))
print("lower bounds (MMD+ over 200 tie-break seeds):", lbs)
ub1, _ = treewidth_min_degree(G); ub2, _ = treewidth_min_fill_in(G)
print("upper bounds: min-degree", ub1, " min-fill-in", ub2)
