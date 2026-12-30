"""Session 104: certificate for tw(G) >= 14, G the dual graph in graph104.txt.
Reruns MMD+ ('least-c' rule) tracking branch sets, keeps the minor H at the step where the
recorded minimum degree is largest, and writes its branch sets to minor104.txt.  Then checks
the certificate independently of the search: branch sets are disjoint, each induces a connected
subgraph of G, and the minor (adjacency between branch sets) has minimum degree >= the bound.
Since tw(minor) <= tw(G) and tw >= min degree, tw(G) >= bound.  Usage: python3 cert104.py"""
import random, networkx as nx

lines = open("graph104.txt").read().split("\n"); V = int(lines[0])
G = nx.Graph(); G.add_nodes_from(range(1, V + 1))
for ln in lines[1:]:
    if ln.strip():
        u, v, _ = map(int, ln.split()); G.add_edge(u, v)

def run(seed):
    rng = random.Random(seed)
    H = nx.Graph(G); bs = {v: {v} for v in G}; best, bestsets = 0, None
    while H.number_of_nodes() > 1:
        dmin = min(d for _, d in H.degree())
        if dmin > best:
            best, bestsets = dmin, [set(s) for s in bs.values()]
        v = rng.choice([w for w, d in H.degree() if d == dmin]); nb = list(H.neighbors(v))
        u = min(nb, key=lambda w: (len(set(H.neighbors(w)) & set(nb)), rng.random()))
        H = nx.contracted_nodes(H, u, v, self_loops=False); bs[u] |= bs.pop(v)
    return best, bestsets

best, sets = max((run(s) for s in range(200)), key=lambda t: t[0])
with open("minor104.txt", "w") as f:
    for s in sets: f.write(" ".join(map(str, sorted(s))) + "\n")
# independent check
owner = {}
for i, s in enumerate(sets):
    for v in s:
        assert v not in owner; owner[v] = i
    assert nx.is_connected(G.subgraph(s))
adj = {i: set() for i in range(len(sets))}
for u, v in G.edges():
    if owner[u] != owner[v]: adj[owner[u]].add(owner[v]); adj[owner[v]].add(owner[u])
mind = min(len(a) for a in adj.values())
print("minor: branch sets", len(sets), " sizes", sorted(len(s) for s in sets),
      " covers all vertices:", len(owner) == V)
print("certified: minor min degree =", mind, "=> tw(G) >=", mind, "(search said", best, ")")
