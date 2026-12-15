"""N5E_orbits.py -- combine the saved partial monodromy maps N5E_maps_*.npy: orbits of the
generated groupoid, cycle types of the complete permutations, and N5E_perms.txt (complete
permutations, 1-based) for a group-order computation.  [numerical]"""
import glob
import numpy as np
maps = np.vstack([np.load(f) for f in sorted(glob.glob("N5E_maps_*.npy"))])
N = maps.shape[1]
parent = list(range(N))
def root(i):
    while parent[i] != i:
        parent[i] = parent[parent[i]]; i = parent[i]
    return i
for m in maps:
    for i, j in enumerate(m):
        if j >= 0:
            parent[root(i)] = root(int(j))
sizes = {}
for i in range(N):
    sizes[root(i)] = sizes.get(root(i), 0) + 1
print(len(maps), "loops; orbit sizes:", sorted(sizes.values(), reverse=True))
perms = [m for m in maps if (m >= 0).all() and len(set(m)) == N]
with open("N5E_perms.txt", "w") as f:
    for m in perms:
        seen = np.zeros(N, bool); cyc = []
        for i in range(N):
            if not seen[i]:
                c, j = 0, i
                while not seen[j]:
                    seen[j] = True; j = m[j]; c += 1
                cyc.append(c)
        print("complete permutation, cycle type:", sorted(cyc, reverse=True))
        f.write(" ".join(str(int(i) + 1) for i in m) + "\n")
