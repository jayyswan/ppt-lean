"""N5E_orbits.py -- combine the saved partial monodromy maps N5E_maps_*.npy: orbits of the
generated groupoid, cycle types of the complete permutations, and N5E_perms.txt (complete
permutations, 1-based) for a group-order computation.  [numerical]"""
import glob
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.perms import UnionFind, cycle_type
maps = np.vstack([np.load(f) for f in sorted(glob.glob(os.path.join(HERE, "N5E_maps_*.npy")))])
N = maps.shape[1]
uf = UnionFind(N)
for m in maps:
    for i, j in enumerate(m):
        if j >= 0:
            uf.union(i, int(j))
print(len(maps), "loops; orbit sizes:", uf.class_sizes())
perms = [m for m in maps if (m >= 0).all() and len(set(m)) == N]
with open(os.path.join(HERE, "N5E_perms.txt"), "w") as f:
    for m in perms:
        print("complete permutation, cycle type:", sorted(cycle_type(m), reverse=True))
        f.write(" ".join(str(int(i) + 1) for i in m) + "\n")
