# wchk80.py (session 80): local dimension (rank of the unsliced Jacobian) and cleanness of every witness point
# in mono80_<k>.npz; points on other (larger) components show up as dimension > d.
import sys, numpy as np
k_in = int(sys.argv[1])
sys.argv = ['mono80.py', str(k_in), '0']
exec(open('mono80.py').read().split("if __name__ == '__main__':")[0])
from blocks79 import rels, rels4
Dm = np.load(f'mono80_{k_in}.npz'); F = Dm['F']; W = Dm['W']; v0 = Dm['v0']; C0 = cn @ v0[16:26]
from collections import Counter
dims = []; tri = []
for w in W:
    R, J = RJ(w); sv = np.linalg.svd(J, compute_uv=False)
    dims.append(36 - int(np.sum(sv > 1e-8 * sv[0])))
    Z = Zof(w); tri.append(len(rels(Z, 1e-6)) + len(rels4(Z, 1e-6)))
print('|W|', len(W), 'local dims', Counter(dims), 'small-support relations', Counter(tri))
print('first 40 dims in order of discovery:', dims[:40])
idx_bad = [i for i, x in enumerate(dims) if x != dims[0]]
print('first index with a different dim:', idx_bad[:5])
