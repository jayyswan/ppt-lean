"""D5: clean monodromy check of the saturated solution set from D5_monodromy.py.

Tracks every solution of the main orbit round K fresh loops W0 -> W1 -> W2 -> W0 with tight step
control (hmax, d1tol below) and NO detours, so each loop is one fixed closed path and acts as a
permutation; paths that fail are simply dropped.  An edge source -> endpoint is kept only if the endpoint is hit by exactly one
source in that loop (the loop then acts injectively there, so no path jumped onto it).
Reports the connected components of the clean-edge graph.  One component covering all the solutions
means the monodromy is transitive: the solutions all lie on one irreducible component.

Usage: py -I D5_monodromy_verify.py IN.npz K OUT.npz
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import sys
import time
import numpy as np
from scipy.spatial import cKDTree
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import D5_monodromy as M

HMAX, D1TOL, NPROC = 0.02, 1e-4, 7


def chunk(args):
    z, W0, W1, W2, tb, seed = args
    rng = np.random.default_rng(seed)
    kw = dict(hmax=HMAX, d1tol=D1TOL)
    z1, ok = M.go(z, W0, W1, rng, tb, depth=0, **kw)
    z2 = z1.copy()
    z2[ok], o = M.go(z1[ok], W1, W2, rng, tb, depth=0, **kw)
    ok[ok] = o
    z3 = z2.copy()
    z3[ok], o = M.go(z2[ok], W2, W0, rng, tb, depth=0, **kw)
    ok[ok] = o
    return z3, ok


def main():
    import multiprocessing as mp
    inp, K, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    d = np.load(inp)
    sols, parent = d['sols'], d['parent']
    u, c = np.unique(parent, return_counts=True)
    sols = sols[parent == u[np.argmax(c)]]
    W0, tb = M.w0()
    # drop lines with an exact pair y_i = -y_j (zeta7-plane points merged by a path jump)
    cu, cv = M.coeffs(sols)
    U, V = cu @ W0, cv @ W0
    pr = np.full(len(sols), np.inf)
    for i in range(9):
        for j in range(i + 1, 9):
            a = np.abs(U[:, i] + U[:, j]) + np.abs(V[:, i] + V[:, j])
            pr = np.minimum(pr, a / (np.abs(U).max(1) + np.abs(V).max(1)))
    print(f'dropping {int((pr < 1e-9).sum())} pair-type lines from the main orbit', flush=True)
    sols = sols[pr >= 1e-9]
    n = len(sols)
    tree = cKDTree(M.rkey(sols))
    rng = np.random.default_rng(99)
    pool = mp.Pool(NPROC)
    rows, cols = [], []
    for L in range(K):
        t0 = time.time()
        W1 = (rng.normal(size=(7, 8)) + 1j * rng.normal(size=(7, 8))) @ tb
        W2 = (rng.normal(size=(7, 8)) + 1j * rng.normal(size=(7, 8))) @ tb
        parts = np.array_split(np.arange(n), NPROC * 4)
        res = pool.map(chunk, [(sols[p], W0, W1, W2, tb, int(rng.integers(1 << 30))) for p in parts])
        z3 = np.vstack([r[0] for r in res])
        ok = np.concatenate([r[1] for r in res])
        zf, rr = M.newton_batch(z3[ok], W0, iters=5)
        src = np.nonzero(ok)[0][rr < 1e-10]
        ends = zf[rr < 1e-10]
        dist, nn = tree.query(M.rkey(ends))
        hit = dist < 1e-6 * (1 + np.linalg.norm(ends, axis=1))
        src, nn = src[hit], nn[hit]
        vals, cnt = np.unique(nn, return_counts=True)
        single = set(vals[cnt == 1].tolist())
        keep = np.array([j in single for j in nn], bool)
        rows += src[keep].tolist()
        cols += nn[keep].tolist()
        g = coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(n, n))
        ncomp, lab = connected_components(g, directed=False)
        big = np.bincount(lab).max()
        print(f'loop {L}: ok {ok.sum()}/{n}, landed on known {hit.sum()}, clean edges {keep.sum()}, '
              f'unknown endpoints {(~hit).sum()}; components {ncomp}, largest {big}, {time.time() - t0:.0f}s',
              flush=True)
        np.savez(out, rows=np.array(rows), cols=np.array(cols), n=n)


if __name__ == '__main__':
    main()
