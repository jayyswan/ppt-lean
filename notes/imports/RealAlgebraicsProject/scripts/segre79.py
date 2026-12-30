# segre79.py: on a quadric surface S = {q' = 0} in P(Lambda) write S = P^1 x P^1 and each coordinate form z_i|S as a
# 2x2 matrix M_i (z_i = s^T M_i t); print |det M_i| / |M_i|^2 (0 means z_i|S = a_i(s) b_i(t), rank 1).
# Usage: python3 segre79.py c <seed>   (complex solutions of quad79.py c, factor t = q')
#        python3 segre79.py r <r> <seed> <k>   (real solution k of quad79.py r)
import sys, numpy as np
from blocks79 import rels
src = open('quad79.py').read()
exec(src.split("\nif mode == 'c':")[0].replace("mode = sys.argv[1]", "mode = 'x'"))
def to_segre(Z, Sp):
    lam, U = np.linalg.eig(Sp)
    # orthonormalise w.r.t. the bilinear form (distinct eigenvalues -> u_i^T u_j = 0)
    U = U / np.sqrt(np.sum(U*U, axis=0))
    W = (U * np.sqrt(lam.astype(complex))).T          # xi = W x, q' = sum xi^2
    # y = (y0,y1,y2,y3) with q' = y0 y3 - y1 y2:  xi1 = (y0+y3)/2, xi2 = (y0-y3)/(2i), xi3 = (y1-y2)/2, xi4 = (y1+y2)/(2i)
    Ay = np.array([[.5, 0, 0, .5], [1/(2j), 0, 0, -1/(2j)], [0, .5, -.5, 0], [0, 1/(2j), 1/(2j), 0]])
    Xy = np.linalg.solve(W, Ay)                        # x = Xy y
    C = Z @ Xy                                         # n x 4: z_i = C_i . y
    out = []
    for c in C:
        M = np.array([[c[0], c[1]], [c[2], c[3]]])
        out.append(abs(np.linalg.det(M)) / np.linalg.norm(M)**2)
    # check: q'(Xy y) = y0 y3 - y1 y2 on random y
    y = np.random.default_rng(1).normal(size=4) + 0j
    x = Xy @ y
    err = abs(x @ Sp @ x - (y[0]*y[3] - y[1]*y[2]))
    return np.array(out), err
if sys.argv[1] == 'c':
    d = np.load(f'quad79_c_{sys.argv[2]}.npz')
    for k in range(len(d['Z'])):
        Z = d['Z'][k]
        for name, v in (('q', d['s'][k]), ("q'", d['t'][k])):
            dets, err = to_segre(Z, qmat(v))
            print(k, name, f"triples {len(rels(Z))} chk {err:.1e} det ratios", np.round(dets, 4))
else:
    r, seed, kk = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    sys.argv = ['quad79.py', 'r', str(r), str(seed), '0']
    exec(src.split("    out = []\n    for st in range(starts):")[0])
    u = np.load(f'quad79_r{r}_{seed}.npy')[kk]
    Qm = lam_of(u); Z = T @ Qm
    s = u[32:42]/np.linalg.norm(u[32:42]); t = u[42:52]
    for name, v in (('q', s), ("q'", t)):
        dets, err = to_segre(Z, qmat(v).astype(complex))
        print(name, f"chk {err:.1e} det ratios", np.round(dets, 4))
