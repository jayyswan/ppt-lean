# margin79.py: genuineness margins of converged real solutions of quad79.py r (rel.res < 1e-8):
#   tri = min over coordinate triples of s3/s1 of the 3 x 4 row block (0: a relation of support <= 3, e.g. a block or
#         a pair), quad = min over 4-subsets of s4/s1 (0: a support-4 relation), stab = |Stab_{S_9}(Lambda)|,
#   signatures of q, q'. A solution is called clean if tri > 1e-3, quad > 1e-3 and stab = 1.
# Usage: python3 margin79.py <r> <seed> [<seed> ...]
import sys, itertools, numpy as np
from stab79 import stab
r = int(sys.argv[1]); seeds = [int(x) for x in sys.argv[2:]]
src = open('quad79.py').read()
def sig(e):
    mx = np.max(np.abs(e)); return (int(np.sum(e > 1e-6*mx)), int(np.sum(e < -1e-6*mx)))
tally = {}
for sd in seeds:
    sys.argv = ['quad79.py', 'r', str(r), str(sd), '0']
    exec(src.split("    out = []\n    for st in range(starts):")[0])
    U = np.load(f'quad79_r{r}_{sd}.npy')
    for k, u in enumerate(U):
        Qm = lam_of(u); f0 = Q4(T @ (Qm @ X)).real
        rel = np.linalg.norm(res(u)) / np.linalg.norm(f0)
        if rel > 1e-8: continue
        Z = T @ Qm; rows = Z / np.abs(Z).max()
        def ratio(ix, j):
            sv = np.linalg.svd(rows[list(ix)], compute_uv=False); return sv[j] / sv[0]
        tri = min(ratio(t, 2) for t in itertools.combinations(range(9), 3))
        quad = min(ratio(t, 3) for t in itertools.combinations(range(9), 4))
        st = len(stab(Z))
        s = u[32:42]/np.linalg.norm(u[32:42]); t = u[42:52]
        sg = tuple(sorted([sig(np.linalg.eigvalsh(qmat(s))), sig(np.linalg.eigvalsh(qmat(t)))]))
        clean = tri > 1e-3 and quad > 1e-3 and st == 1
        tally[(sg, clean)] = tally.get((sg, clean), 0) + 1
        print(f"seed {sd} #{k}: res {rel:.0e} sigs {sg} tri {tri:.1e} quad {quad:.1e} |Stab| {st} {'CLEAN' if clean else ''}", flush=True)
print(f"r = {r} tally (signatures, clean): {tally}")
