# rcls79.py: classify saved real solutions of quad79.py r <r> <seed> <starts> (reads quad79_r<r>_<seed>.npy).
# Prints for each solution with rel.res < 1e-8: signatures of q, q', block relations (triples of rank <= 2), and
# whether any proportional pairs or identically vanishing p_k occur.
import sys, numpy as np
r = int(sys.argv[1]); seed = int(sys.argv[2])
sys.argv = ['quad79.py', 'r', str(r), str(seed), '0']
src = open('quad79.py').read()
exec(src.split("    out = []\n    for st in range(starts):")[0])
from blocks79 import rels
U = np.load(f'quad79_r{r}_{seed}.npy')
def sig(e):
    mx = np.max(np.abs(e)); return (int(np.sum(e > 1e-6*mx)), int(np.sum(e < -1e-6*mx)))
for k, u in enumerate(U):
    Qm = lam_of(u)
    f0 = Q4(T @ (Qm @ X)).real
    rel = np.linalg.norm(res(u)) / np.linalg.norm(f0)
    if rel > 1e-8: continue
    s = u[32:42]/np.linalg.norm(u[32:42]); t = u[42:52]
    Z = T @ Qm
    print(k, f"res {rel:.1e} sig q {sig(np.linalg.eigvalsh(qmat(s)))} sig q' {sig(np.linalg.eigvalsh(qmat(t)))} "
          f"triples {[tr for tr, c in rels(Z)]}  p_k==0 {pk_identically(Z)}")
