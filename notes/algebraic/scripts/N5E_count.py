"""N5E_count.py -- Eckardt count along a line of the spinor P^3 of L's at the certificate x.
1. monodromy-solve a random family of the same shape (9 cubes, two constant + two linear basis
   vectors, constant weights) -> N_gen;
2. straight-line parameter homotopy N_gen paths -> the actual family (weights 1);
3. report finite nonsingular endpoints, distinct s, real s.  Saves N5E_sols.npy, N5E_G.npy
   (refuses to overwrite them unless --force is given).
[numerical]"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs, pop_force
from N5E_core import *
from N5E_target import target_family
OUT = {k: os.path.join(HERE, "N5E_%s.npy" % k) for k in ("sols", "G", "Sgen", "Vgen")}
pop_force()
guard_outputs(*OUT.values())
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 3
rng = np.random.default_rng(seed)
n = 9
G = rc(rng, 4, 4)
mask = {'B1': np.zeros((n, 4), bool), 'w0': np.ones(n, bool), 'w1': np.zeros(n, bool)}
mask['B1'][:, 2:] = True
z0, Vg = start_pair(mask, rng, n, G)
S = monodromy_solve(z0, Vg, G, n, rng, mask, stable=int(sys.argv[2]) if len(sys.argv) > 2 else 5)
print("N_gen (generic member of the shape):", len(S), flush=True)
B0, B1 = target_family(np.array([1.0, 0.0, 0.0]))
Vt = pack(B0, B1, np.ones(n), np.zeros(n))
Z, ok = track(S, Vg, Vt, G, n, hmin=1e-12)
print("paths to target: ok", ok.sum(), "failed/diverged", (~ok).sum())
Zt = newton(Z[ok], Vt, G, n)
res = residual(Zt, Vt, G, n)
cond = np.array([np.linalg.cond(J(z[None], Vt[None], G, n)[0]) for z in Zt])
good = (res < 1e-8) & (cond < 1e10)
Zg = Zt[good]
keep = []
for z in Zg:
    if find_index(z, np.array(keep).reshape(-1, 6)) < 0:
        keep.append(z)
keep = np.array(keep)
print("finite nonsingular distinct endpoints:", len(keep), " (singular/bad:", (~good).sum(), ")")
svals = keep[:, 5]
order = np.argsort(np.abs(svals))
print("distinct s values:", len(np.unique(np.round(svals, 7))))
real = np.abs(svals.imag) < 1e-8 * (1 + np.abs(svals))
print("real s values:", np.sort(svals[real].real))
print("|s| range:", np.abs(svals).min(), np.abs(svals).max())
np.save(OUT["sols"], keep); np.save(OUT["G"], G); np.save(OUT["Sgen"], S); np.save(OUT["Vgen"], Vg)
