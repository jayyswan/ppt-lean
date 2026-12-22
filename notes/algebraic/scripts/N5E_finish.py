"""N5E_finish.py -- complete the target endpoint set: re-track all 150 generic solutions to the
actual family through several random complex detours (smaller steps), union the endpoints.
Rewrites N5E_sols.npy in place, so it needs --force.  [numerical]"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs
from N5E_core import *
from N5E_target import target_family
SOLS = os.path.join(HERE, "N5E_sols.npy")
guard_outputs(SOLS)                 # this run extends N5E_sols.npy in place
n = 9
G = np.load(os.path.join(HERE, "N5E_G.npy")); S = np.load(os.path.join(HERE, "N5E_Sgen.npy")); Vg = np.load(os.path.join(HERE, "N5E_Vgen.npy"))
known = np.load(SOLS)
B0, B1 = target_family(np.array([1.0, 0.0, 0.0]))
Vt = pack(B0, B1, np.ones(n), np.zeros(n))
print("column norms B0", np.linalg.norm(B0, axis=0).round(3), "B1", np.linalg.norm(B1, axis=0).round(3))
rng = np.random.default_rng(99)
mask = {'B1': np.zeros((n, 4), bool), 'w0': np.ones(n, bool), 'w1': np.zeros(n, bool)}
mask['B1'][:, 2:] = True
allend = list(known)
for trial in range(4):
    Vm = perturb(0.5 * (Vg + Vt), rng, n, mask, scale=0.5)
    Z1, o1 = track(S, Vg, Vm, G, n, hmax=0.02, hmin=1e-13)
    Z2, o2 = track(Z1[o1], Vm, Vt, G, n, hmax=0.02, hmin=1e-13)
    Zt = newton(Z2[o2], Vt, G, n)
    res = residual(Zt, Vt, G, n)
    cond = np.array([np.linalg.cond(J(z[None], Vt[None], G, n)[0]) for z in Zt])
    new = 0
    for z, rr, cc in zip(Zt, res, cond):
        if rr < 1e-8 and cc < 1e10 and find_index(z, np.array(allend)) < 0:
            allend.append(z); new += 1
    bad = [(rr, cc, np.linalg.norm(z)) for z, rr, cc in zip(Zt, res, cond) if not (rr < 1e-8 and cc < 1e10)]
    print(f"detour {trial}: ok {o1.sum()}->{o2.sum()}, new {new}, total {len(allend)}, "
          f"bad endpoints {[(f'{a:.1e}', f'{b:.1e}', f'{c:.1e}') for a, b, c in bad][:6]}", flush=True)
    if len(allend) >= 150:
        break
allend = np.array(allend)
np.save(SOLS, allend)
sv = allend[:, 5]
real = np.abs(sv.imag) < 1e-8 * (1 + np.abs(sv))
print("target count", len(allend), "distinct s", len(np.unique(np.round(sv, 7))), "real", real.sum())
