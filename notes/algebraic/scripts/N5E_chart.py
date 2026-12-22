"""N5E_chart.py -- move the target solutions to a new random chart G' and column-normalised
coordinates, then re-run detours from the generic set and refine everything in the new chart,
to settle whether the near-singular endpoints are chart artefacts.  Writes N5E_sols2.npy and
N5E_G2.npy (refuses to overwrite them unless --force is given).  [numerical]"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs
from N5E_core import *
from N5E_target import target_family
OUT_SOLS, OUT_G = os.path.join(HERE, "N5E_sols2.npy"), os.path.join(HERE, "N5E_G2.npy")
guard_outputs(OUT_SOLS, OUT_G)
n = 9
G = np.load(os.path.join(HERE, "N5E_G.npy")); S = np.load(os.path.join(HERE, "N5E_Sgen.npy")); Vg = np.load(os.path.join(HERE, "N5E_Vgen.npy"))
sols = np.load(os.path.join(HERE, "N5E_sols.npy"))
B0, B1 = target_family(np.array([1.0, 0.0, 0.0]))
D = 1 / np.linalg.norm(B0 + 0j, axis=0)            # column scaling (B1 cols 0,1 are zero)
Vt = pack(B0, B1, np.ones(n), np.zeros(n))
Vt2 = pack(B0 * D, B1 * D, np.ones(n), np.zeros(n))   # c' = c / D
rng = np.random.default_rng(2024)
G2 = rc(rng, 4, 4)

def geom(Z, G):
    """(plane normal covector, point) in c-coordinates."""
    lam, p2, p3 = Z[:, :3], Z[:, 3], Z[:, 4]
    m = G.T[None, :3, :] + lam[:, :, None] * G[:, 3][None, None, :]
    pi = m[:, 0] + p2[:, None] * m[:, 1] + p3[:, None] * m[:, 2]
    nu = np.array([np.linalg.svd(mm)[2][-1].conj() for mm in m])   # nu . m_j = 0
    return nu, pi

def to_chart(nu, pi, s, G):
    lam = -(nu @ G[:, :3]) / (nu @ G[:, 3])[:, None]
    out = []
    for k in range(len(s)):
        m = G[:, :3].T + lam[k][:, None] * G[:, 3][None, :]       # 3 x 4
        coef = np.linalg.lstsq(m.T, pi[k], rcond=None)[0]
        out.append([*lam[k], coef[1] / coef[0], coef[2] / coef[0], s[k]])
    return np.array(out)

def conv(Z, G_from, G_to):
    nu, pi = geom(Z, G_from)
    # c' = c / D : point pi' = pi / D ; plane nu' = nu * D
    return to_chart(nu * D, pi / D, Z[:, 5], G_to)

Z2 = newton(conv(sols, G, G2), Vt2, G2, n)
r2 = residual(Z2, Vt2, G2, n)
print("converted known solutions: max residual", r2.max(), "s drift", np.max(np.abs(Z2[:, 5] - sols[:, 5])))
allend = list(Z2)
mask = {'B1': np.zeros((n, 4), bool), 'w0': np.ones(n, bool), 'w1': np.zeros(n, bool)}
mask['B1'][:, 2:] = True
for trial in range(3):
    Vm = perturb(0.5 * (Vg + Vt), rng, n, mask, scale=0.5)
    Z1, o1 = track(S, Vg, Vm, G, n, hmax=0.02, hmin=1e-13)
    Zb, o2 = track(Z1[o1], Vm, Vt, G, n, hmax=0.02, hmin=1e-13)
    Ze = Zb[o2]
    # convert every endpoint (good or not) into the new chart and refine there
    Zc = newton(conv(Ze, G, G2), Vt2, G2, n, it=30)
    res = residual(Zc, Vt2, G2, n)
    cond = np.array([np.linalg.cond(J(z[None], Vt2[None], G2, n)[0]) for z in Zc])
    new = 0
    for z, rr, cc in zip(Zc, res, cond):
        if rr < 1e-9 and cc < 1e9 and find_index(z, np.array(allend)) < 0:
            allend.append(z); new += 1
    badc = sorted(cc for rr, cc in zip(res, cond) if not (rr < 1e-9 and cc < 1e9))
    print(f"detour {trial}: endpoints {len(Ze)}, new {new}, total {len(allend)}, "
          f"bad (cond) {[f'{c:.1e}' for c in badc]}", flush=True)
allend = np.array(allend)
conds = np.array([np.linalg.cond(J(z[None], Vt2[None], G2, n)[0]) for z in allend])
print("total", len(allend), "max cond", conds.max(), "distinct s", len(np.unique(np.round(allend[:, 5], 7))))
np.save(OUT_SOLS, allend); np.save(OUT_G, G2)
