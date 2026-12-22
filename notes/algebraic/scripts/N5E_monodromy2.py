"""N5E_monodromy2.py -- as N5E_monodromy.py, but failed paths are re-tracked in a second random
plane/point chart, and the partial maps are saved (N5E_maps_<seed>.npy) so that several runs
can be combined.  Usage: py N5E_monodromy2.py seed nloops R.  [numerical]"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs, pop_force
from N5E_core import pack, track, newton, residual, find_index, rc
from N5E_target import target_family

n = 9
G = np.load(os.path.join(HERE, "N5E_G2.npy"))
S = np.load(os.path.join(HERE, "N5E_sols2.npy"))
N = len(S)
pop_force()
seed = int(sys.argv[1]); nloops = int(sys.argv[2]); R = float(sys.argv[3])
MAPS_FILE = os.path.join(HERE, "N5E_maps_%d.npy" % seed)
guard_outputs(MAPS_FILE)
rng = np.random.default_rng(seed)
G3 = rc(np.random.default_rng(seed + 1000), 4, 4)
CH = 12
D = 1 / np.linalg.norm(target_family(np.array([1.0, 0, 0]))[0] + 0j, axis=0)


def V_of(ab):
    B0, B1 = target_family(np.array([1.0, ab[0], ab[1]]))
    return pack(B0 * D, B1 * D, np.ones(n), np.zeros(n))


def geom(Z, Gc):
    lam, p2, p3 = Z[:, :3], Z[:, 3], Z[:, 4]
    m = Gc.T[None, :3, :] + lam[:, :, None] * Gc[:, 3][None, None, :]
    pi = m[:, 0] + p2[:, None] * m[:, 1] + p3[:, None] * m[:, 2]
    nu = np.array([np.linalg.svd(mm)[2][-1].conj() for mm in m])
    return nu, pi


def rechart(Z, Gf, Gt):
    nu, pi = geom(Z, Gf)
    lam = -(nu @ Gt[:, :3]) / (nu @ Gt[:, 3])[:, None]
    out = []
    for k in range(len(Z)):
        m = Gt[:, :3].T + lam[k][:, None] * Gt[:, 3][None, :]
        c = np.linalg.lstsq(m.T, pi[k], rcond=None)[0]
        out.append([*lam[k], c[1] / c[0], c[2] / c[0], Z[k, 5]])
    return np.array(out).reshape(-1, 6)


def run_loop(Z, legs, Gc):
    ok = np.ones(len(Z), bool)
    for a0, a1 in legs:
        for k in range(CH):
            a = a0 + (a1 - a0) * k / CH
            b = a0 + (a1 - a0) * (k + 1) / CH
            Z, o = track(Z, V_of(a), V_of(b), Gc, n, hmin=1e-13)
            ok &= o
    return Z, ok


V0 = V_of(np.zeros(2, complex))
maps = []
for L in range(nloops):
    p1 = R * (rng.normal(size=2) + 1j * rng.normal(size=2))
    p2 = R * (rng.normal(size=2) + 1j * rng.normal(size=2))
    legs = ((np.zeros(2, complex), p1), (p1, p2), (p2, np.zeros(2, complex)))
    Z, ok = run_loop(S.copy(), legs, G)
    bad = np.where(~ok)[0]
    if bad.size:
        Zs = newton(rechart(S[bad], G, G3), V0, G3, n)
        Zb, okb = run_loop(Zs, legs, G3)
        if okb.any():
            back = newton(rechart(Zb[okb], G3, G), V0, G, n)
            Z[bad[okb]] = back
            ok[bad[okb]] = True
    Z[ok] = newton(Z[ok], V0, G, n)
    img = np.array([find_index(z, S) if o else -1 for z, o in zip(Z, ok)])
    maps.append(img)
    np.save(MAPS_FILE, np.array(maps))
    good = img >= 0
    print(f"seed {seed} loop {L}: failed {int((~good).sum())} (first pass {bad.size}), "
          f"moved {int((img[good] != np.arange(N)[good]).sum())}, "
          f"injective {len(set(img[good])) == good.sum()}", flush=True)
