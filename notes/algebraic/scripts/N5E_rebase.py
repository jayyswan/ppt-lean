"""N5E_rebase.py -- monodromy over lines through a second base point L' = L(s0) of the same line.

The base line is shared, so loops through L' and loops through L_* generate one group acting on
the same 150 labelled points.  Solutions are moved to the new parametrisation geometrically
(Eckardt point and tangent plane as elements of K (x) R), then refined.  Maps are saved as
N5E_maps_rb<seed>.npy with the labels of N5E_sols2.npy.  Usage: seed nloops R s0.  [numerical]"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs, pop_force
from N5E_core import pack, track, newton, residual, find_index, rc
from N5E_target import target_family, family_through, r as rvec

n = 9
G = np.load(os.path.join(HERE, "N5E_G2.npy"))
S = np.load(os.path.join(HERE, "N5E_sols2.npy"))
N = len(S)
pop_force()
seed, nloops, R, s0 = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
MAPS_FILE = os.path.join(HERE, "N5E_maps_rb%d.npy" % seed)
guard_outputs(MAPS_FILE)
rng = np.random.default_rng(seed)
G3 = rc(np.random.default_rng(seed + 1000), 4, 4)
CH = 12
B0, B1 = target_family(np.array([1.0, 0, 0]))
D = 1 / np.linalg.norm(B0 + 0j, axis=0)
base = (B0[:, 1], B0[:, 2] + s0 * B1[:, 2], B0[:, 3] + s0 * B1[:, 3])   # L(s0) = <r, nn, a1', a2'>
B0n, B1n = family_through(base, np.array([1.0, 0, 0]))
Dn = 1 / np.linalg.norm(B0n + 0j, axis=0)


def V_of(ab):
    b0, b1 = family_through(base, np.array([1.0, ab[0], ab[1]]))
    return pack(b0 * Dn, b1 * Dn, np.ones(n), np.zeros(n))


def chart_pts(Z, Gc, Bm_list):
    """element vectors of the Eckardt point and plane basis for each solution."""
    out = []
    for z, Bm in zip(Z, Bm_list):
        m = Gc[:, :3].T + z[:3, None] * Gc[:, 3][None, :]
        pi = m[0] + z[3] * m[1] + z[4] * m[2]
        out.append((Bm @ pi, [Bm @ mj for mj in m]))
    return out


def to_new(z):
    s = z[5]
    Bm = (B0 + s * B1) * D
    Pe, Es = chart_pts([z], G, [Bm])[0]
    a1n, a2n = B0n[:, 2], B0n[:, 3]
    b2n, b1n = -B1n[:, 2], B1n[:, 3]
    M = np.stack([rvec, B0n[:, 1], a1n, a2n, -b2n, b1n], axis=1)
    c = np.linalg.lstsq(M, Pe, rcond=None)[0]
    sp = c[4] / c[2] if abs(c[2]) > abs(c[3]) else c[5] / c[3]
    Bmn = (B0n + sp * B1n) * Dn
    cp = np.array([np.linalg.lstsq(Bmn, e, rcond=None)[0] for e in Es])   # 3 x 4
    nu = np.linalg.svd(cp)[2][-1].conj()
    pin = np.linalg.lstsq(Bmn, Pe, rcond=None)[0]
    lam = -(nu @ G[:, :3]) / (nu @ G[:, 3])
    mm = G[:, :3].T + lam[:, None] * G[:, 3][None, :]
    cc = np.linalg.lstsq(mm.T, pin, rcond=None)[0]
    return np.array([*lam, cc[1] / cc[0], cc[2] / cc[0], sp])


V0 = V_of(np.zeros(2, complex))
Sn = newton(np.array([to_new(z) for z in S]), V0, G, n)
res = residual(Sn, V0, G, n)
dist = min(np.linalg.norm(Sn[i] - Sn[j]) for i in range(N) for j in range(i))
print(f"transferred: max residual {res.max():.1e}, min pairwise distance {dist:.2e}, "
      f"s' of the three stragglers {np.round(Sn[[5, 11, 101], 5], 4)}", flush=True)
assert res.max() < 1e-8 and dist > 1e-6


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


maps = []
for L in range(nloops):
    p1 = R * (rng.normal(size=2) + 1j * rng.normal(size=2))
    p2 = R * (rng.normal(size=2) + 1j * rng.normal(size=2))
    legs = ((np.zeros(2, complex), p1), (p1, p2), (p2, np.zeros(2, complex)))
    Z, ok = run_loop(Sn.copy(), legs, G)
    bad = np.where(~ok)[0]
    if bad.size:
        Zb, okb = run_loop(newton(rechart(Sn[bad], G, G3), V0, G3, n), legs, G3)
        if okb.any():
            Z[bad[okb]] = newton(rechart(Zb[okb], G3, G), V0, G, n)
            ok[bad[okb]] = True
    Z[ok] = newton(Z[ok], V0, G, n)
    img = np.array([find_index(z, Sn) if o else -1 for z, o in zip(Z, ok)])
    maps.append(img)
    np.save(MAPS_FILE, np.array(maps))
    g = img >= 0
    print(f"rebase seed {seed} loop {L}: failed {int((~g).sum())}, moved "
          f"{int((img[g] != np.arange(N)[g]).sum())}, stragglers -> {img[[5, 11, 101]]}", flush=True)
