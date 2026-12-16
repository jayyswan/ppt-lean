"""D5: monodromy of the good lines of X cap H (split model, n = 9), H moving.

X = {sum y = sum y^3 = sum y^5 = 0} in P^8.  For a 7 x 9 matrix W (rows trace-zero), a line in P(rowspace W)
is spanned by u = c_u @ W, v = c_v @ W with c_u = (1, 0, a1..a5), c_v = (0, 1, b1..b5).
Equations: the 10 coefficients of sum (u + s v)^3 and sum (u + s v)^5.

W0 = the D5 hyperplane (rng 11, as in D5_s11lines.py).  Loops W0 -> W1 -> W2 -> W0 with random complex
W1, W2 (straight segments; generic, so they avoid the discriminant).  Every known solution is tracked
round each loop; endpoints are new solutions or images.  A union-find over solutions records the
monodromy orbits.  Saturation (no new solutions for several loops) gives the size of the orbit, which
is the Pluecker degree of the component of S containing it.

Usage: py -I D5_monodromy.py NSEEDSTARTS NLOOPS STALL OUT.npz
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import sys
import time
import numpy as np
from math import comb
from scipy.spatial import cKDTree

ROWS = [(d, j, comb(d, j)) for d in (3, 5) for j in range(d + 1)]


def w0():
    tb = np.zeros((8, 9))
    for i in range(8):
        tb[i, i], tb[i, 8] = 1, -1
    hr = np.random.default_rng(11)
    h = hr.integers(-5, 6, 8).astype(float)
    _, _, vt = np.linalg.svd(h[None, :])
    return (vt[1:] @ tb).astype(complex), tb


def coeffs(z):
    n = z.shape[0]
    cu = np.concatenate([np.ones((n, 1)), np.zeros((n, 1)), z[:, :5]], axis=1)
    cv = np.concatenate([np.zeros((n, 1)), np.ones((n, 1)), z[:, 5:]], axis=1)
    return cu, cv


def system(z, W, dW=None):
    """F (n,10), J (n,10,10), Ft (n,10) [if dW given].  W: (n,7,9) or (7,9)."""
    cu, cv = coeffs(z)
    if W.ndim == 2:
        u, v = cu @ W, cv @ W
        Wt = np.broadcast_to(W[2:].T, (z.shape[0], 9, 5))
    else:
        u = np.einsum('nk,nki->ni', cu, W)
        v = np.einsum('nk,nki->ni', cv, W)
        Wt = np.transpose(W[:, 2:, :], (0, 2, 1))
    n = z.shape[0]
    pu = {k: u ** k for k in range(6)}
    pv = {k: v ** k for k in range(6)}
    F = np.empty((n, 10), complex)
    Du = np.empty((n, 10, 9), complex)
    Dv = np.empty((n, 10, 9), complex)
    for r, (d, j, c) in enumerate(ROWS):
        F[:, r] = c * np.sum(pu[d - j] * pv[j], axis=1)
        Du[:, r] = c * (d - j) * pu[max(d - j - 1, 0)] * pv[j] if d > j else 0
        Dv[:, r] = c * j * pu[d - j] * pv[max(j - 1, 0)] if j > 0 else 0
    J = np.concatenate([Du @ Wt, Dv @ Wt], axis=2)
    if dW is None:
        return F, J
    if dW.ndim == 2:
        dut, dvt = cu @ dW, cv @ dW
    else:
        dut = np.einsum('nk,nki->ni', cu, dW)
        dvt = np.einsum('nk,nki->ni', cv, dW)
    Ft = np.einsum('nri,ni->nr', Du, dut) + np.einsum('nri,ni->nr', Dv, dvt)
    return F, J, Ft


def newton_batch(z, W, iters=60, tol=1e-12):
    z = z.copy()
    for _ in range(iters):
        F, J = system(z, W)
        try:
            dz = np.linalg.solve(J, -F[..., None])[..., 0]
        except np.linalg.LinAlgError:
            dz = np.zeros_like(z)
            for i in range(len(z)):
                try:
                    dz[i] = np.linalg.solve(J[i], -F[i])
                except np.linalg.LinAlgError:
                    dz[i] = np.nan
        nz = np.linalg.norm(dz, axis=1)
        step = np.where(nz > 1.0 + np.linalg.norm(z, axis=1), (1.0 + np.linalg.norm(z, axis=1)) / nz, 1.0)
        z = z + step[:, None] * dz
    F, J = system(z, W)
    res = np.linalg.norm(F, axis=1) / (1 + np.linalg.norm(z, axis=1)) ** 5
    return z, res


def p7_ok(z, W):
    cu, cv = coeffs(z)
    u, v = cu @ W, cv @ W
    m = np.maximum(np.abs(u).max(1), np.abs(v).max(1))[:, None]
    u, v = u / m, v / m
    vals = [np.abs(np.sum((u + s * v) ** 7, axis=1)) for s in (0.3, -0.7 + 0.2j, 1.1j)]
    return np.max(vals, axis=0) > 1e-6


def track(z0, Wa, Wb, hmax=0.04, d1tol=1e-3):
    """Track solutions z0 of system(., Wa) to system(., Wb) along W(t) = Wa + t (Wb - Wa)."""
    n = len(z0)
    dW = Wb - Wa
    z = z0.copy()
    t = np.zeros(n)
    h = np.full(n, hmax / 4)
    ok = np.ones(n, bool)
    active = np.ones(n, bool)
    succ = np.zeros(n, int)
    steps = np.zeros(n, int)

    def rhs(zz, tt):
        Wt = Wa[None] + tt[:, None, None] * dW[None]
        _, J, Ft = system(zz, Wt, dW)
        return np.linalg.solve(J, -Ft[..., None])[..., 0]

    while active.any():
        idx = np.nonzero(active)[0]
        steps[idx] += 1
        cap = idx[steps[idx] > 1500]
        ok[cap] = False
        active[cap] = False
        idx = np.nonzero(active)[0]
        if len(idx) == 0:
            break
        zi, ti, hi = z[idx], t[idx], np.minimum(h[idx], 1 - t[idx])
        try:
            k1 = rhs(zi, ti)
            k2 = rhs(zi + 0.5 * hi[:, None] * k1, ti + 0.5 * hi)
            k3 = rhs(zi + 0.5 * hi[:, None] * k2, ti + 0.5 * hi)
            k4 = rhs(zi + hi[:, None] * k3, ti + hi)
        except np.linalg.LinAlgError:
            # fall back one path at a time is too slow; just halve all steps in this batch
            h[idx] /= 2
            bad = h[idx] < 1e-10
            ok[idx[bad]] = False
            active[idx[bad]] = False
            continue
        zp = zi + (hi[:, None] / 6) * (k1 + 2 * k2 + 2 * k3 + k4)
        tn = ti + hi
        Wt = Wa[None] + tn[:, None, None] * dW[None]
        zc = zp
        good = np.isfinite(zc).all(1)
        d1 = None
        for it in range(3):
            F, J = system(np.where(good[:, None], zc, 0), Wt)
            dz = np.linalg.solve(J + 0 * np.eye(10), -F[..., None])[..., 0]
            nd = np.linalg.norm(dz, axis=1)
            if it == 0:
                d1 = nd
            zc = zc + dz
        scale = 1 + np.linalg.norm(zc, axis=1)
        acc = good & (d1 < d1tol * scale) & ((nd < 1e-6 * scale) | (nd < 1e-3 * d1)) & np.isfinite(nd)
        # accept
        ai = idx[acc]
        z[ai], t[ai] = zc[acc], tn[acc]
        succ[ai] += 1
        grow = ai[succ[ai] >= 3]
        h[grow] = np.minimum(h[grow] * 2, hmax)
        succ[grow] = 0
        ri = idx[~acc]
        h[ri] /= 2
        succ[ri] = 0
        dead = ri[h[ri] < 1e-9]
        ok[dead] = False
        active[dead] = False
        big = ai[np.linalg.norm(z[ai], axis=1) > 1e7]
        ok[big] = False
        active[big] = False
        fin = ai[t[ai] >= 1 - 1e-14]
        active[fin] = False
    return z, ok


def go(z0, Wa, Wb, rng, tb, depth=2, **kw):
    """track with retries: a failed path is re-routed Wa -> Wr -> Wb through a random detour Wr."""
    z, ok = track(z0, Wa, Wb, **kw)
    if depth > 0 and not ok.all():
        bad = np.nonzero(~ok)[0]
        Wr = Wa + Wb
        Wr = 0.5 * Wr + 0.7 * ((rng.normal(size=(7, 8)) + 1j * rng.normal(size=(7, 8))) @ tb)
        zr, okr = go(z0[bad], Wa, Wr, rng, tb, depth - 1, **kw)
        zb, okb = go(zr[okr], Wr, Wb, rng, tb, depth - 1, **kw) if okr.any() else (zr[:0], okr[:0])
        idx = bad[okr]
        z[idx[okb]] = zb[okb]
        ok[idx[okb]] = True
    return z, ok


def loop_chunk(args):
    z, W0, W1, W2, tb, seed = args
    rng = np.random.default_rng(seed)
    z1, ok = go(z, W0, W1, rng, tb)
    z2 = z1.copy()
    z2[ok], ok2 = go(z1[ok], W1, W2, rng, tb)
    ok[ok] = ok2
    z3 = z2.copy()
    z3[ok], ok3 = go(z2[ok], W2, W0, rng, tb)
    ok[ok] = ok3
    return z3, ok


class UF:
    def __init__(self):
        self.p = []

    def add(self):
        self.p.append(len(self.p))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[max(ra, rb)] = min(ra, rb)


def rkey(z):
    return np.concatenate([z.real, z.imag], axis=1)


NPROC = 7


def main():
    import multiprocessing as mp
    pool = mp.Pool(NPROC)
    nstarts, nloops, stall, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    W0, tb = w0()
    rng = np.random.default_rng(2026)
    # seed solutions from random Newton
    zs = (rng.normal(size=(nstarts, 10)) + 1j * rng.normal(size=(nstarts, 10))) * rng.choice([0.3, 1, 3], (nstarts, 1))
    z, res = newton_batch(zs, W0)
    keep = np.isfinite(res) & (res < 1e-10)
    z = z[keep]
    F, J = system(z, W0)
    sv = np.linalg.svd(J, compute_uv=False)
    keep = (sv[:, -1] / sv[:, 0] > 1e-9) & p7_ok(z, W0)
    z = z[keep]
    sols = []
    for zz in z:
        if not sols or np.min(np.linalg.norm(np.array(sols) - zz, axis=1)) > 1e-6 * (1 + np.linalg.norm(zz)):
            sols.append(zz)
    sols = np.array(sols)
    nseed = len(sols)
    print(f'seed solutions (random Newton, {nstarts} starts): {nseed}', flush=True)
    uf = UF()
    for _ in range(nseed):
        uf.add()
    still = 0
    for L in range(nloops):
        t0 = time.time()
        W1 = rng.normal(size=(7, 8)) + 1j * rng.normal(size=(7, 8))
        W2 = rng.normal(size=(7, 8)) + 1j * rng.normal(size=(7, 8))
        W1, W2 = W1 @ tb, W2 @ tb
        n = len(sols)
        nch = max(1, min(NPROC, n // 50))
        parts = np.array_split(np.arange(n), nch)
        res_ = pool.map(loop_chunk, [(sols[pp], W0, W1, W2, tb, int(rng.integers(1 << 30))) for pp in parts])
        z3 = np.vstack([r[0] for r in res_])
        ok = np.concatenate([r[1] for r in res_])
        z3f, res = newton_batch(z3[ok], W0, iters=5)
        good = res < 1e-10
        src = np.nonzero(ok)[0][good]
        ends = z3f[good]
        tree = cKDTree(rkey(sols))
        dist, nn = tree.query(rkey(ends))
        tolv = 1e-6 * (1 + np.linalg.norm(ends, axis=1))
        known = dist < tolv
        for s_, j in zip(src[known], nn[known]):
            uf.union(s_, j)
        cand, csrc = ends[~known], src[~known]
        new = []
        if len(cand):
            # cluster the new endpoints among themselves
            ct = cKDTree(rkey(cand))
            pairs = ct.query_pairs(1e-6 * (1 + np.linalg.norm(cand, axis=1).max()))
            lab = list(range(len(cand)))

            def f_(x):
                while lab[x] != x:
                    lab[x] = lab[lab[x]]
                    x = lab[x]
                return x
            for i_, j_ in pairs:
                ri, rj = f_(i_), f_(j_)
                if ri != rj:
                    lab[max(ri, rj)] = min(ri, rj)
            reps = {}
            for i_ in range(len(cand)):
                r_ = f_(i_)
                if r_ not in reps:
                    reps[r_] = len(new)
                    new.append((cand[i_], csrc[i_]))
                    uf.add()
                uf.union(csrc[i_], n + reps[r_])
        if new:
            sols = np.vstack([sols, np.array([e for e, _ in new])])
        # injectivity check: distinct sources landing on same known endpoint
        _, cnt = np.unique(nn[dist < 1e-6], return_counts=True)
        coll = int((cnt > 1).sum())
        roots = {uf.find(i) for i in range(len(sols))}
        seedroots = {uf.find(i) for i in range(nseed)}
        print(f'loop {L}: tracked {n}, failed {n - len(src)}, new {len(new)}, total {len(sols)}, '
              f'collisions {coll}, orbits {len(roots)}, seed-orbits {len(seedroots)}, '
              f'{time.time() - t0:.0f}s', flush=True)
        np.savez(out, sols=sols, parent=np.array([uf.find(i) for i in range(len(sols))]), nseed=nseed)
        still = still + 1 if not new else 0
        if still >= stall:
            break
    nreal = int(np.sum(np.abs(sols.imag).max(1) < 1e-8))
    print(f'final: {len(sols)} solutions ({nreal} real), orbits {len(roots)}, seed-orbits {len(seedroots)}')


if __name__ == '__main__':
    main()
