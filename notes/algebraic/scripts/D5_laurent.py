"""D5: degree and monodromy of the Laurent component of F_1(X), X = {p1 = p3 = p5 = 0} in P^8.

Laurent lines: l_t = span(t, 1/t) (coordinatewise inverse), t in (C*)^9 with
    sum t^e = 0 for e in {1, 3, 5, -1, -3, -5}.
Then y = a t + b/t has p_k(y) = sum_m C(k,m) a^(k-m) b^m sum t^(k-2m), which vanishes for k = 1, 3, 5.
l_t lies in the hyperplane {h.y = 0} iff h.t = h.(1/t) = 0.  Normalise t_9 = 1.  t and 1/t give the
same line, so (#solutions)/2 = number of Laurent lines in a general hyperplane = Pluecker sigma_1^2
degree of the component (sigma_11 count on the trace-zero P^7, as in D5 section 1).

Monodromy over h (straight segments through random complex h1, h2) with a union-find of orbits,
exactly as D5_monodromy.py.  Usage: py -I D5_laurent.py NSTARTS NLOOPS STALL
"""
import sys
import numpy as np
from scipy.spatial import cKDTree

E = np.array([1, 3, 5, -1, -3, -5])


def full(t):
    return np.concatenate([t, np.ones((t.shape[0], 1))], axis=1)


def system(t, h, dh=None):
    """t: (n,8); h: (9,) or (n,9).  Returns F (n,8), J (n,8,8)[, Ft]."""
    T = full(t)
    n = t.shape[0]
    hb = np.broadcast_to(h, (n, 9))
    F = np.empty((n, 8), complex)
    J = np.empty((n, 8, 8), complex)
    for r, e in enumerate(E):
        F[:, r] = np.sum(T ** e, axis=1)
        J[:, r, :] = e * t ** (e - 1)
    F[:, 6] = np.sum(hb * T, axis=1)
    F[:, 7] = np.sum(hb / T, axis=1)
    J[:, 6, :] = hb[:, :8]
    J[:, 7, :] = -hb[:, :8] / t ** 2
    if dh is None:
        return F, J
    Ft = np.zeros((n, 8), complex)
    Ft[:, 6] = T @ dh
    Ft[:, 7] = (1 / T) @ dh
    return F, J, Ft


def newton(t, h, iters=60):
    t = t.copy()
    for _ in range(iters):
        F, J = system(t, h)
        try:
            dt = np.linalg.solve(J, -F[..., None])[..., 0]
        except np.linalg.LinAlgError:
            return t, np.full(len(t), np.inf)
        nd = np.linalg.norm(dt, axis=1)
        sc = np.minimum(1.0, 0.5 * np.min(np.abs(t), axis=1) / np.maximum(nd, 1e-300))
        t = t + sc[:, None] * dt
    F, _ = system(t, h)
    return t, np.linalg.norm(F, axis=1)


def track(t0, ha, hb, hmax=0.05):
    n = len(t0)
    dh = hb - ha
    t = t0.copy()
    s = np.zeros(n)
    st = np.full(n, hmax / 4)
    ok = np.ones(n, bool)
    act = np.ones(n, bool)
    succ = np.zeros(n, int)
    steps = np.zeros(n, int)

    def rhs(tt, ss):
        _, J, Ft = system(tt, ha[None] + ss[:, None] * dh[None], dh)
        return np.linalg.solve(J, -Ft[..., None])[..., 0]

    while act.any():
        idx = np.nonzero(act)[0]
        steps[idx] += 1
        cap = idx[steps[idx] > 3000]
        ok[cap] = act[cap] = False
        idx = np.nonzero(act)[0]
        if not len(idx):
            break
        ti, si, hi = t[idx], s[idx], np.minimum(st[idx], 1 - s[idx])
        try:
            k1 = rhs(ti, si)
            k2 = rhs(ti + 0.5 * hi[:, None] * k1, si + 0.5 * hi)
            k3 = rhs(ti + 0.5 * hi[:, None] * k2, si + 0.5 * hi)
            k4 = rhs(ti + hi[:, None] * k3, si + hi)
            tp = ti + (hi[:, None] / 6) * (k1 + 2 * k2 + 2 * k3 + k4)
            sn = si + hi
            hn = ha[None] + sn[:, None] * dh[None]
            tc = tp
            for it in range(3):
                F, J = system(tc, hn)
                d = np.linalg.solve(J, -F[..., None])[..., 0]
                nd = np.linalg.norm(d, axis=1)
                if it == 0:
                    d1 = nd
                tc = tc + d
        except np.linalg.LinAlgError:
            st[idx] /= 2
            continue
        sc = np.min(np.abs(tc), axis=1)
        mx = np.max(np.abs(tc), axis=1)
        acc = np.isfinite(nd) & (d1 < 1e-2 * sc) & ((nd < 1e-9 * mx) | (nd < 1e-3 * d1))
        ai = idx[acc]
        t[ai], s[ai] = tc[acc], sn[acc]
        succ[ai] += 1
        g = ai[succ[ai] >= 3]
        st[g] = np.minimum(st[g] * 2, hmax)
        succ[g] = 0
        ri = idx[~acc]
        st[ri] /= 2
        succ[ri] = 0
        dead = ri[st[ri] < 1e-10]
        ok[dead] = act[dead] = False
        fin = ai[s[ai] >= 1 - 1e-14]
        act[fin] = False
    return t, ok


def key(t):
    # line key: t and 1/t (renormalised to t9 = 1 is automatic) give the same line; use the lexicographically
    # canonical representative by comparing |t_1| vs |1/t_1|
    tt = np.where((np.abs(t[:, :1]) < 1), t, 1 / t)
    return np.concatenate([tt.real, tt.imag], axis=1)


def main():
    nst, nloops, stall = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(5)
    # same hyperplane as D5: h in tb-coordinates; convert to a y-space normal (mod ones)
    tb = np.zeros((8, 9))
    for i in range(8):
        tb[i, i], tb[i, 8] = 1, -1
    hc = np.random.default_rng(11).integers(-5, 6, 8).astype(float)
    # hyperplane {c : hc.c = 0}, y = c @ tb; normal in y-space: find n with n @ tb.T = hc (n defined mod ones)
    h0 = np.linalg.lstsq(tb, hc, rcond=None)[0].astype(complex)
    t0 = np.exp(rng.normal(size=(nst, 8)) * 0.7 + 1j * rng.uniform(0, 2 * np.pi, (nst, 8)))
    t, res = newton(t0, h0)
    good = np.isfinite(res) & (res < 1e-9) & (np.min(np.abs(t), axis=1) > 1e-6)
    t = t[good]
    F, J = system(t, h0)
    svr = np.linalg.svd(J, compute_uv=False)
    svr = svr[:, -1] / svr[:, 0]
    t = t[svr > 1e-10]
    # dedupe as lines
    sols = []
    if len(t):
        kt = key(t)
        tree = cKDTree(kt)
        seen = set()
        for i in range(len(t)):
            if i in seen:
                continue
            for j in tree.query_ball_point(kt[i], 1e-7 * (1 + np.linalg.norm(kt[i]))):
                seen.add(j)
            sols.append(t[i])
    sols = np.array(sols)
    print(f'random Newton: {len(sols)} distinct Laurent lines in H (min svratio {svr.min():.1e})', flush=True)
    parent = list(range(len(sols)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    nseed = len(sols)
    still = 0
    for L in range(nloops):
        h1 = rng.normal(size=9) + 1j * rng.normal(size=9)
        h2 = rng.normal(size=9) + 1j * rng.normal(size=9)
        n = len(sols)
        z, ok = track(sols, h0, h1)
        z2, ok2 = track(z[ok], h1, h2)
        ok[ok] = ok2
        z[ok] = z2[ok2]
        z3, ok3 = track(z[ok], h2, h0)
        ok[ok] = ok3
        z[ok] = z3[ok3]
        src = np.nonzero(ok)[0]
        ends, res = newton(z[ok], h0, iters=5)
        gd = res < 1e-9
        src, ends = src[gd], ends[gd]
        tree = cKDTree(key(sols))
        dist, nn = tree.query(key(ends))
        new = 0
        for sidx, e, dd, j in zip(src, ends, dist, nn):
            if dd < 1e-7 * (1 + np.linalg.norm(e)):
                a, b = find(sidx), find(j)
                parent[max(a, b)] = min(a, b)
            else:
                sols = np.vstack([sols, e[None]])
                parent.append(len(parent))
                a, b = find(sidx), len(parent) - 1
                parent[b] = a
                tree = cKDTree(key(sols))
                new += 1
        orbits = len({find(i) for i in range(len(sols))})
        print(f'loop {L}: tracked {n}, failed {n - len(src)}, new {new}, total {len(sols)}, orbits {orbits}', flush=True)
        still = still + 1 if new == 0 else 0
        if still >= stall:
            break
    np.save('laurent_sols.npy', sols)


if __name__ == '__main__':
    main()
