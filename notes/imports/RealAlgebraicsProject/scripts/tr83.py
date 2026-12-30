#!/usr/bin/env python3
"""Session 83: real linear sections of the decic conic-row target V_C (S74.2) in the real model R^r x C^s.

V_C = {p1 = p3 = 0, F6 = p2^3 - 12 p2 p4 + 32 p6 = 0, F7 = 20 p7 - 7 p2 p5 = 0} in K (degree 10),
the good locus of row CQ (conic x P-affine image of y = x^5 +- x^3); all dials P, every signature.
For a real 4-dim subspace Lam of the trace-zero space (9-dim real), V_C cap P(Lam) is 3*6*7 = 126 points.
We count how many are real and hill-climb over Lam (Grassmannian Gr(4, 9)).

Usage:
  python3 tr83.py plant <seed>                       planted check of the V_C equations
  python3 tr83.py <r> <iters> <seed> [restarts]      hill-climb (env START=<npz>, EPS=<step>, TARGET=max|min)
Writes tr83_<r>_<seed>.npz with the best subspace (4 x 10 real) and its 126 points.
"""
import sys, os, numpy as np

N = 10
DEG = (3, 6, 7)
NPTS = 126

def model(r):
    s = (N - r) // 2
    T = np.zeros((N, N), complex)
    for i in range(r):
        T[i, i] = 1
    for j in range(s):
        a, b = r + 2 * j, r + 2 * j + 1
        T[a, a] = 1; T[a, b] = 1j
        T[b, a] = 1; T[b, b] = -1j
    ell = np.real(np.ones(N) @ T)
    _, _, Vt = np.linalg.svd(ell[None, :])
    Bz = Vt[1:].T                           # N x (N-1) real basis of ker p1
    return T, Bz

def ps(z, k):
    return np.sum(z ** k, axis=-1)

def F_and_J(x, Wc, T):
    """x: (M,3) complex; Wc: 4 x N complex. w = x0 W0 + x1 W1 + x2 W2 + W3."""
    w = x[:, 0:1] * Wc[0] + x[:, 1:2] * Wc[1] + x[:, 2:3] * Wc[2] + Wc[3]
    z = w @ T.T
    dz = [Wc[c] @ T.T for c in range(3)]
    P = {k: ps(z, k) for k in range(2, 8)}
    F = np.stack([P[3], P[2] ** 3 - 12 * P[2] * P[4] + 32 * P[6], 20 * P[7] - 7 * P[2] * P[5]], 1)
    J = np.zeros((len(x), 3, 3), complex)
    zp = {k: z ** k for k in range(1, 7)}
    for c in range(3):
        d = dz[c]
        dP = {k: k * np.sum(zp[k - 1] * d, 1) for k in range(3, 8)}
        dP[2] = 2 * np.sum(z * d, 1)
        J[:, 0, c] = dP[3]
        J[:, 1, c] = 3 * P[2] ** 2 * dP[2] - 12 * (dP[2] * P[4] + P[2] * dP[4]) + 32 * dP[6]
        J[:, 2, c] = 20 * dP[7] - 7 * (dP[2] * P[5] + P[2] * dP[5])
    return F, J

def start_points():
    pts = []
    for i in range(3):
        for j in range(6):
            for k in range(7):
                pts.append([np.exp(2j * np.pi * i / 3), np.exp(2j * np.pi * j / 6), np.exp(2j * np.pi * k / 7)])
    return np.array(pts)

ST = start_points()

def solve_section(P, T, rng, tries=4):
    """P: 4 x N real basis of Lam. Returns (pts (126,N) complex normalised, ok)."""
    for _ in range(tries):
        U = np.linalg.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))[0]
        Wc = U.T @ P
        gam = np.exp(2j * np.pi * rng.random())
        def H(x, t):
            F, J = F_and_J(x, Wc, T)
            G = np.stack([x[:, 0] ** 3 - 1, x[:, 1] ** 6 - 1, x[:, 2] ** 7 - 1], 1)
            JG = np.zeros_like(J)
            JG[:, 0, 0] = 3 * x[:, 0] ** 2; JG[:, 1, 1] = 6 * x[:, 1] ** 5; JG[:, 2, 2] = 7 * x[:, 2] ** 6
            tt = t[:, None]
            return (1 - tt) * gam * G + tt * F, (1 - tt[..., None]) * gam * JG + tt[..., None] * J, F - gam * G
        # track each path with its own t and step (vectorised over active paths)
        x = ST.copy(); t = np.zeros(NPTS); h = np.full(NPTS, 0.01)
        done = np.zeros(NPTS, bool); dead = np.zeros(NPTS, bool)
        nstep = 0
        while not np.all(done | dead) and nstep < 6000:
            nstep += 1
            act = ~(done | dead)
            idx = np.where(act)[0]
            xa, ta, ha = x[idx], t[idx], np.minimum(h[idx], 1 - t[idx])
            Hv, Jv, Ht = H(xa, ta)
            try:
                dx = -np.linalg.solve(Jv, Ht[..., None])[..., 0]
            except np.linalg.LinAlgError:
                h[idx] /= 2; continue
            xn = xa + ha[:, None] * dx; tn = ta + ha
            good = np.ones(len(idx), bool)
            for it in range(4):
                Hv, Jv, _ = H(xn, tn)
                try:
                    d = np.linalg.solve(Jv, Hv[..., None])[..., 0]
                except np.linalg.LinAlgError:
                    good[:] = False; break
                xn = xn - d
            dl = np.abs(d).max(axis=1)
            scale = 1 + np.abs(xn).max(axis=1)
            good &= (dl < 1e-7 * scale) & np.all(np.isfinite(xn), axis=1)
            gi = idx[good]; bi = idx[~good]
            x[gi] = xn[good]; t[gi] = tn[good]; h[gi] = np.minimum(h[gi] * 1.5, 0.04)
            done[gi] = t[gi] >= 1 - 1e-12
            h[bi] /= 2
            dead[bi[h[bi] < 1e-10]] = True
        if not np.all(done):
            continue
        for it in range(6):
            F, J = F_and_J(x, Wc, T)
            x = x - np.linalg.solve(J, F[..., None])[..., 0]
        w = x[:, 0:1] * Wc[0] + x[:, 1:2] * Wc[1] + x[:, 2:3] * Wc[2] + Wc[3]
        k = np.argmax(np.abs(w), axis=1)
        w = w / w[np.arange(len(w)), k][:, None]
        D = np.abs(w[:, None, :] - w[None, :, :]).max(axis=2) + np.eye(NPTS)
        if D.min() < 1e-6 or not np.all(np.isfinite(w)):
            continue
        return w, True
    return None, False

def count_real(w, tol=1e-7):
    im = np.abs(np.imag(w)).max(axis=1)
    return int(np.sum(im < tol)), im

def residual(w, T):
    z = w @ T.T
    P = {k: ps(z, k) for k in range(1, 8)}
    sc = np.abs(z).max(axis=1)
    return np.max(np.abs(np.stack([P[1], P[3] / sc ** 3, (P[2] ** 3 - 12 * P[2] * P[4] + 32 * P[6]) / sc ** 6,
                                   (20 * P[7] - 7 * P[2] * P[5]) / sc ** 7], 1)))

def plant(seed):
    rng = np.random.default_rng(seed)
    worst = 0
    for trial in range(20):
        t3, t1, t0 = rng.normal(size=3)
        M = rng.normal(size=3)
        Tp = np.array([1, 0, t3, 0, t1, t0])
        chi = np.polysub(np.polymul(Tp, Tp), np.concatenate([np.zeros(8), M]))
        u = np.roots(chi)
        P = {k: np.sum(u ** k) for k in range(1, 8)}
        res = [P[1], P[3], P[2] ** 3 - 12 * P[2] * P[4] + 32 * P[6], 20 * P[7] - 7 * P[2] * P[5]]
        sc = max(1, np.abs(u).max())
        worst = max(worst, max(abs(res[0]), abs(res[1]) / sc ** 3, abs(res[2]) / sc ** 6, abs(res[3]) / sc ** 7))
    print("planted: max normalised residual of p1, p3, F6, F7 over 20 conic x (x^5 + t3 x^3) crossings:", worst)

SCORE = int(os.environ.get('SCORE', 0)); EPSMIN = float(os.environ.get('EPSMIN', 0.02)); WSEP = float(os.environ.get('WSEP', 1.0))

def main():
    if sys.argv[1] == 'plant':
        plant(int(sys.argv[2])); return
    r = int(sys.argv[1]); iters = int(sys.argv[2]); seed = int(sys.argv[3])
    restarts = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    target = os.environ.get('TARGET', 'max')
    sgn = 1 if target == 'max' else -1
    rng = np.random.default_rng(seed)
    T, Bz = model(r)
    overall = (None, None, None)
    for rs in range(restarts):
        C = np.linalg.qr(rng.normal(size=(N - 1, 4)))[0]
        if os.environ.get('START'):
            C = np.linalg.qr(Bz.T @ np.load(os.environ['START'])['plane'].T)[0]
        w, ok = solve_section((Bz @ C).T, T, rng)
        while not ok:
            C = np.linalg.qr(rng.normal(size=(N - 1, 4)))[0]
            w, ok = solve_section((Bz @ C).T, T, rng)
        m, im = count_real(w)
        def tie(im, w=None):
            nr = np.sort(im[im >= 1e-7])
            sec = nr[0] if len(nr) else 0.0
            if not SCORE or w is None:
                return sec
            # soft score: small imaginary part of the closest pair, large separation of the real points
            R = w[im < 1e-7]
            if len(R) >= 2:
                R = np.real(R / R[np.arange(len(R)), np.argmax(np.abs(R), axis=1)][:, None])
                D = np.abs(R[:, None, :] - R[None, :, :]).max(axis=2) + 9 * np.eye(len(R))
                rsep = D.min()
            else:
                rsep = 1.0
            return sec - WSEP * min(rsep, 0.05)
        sec = tie(im, w)
        hist = {m}
        eps = float(os.environ.get('EPS', 0.3))
        nfail = 0
        for it in range(iters):
            C2 = np.linalg.qr(C + eps * rng.normal(size=(N - 1, 4)))[0]
            w2, ok = solve_section((Bz @ C2).T, T, rng)
            if not ok:
                nfail += 1; continue
            m2, im2 = count_real(w2)
            sec2 = tie(im2, w2)
            hist.add(m2)
            better = (sgn * m2 > sgn * m) or (m2 == m and (sec2 <= sec if sgn == 1 else sec2 >= sec))
            if better:
                C, w, m, sec = C2, w2, m2, sec2
            if it % 50 == 49:
                eps = max(EPSMIN, eps * 0.8)
                print(f"  r={r} seed={seed} rs={rs} it={it+1}: current {m}, tie {sec:.3g}, eps {eps:.3g}, fails {nfail}", flush=True)
                np.savez(f"tr83_{r}_{seed}.npz", m=m, plane=(Bz @ C).T, pts=w)
        print(f"r={r} seed={seed} restart={rs}: best real count {m}, counts seen {sorted(hist)}, residual {residual(w, T):.2e}", flush=True)
        if overall[0] is None or sgn * m > sgn * overall[0]:
            overall = (m, (Bz @ C).T, w)
    np.savez(f"tr83_{r}_{seed}.npz", m=overall[0], plane=overall[1], pts=overall[2])
    print(f"r={r} seed={seed}: overall best {overall[0]}", flush=True)

if __name__ == '__main__':
    main()
