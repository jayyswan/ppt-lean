#!/usr/bin/env python3
"""Session 81: real plane sections of D_K = {p1 = Q4 = Q5 = 0} in the real model R^r x C^s.

For a real plane Pi in the trace-zero space (8-dim real), D_K cap Pi is 20 points (Bezout 4*5).
We count how many are real, and hill-climb over planes to find the reachable real counts,
in particular whether all 20 can be real (a "totally real plane section").

Usage: python3 tr81.py <r> <iters> <seed> [restarts]   (env START=<npz> starts from a saved plane, EPS=<step>; output then goes to tr81_<r>_<seed>.npz too)
Prints, per restart, the best real count found and the history of counts reached.
Writes tr81_<r>_<seed>.npz with the best plane (3 x 9 real) and its 20 points.
"""
import sys, numpy as np

def model(r):
    s = (9 - r) // 2
    T = np.zeros((9, 9), complex)
    for i in range(r):
        T[i, i] = 1
    for j in range(s):
        a, b = r + 2 * j, r + 2 * j + 1
        T[a, a] = 1; T[a, b] = 1j
        T[b, a] = 1; T[b, b] = -1j
    ell = np.real(np.ones(9) @ T)          # p1 as a real functional of w
    _, _, Vt = np.linalg.svd(ell[None, :])
    Bz = Vt[1:].T                          # 9 x 8 real basis of ker p1
    return T, Bz

def ps(z, k):
    return np.sum(z ** k, axis=-1)

def F_and_J(ab, Wc, T):
    """ab: (N,2) complex; Wc: 3 x 9 complex vectors (plane in a complex chart).
    point w = a W0 + b W1 + W2, z = T w. Returns F (N,2), J (N,2,2)."""
    a, b = ab[:, 0:1], ab[:, 1:2]
    w = a * Wc[0] + b * Wc[1] + Wc[2]
    z = w @ T.T
    dz = [Wc[0] @ T.T, Wc[1] @ T.T]
    p2, p3, p4, p5 = (ps(z, k) for k in (2, 3, 4, 5))
    Q4 = 6 * p4 - p2 ** 2
    Q5 = 18 * p5 - 5 * p2 * p3
    F = np.stack([Q4, Q5], 1)
    J = np.zeros((len(ab), 2, 2), complex)
    for c in range(2):
        d = dz[c]
        dp2 = 2 * np.sum(z * d, 1); dp3 = 3 * np.sum(z ** 2 * d, 1)
        dp4 = 4 * np.sum(z ** 3 * d, 1); dp5 = 5 * np.sum(z ** 4 * d, 1)
        J[:, 0, c] = 6 * dp4 - 2 * p2 * dp2
        J[:, 1, c] = 18 * dp5 - 5 * (dp2 * p3 + p2 * dp3)
    return F, J

def solve_section(P, T, rng, tries=4):
    """P: 3 x 9 real plane basis. Returns (pts (20,9) complex normalised, ok)."""
    for _ in range(tries):
        U = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))[0]
        Wc = U.T @ P          # complex chart
        gam = np.exp(2j * np.pi * rng.random())
        st = np.array([[np.exp(2j * np.pi * i / 4), np.exp(2j * np.pi * j / 5)] for i in range(4) for j in range(5)])
        x = st.copy(); t = 0.0; h = 0.01
        def H(x, t):
            F, J = F_and_J(x, Wc, T)
            G = np.stack([x[:, 0] ** 4 - 1, x[:, 1] ** 5 - 1], 1)
            JG = np.zeros_like(J); JG[:, 0, 0] = 4 * x[:, 0] ** 3; JG[:, 1, 1] = 5 * x[:, 1] ** 4
            return (1 - t) * gam * G + t * F, (1 - t) * gam * JG + t * J, F - gam * G
        fail = False; nstep = 0
        while t < 1 and nstep < 4000:
            nstep += 1
            h = min(h, 1 - t)
            # Euler predictor: dx/dt = -J^{-1} dH/dt
            Hv, Jv, Ht = H(x, t)
            try:
                dx = -np.linalg.solve(Jv, Ht[..., None])[..., 0]
            except np.linalg.LinAlgError:
                h /= 2; continue
            xn = x + h * dx; tn = t + h
            ok = True
            for it in range(4):
                Hv, Jv, _ = H(xn, tn)
                try:
                    d = np.linalg.solve(Jv, Hv[..., None])[..., 0]
                except np.linalg.LinAlgError:
                    ok = False; break
                xn = xn - d
                if it == 0: d0 = np.abs(d).max(axis=1)
            if ok:
                dl = np.abs(d).max(axis=1)
                scale = 1 + np.abs(xn).max(axis=1)
                ok = np.all(dl < 1e-6 * scale) and np.all(np.isfinite(xn))
            if ok:
                x, t = xn, tn; h = min(h * 1.6, 0.05)
            else:
                h /= 2
                if h < 1e-9:
                    fail = True; break
        if fail or t < 1:
            continue
        # polish
        for it in range(8):
            F, J = F_and_J(x, Wc, T)
            x = x - np.linalg.solve(J, F[..., None])[..., 0]
        F, J = F_and_J(x, Wc, T)
        w = x[:, 0:1] * Wc[0] + x[:, 1:2] * Wc[1] + Wc[2]
        k = np.argmax(np.abs(w), axis=1)
        w = w / w[np.arange(len(w)), k][:, None]
        # distinctness
        D = np.abs(w[:, None, :] - w[None, :, :]).max(axis=2) + np.eye(20)
        if D.min() < 1e-6 or not np.all(np.isfinite(w)):
            continue
        return w, True
    return None, False

def count_real(w, tol=1e-7):
    im = np.abs(np.imag(w)).max(axis=1)
    return int(np.sum(im < tol)), im

def main():
    r = int(sys.argv[1]); iters = int(sys.argv[2]); seed = int(sys.argv[3])
    restarts = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rng = np.random.default_rng(seed)
    T, Bz = model(r)
    overall = (-1, None, None)
    import os
    for rs in range(restarts):
        C = np.linalg.qr(rng.normal(size=(8, 3)))[0]
        if os.environ.get('START'):
            C = np.linalg.qr(Bz.T @ np.load(os.environ['START'])['plane'].T)[0]
        w, ok = solve_section((Bz @ C).T, T, rng)
        while not ok:
            C = np.linalg.qr(rng.normal(size=(8, 3)))[0]
            w, ok = solve_section((Bz @ C).T, T, rng)
        m, im = count_real(w)
        nr = np.sort(im[im >= 1e-7]); sec = nr[0] if len(nr) else 0.0
        hist = {m}
        eps = float(os.environ.get('EPS', 0.3))
        for it in range(iters):
            C2 = np.linalg.qr(C + eps * rng.normal(size=(8, 3)))[0]
            w2, ok = solve_section((Bz @ C2).T, T, rng)
            if not ok:
                continue
            m2, im2 = count_real(w2)
            nr2 = np.sort(im2[im2 >= 1e-7]); sec2 = nr2[0] if len(nr2) else 0.0
            hist.add(m2)
            if m2 > m or (m2 == m and sec2 <= sec):
                C, w, m, sec = C2, w2, m2, sec2
            if it % 50 == 49:
                eps = max(0.02, eps * 0.8)
        print(f"r={r} seed={seed} restart={rs}: best real count {m}, counts seen {sorted(hist)}", flush=True)
        if m > overall[0]:
            overall = (m, (Bz @ C).T, w)
    np.savez(f"tr81_{r}_{seed}.npz", m=overall[0], plane=overall[1], pts=overall[2])
    print(f"r={r} seed={seed}: overall best {overall[0]}", flush=True)

if __name__ == '__main__':
    main()
