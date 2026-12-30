#!/usr/bin/env python3
"""Session 84: the plane-through-line transfer for decics.

X = {p1 = p3 = 0} (the decic Hermite-Joubert cubic, trace-zero P^8) and
V_C = X cap {F6 = p2^3 - 12 p2 p4 + 32 p6 = 0, F7 = 20 p7 - 7 p2 p5 = 0} (row CQ, S74.2, S83.1).
For a plane Pi inside X, V_C cap Pi = {F6 = F7 = 0} on Pi: 6*7 = 42 points.
Planes of X containing a given line l of X: w mod l with C(l_a, l_b, w) = 0 (3 linear),
C(l_a, w, w) = 0 (2 quadrics), C(w, w, w) = 0 (cubic): (2,2,3) in P^3, 12 planes.
Everything in the real model R^r x C^s of K (S44.2): z = T w, w real.

Module (imported by the run scripts) plus a self-test:
  python3 dec84.py test <r> <seed>
"""
import sys, numpy as np

N = 10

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
    Bz = Vt[1:].T                           # N x (N-1) real orthonormal basis of ker p1
    return T, Bz

# ---------------- cubic form p3 ----------------
TRIPLES = [(a, b, c) for a in range(3) for b in range(a, 3) for c in range(b, 3)]

def plane_resid(E, T, Bz):
    """E: 3 x 9 (Bz coords). 10 real values C(e_a, e_b, e_c)."""
    Z = (T @ (Bz @ E.T)).T          # 3 x N complex
    return np.array([np.real(np.sum(Z[a] * Z[b] * Z[c])) for (a, b, c) in TRIPLES])

def orth(E):
    q, _ = np.linalg.qr(E.T)
    return q.T

def project_plane(E, T, Bz, iters=60, tol=1e-13):
    """Damped minimum-norm Gauss-Newton onto planes of X (orthonormal 3 x 9). Returns (E, res)."""
    E = orth(E)
    lam = 1e-8
    for it in range(iters):
        R = plane_resid(E, T, Bz)
        nr = np.linalg.norm(R)
        if nr < tol:
            break
        J = np.zeros((10, 27))
        h = 1e-7
        for k in range(27):
            Ep = E.copy().ravel(); Ep[k] += h
            J[:, k] = (plane_resid(Ep.reshape(3, 9), T, Bz) - R) / h
        dx = -J.T @ np.linalg.solve(J @ J.T + lam * np.eye(10), R)
        En = orth(E + dx.reshape(3, 9))
        if np.linalg.norm(plane_resid(En, T, Bz)) < nr:
            E = En; lam = max(lam / 10, 1e-14)
        else:
            lam *= 10
            if lam > 1e4:
                break
    return E, np.linalg.norm(plane_resid(E, T, Bz))

def plane_genuine(E, T, Bz):
    """Smallest norms of the linear forms z_i, z_i - z_j, z_i + z_j restricted to the plane (complex 3-vectors)."""
    Z = T @ (Bz @ E.T)              # N x 3 complex: z_i as linear forms on the plane
    m0 = min(np.linalg.norm(Z[i]) for i in range(N))
    md = min(np.linalg.norm(Z[i] - Z[j]) for i in range(N) for j in range(i + 1, N))
    ms = min(np.linalg.norm(Z[i] + Z[j]) for i in range(N) for j in range(i + 1, N))
    return m0, md, ms

# ---------------- generic total-degree homotopy ----------------
def track(Ffun, degs, rng, nvar, maxstep=8000):
    """Ffun(x) -> (F (M,n), J (M,n,n)) for x (M,n) complex. Total degree homotopy, gamma trick."""
    grids = np.meshgrid(*[np.arange(d) for d in degs], indexing='ij')
    ST = np.stack([np.exp(2j * np.pi * g.ravel() / d) for g, d in zip(grids, degs)], 1)
    M = len(ST)
    gam = np.exp(2j * np.pi * rng.random())
    dg = np.array(degs)
    def H(x, t):
        F, J = Ffun(x)
        G = x ** dg - 1
        JG = np.zeros_like(J)
        for i in range(nvar):
            JG[:, i, i] = dg[i] * x[:, i] ** (dg[i] - 1)
        tt = t[:, None]
        return (1 - tt) * gam * G + tt * F, (1 - tt[..., None]) * gam * JG + tt[..., None] * J, F - gam * G
    x = ST.copy(); t = np.zeros(M); h = np.full(M, 0.01)
    done = np.zeros(M, bool); dead = np.zeros(M, bool)
    nstep = 0
    while not np.all(done | dead) and nstep < maxstep:
        nstep += 1
        idx = np.where(~(done | dead))[0]
        xa, ta, ha = x[idx], t[idx], np.minimum(h[idx], 1 - t[idx])
        Hv, Jv, Ht = H(xa, ta)
        try:
            dx = -np.linalg.solve(Jv, Ht[..., None])[..., 0]
        except np.linalg.LinAlgError:
            h[idx] /= 2; continue
        xn = xa + ha[:, None] * dx; tn = ta + ha
        good = np.ones(len(idx), bool)
        d = np.zeros_like(xn)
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
        return None
    for it in range(6):
        F, J = Ffun(x)
        try:
            x = x - np.linalg.solve(J, F[..., None])[..., 0]
        except np.linalg.LinAlgError:
            return None
    return x

def normalise(w):
    k = np.argmax(np.abs(w), axis=1)
    return w / w[np.arange(len(w)), k][:, None]

def distinct(w, tol=1e-6):
    M = len(w)
    D = np.abs(w[:, None, :] - w[None, :, :]).max(axis=2) + np.eye(M)
    return D.min() > tol

# ---------------- section V_C cap Pi (42 points) ----------------
def section_F(Wc, T):
    dz = [Wc[c] @ T.T for c in range(2)]
    def F(x):
        w = x[:, 0:1] * Wc[0] + x[:, 1:2] * Wc[1] + Wc[2]
        z = w @ T.T
        P = {k: np.sum(z ** k, 1) for k in range(2, 8)}
        Fv = np.stack([P[2] ** 3 - 12 * P[2] * P[4] + 32 * P[6], 20 * P[7] - 7 * P[2] * P[5]], 1)
        J = np.zeros((len(x), 2, 2), complex)
        for c in range(2):
            d = dz[c]
            dP = {k: k * np.sum(z ** (k - 1) * d, 1) for k in range(2, 8)}
            J[:, 0, c] = 3 * P[2] ** 2 * dP[2] - 12 * (dP[2] * P[4] + P[2] * dP[4]) + 32 * dP[6]
            J[:, 1, c] = 20 * dP[7] - 7 * (dP[2] * P[5] + P[2] * dP[5])
        return Fv, J
    return F

def solve_section(Ew, T, rng, tries=4):
    """Ew: 3 x N real basis (w coords) of a plane in X. Returns 42 normalised points (w coords) or None."""
    for _ in range(tries):
        U = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))[0]
        Wc = U.T @ Ew
        x = track(section_F(Wc, T), (6, 7), rng, 2)
        if x is None:
            continue
        w = x[:, 0:1] * Wc[0] + x[:, 1:2] * Wc[1] + Wc[2]
        w = normalise(w)
        if np.all(np.isfinite(w)) and distinct(w):
            return w
    return None

def sec_resid(w, T):
    z = w @ T.T
    P = {k: np.sum(z ** k, 1) for k in range(1, 8)}
    sc = np.abs(z).max(axis=1)
    return np.max(np.abs(np.stack([P[1] / sc, P[3] / sc ** 3, (P[2] ** 3 - 12 * P[2] * P[4] + 32 * P[6]) / sc ** 6,
                                   (20 * P[7] - 7 * P[2] * P[5]) / sc ** 7], 1)))

def count_real(w, tol=1e-7):
    im = np.abs(np.imag(w)).max(axis=1)
    return int(np.sum(im < tol)), im

def coord_sep(w, T):
    """min over points of min_{i<j} |z_i - z_j| / max |z| (generator test)."""
    z = w @ T.T
    out = []
    for zz in z:
        D = np.abs(zz[:, None] - zz[None, :]) + 9 * np.eye(N) * np.abs(zz).max()
        out.append(D.min() / np.abs(zz).max())
    return np.array(out)

# ---------------- planes through a line (12) ----------------
def tri(x, y, z, T):
    return np.sum((T @ x) * (T @ y) * (T @ z))

def planes_through_line(l0, l1, T, Bz, rng, tries=4):
    """l0, l1: real N-vectors spanning a line of X. Returns list of real/complex third vectors w (12) or None."""
    Lb = np.stack([l0, l1])
    # linear conditions C(l_a, l_b, w) = 0 on w in ker p1, w orthogonal to l
    rows = []
    for (a, b) in [(0, 0), (0, 1), (1, 1)]:
        za, zb = T @ Lb[a], T @ Lb[b]
        rows.append(np.real((za * zb) @ T))     # w -> sum za zb (T w)
    A = np.vstack(rows + [Lb]) @ Bz            # 5 x 9
    _, sv, Vt = np.linalg.svd(A)
    S = (Bz @ Vt[5:].T).T                      # 4 x N real basis of the admissible w
    zl = [T @ l for l in Lb]
    for _ in range(tries):
        U = np.linalg.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))[0]
        Wc = U.T @ S                           # 4 x N complex
        TW = Wc @ T.T                          # 4 x N : z-images
        def F(x):
            zw = x[:, 0:1] * TW[0] + x[:, 1:2] * TW[1] + x[:, 2:3] * TW[2] + TW[3]
            Fv = np.stack([np.sum(zl[0] * zw ** 2, 1), np.sum(zl[1] * zw ** 2, 1), np.sum(zw ** 3, 1)], 1)
            J = np.zeros((len(x), 3, 3), complex)
            for c in range(3):
                d = TW[c]
                J[:, 0, c] = 2 * np.sum(zl[0] * zw * d, 1)
                J[:, 1, c] = 2 * np.sum(zl[1] * zw * d, 1)
                J[:, 2, c] = 3 * np.sum(zw ** 2 * d, 1)
            return Fv, J
        x = track(F, (2, 2, 3), rng, 3)
        if x is None:
            continue
        w = x[:, 0:1] * Wc[0] + x[:, 1:2] * Wc[1] + x[:, 2:3] * Wc[2] + Wc[3]
        w = normalise(w)
        if np.all(np.isfinite(w)) and distinct(w):
            return w, S
    return None, S

def random_plane(r, rng, T, Bz, tries=50):
    for _ in range(tries):
        E, res = project_plane(rng.normal(size=(3, 9)), T, Bz)
        if res < 1e-11:
            return E
    return None

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'test':
    r = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    T, Bz = model(r)
    E = random_plane(r, rng, T, Bz)
    print("plane residual", np.linalg.norm(plane_resid(E, T, Bz)), "genuine (z_i, z_i-z_j, z_i+z_j):", plane_genuine(E, T, Bz))
    Ew = (Bz @ E.T).T
    w = solve_section(Ew, T, rng)
    print("section: npts", len(w), "resid", sec_resid(w, T), "real", count_real(w)[0], "min coord sep", coord_sep(w, T).min())
    W, S = planes_through_line(Ew[0], Ew[1], T, Bz, rng)
    # which solution is the plane itself: e2 projected onto span S
    e2 = Ew[2] - S.T @ np.linalg.lstsq(S.T, Ew[2], rcond=None)[0]
    print("planes through line:", len(W), "real", count_real(W)[0], "plane itself reproduced (resid of e2 outside span S):", np.linalg.norm(e2))
    z0 = normalise(np.linalg.lstsq(S.T, Ew[2], rcond=None)[0][None, :] @ S.astype(complex))
    print("distance of own plane to nearest solution:", np.abs(W - z0).max(axis=1).min())
