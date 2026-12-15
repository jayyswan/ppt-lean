"""N5E_core.py -- Eckardt points in a one-parameter family of cubic surfaces (Lead H).

A cubic surface in the family is f_s(c) = sum_e w_e(s) * l_e(c, s)^3, c in C^4, with
l(c, s) = (B0 + s B1) c  (n x 4)  and  w(s) = w0 + s w1  (n weights).

Eckardt point = point P on a plane Pi such that f restricted to Pi is a cone with vertex P,
i.e. the Hessian of f|_Pi vanishes at P (Euler then gives f(P) = 0 and grad f|_Pi(P) = 0).
Unknowns z = (lam1, lam2, lam3, p2, p3, s):
   plane basis  m_j = G[:, j] + lam_j G[:, 3]   (j = 0, 1, 2; G fixed random 4x4),
   point        pi  = m_0 + p2 m_1 + p3 m_2.
Equations  E_jk = sum_e w_e P_e Bj_e Bk_e = 0  (0 <= j <= k <= 2), with Bj = Bm m_j, P = Bm pi.
Square: 6 equations, 6 unknowns.  Backend: numpy double precision.  [numerical]

A family is a flat complex vector  v = (B0, B1, w0, w1)  of length 10 n; per-path families are
arrays of shape (N, 10 n) so that every path can sit at its own homotopy time.
"""
import numpy as np

PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def pack(B0, B1, w0, w1):
    return np.concatenate([np.ravel(B0), np.ravel(B1), w0, w1]).astype(complex)


def unpack(V, n):
    """V: (N, 10n) -> B0 (N,n,4), B1 (N,n,4), w0 (N,n), w1 (N,n)."""
    a = 4 * n
    N = V.shape[0]
    return (V[:, :a].reshape(N, n, 4), V[:, a:2*a].reshape(N, n, 4),
            V[:, 2*a:2*a+n], V[:, 2*a+n:])


def _pieces(Z, V, G, n):
    B0, B1, w0, w1 = unpack(V, n)
    lam, p2, p3, s = Z[:, :3], Z[:, 3], Z[:, 4], Z[:, 5]
    Bm = B0 + s[:, None, None] * B1
    w = w0 + s[:, None] * w1
    m = G.T[None, :3, :] + lam[:, :, None] * G[:, 3][None, None, :]      # (N,3,4)
    pi = m[:, 0] + p2[:, None] * m[:, 1] + p3[:, None] * m[:, 2]
    Bj = np.einsum('nei,nji->nje', Bm, m)
    P = np.einsum('nei,ni->ne', Bm, pi)
    return B1, w1, Bm, w, m, pi, Bj, P


def F(Z, V, G, n):
    *_, w, m, pi, Bj, P = _pieces(Z, V, G, n)
    wP = w * P
    return np.stack([np.sum(wP * Bj[:, j] * Bj[:, k], axis=1) for j, k in PAIRS], axis=1)


def _dE(w, P, Bj, dw, dP, dBj):
    out = []
    for j, k in PAIRS:
        out.append(np.sum(dw * P * Bj[:, j] * Bj[:, k]
                          + w * (dP * Bj[:, j] * Bj[:, k]
                                 + P * dBj[:, j] * Bj[:, k] + P * Bj[:, j] * dBj[:, k]), axis=1))
    return np.stack(out, axis=1)


def J(Z, V, G, n):
    B1, w1, Bm, w, m, pi, Bj, P = _pieces(Z, V, G, n)
    N = Z.shape[0]
    zw, zB = np.zeros_like(w), np.zeros_like(Bj)
    g4 = np.einsum('nei,i->ne', Bm, G[:, 3])
    coef = np.stack([np.ones(N), Z[:, 3], Z[:, 4]], axis=1)
    cols = []
    for l in range(3):
        dB = zB.copy()
        dB[:, l] = g4
        cols.append(_dE(w, P, Bj, zw, coef[:, l:l+1] * g4, dB))
    cols.append(_dE(w, P, Bj, zw, Bj[:, 1], zB))
    cols.append(_dE(w, P, Bj, zw, Bj[:, 2], zB))
    dBj = np.einsum('nei,nji->nje', B1, m)
    dP = np.einsum('nei,ni->ne', B1, pi)
    cols.append(_dE(w, P, Bj, w1, dP, dBj))
    return np.stack(cols, axis=2)          # (N, 6 eq, 6 var)


def FV(Z, V, dV, G, n):
    """Derivative of F in the parameter direction dV (shape (N,10n) or (10n,))."""
    *_, w, m, pi, Bj, P = _pieces(Z, V, G, n)
    dV = np.broadcast_to(dV, V.shape)
    dB0, dB1, dw0, dw1 = unpack(dV, n)
    s = Z[:, 5]
    dBm = dB0 + s[:, None, None] * dB1
    dw = dw0 + s[:, None] * dw1
    dBj = np.einsum('nei,nji->nje', dBm, m)
    dP = np.einsum('nei,ni->ne', dBm, pi)
    return _dE(w, P, Bj, dw, dP, dBj)


def solve(A, b):
    return np.linalg.solve(A, b[..., None])[..., 0]


def newton(Z, V, G, n, it=10, tol=1e-14):
    Z = Z.copy()
    V = np.broadcast_to(V, (Z.shape[0], V.shape[-1]))
    for _ in range(it):
        d = solve(J(Z, V, G, n), -F(Z, V, G, n))
        Z = Z + d
        if np.max(np.linalg.norm(d, axis=1) / (1 + np.linalg.norm(Z, axis=1))) < tol:
            break
    return Z


def residual(Z, V, G, n):
    V = np.broadcast_to(V, (Z.shape[0], V.shape[-1]))
    return np.max(np.abs(F(Z, V, G, n)), axis=1)


def track(Z, va, vb, G, n, hmax=0.05, hmin=1e-9, bound=1e7, h0=0.01):
    """Track every row of Z along v(t) = (1-t) va + t vb, t: 0 -> 1. Returns (Z, ok)."""
    N = Z.shape[0]
    Z = Z.astype(complex).copy()
    t = np.zeros(N)
    h = np.full(N, h0)
    ok = np.ones(N, bool)
    done = np.zeros(N, bool)
    dV = vb - va

    def Vt(tt):
        return (1 - tt)[:, None] * va[None] + tt[:, None] * vb[None]

    def vel(Zs, ts):
        V = Vt(ts)
        return solve(J(Zs, V, G, len(va) // 10), -FV(Zs, V, dV, G, n))

    while True:
        act = np.where(ok & ~done)[0]
        if act.size == 0:
            break
        hh = np.minimum(h[act], 1 - t[act])
        Za, ta = Z[act], t[act]
        with np.errstate(all='ignore'):
            try:
                k1 = vel(Za, ta)
                k2 = vel(Za + 0.5 * hh[:, None] * k1, ta + 0.5 * hh)
                k3 = vel(Za + 0.5 * hh[:, None] * k2, ta + 0.5 * hh)
                k4 = vel(Za + hh[:, None] * k3, ta + hh)
                Zp = Za + hh[:, None] / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            except np.linalg.LinAlgError:
                Zp = np.full_like(Za, np.nan)
            tp = ta + hh
            V = Vt(tp)
            bad = ~np.all(np.isfinite(Zp), axis=1)
            Zp[bad] = Za[bad]
            conv = np.zeros(act.size, bool)
            prev = None
            for itn in range(3):
                try:
                    d = solve(J(Zp, V, G, n), -F(Zp, V, G, n))
                except np.linalg.LinAlgError:
                    d = np.full_like(Zp, np.nan)
                nr = np.linalg.norm(d, axis=1) / (1 + np.linalg.norm(Zp, axis=1))
                bad |= ~np.isfinite(nr)
                if itn == 0:
                    bad |= nr > 1e-3 * (1 + 0 * nr)
                if prev is not None:
                    bad |= (nr > 0.25 * prev) & (nr > 1e-10)
                Zp = np.where(bad[:, None], Zp, Zp + np.nan_to_num(d))
                conv |= (nr < 1e-10) & ~bad
                prev = nr
        good = conv & ~bad & (np.linalg.norm(Zp, axis=1) < bound)
        gi, bi = act[good], act[~good]
        Z[gi] = Zp[good]
        t[gi] = tp[good]
        h[gi] = np.minimum(h[gi] * 1.4, hmax)
        h[bi] /= 2
        ok[bi[h[bi] < hmin]] = False
        done |= t >= 1 - 1e-14
    return Z, ok & done


def rc(rng, *shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def start_pair(mask, rng, n, G):
    """Random z0 and a random family in the zero pattern `mask` (dict of boolean arrays
    'B1' (n,4), 'w0' (n), 'w1' (n)); the free weights, which enter linearly, are fitted so
    that z0 is an exact solution."""
    B0 = rc(rng, n, 4)
    B1 = rc(rng, n, 4) * mask['B1']
    w0 = (1 + 0.3 * rc(rng, n)) * mask['w0']
    w1 = (1 + 0.3 * rc(rng, n)) * mask['w1']
    z0 = 0.7 * rc(rng, 6)
    V = pack(B0, B1, w0, w1)[None]
    *_, Bj, P = _pieces(z0[None], V, G, n)
    s = z0[5]
    M = np.stack([P[0] * Bj[0, j] * Bj[0, k] for j, k in PAIRS])
    A = np.hstack([M[:, mask['w0']], s * M[:, mask['w1']]])
    cur = np.concatenate([w0[mask['w0']], w1[mask['w1']]])
    cur = cur - np.linalg.lstsq(A, A @ cur, rcond=None)[0]
    k = int(mask['w0'].sum())
    w0, w1 = w0.copy(), w1.copy()
    w0[mask['w0']], w1[mask['w1']] = cur[:k], cur[k:]
    V = pack(B0, B1, w0, w1)
    assert residual(z0[None], V, G, n)[0] < 1e-10
    return z0, V


def perturb(V, rng, n, mask, scale=1.0):
    B0, B1, w0, w1 = unpack(V[None], n)
    return pack(B0[0] + scale * rc(rng, n, 4), B1[0] + scale * rc(rng, n, 4) * mask['B1'],
                w0[0] + 0.3 * scale * rc(rng, n) * mask['w0'],
                w1[0] + 0.3 * scale * rc(rng, n) * mask['w1'])


def find_index(z, S, tol=1e-6):
    if len(S) == 0:
        return -1
    d = np.linalg.norm(S - z[None], axis=1) / (1 + np.linalg.norm(z))
    j = int(np.argmin(d))
    return j if d[j] < tol else -1


def loop(Z, V, Va, Vb, G, n):
    Z1, o1 = track(Z, V, Va, G, n)
    Z2, o2 = track(Z1, Va, Vb, G, n)
    Z3, o3 = track(Z2, Vb, V, G, n)
    ok = o1 & o2 & o3
    Z3 = Z3.copy()
    if ok.any():
        Z3[ok] = newton(Z3[ok], V, G, n)
    return Z3, ok


def monodromy_solve(z0, V, G, n, rng, mask, stable=5, maxloops=80, scale=1.0, log=print):
    S = z0[None].copy()
    quiet = 0
    for it in range(maxloops):
        Va, Vb = perturb(V, rng, n, mask, scale), perturb(V, rng, n, mask, scale)
        Z3, ok = loop(S, V, Va, Vb, G, n)
        new = 0
        for z, o in zip(Z3, ok):
            if o and residual(z[None], V, G, n)[0] < 1e-9 and find_index(z, S) < 0:
                S = np.vstack([S, z[None]])
                new += 1
        log(f"loop {it}: tracked {len(ok)}, failed {int(np.sum(~ok))}, new {new}, total {len(S)}")
        quiet = quiet + 1 if new == 0 else 0
        if quiet >= stable:
            break
    return S
