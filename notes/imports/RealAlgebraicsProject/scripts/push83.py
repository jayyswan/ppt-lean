#!/usr/bin/env python3
"""Session 83: pair-pushing optimiser for real linear sections of V_C (decics; see tr83.py).

Starting from a saved subspace (tr83_<r>_<seed>.npz) or a random one, repeat:
  pick the non-real point with the smallest imaginary part, estimate the gradient of its
  imaginary part over the Grassmannian by finite differences (Newton-tracking that single point),
  line-search along the negative gradient with full re-solves (tr83.solve_section),
  accept a step if the real count rises, or stays equal while the chosen imaginary part drops.
Usage: python3 push83.py <r> <rounds> <seed> [start.npz]
Writes push83_<r>_<seed>.npz (plane, pts, m) whenever the count rises.
"""
import sys, os, numpy as np
exec(open(__file__.replace('push83.py', 'tr83.py')).read().split("\ndef main")[0])

def eqs(w, T):
    z = w @ T.T
    P = {k: ps(z, k) for k in range(2, 8)}
    return np.array([P[3], P[2] ** 3 - 12 * P[2] * P[4] + 32 * P[6], 20 * P[7] - 7 * P[2] * P[5]])

def track_point(w0, P, T, k):
    """Newton for a point of V_C in span_C(P) near w0, normalised by w[k] = 1."""
    A = P.T.astype(complex)                       # N x 4
    c = np.linalg.lstsq(A, w0, rcond=None)[0]
    for it in range(12):
        w = A @ c
        F = eqs(w, T)
        # Jacobian by complex finite differences (holomorphic)
        Jm = np.zeros((4, 4), complex)
        h = 1e-7
        for j in range(4):
            e = np.zeros(4, complex); e[j] = h
            Jm[:3, j] = (eqs(A @ (c + e), T) - F) / h
        Jm[3] = A[k]
        R = np.concatenate([F, [A[k] @ c - 1]])
        try:
            d = np.linalg.solve(Jm, R)
        except np.linalg.LinAlgError:
            return None
        c = c - d
        if np.abs(d).max() < 1e-13 * (1 + np.abs(c).max()):
            break
    w = A @ c
    if not np.all(np.isfinite(w)) or np.abs(eqs(w, T)).max() > 1e-8 * max(1, np.abs(w).max() ** 7):
        return None
    return w

def imag_meas(w, k):
    return np.abs(np.imag(w / w[k])).max()

VERB = int(os.environ.get('VERB', 0)); NBAR = int(os.environ.get('NBAR', 4)); MU = float(os.environ.get('MU', 0.05))

def main():
    r = int(sys.argv[1]); rounds = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    T, Bz = model(r)
    if len(sys.argv) > 4:
        C = np.linalg.qr(Bz.T @ np.load(sys.argv[4])['plane'].T)[0]
    else:
        C = np.linalg.qr(rng.normal(size=(N - 1, 4)))[0]
    w, ok = solve_section((Bz @ C).T, T, rng)
    while not ok:
        C = np.linalg.qr(rng.normal(size=(N - 1, 4)))[0]; w, ok = solve_section((Bz @ C).T, T, rng)
    m, im = count_real(w)
    print(f"r={r} seed={seed}: start count {m}", flush=True)
    stall = 0
    for rd in range(rounds):
        nonreal = np.where(im >= 1e-7)[0]
        if len(nonreal) == 0:
            print("all real"); break
        # choose among the few smallest imaginary parts (rotate on stalls)
        order = nonreal[np.argsort(im[nonreal])]
        i0 = order[min(stall % 4, len(order) - 1) * 2 if len(order) > 2 else 0]
        w0 = w[i0]; k = int(np.argmax(np.abs(w0)))
        g0 = imag_meas(w0, k)
        # tangent directions of the Grassmannian at C: D with C^T D = 0
        Q = np.linalg.qr(np.concatenate([C, rng.normal(size=(N - 1, N - 1 - 4))], 1))[0][:, 4:]
        # barrier: keep the closest real points apart (two real points merging = count drops by 2)
        realidx = np.where(im < 1e-7)[0]
        pairs = []
        if len(realidx) >= 2:
            WR = w[realidx] / w[realidx][np.arange(len(realidx)), np.argmax(np.abs(w[realidx]), axis=1)][:, None]
            DR = np.abs(WR[:, None, :] - WR[None, :, :]).max(axis=2) + 1e9 * np.eye(len(realidx))
            flat = np.argsort(DR, axis=None)[:2 * NBAR:2]
            pairs = [(realidx[f // len(realidx)], realidx[f % len(realidx)]) for f in flat]
        track = [i0] + sorted({p for pr in pairs for p in pr})
        kk = {i: int(np.argmax(np.abs(w[i]))) for i in track}
        mu = MU * g0
        def phi(ws):
            val = imag_meas(ws[i0], kk[i0])
            for (i, j) in pairs:
                kij = kk[i]
                val -= mu * np.log(np.abs(np.real(ws[i] / ws[i][kij]) - np.real(ws[j] / ws[j][kij])).max())
            return val
        ws0 = {i: w[i] for i in track}
        f0 = phi(ws0)
        grad = np.zeros((N - 1, 4))
        h = 1e-6
        okg = True
        for a in range(Q.shape[1]):
            for b in range(4):
                D = np.zeros((N - 1, 4)); D[:, b] = Q[:, a]
                Pn = (Bz @ (C + h * D)).T
                ws1 = {}
                for i in track:
                    ws1[i] = track_point(w[i], Pn, T, kk[i])
                    if ws1[i] is None:
                        okg = False; break
                if not okg:
                    break
                grad += (phi(ws1) - f0) / h * D
            if not okg:
                break
        gn = np.linalg.norm(grad)
        step = min(0.5, 2 * g0 / max(gn, 1e-12))
        accepted = False
        for ls in range(10):
            C2 = np.linalg.qr(C - step * grad / gn)[0]
            w2, ok2 = solve_section((Bz @ C2).T, T, rng)
            if ok2:
                m2, im2 = count_real(w2)
                if m2 > m:
                    C, w, m, im = C2, w2, m2, im2; accepted = True
                    np.savez(f"push83_{r}_{seed}.npz", m=m, plane=(Bz @ C).T, pts=w)
                    print(f"  round {rd}: count {m}", flush=True); stall = 0
                    break
                if m2 == m:
                    # accept if the barrier objective dropped (points matched by tracking)
                    Pn = (Bz @ C2).T
                    ws2 = {i: track_point(w[i], Pn, T, kk[i]) for i in track}
                    if all(v is not None for v in ws2.values()) and phi(ws2) < f0 - 1e-6 * abs(f0):
                        C, w, m, im = C2, w2, m2, im2; accepted = True; stall = 0
                        break
            if VERB: print(f"    ls {ls}: step {step:.3g} count {m2 if ok2 else None}", flush=True)
            step /= 2
        if not accepted:
            stall += 1
        if rd % 20 == 19:
            print(f"  round {rd+1}: count {m}, smallest imag {np.sort(im[im >= 1e-7])[:3] if np.any(im >= 1e-7) else 0}, stall {stall}", flush=True)
    np.savez(f"push83_{r}_{seed}.npz", m=m, plane=(Bz @ C).T, pts=w)
    print(f"r={r} seed={seed}: final count {m}, residual {residual(w, T):.2e}", flush=True)

if __name__ == '__main__':
    main()
