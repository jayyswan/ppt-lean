#!/usr/bin/env python3
"""Session 84: push the non-real pair of smallest imaginary part of V_C cap Pi toward the real locus,
by finite-difference gradients along the tangent space of the variety of planes of X (dec84.py).

  python3 push84.py <npz> <rounds> <seed>
Prints count, smallest imaginary part, gradient norm, min real separation per round; saves push84_<r>_<seed>.npz.
"""
import sys, numpy as np
from dec84 import *
import os
DEBUG=int(os.environ.get('DEBUG',0))

def jac(E, T, Bz):
    R = plane_resid(E, T, Bz); J = np.zeros((10, 27)); h = 1e-7
    for k in range(27):
        Ep = E.copy().ravel(); Ep[k] += h
        J[:, k] = (plane_resid(Ep.reshape(3, 9), T, Bz) - R) / h
    return J

def state(E, T, Bz, rng):
    w = solve_section((Bz @ E.T).T, T, rng)
    if w is None:
        return None
    m, im = count_real(w)
    R = np.real(w[im < 1e-7])
    D = np.abs(R[:, None, :] - R[None, :, :]).max(axis=2) + 9 * np.eye(len(R)) if len(R) > 1 else np.ones((1, 1))
    return m, im, w, D.min()

def target_im(E, T, Bz, rng, wref):
    s = state(E, T, Bz, rng)
    if s is None:
        return None
    m, im, w, rs = s
    # point nearest to the reference point (and its conjugate)
    d = np.minimum(np.abs(w - wref).max(1), np.abs(w - np.conj(wref)).max(1))
    k = np.argmin(d)
    return im[k], m, rs, w

def main():
    Z = np.load(sys.argv[1]); r = int(Z['r']); rounds = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed); T, Bz = model(r)
    E = Z['E']
    m, im, w, rs = state(E, T, Bz, rng)
    for rd in range(rounds):
        nr = np.where(im >= 1e-7)[0]
        if len(nr) == 0:
            print("totally real", m); break
        k = nr[np.argmin(im[nr])]; wref = w[k]; f0 = im[k]
        J = jac(E, T, Bz)
        _, sv, Vt = np.linalg.svd(J)
        K = Vt[10:]                       # 17 tangent directions (9 of them move inside the plane)
        g = np.zeros(len(K)); h = 1e-4
        for i, d in enumerate(K):
            E2, res = project_plane(E + h * d.reshape(3, 9), T, Bz)
            v = target_im(E2, T, Bz, rng, wref)
            g[i] = (v[0] - f0) / h if v is not None else 0
        gn = np.linalg.norm(g)
        step = -(K.T @ g) / max(gn, 1e-12)
        moved = False
        for a in [0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]:
            E2, res = project_plane(E + a * step.reshape(3, 9), T, Bz)
            if res > 1e-11 or min(plane_genuine(E2, T, Bz)) < 1e-3:
                continue
            v = target_im(E2, T, Bz, rng, wref)
            if v is None:
                continue
            f2, m2, rs2, w2 = v
            if DEBUG: print('   a',a,'count',m2,'im',round(f2,5),'rsep',round(rs2,4))
            if m2 >= m and (m2 > m or f2 < f0):
                E = E2; moved = True
                m, im, w, rs = state(E, T, Bz, rng)
                break
        print(f"round {rd}: count {m}, target im {f0:.5f}, |grad| {gn:.4f}, moved {moved} (step {a if moved else 0}), min real sep {rs:.4f}", flush=True)
        if not moved:
            break
    out = f"push84_{r}_{seed}.npz"
    np.savez(out, E=E, a=np.zeros(3), r=r, m=m, ml=0, w=w)
    print("saved", out, "count", m, "resid", sec_resid(w, T), "coord sep", coord_sep(w, T).min())

main()
