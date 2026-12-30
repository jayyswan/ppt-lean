#!/usr/bin/env python3
"""Session 84: hill-climbs for the plane-through-line transfer (see dec84.py).

  python3 hc84.py sec <r> <iters> <seed> [restarts]     maximise real points of V_C cap Pi over planes Pi of X
  python3 hc84.py line <npz> <iters> <seed>              in a saved plane, maximise real planes of X through a line of Pi
  python3 hc84.py joint <npz> <iters> <seed>             move plane and line together: lexicographic (section, planes)
env: EPS (step, default 0.15), EPSMIN (0.005), SCORE=1 (soft tie score), START=<npz> for sec.
Writes hc84_<mode>_<r>_<seed>.npz (plane E in Bz coords, line vector a, counts).
"""
import sys, os, numpy as np
from dec84 import *

EPS0 = float(os.environ.get('EPS', 0.15)); EPSMIN = float(os.environ.get('EPSMIN', 0.005))
SCORE = int(os.environ.get('SCORE', 1)); WSEP = 1.0
ANNEAL = float(os.environ.get('ANNEAL', 0.0))

def tie(w, im, T):
    nr = np.sort(im[im >= 1e-7]); sec = nr[0] if len(nr) else 0.0
    if not SCORE:
        return sec
    R = w[im < 1e-7]
    if len(R) >= 2:
        R = np.real(R)
        D = np.abs(R[:, None, :] - R[None, :, :]).max(axis=2) + 9 * np.eye(len(R))
        rsep = D.min()
    else:
        rsep = 1.0
    return sec - WSEP * min(rsep, 0.05)

def eval_sec(E, T, Bz, rng):
    g = plane_genuine(E, T, Bz)
    if min(g) < 1e-3:
        return None
    w = solve_section((Bz @ E.T).T, T, rng)
    if w is None:
        return None
    m, im = count_real(w)
    return m, tie(w, im, T), w

def line_vecs(E, a, Bz):
    Ew = (Bz @ E.T).T
    a = a / np.linalg.norm(a)
    _, _, Vt = np.linalg.svd(a[None, :])
    B = Vt[1:]                     # 2 x 3 basis of a-perp
    return B @ Ew                  # 2 x N

def eval_line(E, a, T, Bz, rng):
    L = line_vecs(E, a, Bz)
    W, S = planes_through_line(L[0], L[1], T, Bz, rng)
    if W is None:
        return None
    m, im = count_real(W)
    nr = np.sort(im[im >= 1e-7]); sec = nr[0] if len(nr) else 0.0
    return m, sec, W

def main():
    mode = sys.argv[1]
    if mode == 'sec':
        r = int(sys.argv[2]); iters = int(sys.argv[3]); seed = int(sys.argv[4])
        restarts = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    else:
        Z = np.load(sys.argv[2]); r = int(Z['r']); iters = int(sys.argv[3]); seed = int(sys.argv[4]); restarts = 1
    rng = np.random.default_rng(seed)
    T, Bz = model(r)
    best = None
    for rs in range(restarts):
        if mode == 'sec':
            if os.environ.get('START'):
                E = np.load(os.environ['START'])['E']
            else:
                E = random_plane(r, rng, T, Bz)
            v = eval_sec(E, T, Bz, rng)
            while v is None:
                E = random_plane(r, rng, T, Bz); v = eval_sec(E, T, Bz, rng)
            m, sc, w = v; a = rng.normal(size=3); ml, scl = 0, 0.0
        else:
            E = Z['E']; a = Z['a'] if 'a' in Z.files and Z['a'].size == 3 else rng.normal(size=3)
            m, sc, w = eval_sec(E, T, Bz, rng)
            ml, scl, W = eval_line(E, a, T, Bz, rng)
        hist = {m}; histl = {ml}
        best_run = (m, E.copy(), w)
        eps = EPS0
        for it in range(iters):
            if mode == 'sec':
                E2, res = project_plane(E + eps * rng.normal(size=E.shape), T, Bz)
                if res > 1e-11:
                    continue
                v = eval_sec(E2, T, Bz, rng)
                if v is None:
                    continue
                m2, sc2, w2 = v; hist.add(m2)
                if m2 > m or (m2 == m and sc2 <= sc) or (m2 == m - 2 and rng.random() < ANNEAL):
                    E, m, sc, w = E2, m2, sc2, w2
                    if best_run is None or m > best_run[0]:
                        best_run = (m, E.copy(), w)
            elif mode == 'line':
                a2 = a / np.linalg.norm(a) + eps * rng.normal(size=3)
                v = eval_line(E, a2, T, Bz, rng)
                if v is None:
                    continue
                ml2, scl2, W2 = v; histl.add(ml2)
                if ml2 > ml or (ml2 == ml and scl2 <= scl):
                    a, ml, scl, W = a2, ml2, scl2, W2
            else:  # joint
                E2, res = project_plane(E + eps * rng.normal(size=E.shape), T, Bz)
                if res > 1e-11:
                    continue
                a2 = a / np.linalg.norm(a) + eps * rng.normal(size=3)
                v = eval_sec(E2, T, Bz, rng)
                if v is None:
                    continue
                m2, sc2, w2 = v
                if m2 < m:
                    continue
                vl = eval_line(E2, a2, T, Bz, rng)
                if vl is None:
                    continue
                ml2, scl2, W2 = vl; hist.add(m2); histl.add(ml2)
                key2 = (m2, ml2, -scl2 - sc2); key = (m, ml, -scl - sc)
                if key2 >= key:
                    E, a, m, sc, w, ml, scl, W = E2, a2, m2, sc2, w2, ml2, scl2, W2
            if it % 50 == 49:
                eps = max(EPSMIN, eps * 0.85)
                print(f"restart {rs} it {it+1}: section {m}/42, line {ml}/12, tie {sc:.4f} {scl:.4f}, eps {eps:.4f}", flush=True)
        if mode == 'sec' and best_run[0] > m:
            m, E, w = best_run
        print(f"restart {rs} done: section {m}/42 seen {sorted(hist)}; line {ml}/12 seen {sorted(histl)}", flush=True)
        key = (m, ml)
        if best is None or key > best[0]:
            best = (key, E.copy(), a.copy(), w)
    (m, ml), E, a, w = best
    out = f"hc84_{mode}_{r}_{seed}.npz"
    np.savez(out, E=E, a=a, r=r, m=m, ml=ml, w=w)
    print("best", m, ml, "saved", out, "resid", sec_resid(w, T), "min coord sep", coord_sep(w, T).min())

main()
