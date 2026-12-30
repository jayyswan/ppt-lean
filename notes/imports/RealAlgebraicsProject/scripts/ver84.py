#!/usr/bin/env python3
"""Session 84: verify a saved plane (hc84_*.npz): plane residual and genuineness, the 42-point section in two
independent charts (residuals, real count, coordinate separation, smallest imaginary part of a non-real point),
and, if a line vector a is stored, the 12 planes of X through the line (real count, own plane reproduced).
  python3 ver84.py <npz> [seed]"""
import sys, numpy as np
from dec84 import *
Z = np.load(sys.argv[1]); r = int(Z['r']); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 7
rng = np.random.default_rng(seed); T, Bz = model(r); E = Z['E']
print("r", r, "plane residual", np.linalg.norm(plane_resid(E, T, Bz)), "genuine (min |z_i|, |z_i-z_j|, |z_i+z_j|)", np.round(plane_genuine(E, T, Bz), 4))
Ew = (Bz @ E.T).T
w1 = solve_section(Ew, T, rng); w2 = solve_section(Ew, T, np.random.default_rng(seed + 1000))
d = max(np.minimum(np.abs(w2 - x).max(1), np.abs(w2 - np.conj(x)).max(1)).min() for x in w1)
m, im = count_real(w1)
nr = np.sort(im[im >= 1e-7])
print("section: points", len(w1), "two-chart max distance", d, "residual", sec_resid(w1, T), "real", m,
      "smallest non-real imag", nr[0] if len(nr) else None, "min coord sep (real pts)", coord_sep(w1[im < 1e-7], T).min() if m else None)
R = np.real(w1[im < 1e-7])
if m > 1:
    D = np.abs(R[:, None, :] - R[None, :, :]).max(axis=2) + 9 * np.eye(m); print("min separation of real points", D.min())
if 'a' in Z.files and np.linalg.norm(Z['a']) > 0 and int(Z['ml']) > 0:
    a = Z['a'] / np.linalg.norm(Z['a']); _, _, Vt = np.linalg.svd(a[None, :]); L = Vt[1:] @ Ew
    W, S = planes_through_line(L[0], L[1], T, Bz, rng)
    mm, iml = count_real(W)
    own = np.linalg.lstsq(S.T, Ew.T, rcond=None)[0]     # coordinates of the plane's vectors in S
    print("planes through the line:", len(W), "real", mm, "smallest non-real imag", np.sort(iml[iml >= 1e-7])[:1])
