"""Real local dimension of the family of real lines on H4 = {p1 = 0, 6 p4 = p2^2}, by signature.
(notes/beyond-octics/D9-session-3.md, section 3.)  [numerical]

Start from one real line (u, v) (gauge u.a = 1, v.b = 1, u.b = v.a = 0 fixes the basis), add m random
affine conditions C (u, v) = C (u0, v0) + small, and see whether least squares still finds an exact
solution.  The largest m that keeps (almost) all 6 trials solvable is the local real dimension of the
family of lines.  Over C the family has dimension 7.
Run (from the repository root): python3 -I notes/beyond-octics/scripts/d9_h4_real_dims.py
"""
import numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "d9_h4_line_dims.py")).read().split("rng = np.random.default_rng(5)")[0]
exec(src)
from scipy.optimize import least_squares
rng = np.random.default_rng(7)
for r in (9, 7, 5):
    # find a base line
    while True:
        a, b = rng.normal(size=9), rng.normal(size=9)
        sol = least_squares(residual, rng.normal(size=18), args=(r, a, b), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if max(abs(residual(sol.x, r, a, b))) < 1e-11 and gap(sol.x[:9], sol.x[9:], r) > 1e-3: break
    x0 = sol.x
    out = []
    for m in range(0, 9):
        ok = 0
        for trial in range(6):
            C = rng.normal(size=(m, 18))
            tgt = C @ (x0 + 0.02 * rng.normal(size=18))
            def res(x):
                return np.concatenate([residual(x, r, a, b), C @ x - tgt])
            s2 = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
            if max(abs(res(s2.x))) < 1e-10: ok += 1
        out.append(f"m={m}:{ok}/6")
    print(f"r={r}:", " ".join(out))
