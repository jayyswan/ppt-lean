"""Do real lines exist on H4 = {p1 = 0, p4 = p2^2/6} in A = R^r x C^s, off degenerate loci?
(notes/beyond-octics/D9-session-1.md, section 4).  [numerical]

A point of A is (y_1..y_r real, z_1..z_s complex); p_k = sum y_i^k + 2 sum Re z_j^k.
A line is span(u, v), u, v in A (as real vectors of length 9).  Conditions:
  p1(u) = p1(v) = 0 and the binary quartic Q4(s u + t v) vanishes identically (5 coefficients).
Gauge: <u,a> = 1, <v,b> = 1, <u,b> = 0, <v,a> = 0 for fixed random a, b.
Nondegeneracy: on 7 sample points of the line, the 9 roots (y_i, z_j, conj z_j) are pairwise
separated (min gap reported), so the line is not inside a diagonal {root_i = root_j}.
Run: python3 -I notes/beyond-octics/scripts/d9_h4_lines.py
"""
import numpy as np, itertools
from scipy.optimize import least_squares

def roots(w, r):
    s = (9 - r) // 2
    ys = list(w[:r]); zs = [complex(w[r + 2*j], w[r + 2*j + 1]) for j in range(s)]
    return ys + zs + [z.conjugate() for z in zs]

def psum(w, r, k):
    return sum((x**k) for x in roots(w, r)).real

def Q4(w, r):
    return psum(w, r, 4) - psum(w, r, 2)**2 / 6

def residual(x, r, a, b):
    u, v = x[:9], x[9:]
    res = [psum(u, r, 1), psum(v, r, 1), u @ a - 1, v @ b - 1, u @ b, v @ a]
    # binary quartic coefficients via 5 sample values (interpolation-free: vanish at 5 ratios)
    for th in (0.0, 0.6, 1.3, 2.0, 2.7):
        res.append(Q4(np.cos(th) * u + np.sin(th) * v, r))
    return res

def gap(x, r):
    u, v = x[:9], x[9:]
    g = np.inf
    for th in np.linspace(0.1, 3.0, 7):
        rt = roots(np.cos(th) * u + np.sin(th) * v, r)
        nrm = max(abs(z) for z in rt)
        g = min(g, min(abs(p - q) for p, q in itertools.combinations(rt, 2)) / nrm)
    return g

NSTART = 120
rng = np.random.default_rng(2)
for r in (9, 7, 5, 3, 1):
    hits, best = 0, None
    for trial in range(NSTART):
        a, b = rng.normal(size=9), rng.normal(size=9)
        sol = least_squares(residual, rng.normal(size=18), args=(r, a, b),
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if max(abs(np.array(residual(sol.x, r, a, b)))) < 1e-11:
            g = gap(sol.x, r)
            if g > 1e-4:
                hits += 1
                if best is None or g > best[0]:
                    best = (g, sol.x)
    print(f"r = {r}: real lines on H4 off diagonals: {hits} of {NSTART} starts;"
          f" best min relative root gap = {best[0]:.3g}" if best else f"r = {r}: none found")
