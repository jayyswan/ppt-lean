"""Local dimension of the real family of lines on H4 = {p1 = 0, 6 p4 = p2^2}, by signature.
(notes/beyond-octics/D9-session-3.md, section 3.)  [numerical]

For each real line span(u, v) found by least squares (as in d9_h4_lines.py), compute the Jacobian of
    F(u, v) = (p1(u), p1(v), the 5 coefficients of the binary quartic (6 p4 - p2^2)(s u + t v))
on R^18.  Over C the lines on H4 form a 7-dimensional family, so at a smooth point rank J = 7 and the
solution set in R^18 has dimension 11 (= 7 + 4 for the choice of basis).  At r = 9, S122.3 says the
real lines form a 2-dimensional family on which F(H4) is singular (sum of squares), so rank J < 7.
Run: python3 -I notes/beyond-octics/scripts/d9_h4_line_dims.py
"""
import itertools
import numpy as np
from scipy.optimize import least_squares

def roots(w, r):
    s_ = (9 - r) // 2
    ys = list(w[:r]); zs = [complex(w[r + 2*j], w[r + 2*j + 1]) for j in range(s_)]
    return ys + zs + [z.conjugate() for z in zs]

def psum(w, r, k):
    return sum((x**k) for x in roots(w, r)).real

THS = (0.0, 0.6, 1.3, 2.0, 2.7)
# binary quartic coefficients from 5 samples q(th) = sum_k c_k cos^(4-k) sin^k
VM = np.array([[np.cos(t)**(4 - k) * np.sin(t)**k for k in range(5)] for t in THS])
VMinv = np.linalg.inv(VM)

def F(x, r):
    u, v = x[:9], x[9:]
    vals = [6 * psum(np.cos(t)*u + np.sin(t)*v, r, 4) - psum(np.cos(t)*u + np.sin(t)*v, r, 2)**2
            for t in THS]
    return np.concatenate([[psum(u, r, 1), psum(v, r, 1)], VMinv @ np.array(vals)])

def residual(x, r, a, b):
    u, v = x[:9], x[9:]
    return np.concatenate([F(x, r), [u @ a - 1, v @ b - 1, u @ b, v @ a]])

def gap(u, v, r):
    g = np.inf
    for th in np.linspace(0.1, 3.0, 7):
        rt = roots(np.cos(th) * u + np.sin(th) * v, r)
        nrm = max(abs(z) for z in rt)
        g = min(g, min(abs(p - q) for p, q in itertools.combinations(rt, 2)) / nrm)
    return g

def jac(x, r, h=1e-6):
    J = np.zeros((7, 18))
    for i in range(18):
        e = np.zeros(18); e[i] = h
        J[:, i] = (F(x + e, r) - F(x - e, r)) / (2 * h)
    return J

rng = np.random.default_rng(5)
for r in (9, 7, 5):
    ranks, ratios, n = [], [], 0
    for _ in range(25):
        a, b = rng.normal(size=9), rng.normal(size=9)
        sol = least_squares(residual, rng.normal(size=18), args=(r, a, b),
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if max(abs(residual(sol.x, r, a, b))) > 1e-11:
            continue
        x = sol.x
        x = x / np.linalg.norm(x) * np.sqrt(2)          # rescale (F is homogeneous in (u, v))
        if gap(x[:9], x[9:], r) < 1e-4:
            continue
        sv = np.linalg.svd(jac(x, r), compute_uv=False)
        sv = sv / sv[0]
        rk = int(np.sum(sv > 1e-6))
        ranks.append(rk); ratios.append(sv[-1]); n += 1
    print(f"r = {r}: {n} lines; rank of J over the lines: {sorted(set(ranks))};"
          f" smallest relative singular value: min {min(ratios):.1e}, max {max(ratios):.1e}")
