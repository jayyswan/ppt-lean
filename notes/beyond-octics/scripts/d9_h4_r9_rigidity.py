"""Line rigidity on H4 = {p1 = 0, 6 p4 = p2^2} in the totally real case r = 9.
(notes/beyond-octics/D9-session-3.md, sections 1-2.)

Claim (Theorem LR).  Let M = span(u, v) be a real 2-plane in {p1 = 0} of R^9 with p2-orthonormal
basis, z_j = u_j + i v_j, N_j = |z_j|^2, Z2 = sum z_j^2 (= 0 for an orthonormal basis).  Then
    mean over theta of (6 p4 - p2^2)(u cos t + v sin t) = (1/4) sum_{i<j} (N_i - N_j)^2 - |Z2|^2/8.
So a real line in H4 has all N_j equal, the w_j = z_j/|z_j| are unimodular with
sum w = sum w^2 = sum w^4 = 0, hence prod (X - w_j) = H(X^3), and every point of the line has a
decomposable characteristic polynomial H(T^3 - (3/4) rho^2 T).

(A) [exact]   the mean identity, symbolically in the 18 coordinates (sympy).
(B) [numerical] real lines on H4 for r = 9 (same least-squares search as d9_h4_lines.py, with
    fresh seeds): spread of N, the coefficients sigma_1,2,4,5,7,8 of prod (X - w_j), and the
    decomposability of charpoly at a point of the line.
(C) [numerical] control: r = 7, where no rigidity is claimed.
Run: python3 -I notes/beyond-octics/scripts/d9_h4_r9_rigidity.py
"""
import itertools
import numpy as np
import sympy as sp
from scipy.optimize import least_squares

# ---------------------------------------------------------------- (A) exact identity
print("(A) exact mean identity")
us = sp.symbols("u1:10", real=True)
vs = sp.symbols("v1:10", real=True)
c, s = sp.symbols("c s", real=True)
y = [ui * c + vi * s for ui, vi in zip(us, vs)]
p2 = sum(yi**2 for yi in y)
p4 = sum(yi**4 for yi in y)
F = sp.Poly(sp.expand(6 * p4 - p2**2), c, s)
# mean over the circle of c^a s^b (a + b = 4): c^4, s^4 -> 3/8; c^2 s^2 -> 1/8; odd -> 0
MEAN = {(4, 0): sp.Rational(3, 8), (0, 4): sp.Rational(3, 8), (2, 2): sp.Rational(1, 8)}
mean = sum(coef * MEAN.get(mon, 0) for mon, coef in F.terms())
N = [ui**2 + vi**2 for ui, vi in zip(us, vs)]
Z2re = sum(ui**2 - vi**2 for ui, vi in zip(us, vs))
Z2im = sum(2 * ui * vi for ui, vi in zip(us, vs))
rhs = sp.Rational(1, 4) * sum((N[i] - N[j])**2 for i, j in itertools.combinations(range(9), 2)) \
    - sp.Rational(1, 8) * (Z2re**2 + Z2im**2)
print("   mean(6p4 - p2^2) - [(1/4) sum (N_i-N_j)^2 - |Z2|^2/8] =", sp.expand(mean - rhs))
# Note: the identity does not use p1 = 0; p1 = 0 is only needed for the line to lie in {p1=0}.

# ---------------------------------------------------------------- (B), (C) numerics
def roots(w, r):
    s_ = (9 - r) // 2
    ys = list(w[:r]); zs = [complex(w[r + 2*j], w[r + 2*j + 1]) for j in range(s_)]
    return ys + zs + [z.conjugate() for z in zs]

def psum(w, r, k):
    return sum((x**k) for x in roots(w, r)).real

def Q4(w, r):
    return psum(w, r, 4) - psum(w, r, 2)**2 / 6

def residual(x, r, a, b):
    u, v = x[:9], x[9:]
    res = [psum(u, r, 1), psum(v, r, 1), u @ a - 1, v @ b - 1, u @ b, v @ a]
    for th in (0.0, 0.6, 1.3, 2.0, 2.7):
        res.append(Q4(np.cos(th) * u + np.sin(th) * v, r))
    return res

def gap(u, v, r):
    g = np.inf
    for th in np.linspace(0.1, 3.0, 7):
        rt = roots(np.cos(th) * u + np.sin(th) * v, r)
        nrm = max(abs(z) for z in rt)
        g = min(g, min(abs(p - q) for p, q in itertools.combinations(rt, 2)) / nrm)
    return g

def find_lines(r, nstart, seed):
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(nstart):
        a, b = rng.normal(size=9), rng.normal(size=9)
        sol = least_squares(residual, rng.normal(size=18), args=(r, a, b),
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if max(abs(np.array(residual(sol.x, r, a, b)))) < 1e-11:
            u, v = sol.x[:9], sol.x[9:]
            if gap(u, v, r) > 1e-4:
                out.append((u, v))
    return out

print("\n(B) r = 9: real lines on H4 and their frames")
lines9 = find_lines(9, 60, seed=11)
worst_N, worst_sig, worst_dec = 0.0, 0.0, 0.0
for u, v in lines9:
    # p2-orthonormalise (p2 = Euclidean form for r = 9)
    G = np.array([[u @ u, u @ v], [u @ v, v @ v]])
    L = np.linalg.cholesky(G)
    U, V = np.linalg.solve(L, np.vstack([u, v]))
    z = U + 1j * V
    Nn = np.abs(z)**2
    worst_N = max(worst_N, (Nn.max() - Nn.min()) / Nn.mean())
    w = z / np.abs(z)
    sig = np.poly(w)                         # coefficients of prod (X - w_j), sig[k] ~ sigma_k
    worst_sig = max(worst_sig, max(abs(sig[k]) for k in (1, 2, 4, 5, 7, 8)))
    # decomposability at theta = 0.37: charpoly(y) should be H(T^3 - (3/4) rho^2 T)
    th = 0.37
    yv = np.cos(th) * U + np.sin(th) * V
    rho2 = Nn.mean()
    Uval = yv**3 - 0.75 * rho2 * yv
    # 9 values U(y_j) should take only 3 distinct values (one per triangle)
    srt = np.sort(Uval)
    spread = max(np.ptp(srt[3*m:3*m+3]) for m in range(3)) / np.ptp(srt)
    worst_dec = max(worst_dec, spread)
print(f"   lines found: {len(lines9)} of 60 starts")
print(f"   max relative spread of N_j = |z_j|^2 over the lines:      {worst_N:.2e}")
print(f"   max |sigma_k(w)|, k in (1,2,4,5,7,8):                     {worst_sig:.2e}")
print(f"   max within-triangle spread of U(y_j) = y^3 - (3/4)rho^2 y: {worst_dec:.2e}")

print("\n(C) r = 7 control: spread of N on real lines (no rigidity expected)")
lines7 = find_lines(7, 30, seed=12)
spreads = []
for u, v in lines7:
    # use the Euclidean (not p2) orthonormalisation only to measure the frame; p2 is indefinite
    z = u + 1j * v
    Nn = np.abs(z[:7])**2
    spreads.append((Nn.max() - Nn.min()) / Nn.mean())
print(f"   lines found: {len(lines7)}; relative spread of N over the 7 real coordinates:"
      f" min {min(spreads):.3f}, median {np.median(spreads):.3f}")
