"""Real lines on H4 = {p1 = 0, 6 p4 = p2^2} at signature r = 7 all pass through the singular
locus of H4 (points whose 9 coordinates take <= 3 values).  [numerical]
(notes/beyond-octics/D9-session-3.md, section 4.)

Test 1 (direct, no Jacobian): for a line span(u, v), every pair i < j of coordinates gives the
unique point t u + v (t in C) with y_i = y_j.  Count the distinct coordinate values of that
point (values equal within 1e-3 after normalising) and take the minimum over the 36 pairs.  A generic line has minimum 8.  A line through a
point with value pattern 3|3|3 has minimum 3.
Test 2 (Jacobian): the left null vector of the 7 x 18 Jacobian of
    (p1(u), p1(v), coefficients c_k of Q(u + t v) = sum_k c_k t^k)
is checked to be (p1 part, (1, m, m^2, m^3, m^4)), i.e. evaluation of dQ at the point u + m v,
and that point is compared with the point of Test 1.
Run: python3 -I notes/beyond-octics/scripts/d9_h4_r7_singular.py
"""
import itertools
import numpy as np
from scipy.optimize import least_squares

def roots(w, r):
    s_ = (9 - r) // 2
    ys = list(w[:r]); zs = [complex(w[r + 2*j], w[r + 2*j + 1]) for j in range(s_)]
    return np.array(ys + zs + [z.conjugate() for z in zs], dtype=complex)

def psum(w, r, k):
    return np.sum(roots(w, r) ** k).real

TS = (-1.0, -0.4, 0.3, 0.9, 1.6)                      # Q(u + t v) sampled at 5 values of t
VM = np.array([[t ** k for k in range(5)] for t in TS]); VMinv = np.linalg.inv(VM)

def F(x, r):
    u, v = x[:9], x[9:]
    q = [6 * psum(u + t * v, r, 4) - psum(u + t * v, r, 2) ** 2 for t in TS]
    return np.concatenate([[psum(u, r, 1), psum(v, r, 1)], VMinv @ np.array(q)])

def residual(x, r, a, b):
    u, v = x[:9], x[9:]
    return np.concatenate([F(x, r), [u @ a - 1, v @ b - 1, u @ b, v @ a]])

def jac(x, r, h=1e-6):
    J = np.zeros((7, 18))
    for i in range(18):
        e = np.zeros(18); e[i] = h
        J[:, i] = (F(x + e, r) - F(x - e, r)) / (2 * h)
    return J

def nvalues(y, tol):
    vals = []
    for z in y:
        if not any(abs(z - w) < tol for w in vals): vals.append(z)
    return [int(np.sum(abs(y - w) < tol)) for w in vals]

def min_pattern(u, v, r, tol=1e-3):
    X, Y = roots(u, r), roots(v, r)
    best = None
    for i, j in itertools.combinations(range(9), 2):
        if abs(Y[i] - Y[j]) < 1e-12: continue
        t = -(X[i] - X[j]) / (Y[i] - Y[j])              # point X + t Y has y_i = y_j
        y = X + t * Y; y = y / np.max(abs(y))
        pat = sorted(nvalues(y, tol), reverse=True)
        if best is None or len(pat) < len(best[0]): best = (pat, t, y)
    return best

def separation(y, tol=1e-3):
    # clusters of the values of y: (max spread inside a cluster, min distance between clusters)
    cl = []
    for z in y:
        for c in cl:
            if abs(z - c[0]) < tol: c.append(z); break
        else: cl.append([z])
    inside = max(max(abs(a - b) for a in c for b in c) for c in cl)
    between = min(abs(np.mean(c1) - np.mean(c2)) for c1, c2 in itertools.combinations(cl, 2))
    return inside, between

rng = np.random.default_rng(2026)
for r in (7, 9, 5):
    pats, agree, n, tries, ins, bet = {}, 0, 0, 0, [], []
    while n < 30 and tries < 400:
        tries += 1
        a, b = rng.normal(size=9), rng.normal(size=9)
        sol = least_squares(residual, rng.normal(size=18), args=(r, a, b),
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if max(abs(residual(sol.x, r, a, b))) > 1e-11: continue
        u, v = sol.x[:9], sol.x[9:]
        if len(nvalues(roots(u, r) / np.max(abs(roots(u, r))), 1e-4)) < 9: continue
        n += 1
        pat, t, y = min_pattern(u, v, r)
        pats[tuple(pat)] = pats.get(tuple(pat), 0) + 1
        i_, b_ = separation(y); ins.append(i_); bet.append(b_)
        if r == 7:                                         # Test 2: null vector = evaluation at t*
            Uu, s, Vt = np.linalg.svd(jac(sol.x, r)); lam = Uu[:, -1]
            c = lam[2:] / lam[2]
            # lam_k ~ m^k is evaluation of dQ(u + t v) at t = m, i.e. at the point u + m v
            m = c[1]; geo = np.max(abs(c - m ** np.arange(5))) / max(1, abs(m) ** 4)
            if abs(t - m) < 1e-4 * max(1, abs(m)) and geo < 1e-4: agree += 1
    print(f"r = {r}: {n} lines; minimal value pattern over the 36 pair-points (tol 1e-3): {pats}")
    print(f"       at that point: max spread inside a cluster {max(ins):.1e}, min gap between clusters {min(bet):.2f}")
    if r == 7:
        print(f"       Jacobian null vector = evaluation of dQ at that point: {agree}/{n}")
