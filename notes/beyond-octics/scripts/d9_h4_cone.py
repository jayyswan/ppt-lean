"""Cone test (notes/beyond-octics/D9-session-1.md section 5, item 1).  [numerical]
Totally real case (r = 9).  Look for Q in H4 = {p1 = 0, 6 p4 = p2^2} and a 3-dim W (inside
{p1 = 0}) with D1|W = D2|W = D3|W = 0, where Q4(Q + k w) = k D1(w) + k^2 D2(w) + k^3 D3(w) + k^4 D4(w).
Then H4 meets P(Q + W) in a cone over the plane quartic D4|W, and P-lines in H4 come from quartic steps.
Expected dimension of such (Q, W): 18 - 19 = -1.  Report min residual over many starts and whether the
near-solutions are degenerate (Q or W inside a diagonal {y_i = y_j}).
Run: python3 -I -u notes/beyond-octics/scripts/d9_h4_cone.py
"""
import numpy as np, itertools
from scipy.optimize import least_squares

def Q4(y):
    return 6*np.sum(y**4) - np.sum(y**2)**2

def D(Q, w):
    # coefficients k^1..k^3 of Q4(Q + k w) by exact polynomial expansion in k
    a2, a1, a0 = np.sum(w*w), 2*np.sum(Q*w), np.sum(Q*Q)
    c = [np.sum(Q**(4-j) * w**j) * [1, 4, 6, 4, 1][j] for j in range(5)]   # p4 expansion
    s = np.polynomial.polynomial.polymul([a0, a1, a2], [a0, a1, a2])         # p2^2 expansion
    return [6*c[j] - s[j] for j in (1, 2, 3)]

ZS = [np.array(z) for z in itertools.product([0, 1], repeat=3)]
DIRS = []
for z in itertools.product(range(-1, 2), repeat=3):
    if any(z):
        DIRS.append(np.array(z, float))
def residual(x, g):
    Q = x[:9]; W = x[9:].reshape(3, 9)
    res = [np.sum(Q), Q4(Q), np.sum(Q*Q) - 1]
    res += [np.sum(w) for w in W]
    res += list(W @ g[0] - np.array([1, 0, 0]))
    res += list(W @ g[1] - np.array([0, 1, 0])) + list(W @ g[2] - np.array([0, 0, 1]))
    res += list(W @ Q)          # W orthogonal to Q (directions mod Q)
    # D1 on W: linear -> 3 conditions; D2: quadratic form, 6 conditions; D3: cubic, 10 conditions.
    # Impose them at enough sample directions (26 integer directions; overdetermined but exact if zero).
    for z in DIRS:
        w = z @ W
        d1, d2, d3 = D(Q, w)
        res += [d1, d2, d3]
    return res

def gaps(x):
    """(min gap of Q coordinates, 1 - max |cos| between coordinate functions a_i on W,
    rank of the 9 x 10 matrix of cubes of the a_i).  A solution is degenerate if Q has equal
    coordinates or two coordinate functions are proportional on W (then W is not P-rational for a
    primitive K); the first 30-start run found only solutions whose a_i fall into 3 proportional groups."""
    Q = x[:9]; A = x[9:].reshape(3, 9).T
    g = min(abs(a - b) for a, b in itertools.combinations(Q, 2))
    An = A / np.linalg.norm(A, axis=1)[:, None]
    c = 1 - max(abs(An[i] @ An[j]) for i, j in itertools.combinations(range(9), 2))
    mons = [(a, b, d) for a in range(4) for b in range(4) for d in range(4) if a + b + d == 3]
    M = np.array([[p[0]**a * p[1]**b * p[2]**d for (a, b, d) in mons] for p in An])
    return g, c, np.linalg.matrix_rank(M, tol=1e-6)

rng = np.random.default_rng(5)
results = []
NSTART = 30
for trial in range(NSTART):
    g = rng.normal(size=(3, 9))
    sol = least_squares(residual, rng.normal(size=36), args=(g,), xtol=1e-15, ftol=1e-15,
                        gtol=1e-15, max_nfev=1500)
    rr = np.max(np.abs(residual(sol.x, g)))
    results.append((rr, gaps(sol.x)))
    print(f"  start {trial}: max residual {rr:.2e}, Q-gap {gaps(sol.x)[0]:.2e}, 1-max|cos| {gaps(sol.x)[1]:.2e}, cube rank {gaps(sol.x)[2]}", flush=True)
results.sort(key=lambda t: t[0])
print("smallest max-residuals:")
for rr, gp in results[:10]:
    print(f"  {rr:.3e}   Q-gap {gp[0]:.3e}   1-max|cos| {gp[1]:.3e}   cube rank {gp[2]}")
good = [t for t in results if t[0] < 1e-10 and t[1][0] > 1e-4 and t[1][1] > 1e-4]
degen3 = [t for t in results if t[0] < 1e-10 and t[1][2] <= 3]
print("exact solutions with cube rank <= 3 (3 proportional groups):", len(degen3))
print("nondegenerate exact solutions:", len(good), "of", len(results))
