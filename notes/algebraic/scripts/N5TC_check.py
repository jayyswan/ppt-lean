"""N5TC_check.py -- numerical sanity check of the twisted-cubic (Z') mechanism for nonics
with five real roots (notes/algebraic/Nonic-five-twisted-cubic.md).

Split model: K (x) C = C^9 coordinatewise, T = sum.  Fix g in C^9 (distinct entries),
c_i = 1/f'(g)_i with f'(g)_i = prod_{j != i} (g_i - g_j).

Unknown t in P^8 with
   (a)  T(t^2 g^k / f'(g)) = 0        k = 0, 1         (two quadrics)
   (b)  T(t^3 g^k / f'(g)^2) = 0      k = 0..5         (six cubics)
Then h = 1/t, q(g) = t^3/f'(g) is a quadratic in g, P(g) = t^2 has degree <= 6, and
   V4 = h * span(1, g, g^2, g^3),   M = h q(g) * span(1, g)
should satisfy  T(M) = 0  and  T(m a b) = 0  for m in M, a, b in V4.
For u in V4 with 81 T(u^3) = T(u)^3, N = <u - T(u)/9, M> has p3|N = l * p2|N.

Backend: numpy (double precision Newton with random patches).  [numerical]
"""
import numpy as np

rng = np.random.default_rng(1)
n = 9


def setup(g):
    fp = np.array([np.prod([g[i] - g[j] for j in range(n) if j != i]) for i in range(n)])
    return fp


def F(t, g, fp, patch):
    eq = [np.sum(t**2 * g**k / fp) for k in range(2)]
    eq += [np.sum(t**3 * g**k / fp**2) for k in range(6)]
    eq.append(patch @ t - 1)
    return np.array(eq)


def J(t, g, fp, patch):
    rows = [2 * t * g**k / fp for k in range(2)]
    rows += [3 * t**2 * g**k / fp**2 for k in range(6)]
    rows.append(patch)
    return np.array(rows)


def newton(t, g, fp, patch, it=200):
    for _ in range(it):
        f = F(t, g, fp, patch)
        if np.linalg.norm(f) < 1e-13 * (1 + np.linalg.norm(t)**3):
            return t, True
        dt = np.linalg.solve(J(t, g, fp, patch), -f)
        lam = 1.0
        while lam > 1e-6:
            tn = t + lam * dt
            if np.linalg.norm(F(tn, g, fp, patch)) < np.linalg.norm(f):
                break
            lam /= 2
        t = tn
    return t, np.linalg.norm(F(t, g, fp, patch)) < 1e-9


def normalize(t):
    # projective class: divide by the entry of largest modulus, then fix phase
    k = np.argmax(np.abs(t))
    return t / t[k]


g = rng.normal(size=n) + 1j * rng.normal(size=n)
fp = setup(g)
sols = []
for trial in range(4000):
    patch = rng.normal(size=n) + 1j * rng.normal(size=n)
    t0 = rng.normal(size=n) + 1j * rng.normal(size=n)
    t0 = t0 / (patch @ t0)
    t, ok = newton(t0, g, fp, patch)
    if not ok or not np.all(np.isfinite(t)):
        continue
    if np.min(np.abs(t)) < 1e-8 * np.max(np.abs(t)):
        continue  # degenerate: a zero coordinate
    s = normalize(t)
    if any(np.linalg.norm(s - u) < 1e-7 for u in sols):
        continue
    sols.append(s)
print("distinct nondegenerate solutions found by random-start Newton:", len(sols))

# ---- verify the construction on each solution
Tr = lambda v: np.sum(v)
worst = 0.0
for t in sols[:20]:
    h = 1 / t
    V4 = [h * g**j for j in range(4)]
    qv = t**3 / fp            # should be a quadratic in g
    Pv = t**2                 # should have degree <= 6 in g
    # check degrees by interpolation (Vandermonde solve)
    Vd = np.vander(g, n, increasing=True)
    qc = np.linalg.solve(Vd, qv)
    Pc = np.linalg.solve(Vd, Pv)
    deg_err = max(np.max(np.abs(qc[3:])) / np.max(np.abs(qc)), np.max(np.abs(Pc[7:])) / np.max(np.abs(Pc)))
    M = [h * qv, h * qv * g]
    e1 = max(abs(Tr(m)) for m in M)
    e2 = max(abs(Tr(m * a * b)) for m in M for a in V4 for b in V4)
    scale = max(abs(Tr(a * b * c)) for a in V4 for b in V4 for c in V4)
    worst = max(worst, deg_err, e1 / np.max(np.abs(h)), e2 / scale)
print("max relative error over checks (deg(q)<=2, deg(P)<=6, T(M)=0, T(M V4 V4)=0):", worst)

# ---- the u step and the identity p3|N = l * p2|N on one solution
t = sols[0]
h = 1 / t
V4 = np.array([h * g**j for j in range(4)])
qv = t**3 / fp
M = np.array([h * qv, h * qv * g])
# complement R: two of the V4 basis vectors independent of M
B = np.vstack([M, V4])
# pick R = first two V4 vectors that complete M to rank 4
R = []
for v in V4:
    if np.linalg.matrix_rank(np.vstack([M] + R + [v]), tol=1e-8) == 2 + len(R) + 1:
        R.append(v)
    if len(R) == 2:
        break
R = np.array(R)
# binary cubic 81 T(u^3) - T(u)^3 on u = a R0 + b R1; T(u^3) is unchanged by adding M
def cub(a, b):
    u = a * R[0] + b * R[1]
    return 81 * Tr(u**3) - Tr(u)**3
# coefficients of the binary cubic in (a, b): sample
pts = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2)]
A = np.array([[a**3, a**2 * b, a * b**2, b**3] for a, b in pts[:4]], dtype=complex)
coef = np.linalg.solve(A, np.array([cub(a, b) for a, b in pts[:4]]))
roots = np.roots(coef)  # roots in lambda = a/b
lam = roots[0]
u = lam * R[0] + R[1]
print("binary cubic residual at the root:", abs(cub(lam, 1)) / max(abs(c) for c in coef))
w0 = u - Tr(u) / 9
N = np.array([w0, M[0], M[1]])
# p2, p3 on N as ternary forms; test p3 = l * p2 for some linear l via least squares on samples
samples = rng.normal(size=(40, 3)) + 1j * rng.normal(size=(40, 3))
rows, rhs = [], []
for s in samples:
    w = s @ N
    p2 = Tr(w**2)
    p3 = Tr(w**3)
    rows.append(s * p2)
    rhs.append(p3)
rows, rhs = np.array(rows), np.array(rhs)
l, res, rk, sv = np.linalg.lstsq(rows, rhs, rcond=None)
print("p3|N = l * p2|N  relative residual:", np.linalg.norm(rows @ l - rhs) / np.linalg.norm(rhs))
print("l =", l, "(l vanishes on M iff l[1], l[2] ~ 0)")
print("trace of N basis:", [abs(Tr(v)) for v in N])
