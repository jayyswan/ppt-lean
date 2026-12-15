"""Humbert curve C_{K,1}: x^2 in <1, theta>  (K = Q[theta]/f, f totally real S5).

P0 = [1] (s = infinity) is a Q-point.  Its osculating plane is <1, theta, theta^2>, and the
hyperplanes through it are T(x (lam + mu theta)/f'(theta)) = 0 (Euler).  The residual map
phi = F/G : C -> P^1 has degree 8 - 3 = 5, with
    F(x) = sum x_i / f'(theta_i),   G(x) = sum x_i theta_i / f'(theta_i).

Over R, C(R) = 16 sheets x_i = eps_i sqrt(a + b theta_i), (a, b) = (cos psi, sin psi) on the arc
where every a + b theta_i > 0, eps in {+-1}^5 mod +-1.  For each tau we count the real points
of the fibre phi = tau as (sign changes of F - tau G on all sheets) - 1, the -1 being P0
(a zero of odd order 3 on the all-plus sheet).
"""
import numpy as np, itertools, sys

c = int(sys.argv[1]) if len(sys.argv) > 1 else 3
coef = [1, 0, -5, 1, c, -1]            # x^5 - 5x^3 + x^2 + c x - 1
th = np.sort(np.roots(coef).real)
fp = np.polyval(np.polyder(coef), th)
assert len(th) == 5

# arc of psi with cos psi + sin psi * th_i > 0 for all i: find by dense scan
psis = np.linspace(-np.pi, np.pi, 2_000_001)[:-1]
ok = np.all(np.cos(psis)[:, None] + np.sin(psis)[:, None] * th[None, :] > 0, axis=1)
# the arc is contiguous on the circle and contains psi = 0 (a = 1, b = 0)
idx = np.where(ok)[0]
lo, hi = psis[idx].min(), psis[idx].max()
assert ok[np.argmin(abs(psis))]
N = 400_000
psi = np.linspace(lo, hi, N)[1:-1]
beta = np.tan(psi)                      # x_i = sqrt(cos psi) * sqrt(1 + beta theta_i)
Y = beta[:, None] * th[None, :]
S = np.sqrt(1 + Y)                      # sign-free part, (N, 5)

def taylor_rem(Y, k):
    """sqrt(1+y) minus its Taylor polynomial of degree k, computed without cancellation."""
    out = np.empty_like(Y)
    small = np.abs(Y) < 0.5
    ys = Y[small]
    acc = np.zeros_like(ys); term_c = 1.0; p = np.ones_like(ys)
    for j in range(0, 80):
        if j > k:
            acc += term_c * p
        p = p * ys
        term_c = term_c * (0.5 - j) / (j + 1)
    out[small] = acc
    yb = Y[~small]
    poly = np.zeros_like(yb); c_ = 1.0; p = np.ones_like(yb)
    for j in range(k + 1):
        poly += c_ * p; p = p * yb; c_ = c_ * (0.5 - j) / (j + 1)
    out[~small] = np.sqrt(1 + yb) - poly
    return out

R3 = taylor_rem(Y, 3)   # for F on the all-plus sheet  (sum theta^k/f' = 0, k <= 3)
R2 = taylor_rem(Y, 2)   # for G on the all-plus sheet  (theta * deg<=2 has degree <= 3)
sheets = [np.array((1,) + e) for e in itertools.product((1, -1), repeat=4)]
FG = []
for eps in sheets:
    if np.all(eps == 1):
        FG.append((R3 @ (1 / fp), R2 @ (th / fp), True))
    else:
        X = S * eps[None, :]
        FG.append((X @ (1 / fp), X @ (th / fp), False))

def count(tau):
    n = 0
    for F, G, plus in FG:
        h = F - tau * G
        n += np.count_nonzero(np.sign(h[1:]) != np.sign(h[:-1]))
        if plus and tau != 0:
            n -= 1      # P0 itself (beta = 0): F - tau G ~ -tau beta^3/16 changes sign
    return n

taus = np.concatenate([-np.logspace(3, -3, 300), [0.0], np.logspace(-3, 3, 300)])
counts = np.array([count(t) for t in taus])
print("f = x^5 - 5x^3 + x^2 + %dx - 1, theta =" % c, np.round(th, 6))
print("psi arc:", lo, hi)
vals, mult = np.unique(counts, return_counts=True)
print("real-fibre counts over the tau grid:", dict(zip(vals.tolist(), mult.tolist())))
# report intervals
prev = None
for t, k in zip(taus, counts):
    if k != prev:
        print("  from tau = %+.4g : %d real points" % (t, k))
        prev = k
