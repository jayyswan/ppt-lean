# conic106.py (session 106, S106.4): the X_0(2) route through conics in the fact-7 plane, q = 1.
# A conic G through (a, c) = (0, 1) (the 2^6 point: T_12 + 1 = 2 T_6^2) with two a-dominant simple poles
# (local type (11,1) each) can carry the data (2^6, 11, 11) (root genus 2, X_0(22) -> X_0(2)) only if every
# other intersection with Delta = {R(a, -c) = 0} has even multiplicity:
#     N(t) := Q^12 R(A/Q, -C/Q) = kappa t^6 S(t)^2,  S monic of degree 9
# (q = 1: the top form of R is -11^11 a^12, so N does not vanish at a-dominant poles).
# Conic through (0, 1): A = t + p2 t^2, C = 1 + q1 t + q2 t^2, Q = 1 + r1 t + r2 t^2 (a'(0) = 1).
# The polynomial identity (degree 24) is imposed at 25 points t_k = rho e^{2 pi i k/25} (real and imaginary parts).
# Levenberg-Marquardt from random starts; prints the residual distribution.
# Usage: python3 conic106.py <starts> <seed> [true|ctl0|ctl1]
#   ctl0: R replaced by (v+1)^6 (v-1)^4 (v-1+a)^2 (every conic is a solution: residual must reach ~0)
#   ctl1: R replaced by (v+1)^6 (v-1)^5 (v-1+a) (solutions exist: C + Q and A - C - Q both squares)
import sys, ast, numpy as np
from scipy.optimize import least_squares
mode = sys.argv[3] if len(sys.argv) > 3 else 'true'
if mode == 'true':
    L = ast.literal_eval(open('R106_q1.txt').read())
    sc = max(abs(c) for i, j, c in L); terms = [(i, j, c / sc) for i, j, c in L]
    def R(a, v): 
        out = 0
        for i, j, c in terms: out = out + c * a**i * v**j
        return out
elif mode == 'ctl0':
    def R(a, v): return (v + 1)**6 * (v - 1)**4 * (v - 1 + a)**2
else:
    def R(a, v): return (v + 1)**6 * (v - 1)**5 * (v - 1 + a)
D = 12; K = 25; rho = 0.7
tk = rho * np.exp(2j * np.pi * np.arange(K) / K)
def N_at(x, t):
    p2, q1, q2, r1, r2 = x
    A = t + p2 * t**2; C = 1 + q1 * t + q2 * t**2; Q = 1 + r1 * t + r2 * t**2
    return Q**D * R(A / Q, -C / Q)
def resid(y):
    x = y[:5]; kap = y[5]; s = y[6:15]
    S = np.polyval(np.concatenate([[1.0], s[::-1]]), tk)
    N = N_at(x, tk); T = kap * tk**6 * S**2
    nrm = np.sqrt(np.sum(np.abs(N)**2)) + 1e-300
    r = (N - T) / nrm
    return np.concatenate([r.real, r.imag])
starts = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2]))
res = []
for k in range(starts):
    x0 = rng.normal(size=5) * rng.choice([0.3, 1.0, 3.0])
    y0 = np.concatenate([x0, [rng.normal()], rng.normal(size=9)])
    try:
        sol = least_squares(resid, y0, method='lm', max_nfev=3000, xtol=1e-15, ftol=1e-15)
    except Exception:
        continue
    res.append((np.linalg.norm(sol.fun), sol.x[:5]))
res.sort(key=lambda z: z[0])
r = np.array([z[0] for z in res])
print(mode, 'starts', len(res), ' residual quantiles min/10%/50%:', r.min(), np.quantile(r, 0.1), np.median(r))
print('best conic (p2, q1, q2, r1, r2):', np.round(res[0][1], 6))
