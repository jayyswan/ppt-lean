# polish106.py (session 106, S106.4): separates genuine solutions of the conic condition of conic106.py from
# finite-difference stalls. Float LM from random starts (as conic106.py), then Levenberg-Marquardt at 50 digits
# (mpmath, central differences h = 1e-22, adaptive damping; a step is kept only if it lowers the residual).
# A genuine solution polishes far below the float stall (~1e-7); a stall does not move.
# Usage: python3 polish106.py <starts> <seed> <true|ctl1> <npolish>
import sys, ast, numpy as np, mpmath as mp
mode = sys.argv[3]
SPLIT = "starts = int(" + "sys.argv[1])"
src = open('conic106.py').read().split(SPLIT)[0].replace("mode = sys.argv[3] if len(sys.argv) > 3 else 'true'", "mode = %r" % mode)
exec(src)
mp.mp.dps = 50
if mode == 'true':
    Lx = ast.literal_eval(open('R106_q1.txt').read()); scx = max(abs(c) for i, j, c in Lx)
    termsm = [(i, j, mp.mpf(c) / scx) for i, j, c in Lx]
    def Rm(a, v): return mp.fsum(c * a**i * v**j for i, j, c in termsm)
else:
    def Rm(a, v): return (v + 1)**6 * (v - 1)**5 * (v - 1 + a)
tkm = [mp.mpf('0.7') * mp.expjpi(mp.mpf(2) * k / 25) for k in range(25)]
def residm(y):
    p2, q1, q2, r1, r2, kap = y[:6]; s = y[6:15]
    out = []; Ns = []
    for t in tkm:
        A = t + p2 * t**2; C = 1 + q1 * t + q2 * t**2; Q = 1 + r1 * t + r2 * t**2
        N = Q**12 * Rm(A / Q, -C / Q)
        S = mp.polyval([1] + [s[8 - i] for i in range(9)], t)
        Ns.append(N); out.append(N - kap * t**6 * S**2)
    nrm = mp.sqrt(mp.fsum(abs(z)**2 for z in Ns))
    v = [z / nrm for z in out]
    return [z.real for z in v] + [z.imag for z in v]
def polish(y, its=16):
    y = [mp.mpf(float(c)) for c in y]; h = mp.mpf('1e-22'); hist = []; mu = mp.mpf('1e-6')
    r = residm(y); f = mp.sqrt(mp.fsum(z**2 for z in r))
    for it in range(its):
        hist.append(float(f))
        J = mp.matrix(len(r), len(y))
        for k in range(len(y)):
            yp = list(y); ym = list(y); yp[k] += h; ym[k] -= h
            rp = residm(yp); rm = residm(ym)
            for i in range(len(r)): J[i, k] = (rp[i] - rm[i]) / (2 * h)
        JT = J.T; M0 = JT * J; g = JT * mp.matrix([-z for z in r]); sc = max(M0[i, i] for i in range(M0.rows))
        ok = False
        for tries in range(30):
            M = M0.copy()
            for i in range(M.rows): M[i, i] += mu * sc
            dx = mp.lu_solve(M, g); yn = [y[k] + dx[k] for k in range(len(y))]
            rn = residm(yn); fn = mp.sqrt(mp.fsum(z**2 for z in rn))
            if fn < f:
                y, r, f = yn, rn, fn; mu = max(mu / 10, mp.mpf('1e-40')); ok = True; break
            mu *= 10
        if not ok: break
    hist.append(float(f))
    return hist
starts = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2])); npol = int(sys.argv[4])
res = []
for k in range(starts):
    x0 = rng.normal(size=5) * rng.choice([0.3, 1.0, 3.0])
    y0 = np.concatenate([x0, [rng.normal()], rng.normal(size=9)])
    sol = least_squares(resid, y0, method='lm', max_nfev=3000, xtol=1e-15, ftol=1e-15)
    res.append((np.linalg.norm(sol.fun), sol.x))
res.sort(key=lambda z: z[0])
for f, y in res[:npol]:
    h = polish(y)
    print(mode, 'float residual %.2e' % f, ' 50-digit LM residuals:', ' '.join('%.1e' % z for z in h[::3]), ' final %.1e' % h[-1], flush=True)
