# conicchk106.py: inspect near-solutions of conic106.py (true R): polish, then look at the roots of N(t)/t^6,
# the conic's degeneracy (common roots of A, C, Q) and where the poles go.
import sys, numpy as np
exec(open('conic106.py').read().split("starts = int(sys.argv[1])")[0].replace("mode = sys.argv[3] if len(sys.argv) > 3 else 'true'", "mode = 'true'"))
from numpy.polynomial import polynomial as Pn
def Npoly(x):
    # exact coefficients of N(t) (degree 24) via interpolation at 49 points on |t| = 0.7
    K2 = 49; t = 0.7*np.exp(2j*np.pi*np.arange(K2)/K2); vals = N_at(x, t)
    c = np.fft.fft(vals)/K2  # coefficients c_k * 0.7^k
    coef = c / 0.7**np.arange(K2)
    return coef[:25]
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 11)
best = []
for k in range(int(sys.argv[1]) if len(sys.argv) > 1 else 40):
    x0 = rng.normal(size=5)*rng.choice([0.3, 1.0, 3.0])
    y0 = np.concatenate([x0, [rng.normal()], rng.normal(size=9)])
    sol = least_squares(resid, y0, method='lm', max_nfev=6000, xtol=1e-15, ftol=1e-15)
    best.append((np.linalg.norm(sol.fun), sol.x))
best.sort(key=lambda z: z[0])
for f, y in best[:4]:
    x = y[:5]; p2, q1, q2, r1, r2 = x
    A = [0, 1, p2]; C = [1, q1, q2]; Q = [1, r1, r2]
    co = Npoly(x); co = co / np.max(np.abs(co))
    rts = np.roots(co[::-1][:-6] if False else np.trim_zeros(co[::-1], 'b')) if False else None
    c6 = co[6:]
    r = np.roots(np.trim_zeros(c6[::-1], 'f'))
    print('residual %.2e  conic' % f, np.round(x, 5))
    print('   |N coeffs t^0..t^5| max', np.max(np.abs(co[:6])), '  leading |c24|', abs(co[24]))
    print('   roots of Q:', np.round(np.roots(Q[::-1]), 4), ' roots of A:', np.round(np.roots(A[::-1]), 4), ' roots of C:', np.round(np.roots(C[::-1]), 4))
    rs = sorted(r, key=lambda z: (round(z.real, 3), round(z.imag, 3)))
    print('   roots of N/t^6 (deg %d):' % len(r), np.round(rs, 4))
