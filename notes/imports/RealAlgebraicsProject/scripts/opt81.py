"""Session 81: from a saved plane with m real points, minimise the smallest imaginary part among the
non-real points of D_K cap Pi (Nelder-Mead over the plane), keeping m; if it reaches 0 the pair
becomes real. Usage: python3 opt81.py <npz> <r> <maxeval> [seed]"""
import sys, numpy as np
from scipy.optimize import minimize
exec(open('tr81.py').read().split("\ndef main")[0])
f, r, maxev = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
rng = np.random.default_rng(seed); T, Bz = model(r)
C0 = np.linalg.qr(Bz.T @ np.load(f)['plane'].T)[0]
w, ok = solve_section((Bz @ C0).T, T, rng); m0, im = count_real(w)
print('start real count', m0, 'smallest non-real imag %.3e' % np.sort(im[im >= 1e-7])[0], flush=True)
best = [1e9, None, m0]
def obj(x):
    C = np.linalg.qr(C0 + x.reshape(8, 3))[0]
    w, ok = solve_section((Bz @ C).T, T, rng)
    if not ok: return 10.0
    m, im = count_real(w)
    nr = np.sort(im[im >= 1e-7])
    val = (nr[0] if len(nr) else 0.0) + 10.0 * max(0, m0 - m) - (5.0 if m > m0 else 0)
    if val < best[0]: best[:] = [val, C, m]
    return val
res = minimize(obj, np.zeros(24), method='Nelder-Mead', options={'maxfev': maxev, 'initial_simplex': None, 'xatol': 1e-9, 'fatol': 1e-12})
w, ok = solve_section((Bz @ best[1]).T, T, rng); m, im = count_real(w)
nr = np.sort(im[im >= 1e-7])
print('end: real count', m, 'smallest non-real imag', ('%.3e' % nr[0]) if len(nr) else 'none', 'objective', best[0], flush=True)
np.savez(f.replace('.npz', '_opt.npz'), m=m, plane=(Bz @ best[1]).T, pts=w)
