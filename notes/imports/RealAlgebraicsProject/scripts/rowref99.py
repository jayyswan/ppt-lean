import numpy as np, sys
member, seed, nst = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
sys.argv = ['row99.py', member, '1', '1', 'x', 'finite']
exec(open('row99.py').read().split("rng = np.random.default_rng")[0])
from scipy.optimize import least_squares
rng = np.random.default_rng(seed)
# multistart then refine the best few with tight tolerances
cands = []
for k in range(nst):
    p0 = np.concatenate([rng.normal(size=2)*1.0, [rng.uniform(0, np.pi)], rng.normal(size=4)])
    try: res = least_squares(resid, p0, method='lm', max_nfev=2000)
    except Exception: continue
    cands.append((np.linalg.norm(res.fun), res.x))
cands.sort(key=lambda c: c[0])
for r0, x in cands[:4]:
    res = least_squares(resid, x, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    J = res.jac; sv = np.linalg.svd(J, compute_uv=False)
    print('start %.3g -> refined %.4g  O=(%.4f,%.4f) phi=%.4f  sing.vals of J: %s' % (r0, np.linalg.norm(res.fun), *res.x[:3], np.array2string(sv, precision=2)))
