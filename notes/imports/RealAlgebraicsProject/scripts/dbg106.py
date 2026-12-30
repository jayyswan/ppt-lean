import sys
sys.argv = ['polish106.py', '6', '2', 'ctl1', '0']
src = open('polish106.py').read().split("starts = int(sys.argv[1]); rng")[0]
exec(src)
rng = np.random.default_rng(2); best = None
for k in range(6):
    x0 = rng.normal(size=5) * rng.choice([0.3, 1.0, 3.0]); y0 = np.concatenate([x0, [rng.normal()], rng.normal(size=9)])
    sol = least_squares(resid, y0, method='lm', max_nfev=3000, xtol=1e-15, ftol=1e-15)
    if best is None or np.linalg.norm(sol.fun) < best[0]: best = (np.linalg.norm(sol.fun), sol.x)
y = best[1]; print('float f', best[0], ' x', np.round(y[:6], 5))
p2, q1, q2, r1, r2 = y[:5]
print('disc(C+Q) =', (q1 + r1)**2 - 8*(q2 + r2), '  disc(A-C-Q) =', (1 - q1 - r1)**2 + 8*(p2 - q2 - r2), '  (r1-q1, r2-q2) =', r1 - q1, r2 - q2)
ym = [mp.mpf(float(c)) for c in y]
r = residm(ym); print('mp f', mp.nstr(mp.sqrt(mp.fsum(z**2 for z in r)), 5))
