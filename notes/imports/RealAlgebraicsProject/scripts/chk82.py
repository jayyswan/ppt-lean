"""Session 82: two-chart check of a saved plane section (tr81_<r>_<seed>.npz): recompute the 20 points with two
random charts, compare the point sets, print the real counts and the normalised residuals of Q4, Q5, p1."""
import sys, numpy as np
exec(open('tr81.py').read().split("\ndef main")[0])
f = sys.argv[1]; d = np.load(f, allow_pickle=True); r = int(f.split('_')[1]); T, Bz = model(r); P = d['plane']
out = []
for sd in (101, 202):
    w, ok = solve_section(P, T, np.random.default_rng(sd)); m, im = count_real(w); out.append((w, m))
    z = w @ T.T; nz = np.abs(z).max(1)
    q4 = np.abs(6*ps(z,4) - ps(z,2)**2)/nz**4; q5 = np.abs(18*ps(z,5) - 5*ps(z,2)*ps(z,3))/nz**5; p1 = np.abs(ps(z,1))/nz
    print('chart seed', sd, 'ok', ok, 'real', m, 'max resid Q4 %.1e Q5 %.1e p1 %.1e' % (q4.max(), q5.max(), p1.max()))
def norm(w):
    v = w / w[np.arange(len(w)), np.abs(w).argmax(1)][:, None]; return v
A, B = norm(out[0][0]), norm(out[1][0])
D = np.abs(A[:, None, :] - B[None, :, :]).max(2)
print('max over points of distance to nearest point of the other chart: %.1e' % D.min(1).max())
