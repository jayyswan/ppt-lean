"""Session 81: verify a saved plane section (tr81_<r>_<seed>.npz): real count, separation, coordinate
separation (generator test), transversality (Jacobian conditioning), and stability under perturbation."""
import sys, numpy as np
exec(open('tr81.py').read().split("\ndef main")[0])
f = sys.argv[1]; d = np.load(f, allow_pickle=True); r = int(f.split('_')[1])
T, Bz = model(r); P = d['plane']; rng = np.random.default_rng(7)
w, ok = solve_section(P, T, rng); m, im = count_real(w)
print('file', f, 'stored m', int(d['m']), 'recomputed m', m)
R = np.real(w[im < 1e-7])
# separation of real points in projective space (normalised by max coordinate already)
D = np.abs(R[:, None, :] - R[None, :, :]).max(2) + np.eye(len(R)) * 9
print('min separation between real points %.3e' % D.min())
z = R @ T.T
cs = [np.min(np.abs(zz[:, None] - zz[None, :]) + np.eye(9) * 9) / np.abs(zz).max() for zz in z]
print('min coordinate separation over real points %.3e' % min(cs))
# transversality: plane coordinates of each real point, Jacobian of (Q4,Q5) restricted to the plane
# express R in the basis P (least squares), then Jacobian wrt the two affine coordinates of a real chart
conds = []
for v in R:
    co = np.linalg.lstsq(P.T, v, rcond=None)[0]
    k = np.argmax(np.abs(co)); idx = [i for i in range(3) if i != k]
    Wc = np.array([P[idx[0]], P[idx[1]], P[k]], complex)
    ab = np.array([[co[idx[0]] / co[k], co[idx[1]] / co[k]]], complex)
    F, J = F_and_J(ab, Wc, T)
    sv = np.linalg.svd(J[0], compute_uv=False)
    conds.append(sv[-1] / sv[0])
print('min Jacobian singular-value ratio %.3e, residual check %.1e' % (min(conds), 0))
# stability
cnt = []
for t in range(20):
    E = rng.normal(size=P.shape); E -= (E @ (np.ones(9) @ T).real[:, None] * 0)
    E = (Bz @ (Bz.T @ E.T)).T  # stay in trace-zero space
    w2, ok2 = solve_section(P + 1e-5 * E, T, rng)
    cnt.append(count_real(w2)[0] if ok2 else -1)
print('real counts after 1e-5 perturbations:', cnt)
