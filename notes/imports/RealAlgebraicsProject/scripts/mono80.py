# mono80.py (session 80): witness sets of the clean components of the quadric-surface variety of Y and
# their S_9-stabilisers.
# Unknowns v = (N, s, t) in C^36: Lambda = span F [I_4 | N]^T (F a fixed random unitary trace-zero frame),
# Q4(Lambda x) = q_s(x) q_t(x) at m sample points, normalisation cn . s = 1.  A component C of dimension d
# (in v-space) is cut by d random linear slices A v = b to a finite witness set W (deg C points); monodromy
# loops of the slice collect W; a point y lies on C iff it is an endpoint when W is tracked to a slice through y.
# Test: for g in {(012), (012345678)} (generators of A_9) and a transposition (01), is g.Lambda on C?
# (both orders (q, q') and (q', q) are tested, since swapping is a second point of v-space over the same Lambda)
# Usage: python3 mono80.py <clean80.npz index> <loops> [seed]      (writes mono80_<index>.npz)
import sys, time, numpy as np
from cls80 import idx, famdim, Q4, gradQ4
n = 9
k_in = int(sys.argv[1]); LOOPS = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 7
rng = np.random.default_rng(seed)
E = np.linalg.qr(np.vstack([np.ones(n), np.eye(n)[:-1]]).T)[0][:, 1:]
F = None
def init_chart(Z, eps=0.3):
    # frame adapted to Lambda: orthonormal basis of Lambda, then its complement in trace-zero, mixed by a
    # random unitary close to the identity (keeps the chart generic but well conditioned near Lambda)
    global F
    Qz = np.linalg.qr(Z)[0]
    C = E - Qz @ (Qz.conj().T @ E); Qc = np.linalg.svd(C)[0][:, :4]
    M = np.eye(8) + eps * (rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8)))
    F = np.hstack([Qz, Qc]) @ np.linalg.qr(M)[0]
m = 46
X = rng.normal(size=(4, m)) + 1j * rng.normal(size=(4, m))
MON = np.array([X[i] * X[j] for (i, j) in idx])
cn = rng.normal(size=10) + 1j * rng.normal(size=10)
C0 = 1.0

def smat(s):
    S = np.zeros((4, 4), complex)
    for k, (i, j) in enumerate(idx):
        if i == j: S[i, i] = s[k]
        else: S[i, j] = S[j, i] = s[k] / 2
    return S
def svec(S): return np.array([S[i, j] * (1 if i == j else 2) for (i, j) in idx])

def to_v(Z, s, t):
    Y = F.conj().T @ Z                       # 8 x 4
    Yt = Y[:4]; N = Y[4:] @ np.linalg.inv(Yt)
    Yi = np.linalg.inv(Yt)
    S = Yi.T @ smat(s) @ Yi; T = Yi.T @ smat(t) @ Yi
    s2, t2 = svec(S), svec(T)
    lam = np.sqrt(np.linalg.norm(t2) / np.linalg.norm(s2))
    return np.concatenate([N.T.flatten(), lam * s2, t2 / lam])
def Zof(v): return F @ np.hstack([np.eye(4), v[:16].reshape(4, 4)]).T

def RJ(v):
    N = v[:16].reshape(4, 4); s = v[16:26]; t = v[26:36]
    Z = Zof(v); Zx = Z @ X
    qs, qt = s @ MON, t @ MON
    R = np.concatenate([Q4(Zx) - qs * qt, [cn @ s - C0]])
    GF = F[:, 4:].T @ gradQ4(Zx)
    J = np.zeros((m + 1, 36), complex)
    for a in range(4):
        for b in range(4):
            J[:m, 4 * a + b] = X[a] * GF[b]
    J[:m, 16:26] = -(MON * qt).T; J[:m, 26:36] = -(MON * qs).T; J[m, 16:26] = cn
    return R, J

def H(v, tau, Sl0, Sl1, gam):
    A0, b0 = Sl0; A1, b1 = Sl1
    w0, w1 = (1 - tau), tau * gam
    R, J = RJ(v)
    Rs = w0 * (A0 @ v - b0) + w1 * (A1 @ v - b1)
    Js = w0 * A0 + w1 * A1
    dt = -(A0 @ v - b0) + gam * (A1 @ v - b1)
    return np.concatenate([R, Rs]), np.vstack([J, Js]), np.concatenate([np.zeros(m + 1), dt])

def newton(v, tau, Sl0, Sl1, gam, it=6, tol=1e-12):
    for _ in range(it):
        R, J, _ = H(v, tau, Sl0, Sl1, gam)
        dv = np.linalg.lstsq(J, -R, rcond=None)[0]
        v = v + dv
        if np.linalg.norm(dv) < tol * (1 + np.linalg.norm(v)): break
    R, _, _ = H(v, tau, Sl0, Sl1, gam)
    return v, np.linalg.norm(R)

def track(v, Sl0, Sl1, gam, hmax=0.03):
    tau, h = 0.0, 0.004
    sc = 1 + np.linalg.norm(v)
    while tau < 1:
        h = min(h, 1 - tau)
        R, J, dt = H(v, tau, Sl0, Sl1, gam)
        dv = np.linalg.lstsq(J, -dt, rcond=None)[0]          # tangent dv/dtau
        # Heun predictor
        vp1 = v + h * dv
        R2, J2, dt2 = H(vp1, tau + h, Sl0, Sl1, gam)
        dv2 = np.linalg.lstsq(J2, -dt2, rcond=None)[0]
        vp = v + 0.5 * h * (dv + dv2)
        vc, nr = newton(vp, tau + h, Sl0, Sl1, gam, it=5)
        if nr < 1e-10 * sc**2 and np.linalg.norm(vc - vp) < 1e-3 * sc:
            v, tau = vc, tau + h; h = min(h * 1.5, hmax); sc = 1 + np.linalg.norm(v)
            if sc > 1e5: return None
        else:
            h /= 2
            if h < 1e-9: return None
    v, nr = newton(v, 1.0, Sl0, Sl1, gam, it=10)
    return v if nr < 1e-10 * sc**2 else None

def rslice(d, v=None):
    A = rng.normal(size=(d, 36)) + 1j * rng.normal(size=(d, 36))
    b = A @ v if v is not None else rng.normal(size=d) + 1j * rng.normal(size=d)
    return (A, b)
def rg(): return np.exp(2j * np.pi * rng.random())

from blocks79 import rels, rels4
def good(w, d):
    R, J = RJ(w); sv = np.linalg.svd(J, compute_uv=False)
    if 36 - int(np.sum(sv > 1e-8 * sv[0])) != d: return False
    Z = Zof(w); return len(rels(Z, 1e-6)) == 0 and len(rels4(Z, 1e-6)) == 0
def same(a, b): return np.linalg.norm(a - b) < 1e-6 * (1 + np.linalg.norm(a))
def addnew(Wl, w):
    if all(not same(w, x) for x in Wl): Wl.append(w); return True
    return False

if __name__ == '__main__':
    D = np.load('clean80.npz')
    Z, s, t = D['Z'][k_in], D['s'][k_in], D['t'][k_in]
    d = famdim(Z, s, t)
    init_chart(Z)
    v0 = to_v(Z, s, t); C0 = cn @ v0[16:26]
    print(f"component {D['src'][k_in]} dim {d}; residual at v0 {np.linalg.norm(RJ(v0)[0]):.1e}", flush=True)
    L1 = rslice(d)
    L0 = rslice(d, v0); L0 = (L0[0], L0[1])
    w = track(v0, L0, L1, rg())
    assert w is not None, 'first track failed'
    W = [w]; t0 = time.time()
    import os
    if os.environ.get('RESUME'):
        Dr = np.load(os.environ['RESUME']); F = Dr['F']; L1 = (Dr['A'], Dr['b']); v0 = Dr['v0']; C0 = cn @ v0[16:26]
        W = [x for x in Dr['W'] if good(x, d)]
        print('resumed with', len(W), 'filtered witness points', flush=True)
    def tracetest(W):
        e = rng.normal(size=d) + 1j * rng.normal(size=d); e /= np.linalg.norm(e)
        trs = []
        for lam in (0.7, -0.7):
            Ll = (L1[0], L1[1] + lam * e); acc = np.zeros(36, complex); ok = 0
            for x in W:
                y = track(x, L1, Ll, 1.0)
                if y is None: return np.inf
                acc += y; ok += 1
            trs.append(acc)
        t0v = np.sum(W, axis=0)
        return np.linalg.norm(trs[0] + trs[1] - 2 * t0v) / (np.linalg.norm(trs[0] - trs[1]) + 1e-300)
    for lp in range(LOOPS):
        L2 = rslice(d); g1, g2 = rg(), rg()
        new = 0; fails = 0
        for x in list(W):
            y = track(x, L1, L2, g1)
            if y is None: fails += 1; continue
            z = track(y, L2, L1, g2)
            if z is None: fails += 1; continue
            if not good(z, d): fails += 1; continue
            if addnew(W, z): new += 1
        msg = ''
        if lp % 5 == 4:
            tt = tracetest(W); msg = f' trace-test {tt:.1e}'
            if tt < 1e-8: print(f"loop {lp}: |W| = {len(W)} (+{new}, fails {fails}){msg}  COMPLETE", flush=True); break
        print(f"loop {lp}: |W| = {len(W)} (+{new}, fails {fails}){msg}  {time.time() - t0:.0f}s", flush=True)
        np.savez(f'mono80_{k_in}.npz', W=np.array(W), A=L1[0], b=L1[1], v0=v0, F=F)
    np.savez(f'mono80_{k_in}.npz', W=np.array(W), A=L1[0], b=L1[1], v0=v0, F=F)
    # membership of g.Lambda
    def perm_mat(p): P = np.zeros((n, n)); P[np.arange(n), p] = 1; return P
    gens = {'(012)': [1, 2, 0, 3, 4, 5, 6, 7, 8], '(0..8)': [1, 2, 3, 4, 5, 6, 7, 8, 0], '(01)': [1, 0, 2, 3, 4, 5, 6, 7, 8],
            'id-swap': list(range(9))}
    for name, p in gens.items():
        Zg = perm_mat(p) @ Z
        for order in ([s, t], [t, s]):
            if name == 'id-swap' and order[0] is s: continue
            vg = to_v(Zg, *order).copy(); lam = C0 / (cn @ vg[16:26]); vg[16:26] *= lam; vg[26:36] /= lam
            Lg = rslice(d, vg)
            hit = False; ends = 0
            for x in W:
                y = track(x, L1, Lg, rg())
                if y is None: continue
                ends += 1
                if same(y, vg): hit = True
            print(f"g = {name} order {'(q,q)' if order[0] is s else '(q,q) swapped'}: on C: {hit}  ({ends}/{len(W)} paths ok)", flush=True)
