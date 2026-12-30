# chain79.py: for a saved real solution of quad79.py r (index k): (1) complex family dimension of (Lambda, q, q') via the
# quad79 'c' Jacobian in a random chart; (2) real lines on the (2,2) factor (both rulings, several lines each): check
# p1 = Q4 = 0 along the line, coordinate structure (equal / paired coordinate functions), real roots of
# Q5 = 18 p5 - 5 p2 p3 on the line, and at each real root the minimal coordinate separation (a generator of K needs > 0).
# Usage: python3 chain79.py <r> <seed> <k> [nlines]
import sys, numpy as np, itertools
r = int(sys.argv[1]); seed = int(sys.argv[2]); kk = int(sys.argv[3]); nl = int(sys.argv[4]) if len(sys.argv) > 4 else 4
argv0 = sys.argv[:]
src = open('quad79.py').read()
sys.argv = ['quad79.py', 'r', str(r), str(seed), '0']
exec(src.split("    out = []\n    for st in range(starts):")[0])
U = np.load(f'quad79_r{r}_{seed}.npy'); u = U[kk]
Qm = lam_of(u); Z = T @ Qm
s = u[32:42]/np.linalg.norm(u[32:42]); t = u[42:52]
S, Sp = qmat(s), qmat(t)
# --- (1) complex family dimension ---
rng2 = np.random.default_rng(99)
E = np.linalg.qr(np.vstack([np.ones(n), np.eye(n)[:-1]]).T)[0][:, 1:]
Fc = E @ np.linalg.qr(rng2.normal(size=(8, 8)) + 1j*rng2.normal(size=(8, 8)))[0]
C = np.linalg.lstsq(Fc, Z, rcond=None)[0]            # 8 x 4
G = np.linalg.inv(C[:4]); Zc = Z @ G; N = (C[4:] @ G).T
Sn, Spn = G.T @ S @ G, G.T @ Sp @ G
def vec(M): return np.array([M[i, i] if i == j else 2*M[i, j] for (i, j) in idx])
sv_, tv_ = vec(Sn), vec(Spn)
m = 50
X2 = rng2.normal(size=(4, m)) + 1j*rng2.normal(size=(4, m))
MON2 = np.array([X2[i]*X2[j] for (i, j) in idx])
cn = rng2.normal(size=10)
c0 = cn @ sv_; sv_, tv_ = sv_ / c0, tv_ * c0
def res_jac(v):
    N = v[:16].reshape(4, 4); s_ = v[16:26]; t_ = v[26:36]
    Zz = Fc @ np.hstack([np.eye(4), N]).T; Zx = Zz @ X2
    qs, qt = s_ @ MON2, t_ @ MON2
    R = Q4(Zx) - qs*qt; Gq = gradQ4(Zx); GF = Fc[:, 4:].T @ Gq
    J = np.zeros((m+1, 36), complex)
    for a in range(4):
        for b in range(4): J[:m, 4*a+b] = X2[a]*GF[b]
    J[:m, 16:26] = -(MON2*qt).T; J[:m, 26:36] = -(MON2*qs).T
    J[m, 16:26] = cn
    return np.concatenate([R, [cn @ s_ - 1]]), J
v = np.concatenate([N.ravel(), sv_, tv_])
for it in range(30):                     # refine in the complex chart (Newton, min-norm)
    R, J = res_jac(v)
    if np.linalg.norm(R) < 1e-13: break
    v = v - np.linalg.lstsq(J, R, rcond=None)[0]
R, J = res_jac(v)
sv = np.linalg.svd(J, compute_uv=False)
print(f"complex chart residual {np.linalg.norm(R):.1e}; smallest singular values {' '.join(f'{x:.1e}' for x in sv[-12:])}")
print(f"family dimension estimate: {int(np.sum(sv < 1e-9*sv[0]))}")
# --- (2) lines on the (2,2) factor ---
def sig(M):
    e = np.linalg.eigvalsh(M); mx = np.abs(e).max(); return (int(np.sum(e > 1e-6*mx)), int(np.sum(e < -1e-6*mx)))
Mq = Sp if sig(Sp) == (2, 2) else (S if sig(S) == (2, 2) else None)
if Mq is None: raise SystemExit("no (2,2) factor")
ev, V = np.linalg.eigh(Mq)
o = np.argsort(-ev); ev, V = ev[o], V[:, o]
B = V / np.sqrt(np.abs(ev))            # x = B y  ->  q = y1^2 + y2^2 - y3^2 - y4^2
def coeffs_along(A0, A1, f, deg):
    ks = np.linspace(-1, 1, deg + 1)
    vals = [f(A0 + k*A1) for k in ks]
    return np.polyfit(ks, vals, deg)
def p(z, k): return np.sum(z**k).real
for ruling in (+1, -1):
    for th in np.linspace(0.3, 2.9, nl):
        Rm = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
        if ruling < 0: Rm = Rm @ np.diag([1, -1])
        y0 = np.concatenate([Rm @ [1, 0], [1, 0]]); y1 = np.concatenate([Rm @ [0, 1], [0, 1]])
        A0 = Z @ (B @ y0); A1 = Z @ (B @ y1)
        sc = np.abs(A0).max(); A0, A1 = A0/sc, A1/sc
        cQ4 = coeffs_along(A0, A1, lambda z: (6*p(z, 4) - p(z, 2)**2), 4)
        cp1 = max(abs(np.sum(A0)), abs(np.sum(A1)))
        # coordinate functions z_i(k) = A0_i + k A1_i : equal or paired pairs
        eq = [(i, j) for i, j in itertools.combinations(range(n), 2)
              if np.linalg.norm([A0[i]-A0[j], A1[i]-A1[j]]) < 1e-8]
        pr = [(i, j) for i, j in itertools.combinations(range(n), 2)
              if np.linalg.norm([A0[i]+A0[j], A1[i]+A1[j]]) < 1e-8]
        c5 = coeffs_along(A0, A1, lambda z: 18*p(z, 5) - 5*p(z, 2)*p(z, 3), 5)
        rts = np.roots(c5); rr = rts[np.abs(rts.imag) < 1e-9].real
        seps = []
        for k in rr:
            z = A0 + k*A1
            seps.append(min(abs(z[i]-z[j]) for i, j in itertools.combinations(range(n), 2)) / np.abs(z).max())
        print(f"ruling {ruling:+d} th {th:.2f}: |p1| {cp1:.1e} |Q4 coeffs| {np.abs(cQ4).max():.1e} equal {eq} paired {pr} "
              f"Q5 real roots {len(rr)} min sep at roots {[f'{x:.3f}' for x in seps]}")
