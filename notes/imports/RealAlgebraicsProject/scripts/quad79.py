# quad79.py (session 79): quadric surfaces in Y = {p1 = 0, Q4 = 6 p4 - p2^2 = 0} (split model C^n, n = 9).
# A quadric surface S in Y spans a P^3 = P(Lambda), Lambda a 4-dim trace-zero subspace, and Q4|Lambda = q * q'
# (q, q' quaternary quadrics). Unknowns: Lambda in the chart [I_4 | N] of a random frame (16), q, q' (10 + 10),
# one random linear normalisation of q (fixes the scale between q and q'): 36 unknowns.
# Equations: Q4(Lambda x_k) - q(x_k) q'(x_k) = 0 at m fixed sample points x_k (m = 50 > 35, unisolvent), plus the
# normalisation. Damped Newton (LM, analytic Jacobian). Jacobian rank at a solution gives the local family dimension.
# Usage:
#   python3 quad79.py c <seed> <starts>            complex search, classification of each solution, saves quad79_c_<seed>.npz
#   python3 quad79.py r <r> <seed> <starts>         real search in R^r x C^s (QR-normalised Lambda, |q| = 1), scipy least_squares
import sys, itertools
import numpy as np

n = 9
mode = sys.argv[1]
idx = [(i, j) for i in range(4) for j in range(i, 4)]          # 10 quadratic monomials x_i x_j, i <= j

def qvals(s, X):
    """s: 10 coefficients, X: 4 x m points -> q(x_k)."""
    return sum(s[t] * X[i] * X[j] for t, (i, j) in enumerate(idx))

def qmat(s):
    S = np.zeros((4, 4), dtype=s.dtype)
    for t, (i, j) in enumerate(idx):
        if i == j: S[i, i] = s[t]
        else: S[i, j] = S[j, i] = s[t] / 2
    return S

def Q4(Zx):
    """Zx: n x m coordinate vectors -> Q4 values."""
    return 6 * np.sum(Zx**4, axis=0) - np.sum(Zx**2, axis=0)**2

def gradQ4(Zx):
    p2 = np.sum(Zx**2, axis=0)
    return 24 * Zx**3 - 4 * p2 * Zx

def pk_identically(Z, kmax=10, tol=1e-8, rng=None):
    """Which p_k vanish identically on the column span of Z (n x d)?"""
    rng = rng or np.random.default_rng(0)
    X = rng.normal(size=(Z.shape[1], 6)) + 1j * rng.normal(size=(Z.shape[1], 6))
    Zx = Z @ X
    scale = np.max(np.abs(Zx))
    out = []
    for k in range(1, kmax + 1):
        v = np.sum(Zx**k, axis=0) / scale**k
        if np.max(np.abs(v)) < tol: out.append(k)
    return out

def coord_structure(Z, tol=1e-6):
    rows = Z / max(1e-300, np.abs(Z).max())
    nz = [i for i in range(n) if np.linalg.norm(rows[i]) < tol]
    prop = []
    for i, j in itertools.combinations(range(n), 2):
        if i in nz or j in nz: continue
        sv = np.linalg.svd(np.vstack([rows[i], rows[j]]), compute_uv=False)
        if sv[1] < tol * sv[0]:
            lam = (rows[j] @ rows[i].conj()) / (rows[i] @ rows[i].conj())
            prop.append((i, j, complex(np.round(lam, 4))))
    return nz, prop

if mode == 'c':
    seed = int(sys.argv[2]); starts = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    E = np.linalg.qr(np.vstack([np.ones(n), np.eye(n)[:-1]]).T)[0][:, 1:]
    Xr = rng.normal(size=(n - 1, n - 1)) + 1j * rng.normal(size=(n - 1, n - 1))
    F = E @ np.linalg.qr(Xr)[0]                                   # n x 8, generic chart
    m = 50
    X = rng.normal(size=(4, m)) + 1j * rng.normal(size=(4, m))
    cn = rng.normal(size=10) + 1j * rng.normal(size=10)
    MON = np.array([X[i] * X[j] for (i, j) in idx])               # 10 x m

    def unpack(v):
        N = v[:16].reshape(4, 4); s = v[16:26]; t = v[26:36]
        Z = F @ np.hstack([np.eye(4), N]).T                        # n x 4
        return Z, N, s, t

    def res_jac(v):
        Z, N, s, t = unpack(v)
        Zx = Z @ X
        qs, qt = s @ MON, t @ MON
        R = Q4(Zx) - qs * qt
        G = gradQ4(Zx)                                             # n x m
        GF = F[:, 4:].T @ G                                        # 4 x m  (g . F[:,4+b])
        J = np.zeros((m + 1, 36), complex)
        # dR/dN_ab = x_a * (g . F[:,4+b])
        for a in range(4):
            for b in range(4):
                J[:m, 4 * a + b] = X[a] * GF[b]
        J[:m, 16:26] = -(MON * qt).T
        J[:m, 26:36] = -(MON * qs).T
        R = np.concatenate([R, [cn @ s - 1]])
        J[m, 16:26] = cn
        return R, J

    def solve(v, iters=300):
        lam = 1e-3
        for it in range(iters):
            R, J = res_jac(v); nr = np.linalg.norm(R)
            if not np.isfinite(nr): return v, np.inf
            sc = 1 + np.linalg.norm(v)**4
            if nr < 1e-12 * sc: return v, nr / sc
            A = J.conj().T @ J
            dv = -np.linalg.solve(A + lam * np.eye(36), J.conj().T @ R)
            if np.linalg.norm(res_jac(v + dv)[0]) < nr: v = v + dv; lam = max(lam / 3, 1e-14)
            else: lam *= 5
            if lam > 1e12: break
        R, _ = res_jac(v)
        return v, np.linalg.norm(R) / (1 + np.linalg.norm(v)**4)

    sols = []
    for st in range(starts):
        v0 = rng.normal(size=36) + 1j * rng.normal(size=36)
        v, nr = solve(v0)
        if not np.isfinite(nr) or nr > 1e-10: continue
        Z, N, s, t = unpack(v)
        R, J = res_jac(v)
        sv = np.linalg.svd(J, compute_uv=False)
        rank = int(np.sum(sv > 1e-7 * sv[0]))
        P = Z @ np.linalg.solve(Z.conj().T @ Z, Z.conj().T)
        new = all(np.linalg.norm(P - Q) > 1e-5 for Q in [x[0] for x in sols])
        Ss, St = qmat(s), qmat(t)
        rs = np.linalg.svd(Ss, compute_uv=False); rt = np.linalg.svd(St, compute_uv=False)
        rks = int(np.sum(rs > 1e-7 * rs[0])); rkt = int(np.sum(rt > 1e-7 * rt[0]))
        van = pk_identically(Z)
        nz, prop = coord_structure(Z)
        sols.append((P, Z, s, t, rank, rks, rkt))
        print(f"start {st}: res {nr:.1e} new {new} Jrank {rank}/36 (family dim {36 - rank}) rank q {rks} rank q' {rkt} "
              f"p_k==0 {van} zero-rows {nz} prop {[(i, j, l) for i, j, l in prop]}", flush=True)
    print(f"converged {len(sols)} of {starts}")
    np.savez(f"quad79_c_{seed}.npz", Z=np.array([x[1] for x in sols]), s=np.array([x[2] for x in sols]),
             t=np.array([x[3] for x in sols]))

else:
    from scipy.optimize import least_squares
    r = int(sys.argv[2]); seed = int(sys.argv[3]); starts = int(sys.argv[4])
    s_ = (n - r) // 2
    rng = np.random.default_rng(seed)
    T = np.zeros((n, n), complex)
    for i in range(r): T[i, i] = 1
    for j in range(s_):
        a, b = r + 2 * j, r + 2 * j + 1
        T[a, a] = 1; T[a, b] = 1j; T[b, a] = 1; T[b, b] = -1j
    tr = np.array([1.0] * r + [2.0, 0.0] * s_)
    Er = np.linalg.svd(tr.reshape(1, -1))[2][1:].T                 # n x 8 real basis of trace-zero
    m = 60
    X = rng.normal(size=(4, m))
    MON = np.array([X[i] * X[j] for (i, j) in idx])

    def lam_of(u):
        W = Er @ u[:32].reshape(8, 4)
        Qm, _ = np.linalg.qr(W)
        return Qm                                                  # n x 4 real orthonormal

    def res(u):
        Qm = lam_of(u)
        Zx = T @ (Qm @ X)
        f = Q4(Zx).real
        s = u[32:42]; s = s / np.linalg.norm(s); t = u[42:52]
        return f - (s @ MON) * (t @ MON)

    out = []
    for st in range(starts):
        u0 = rng.normal(size=52)
        sol = least_squares(res, u0, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        u = sol.x
        Qm = lam_of(u)
        f0 = Q4(T @ (Qm @ X)).real
        rel = np.linalg.norm(res(u)) / np.linalg.norm(f0)
        s = u[32:42] / np.linalg.norm(u[32:42]); t = u[42:52]
        es = np.linalg.eigvalsh(qmat(s)); et = np.linalg.eigvalsh(qmat(t))
        def sig(e):
            mx = np.max(np.abs(e)); return (int(np.sum(e > 1e-6 * mx)), int(np.sum(e < -1e-6 * mx)))
        Z = T @ Qm
        info = ''
        if rel < 1e-8:
            van = pk_identically(Z); nz, prop = coord_structure(Z)
            info = f"p_k==0 {van} zero-rows {nz} prop {prop}"
        out.append((rel, u))
        print(f"r={r} start {st}: rel.res {rel:.2e} sig q {sig(es)} sig q' {sig(et)} {info}", flush=True)
        if st % 10 == 9: np.save(f"quad79_r{r}_{seed}.npy", np.array([o[1] for o in out]))
    rels = sorted(o[0] for o in out)
    print(f"r={r}: smallest residuals {[f'{x:.2e}' for x in rels[:6]]}; below 1e-8: {sum(x < 1e-8 for x in rels)} of {starts}")
    np.save(f"quad79_r{r}_{seed}.npy", np.array([o[1] for o in out]))
