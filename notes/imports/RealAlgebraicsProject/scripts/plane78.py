# plane78.py (session 78): planes in Y = {p1 = 0, Q4 = 6 p4 - p2^2 = 0} in the split model C^n (n = 9 default).
# A plane is z = x A + y B + w C with A, B, C trace-zero; Q4 restricted to it is a ternary quartic (15 coefficients).
# Gauge: the 3 x (n-1) coordinate matrix in an orthonormal basis of the trace-zero space is [I_3 | N] after a random
# unitary change of basis (so the gauge chart is generic). Damped Newton (LM) from random complex starts.
# Usage: python3 plane78.py <seed> <starts> [n] [mode]
#   mode 'c' (default): complex split model; prints distinct planes, Jacobian rank, coordinate-form structure.
#   mode 'r<r>': real model R^r x C^s (n - r even): planes spanned by vectors of K (x) R, i.e. coordinates
#                 z_1..z_r real, z_{r+2j-1} = conj z_{r+2j}; real parametrisation by 3 real vectors in R^(n-1).
import sys, itertools
import numpy as np

seed = int(sys.argv[1]); starts = int(sys.argv[2])
n = int(sys.argv[3]) if len(sys.argv) > 3 else 9
mode = sys.argv[4] if len(sys.argv) > 4 else 'c'
rng = np.random.default_rng(seed)

# monomials of the ternary quartic
mons = [(a, b, 4 - a - b) for a in range(5) for b in range(5 - a)]
from math import factorial
def mult(al):
    return factorial(sum(al)) / np.prod([factorial(t) for t in al])

def quartic_coeffs(Z):
    """Z: n x 3 matrix (columns A, B, C as coordinate vectors). Returns the 15 coefficients of Q4(xA+yB+wC)."""
    a, b, c = Z[:, 0], Z[:, 1], Z[:, 2]
    # p4 coefficients
    p4 = {m: mult(m) * np.sum(a**m[0] * b**m[1] * c**m[2]) for m in mons}
    # p2 as quadratic form: coefficients
    q2m = [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
    q = {m: mult(m) * np.sum(a**m[0] * b**m[1] * c**m[2]) for m in q2m}
    sq = {m: 0j for m in mons}
    for m1 in q2m:
        for m2 in q2m:
            mm = (m1[0]+m2[0], m1[1]+m2[1], m1[2]+m2[2])
            sq[mm] = sq[mm] + q[m1]*q[m2]
    return np.array([6*p4[m] - sq[m] for m in mons])

# trace-zero orthonormal basis (n x (n-1)), real
E = np.linalg.qr(np.vstack([np.ones(n), np.eye(n)[:-1]]).T)[0][:, 1:]   # columns orthogonal to (1,...,1)
assert np.allclose(E.T @ np.ones(n), 0)

def frame_complex():
    # random unitary on C^(n-1) to make the gauge chart generic
    X = rng.normal(size=(n-1, n-1)) + 1j*rng.normal(size=(n-1, n-1))
    U, _ = np.linalg.qr(X)
    return E @ U          # n x (n-1)

def unpack(v, F):
    N = v.reshape(3, n - 4)
    Mc = np.hstack([np.eye(3), N])        # 3 x (n-1)
    return F @ Mc.T                        # n x 3

def resid(v, F):
    return quartic_coeffs(unpack(v, F))

def jac(v, F, h=1e-7):
    f0 = resid(v, F); J = np.zeros((15, v.size), complex)
    for k in range(v.size):
        e = np.zeros(v.size, complex); e[k] = h
        J[:, k] = (resid(v + e, F) - f0) / h
    return J

def solve_c(F, v0, iters=200):
    v = v0.copy(); lam = 1e-3
    for it in range(iters):
        f = resid(v, F); nf = np.linalg.norm(f)
        if not np.isfinite(nf): return None, np.inf
        if nf < 1e-13 * (1 + np.linalg.norm(v)**4): return v, nf
        J = jac(v, F)
        dv = -np.linalg.lstsq(J.conj().T @ J + lam*np.eye(v.size), J.conj().T @ f, rcond=None)[0]
        fn = np.linalg.norm(resid(v + dv, F))
        if fn < nf: v = v + dv; lam = max(lam/3, 1e-12)
        else: lam *= 5
    return v, np.linalg.norm(resid(v, F))

def structure(Z, tol=1e-6):
    """Coordinate linear forms on the plane: rows of Z (n x 3). Classify zero rows, proportional pairs, ratios."""
    rows = Z / max(1e-300, np.abs(Z).max())
    nz = [i for i in range(n) if np.linalg.norm(rows[i]) < tol]
    prop = []
    for i, j in itertools.combinations(range(n), 2):
        if i in nz or j in nz: continue
        M = np.vstack([rows[i], rows[j]])
        s = np.linalg.svd(M, compute_uv=False)
        if s[1] < tol * s[0]:
            lam = (rows[j] @ rows[i].conj()) / (rows[i] @ rows[i].conj())
            prop.append((i, j, lam))
    # rank of the n coordinate forms is 3 by construction; count distinct projective classes
    return nz, prop

def canon(Z):
    """A plane invariant: the 3-dim column space, as the projector, up to coordinate permutations is hard;
    use the sorted multiset of |row norms| after normalising the Plücker-type invariant G = Z (Z^* Z)^-1 Z^* diag."""
    P = Z @ np.linalg.solve(Z.conj().T @ Z, Z.conj().T)
    return P

if mode == 'c':
    F = frame_complex()
    sols = []
    for st in range(starts):
        v0 = (rng.normal(size=3*(n-4)) + 1j*rng.normal(size=3*(n-4)))
        v, nf = solve_c(F, v0)
        if v is None or nf > 1e-9: continue
        Z = unpack(v, F)
        P = canon(Z)
        new = all(np.linalg.norm(P - Q) > 1e-6 for Q, _ in sols)
        J = jac(v, F); sv = np.linalg.svd(J, compute_uv=False)
        rank = int(np.sum(sv > 1e-6 * sv[0]))
        nz, prop = structure(Z)
        lam_types = sorted(set((round(l.real, 4), round(l.imag, 4)) for _, _, l in prop))
        if new:
            sols.append((P, Z))
            print(f"start {st}: res {nf:.1e} rank {rank}/15 zero-rows {len(nz)} prop-pairs {len(prop)} ratios {lam_types} diag(P) {np.round(np.sort(np.abs(np.diag(P))),3)}", flush=True)
    print(f"distinct planes: {len(sols)} of {starts} starts")
    np.save(f"planes78_c_{seed}.npy", np.array([Z for _, Z in sols]))
else:
    r = int(mode[1:]); s = (n - r) // 2
    # real coordinates of K (x) R: z = T w with w in R^n: z_1..z_r = w_1..w_r, z_{r+2j-1,r+2j} = w_a +- i w_b
    T = np.zeros((n, n), complex)
    for i in range(r): T[i, i] = 1
    for j in range(s):
        a, b = r + 2*j, r + 2*j + 1
        T[a, a] = 1; T[a, b] = 1j; T[b, a] = 1; T[b, b] = -1j
    # trace-zero real subspace: Tr z = sum w_1..w_r + 2 sum w_a
    tr = np.array([1.0]*r + [2.0, 0.0]*s)
    Er = np.linalg.svd(tr.reshape(1, -1))[2][1:].T     # n x (n-1) real basis of {tr.w = 0}
    def rres(u):
        W = Er @ u.reshape(n-1, 3)   # n x 3 real
        Z = T @ W
        f = quartic_coeffs(Z)
        # gauge: orthonormal-ish columns (6 real equations) to fix GL3(R)
        G = W.T @ W - np.eye(3)
        return np.concatenate([f.real, f.imag, G[np.triu_indices(3)]])
    def rjac(u, h=1e-7):
        f0 = rres(u); J = np.zeros((f0.size, u.size))
        for k in range(u.size):
            e = np.zeros(u.size); e[k] = h
            J[:, k] = (rres(u + e) - f0) / h
        return J
    found = 0; best = []
    for st in range(starts):
        u = rng.normal(size=3*(n-1)); lam = 1e-2; ok = False
        for it in range(400):
            f = rres(u); nf = np.linalg.norm(f)
            if nf < 1e-12: ok = True; break
            J = rjac(u)
            du = -np.linalg.lstsq(J.T @ J + lam*np.eye(u.size), J.T @ f, rcond=None)[0]
            if np.linalg.norm(rres(u + du)) < nf: u = u + du; lam = max(lam/3, 1e-12)
            else: lam *= 5
        best.append(nf)
        if ok:
            found += 1
            Z = T @ (Er @ u.reshape(n-1, 3)); nz, prop = structure(Z)
            print(f"start {st}: REAL plane, res {nf:.1e}, zero-rows {len(nz)}, prop-pairs {[(i,j,np.round(l,4)) for i,j,l in prop]}", flush=True)
    print(f"r = {r}: real planes found {found} of {starts}; smallest residuals {np.round(np.sort(best)[:5], 6)}")
