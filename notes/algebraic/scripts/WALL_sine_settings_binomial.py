"""Local check of W_5(p,q) at a binomial-square point S0 = (z^p - 1)^2
with five distinct listed roots x_i = exp(2 pi i k_i / p).  [numerical]
(the statement itself is proved by hand in Wall-Sine-Settings-Variety §4).

Variables: dS = (db, dc, dd, de) (chart a = 1) and dr_1..dr_5.
f_i(dS, dr) = F_{S0+dS}(x_i + dr_i).  We check:
  1. rank of the Jacobian at the point is 3 (so W is singular there);
  2. on the kernel of the Jacobian (6-dim: ell-direction + 5 dr's after
     eliminating three dS coordinates) the two residual quadrics form a
     pencil whose generic member has rank 5 with 1-dim kernel (the curve
     direction), and the pencil's 5 degenerate members are distinct
     (smooth del Pezzo quartic transversally).
"""
import numpy as np, sys

def check(p, q, ks):
    x = np.exp(2j * np.pi * np.array(ks) / p)
    # F = z^{2p} + c z^{p+q} + e z^p + d z^{p-q} + b, S0: c=d=0, e=-2, b=1
    exps = {'b': 0, 'c': p + q, 'd': p - q, 'e': p}
    names = ['b', 'c', 'd', 'e']
    # gradient wrt dS: v(x) ; wrt dr_i: F'(x_i) = 0
    V = np.array([[xi ** exps[n] for n in names] for xi in x])
    J = np.hstack([V, np.zeros((5, 5))])
    rank = np.linalg.matrix_rank(J, tol=1e-9)
    # second-order terms: d^2/ddr^2 : F''(x)/1 ; mixed dS_n ddr_i : exps*x^(exps-1)
    def Fpp(z):
        return 2 * p * p * z ** (2 * p - 2) * 2 / 2 + 0  # placeholder replaced below
    # exact F0 = (z^p - 1)^2 ; F0'' = 2 p^2 z^{2p-2} + 2 p (p-1) z^{p-2} (z^p - 1)
    F0pp = 2 * p * p * x ** (2 * p - 2)
    # Hessians H_i in variables (db,dc,dd,de, dr1..dr5)
    Hs = []
    for i in range(5):
        H = np.zeros((9, 9), dtype=complex)
        H[4 + i, 4 + i] = F0pp[i]
        for a, n in enumerate(names):
            e = exps[n]
            val = e * x[i] ** (e - 1) if e > 0 else 0
            H[a, 4 + i] = H[4 + i, a] = val
        Hs.append(H)
    # kernel of J (directions), residual relations lambda: left kernel of V
    u, s, vh = np.linalg.svd(V.T)
    lam = vh.conj()[3:]            # 2 x 5, rows span relations sum lam_i V_i = 0
    # check relations
    assert np.allclose(lam @ V, 0, atol=1e-9)
    _, s2, vh2 = np.linalg.svd(J)
    K = vh2.conj()[3:].T           # 9 x 6 kernel basis
    Q = [K.T @ sum(l[i] * Hs[i] for i in range(5)) @ K for l in lam]
    # pencil s Q0 + t Q1: det is a degree-6 form; expect Q's of rank 5 with a
    # common kernel vector (curve direction) and 5 distinct degenerate members
    common = np.linalg.svd(np.vstack(Q))[1]
    # restrict to complement of common kernel
    _, sv, vv = np.linalg.svd(np.vstack(Q))
    ker = vv.conj()[-1]
    B = vv.conj()[:-1].T            # 6x5 complement
    Q5 = [B.T @ Qj @ B for Qj in Q]
    # generalized eigenvalues of pencil
    ev = np.linalg.eigvals(np.linalg.solve(Q5[1], Q5[0]))
    ev = np.sort_complex(ev)
    mind = min(abs(ev[i] - ev[j]) for i in range(5) for j in range(i + 1, 5))
    return rank, sv[-1], ev, mind

if __name__ == "__main__":
    for (p, q, ks) in [(6, 1, [0, 1, 2, 3, 4]), (7, 2, [0, 1, 3, 4, 6]), (9, 4, [0, 2, 3, 5, 8]), (11, 3, [1, 2, 4, 7, 10])]:
        rank, small, ev, mind = check(p, q, ks)
        print(f"p={p} q={q} roots {ks}: Jacobian rank {rank}, common-kernel sv {small:.1e}, "
              f"min gap of pencil roots {mind:.3f}")
