# insp80.py (session 80): structure tests on clean quadric surfaces (clean80.npz from cls80.py).
# Coordinate forms l_i in Lambda* (rows of Z, n x 4). Tests:
#  (a) tangency of the coordinate planes {z_i = 0} to the quadrics q, q': l_i^T S^{-1} l_i (normalised)
#  (b) the unique quadric through the 9 points [l_i] in P(Lambda*) versus the dual quadrics adj(S), adj(S')
#  (c) twisted cubic through the 9 points (rank of the 9 x 20 cubic Veronese matrix restricted test via
#      the 9 x 10 quadric matrix: points on a twisted cubic lie on a 3-dim net of quadrics, i.e. rank 7)
#  (d) pencil test: p2|Lambda against span(q, q'); rank of p2|Lambda; discriminant pencil det(q - lam q')
import sys, numpy as np
from cls80 import idx, famdim
def qmat(s):
    S = np.zeros((4, 4), dtype=complex)
    for k, (i, j) in enumerate(idx):
        if i == j: S[i, i] = s[k]
        else: S[i, j] = S[j, i] = s[k] / 2
    return S
D = np.load(sys.argv[1] if len(sys.argv) > 1 else 'clean80.npz')
for k in range(len(D['Z'])):
    Z, s, t, src = D['Z'][k], D['s'][k], D['t'][k], D['src'][k]
    S, T = qmat(s), qmat(t)
    L = Z / np.linalg.norm(Z, axis=1, keepdims=True)
    def tang(M):
        Mi = np.linalg.inv(M); Mi /= np.linalg.norm(Mi)
        return np.abs(np.einsum('ia,ab,ib->i', L, Mi, L))
    V2 = np.array([[l[i] * l[j] * (1 if i == j else 2) for (i, j) in idx] for l in L])   # 9 x 10 (quadric through points)
    sv2 = np.linalg.svd(V2, compute_uv=False)
    _, _, vh = np.linalg.svd(V2); c = vh[-1].conj()        # coefficients of the quadric through the 9 points
    Cq = np.zeros((4, 4), complex)
    for kk, (i, j) in enumerate(idx):
        if i == j: Cq[i, i] = c[kk]
        else: Cq[i, j] = Cq[j, i] = c[kk] / 2
    def angle(A, B):
        a = A.flatten() / np.linalg.norm(A); b = B.flatten() / np.linalg.norm(B)
        return np.sqrt(max(0, 1 - abs(np.vdot(a, b))**2))
    adjS = np.linalg.inv(S) * np.linalg.det(S); adjT = np.linalg.inv(T) * np.linalg.det(T)
    # pencil spanned by adjS, adjT: distance of Cq to that span
    B = np.array([adjS.flatten(), adjT.flatten()]).T
    co = np.linalg.lstsq(B, Cq.flatten(), rcond=None)[0]
    dpen = np.linalg.norm(B @ co - Cq.flatten()) / np.linalg.norm(Cq)
    P2 = Z.T @ Z
    B2 = np.array([S.flatten(), T.flatten()]).T
    co2 = np.linalg.lstsq(B2, P2.flatten(), rcond=None)[0]
    dp2 = np.linalg.norm(B2 @ co2 - P2.flatten()) / np.linalg.norm(P2)
    ev = np.linalg.eigvals(np.linalg.solve(T, S))
    print(f"{src}: dim {famdim(Z, s, t)}")
    print("  tangency to q :", np.round(tang(S), 4))
    print("  tangency to q':", np.round(tang(T), 4))
    print("  quadric-through-9 sv:", np.array2string(sv2 / sv2[0], precision=2), " angle to adj q", round(angle(Cq, adjS), 4), " adj q'", round(angle(Cq, adjT), 4), " dist to span", f"{dpen:.2e}")
    print("  p2 vs span(q,q') dist", f"{dp2:.2e}", " rank p2:", np.round(np.linalg.svd(P2, compute_uv=False) / np.linalg.norm(P2), 4))
    print("  pencil roots det(q - lam q'):", np.round(np.sort_complex(ev), 4))
