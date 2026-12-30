# anal78.py: structure of planes from plane78.py: which power sums vanish identically on the plane,
# and the Gram structure of the coordinate forms.
import sys, numpy as np
exec(open('plane78.py').read().split("\nif mode == 'c':")[0].replace("seed = int(sys.argv[1]); starts = int(sys.argv[2])","seed=0; starts=0"))
Zs = np.load(sys.argv[1])
def psum_coeffs(Z, k, N=40, rng=np.random.default_rng(5)):
    # max |p_k| on random unit points of the plane relative to scale
    X = rng.normal(size=(3, N)) + 1j*rng.normal(size=(3, N))
    W = Z @ X
    return np.max(np.abs(np.sum(W**k, axis=0))) / np.max(np.sum(np.abs(W)**k, axis=0))
for idx, Z in enumerate(Zs[:int(sys.argv[2])]):
    Z = Z / np.abs(Z).max()
    van = [k for k in range(1, 13) if psum_coeffs(Z, k) < 1e-8]
    q4 = psum_coeffs(Z, 4); q2 = psum_coeffs(Z, 2)
    # rank of the n x 3 coordinate matrix restricted to pairs: find pairs (i,j) with z_i^2 = c z_j^2?
    sq = Z  # rows
    print(idx, "vanishing p_k:", van, " rel|p2| %.2e rel|p4| %.2e" % (q2, q4))
print("--- p2 Gram rank on plane, and Jacobian ranks ---")
for idx, Z in enumerate(Zs[:int(sys.argv[2])]):
    Z = Z / np.abs(Z).max()
    G = Z.T @ Z
    sv = np.linalg.svd(G, compute_uv=False)
    # cubic p3 restricted: vanishes?
    print(idx, "sv(p2 Gram):", np.round(sv/sv[0], 6))
