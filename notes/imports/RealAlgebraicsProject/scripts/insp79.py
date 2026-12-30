# insp79.py: inspect complex solutions of quad79.py c: fresh-point check, singular values, relation of q, q' to p2|Lambda.
import sys, numpy as np
exec(open('quad79.py').read().split("\nif mode == 'c':")[0].replace("mode = sys.argv[1]", "mode = 'x'"))
d = np.load(sys.argv[1]); Zs, ss, ts = d['Z'], d['s'], d['t']
rng = np.random.default_rng(5)
for k in range(len(Zs)):
    Z, s, t = Zs[k], ss[k], ts[k]
    X = rng.normal(size=(4, 30)) + 1j*rng.normal(size=(4, 30))
    MON = np.array([X[i]*X[j] for (i, j) in idx])
    f = Q4(Z @ X); g = (s @ MON) * (t @ MON)
    chk = np.linalg.norm(f - g) / np.linalg.norm(f)
    P2 = Z.T @ Z     # p2|Lambda as symmetric matrix (complex bilinear)
    S, T_ = qmat(s), qmat(t)
    # is P2 in span{S, T}? least squares
    A = np.stack([S.ravel(), T_.ravel()], 1)
    c, *_ = np.linalg.lstsq(A, P2.ravel(), rcond=None)
    rel = np.linalg.norm(A @ c - P2.ravel()) / np.linalg.norm(P2)
    # p4 quartic: is p4 in span of {S^2-type products}? skip. Ranks of P2
    ev = np.linalg.svd(P2, compute_uv=False)
    print(k, f"fresh {chk:.1e}  P2 in span(q,q') rel {rel:.2e} coeffs {np.round(c,4)}  svd(P2) {np.round(ev/ev[0],4)}")
