# rstruct78.py: real planes (QR-normalised least squares) for signature r; on each found plane print
# which p_k vanish identically, the signature of p2 on the plane, and the zero / paired coordinate structure.
# Usage: rstruct78.py <r> <starts> <seed>
import sys, numpy as np
exec(open('realchk78.py').read().split("best = []")[0])
def sig(Wf):
    Z = T @ Wf; G = (Z.T @ Z).real; ev = np.linalg.eigvalsh(G); sc = max(abs(ev))
    return (int(np.sum(ev > 1e-8*sc)), int(np.sum(ev < -1e-8*sc)))
rr = np.random.default_rng(7)
found = 0; mins = []
for k in range(st):
    x0 = rng.normal(size=3*(n-4))*2
    out = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=800)
    v = np.linalg.norm(out.fun); mins.append(v)
    if v < 1e-9:
        found += 1
        N = out.x.reshape(n-4, 3); W = np.linalg.qr(Er @ R @ np.vstack([np.eye(3), N]))[0]; Z = T @ W
        X = rr.normal(size=(3, 30)); P = Z @ X
        van = [kk for kk in range(1, 11) if np.max(np.abs(np.sum(P**kk, axis=0)))/np.max(np.sum(np.abs(P)**kk, axis=0)) < 1e-7]
        rows = Z/np.abs(Z).max(); zr = [i for i in range(n) if np.linalg.norm(rows[i]) < 1e-6]
        print(f"start {k}: real plane; vanishing p_k {van}; p2 signature on plane {sig(W)}; zero coords {zr}", flush=True)
print(f"r = {r}: {found} of {st}; smallest residuals {np.round(np.sort(mins)[:5], 4)}")
