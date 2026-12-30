"""Session 93: structure of complex lines in V_4 (degree 10) found by fano93.py: pairing / zero / block tests.
usage: python3 fano93b.py <seed> <starts>"""
import sys, numpy as np
src = open('fano93.py').read().split("\nfound = 0")[0]
exec(src)
for st in range(starts):
    z = rng.normal(size=16) + 1j * rng.normal(size=16)
    for it in range(200):
        f = F(z)
        if not np.all(np.isfinite(f)) or np.linalg.norm(f) < 1e-13: break
        z = z + np.linalg.lstsq(jac(z), -f, rcond=None)[0]
    f = F(z)
    if not np.all(np.isfinite(f)) or np.linalg.norm(f) > 1e-10: continue
    a, b = unpack(z)
    # coordinate functions l_i(k) = a_i + k b_i; classify: zero functions, pairs l_i = -l_j, equal l_i = l_j,
    # and roots-of-unity relations l_i = w l_j (w^3 = 1, w^4 = 1)
    V = np.stack([a, b], 1)
    nz = [i for i in range(n) if np.linalg.norm(V[i]) < 1e-8]
    rel = {}
    for i in range(n):
        for j in range(i):
            if np.linalg.norm(V[j]) < 1e-8: continue
            # is V[i] proportional to V[j]?
            M = np.stack([V[i], V[j]])
            if np.linalg.svd(M, compute_uv=False)[1] < 1e-8 * np.linalg.norm(V[j]):
                lam = (V[i] @ V[j].conj()) / (V[j] @ V[j].conj())
                rel[(i, j)] = np.round(lam, 6)
    W = np.array([a, b, a*a, a*b, b*b]); dimW = int(np.sum(np.linalg.svd(W, compute_uv=False) > 1e-8*np.linalg.norm(W)))
    # number of distinct coordinate functions up to scalar: classes
    print(f"start {st}: dim(Pi+Pi^2)={dimW} zero coords={nz} proportional pairs={len(rel)} ratios={sorted(set(rel.values()), key=lambda c:(c.real,c.imag))}")
