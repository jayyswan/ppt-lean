"""Session 93: singular values of [a, b, a^2, ab, b^2] and of Pi^2 on complex lines in V_4 (degree 10).
usage: python3 fano93c.py <seed> <starts>"""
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
    W = np.array([a, b, a*a, a*b, b*b]); W = W / np.linalg.norm(W, axis=1, keepdims=True)
    P2 = np.array([a*a, a*b, b*b]); P2 = P2 / np.linalg.norm(P2, axis=1, keepdims=True)
    t = a / b  # coordinatewise ratio: Moebius structure test
    print(f"start {st}: sv(Pi+Pi^2) = {np.array2string(np.linalg.svd(W, compute_uv=False), precision=2)}  sv(Pi^2) = {np.array2string(np.linalg.svd(P2, compute_uv=False), precision=2)}")
