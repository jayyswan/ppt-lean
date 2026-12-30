"""Session 93: analytic Jacobian rank of the V_4 line system (degree 10) at polished solutions, plus the
Moebius normal form sigma and its Laurent moments P_j (j = -5..5).
usage: python3 fano93e.py <seed> <starts>"""
import sys, numpy as np
from math import comb
src = open('fano93.py').read().split("\nfound = 0")[0]
exec(src)
def jacA(z):
    a, b = unpack(z)
    rows = []
    for j in range(1, 5):
        for i in range(j + 1):
            da = comb(j, i) * (j - i) * a ** max(j - i - 1, 0) * b ** i if j - i >= 1 else np.zeros(n, complex)
            db = comb(j, i) * i * a ** (j - i) * b ** max(i - 1, 0) if i >= 1 else np.zeros(n, complex)
            rows.append(np.concatenate([da[free_a], db[free_b]]))
    return np.array(rows)
for st in range(starts):
    z = rng.normal(size=16) + 1j * rng.normal(size=16)
    for it in range(300):
        f = F(z)
        if not np.all(np.isfinite(f)) or np.linalg.norm(f) < 1e-15: break
        z = z + np.linalg.lstsq(jacA(z), -f, rcond=None)[0]
    f = F(z)
    if not np.all(np.isfinite(f)) or np.linalg.norm(f) > 1e-12: continue
    S = np.linalg.svd(jacA(z), compute_uv=False)
    a, b = unpack(z)
    a2, b2 = a - 0.7 * b, b + 0.3 * a
    t = a2 / b2
    M = np.stack([b2 * t**2, b2 * t, b2, -t, -np.ones(n)], 1)
    U, s5, Vh = np.linalg.svd(M); c = Vh[-1].conj()
    Q = np.array([c[0], c[1], c[2]]); L = np.array([c[3], c[4]])
    r = np.roots(Q); t0 = -L[1] / L[0]
    mob = lambda x: (x - r[0]) / (x - r[1])
    sig = mob(t) / mob(t0)
    P = [np.sum(sig ** j) for j in range(-5, 6)]
    print(f"start {st}: |F|={np.linalg.norm(f):.0e} sv[11..13]={S[11]:.1e},{S[12]:.1e},{S[13]:.1e}  "
          f"max_|j|<=4 |P_j-10| = {max(abs(P[j+5]-10) for j in range(-4,5)):.1e}  P_5={P[10]:.3f} P_-5={P[0]:.3f}")
