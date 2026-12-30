"""Session 93: complex lines in V_4 = {p1..p4 = 0} in degree 10 (split model C^10).
Unknowns a, b in C^10 (line a + k b), equations: coefficients of k^i in p_j(a + k b), j = 1..4 (14 equations),
gauge: a[0] = 1, b[0] = 0, b[1] = 1, a[1] = 0 (GL2 on the basis) -> 16 unknowns.
Prints: residual, Jacobian rank (expect 14 -> 2-dim family), dim(Pi + Pi^2) (expect 5),
max |Tr(w w')| over w, w' in Pi + Pi^2 (expect 0: the coupled isotropy lemma),
min coordinate separation (to exclude degenerate lines with repeated coordinates).
usage: python3 fano93.py <seed> <starts>
"""
import sys, numpy as np
from math import comb
seed, starts = int(sys.argv[1]), int(sys.argv[2])
rng = np.random.default_rng(seed)
n = 10
free_a = [i for i in range(n) if i not in (0, 1)]
free_b = [i for i in range(n) if i not in (0, 1)]

def unpack(z):
    a = np.zeros(n, complex); b = np.zeros(n, complex)
    a[0] = 1; b[1] = 1
    a[free_a] = z[:8]; b[free_b] = z[8:]
    return a, b

def F(z):
    a, b = unpack(z)
    out = []
    for j in range(1, 5):
        for i in range(j + 1):
            out.append(comb(j, i) * np.sum(a ** (j - i) * b ** i))
    return np.array(out)

def jac(z, h=1e-7):
    f0 = F(z); J = np.zeros((len(f0), len(z)), complex)
    for k in range(len(z)):
        dz = np.zeros(len(z), complex); dz[k] = h
        J[:, k] = (F(z + dz) - f0) / h
    return J

found = 0
for st in range(starts):
    z = rng.normal(size=16) + 1j * rng.normal(size=16)
    for it in range(200):
        f = F(z)
        if not np.all(np.isfinite(f)): break
        if np.linalg.norm(f) < 1e-13: break
        J = jac(z)
        dz = np.linalg.lstsq(J, -f, rcond=None)[0]
        z = z + dz
    f = F(z)
    if not np.all(np.isfinite(f)) or np.linalg.norm(f) > 1e-10:
        continue
    a, b = unpack(z)
    J = jac(z)
    sv = np.linalg.svd(J, compute_uv=False)
    rank = int(np.sum(sv > 1e-6 * sv[0]))
    W = np.array([a, b, a * a, a * b, b * b])
    svW = np.linalg.svd(W, compute_uv=False)
    dimW = int(np.sum(svW > 1e-8 * svW[0]))
    G = W @ W.T  # trace form Tr(w w') in the split model
    iso = np.max(np.abs(G)) / np.max(np.abs(W)) ** 2
    pts = a  # coordinates of the point a; also check separation along a generic point of the line
    c = a + 0.37 * b
    sep = min(abs(c[i] - c[j]) for i in range(n) for j in range(i))
    zero = min(abs(c))
    found += 1
    print(f"start {st}: |F|={np.linalg.norm(f):.1e} jac rank={rank} dim(Pi+Pi^2)={dimW} "
          f"max|Tr| on Pi+Pi^2 (rel)={iso:.1e} min sep={sep:.2e} min|coord|={zero:.2e}")
print("converged:", found, "of", starts)
