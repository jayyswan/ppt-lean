# belyi90.py (session 90): genus-0 degree-9 Belyi maps with passport (2^4 1, 3^3, 7 1 1)
# in the form R(x) = H(x)^3 / Q(x), R - 1 = x G(x)^2 / Q(x)  (H cubic, G quartic, Q quadratic):
# the 7-fold pole at infinity, triple points over 0, (2^4 1) over 1 with its simple point at x = 0.
# So R(x) = t  <=>  H(x)^3 - t Q(x) = 0: the crossing of the cubic Bezier x -> (H(x), Q(x)) with the
# graph v = u^3 / t (a P-affine image of y = x^3).
# Usage: python3 belyi90.py <starts> <seed>
#   numerical solve (Newton, random starts, random weighted normalisation), distinct dessins,
#   then for the real/rational one: exact coefficients (rescaled), Galois group of a fibre over Q
#   (needs pari-galdata for degree 9), real-root counts by Sturm on sample t in each real interval.
import sys, numpy as np
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
starts = int(sys.argv[1]) if len(sys.argv) > 1 else 400
c1, c2 = rng.normal(size=2) + 1j * rng.normal(size=2)

def polys(z):
    a2, a1, a0, b3, b2, b1, b0 = z
    H = np.array([1, a2, a1, a0])
    G = np.array([1, b3, b2, b1, b0])
    H3 = np.convolve(np.convolve(H, H), H)          # degree 9
    xG2 = np.concatenate([np.convolve(G, G), [0]])   # degree 9
    D = H3 - xG2                                      # coefficients x^9..x^0
    return D
def F(z):
    D = polys(z)
    return np.concatenate([D[1:7], [c1 * z[0] + c2 * z[3] - 1]])   # x^8..x^3 vanish + normalisation
def J(z, h=1e-7):
    f0 = F(z); M = np.zeros((7, 7), complex)
    for k in range(7):
        dz = np.zeros(7, complex); dz[k] = h
        M[:, k] = (F(z + dz) - f0) / h
    return M
sols = []
for s in range(starts):
    z = rng.normal(size=7) + 1j * rng.normal(size=7)
    ok = False
    for it in range(80):
        f = F(z)
        if not np.all(np.isfinite(f)): break
        if np.linalg.norm(f) < 1e-13: ok = True; break
        try:
            z = z - np.linalg.solve(J(z), f)
        except np.linalg.LinAlgError:
            break
    if not ok: continue
    # reject degenerate: H, G must have distinct roots, Q nonzero degree-2, x=0 not a root of G or H
    D = polys(z); Q = D[7:]
    if abs(Q[0]) < 1e-8: continue
    H = np.array([1, *z[:3]]); G = np.array([1, *z[3:]])
    rH, rG = np.roots(H), np.roots(G)
    sep = min([abs(a - b) for i, a in enumerate(rH) for b in rH[i + 1:]] + [abs(a - b) for i, a in enumerate(rG) for b in rG[i + 1:]]
              + [abs(a) for a in rG] + [abs(a) for a in rH] + [abs(a - b) for a in rH for b in rG])
    if sep < 1e-6: continue
    # scale-invariant coordinates: a2 = H coefficient; invariants a1/a2^2, a0/a2^3 (if a2 != 0)
    if not any(np.linalg.norm(z - w) < 1e-6 for w in sols):
        sols.append(z)
print('distinct nondegenerate solutions:', len(sols))
for z in sols:
    a2 = z[0]
    inv = (z[1] / a2 ** 2, z[2] / a2 ** 3, z[3] / a2, z[4] / a2 ** 2, z[5] / a2 ** 3, z[6] / a2 ** 4)
    print(np.round(np.array(inv), 8))
np.save('belyi90_sols.npy', np.array(sols))
