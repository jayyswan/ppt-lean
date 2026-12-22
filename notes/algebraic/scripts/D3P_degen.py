"""Follow-up to D3P_monodromy.py: classify the saved solutions at the complex base point by
degeneracy, to see how many of the monodromy count are geometrically meaningful.

For each solution x = (b, l1, l2, z, q) it reports, as log10 of a scale-free size:
  cond    cond(J): large = not isolated (a positive-dimensional component)
  detq    |det| of the conic's 3x3 matrix / |q|^3: small = conic splits into two lines
  quad    |(q3, q4, q5)| / |q|: small = conic degenerates to a line
  zs      min_i |s_i - z|: small = z sits on a data slope (point at infinity)
  l1, l2  |l_j|: small = that offset layer vanishes (a lower tower)
  b       |b|: small = the cusp term vanishes (back to the parabola-type base)
  pts     min pairwise |P_i - P_j| / max |P_i|: small = two of the nine points coincide
  size    |x|: large = solution running off to infinity
Floats for discovery only.  Run: py -I D3P_degen.py [seed]   (needs D3P_sols_seed<seed>.npy)
"""
import os, sys
import numpy as np

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.argv = [sys.argv[0], str(seed), "0"]          # D3P_monodromy reads the seed from argv on import
from D3P_monodromy import *                       # noqa: F401,F403  start construction: F, pts_and_jac, refine, p0, ...
sols = np.load(os.path.join(HERE, f"D3P_sols_seed{seed}.npy"))
print("loaded", len(sols), "solutions at the complex base point")

S, Q1, Q2, R1, R2 = p0
names = ["cond", "detq", "quad", "zs", "l1", "l2", "b", "pts", "size"]
rows = []
for x in sols:
    b, l1, l2, z = x[:4]
    q = x[4:]
    _, J = F(x, p0)
    M = np.array([[2 * q[0], q[1], q[2]], [q[1], 2 * q[3], q[4]], [q[2], q[4], 2 * q[5]]]) / 2
    nq = np.linalg.norm(q)
    X, Y, _, _ = pts_and_jac(x, S, Q1, Q2, R1, R2)
    P = np.stack([X, Y], 1)
    dP = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2) + np.diag(np.full(9, np.inf))
    rows.append([np.linalg.cond(J), abs(np.linalg.det(M)) / nq**3, np.linalg.norm(q[3:]) / nq,
                 np.min(np.abs(S - z)), abs(l1), abs(l2), abs(b),
                 dP.min() / np.abs(P).max(), np.linalg.norm(x)])
L = np.log10(np.array(rows, dtype=float))

print("\nlog10 distribution per indicator (counts per bin)")
edges = [-np.inf, -12, -9, -6, -3, 0, 3, 6, 9, 12, np.inf]
labels = ["<-12", "-12..-9", "-9..-6", "-6..-3", "-3..0", "0..3", "3..6", "6..9", "9..12", ">12"]
print("       " + " ".join(f"{s:>8}" for s in labels))
for k, nm in enumerate(names):
    h, _ = np.histogram(L[:, k], bins=edges)
    print(f"{nm:>6} " + " ".join(f"{c:>8}" for c in h))

# flags: thresholds chosen well away from the bulk; the histogram above shows whether they are
flags = {
    "not isolated (cond > 1e10)": L[:, 0] > 10,
    "split conic (detq < 1e-8)": L[:, 1] < -8,
    "line conic (quad < 1e-8)": L[:, 2] < -8,
    "z on a data slope (< 1e-6)": L[:, 3] < -6,
    "l1 = 0 (< 1e-8)": L[:, 4] < -8,
    "l2 = 0 (< 1e-8)": L[:, 5] < -8,
    "b = 0 (< 1e-8)": L[:, 6] < -8,
    "coincident points (< 1e-8)": L[:, 7] < -8,
    "huge (|x| > 1e6)": L[:, 8] > 6,
}
print()
anyf = np.zeros(len(sols), bool)
for k, v in flags.items():
    print(f"{k:<30} {int(v.sum()):>6}")
    anyf |= v
print(f"{'any flag':<30} {int(anyf.sum()):>6}")
print(f"{'clean':<30} {int((~anyf).sum()):>6}")
