"""Follow-up to D3P_monodromy.py: carry all solutions from the complex base point to a REAL
configuration (nine real slopes on D(R), real positive forms, real roots) by a gamma-trick
homotopy, and count real solutions.  Floats for discovery only.

Run: py -I D3P_real.py <seed> [realseed]   (needs D3P_sols_seed<seed>.npy from the monodromy run;
the base point is rebuilt by re-running the start-system construction with the same seed).
"""
import os, sys
import numpy as np

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rseed = int(sys.argv[2]) if len(sys.argv) > 2 else 5
NLOOPS_SAVE = sys.argv[:]
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.argv = [sys.argv[0], str(seed), "0"]          # D3P_monodromy reads the seed from argv on import
from D3P_monodromy import *                       # noqa: F401,F403  start construction: F, track, refine, p0, alpha, ...
sols = np.load(os.path.join(HERE, f"D3P_sols_seed{seed}.npy"))
print("loaded", len(sols), "solutions at the complex base point")

rr = np.random.default_rng(rseed)
# real data: positive definite forms A t^2 + 2B t + C (A>0, AC>B^2), nine real slopes, real roots
def posdef():
    A = rr.uniform(0.5, 2); B = rr.uniform(-1, 1); C = (B * B + rr.uniform(0.5, 2)) / A
    return np.array([A, B, C], complex)
Q1r, Q2r = posdef(), posdef()
Sr = np.sort(rr.uniform(-3, 3, 9)).astype(complex)
sg1 = rr.choice([-1, 1], 9); sg2 = rr.choice([-1, 1], 9)
R1r = sg1 * np.sqrt(Q1r[0] * Sr**2 + 2 * Q1r[1] * Sr + Q1r[2])
R2r = sg2 * np.sqrt(Q2r[0] * Sr**2 + 2 * Q2r[1] * Sr + Q2r[2])
pR = (Sr, Q1r, Q2r, R1r, R2r)

# gamma trick: go through a random complex midpoint so paths avoid the real discriminant
mid = tuple(0.5 * (a + b) + 0.5 * crandn(*a.shape) for a, b in zip(p0, pR))
out = []
fails = 0
for x in sols:
    y = track(x, (p0, mid))
    if y is not None:
        y = track(y, (mid, pR))
    if y is None:
        fails += 1
        continue
    try:
        y, res, cnd = refine(y, pR)
    except np.linalg.LinAlgError:
        fails += 1
        continue
    if res < 1e-8:
        out.append(y)
uniq = []
for y in out:
    if all(np.linalg.norm(y - w) > 1e-6 * (1 + np.linalg.norm(w)) for w in uniq):
        uniq.append(y)
real = [y for y in uniq if np.max(np.abs(y.imag)) < 1e-7 * (1 + np.max(np.abs(y)))]
print(f"tracked {len(uniq)} distinct endpoints ({fails} path failures); real solutions: {len(real)}")
for y in real:
    b, l1, l2, z = y[:4].real
    print(f"  b={b:+.5f} l1={l1:+.5f} l2={l2:+.5f} z={z:+.5f}")
