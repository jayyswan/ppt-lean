"""N5TC_monodromy.py -- monodromy orbit of one solution of the twisted-cubic system
(notes/algebraic/Nonic-five-twisted-cubic.md), using the 2916 solutions saved by N5TC_count.py.

Two loops in g-space based at the saved g: triangles g -> g1 -> g2 -> g and g -> g3 -> g4 -> g
with random complex corners.  Breadth-first search from solution 0, tracking one path per
(element, loop); endpoints are matched against the saved fibre.  Prints the orbit size reached.
Backend: numpy, double precision.  [numerical]
"""
import sys
import numpy as np
sys.path.insert(0, "notes/algebraic/scripts")
from N5TC_count import coeffs, Fsys, Jsys, track, refine

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rng = np.random.default_rng(11)
n = 9
gp = np.load("notes/algebraic/scripts/N5TC_g_seed.npy")
g0, patch = gp[:n], gp[n:]
sols = np.load("notes/algebraic/scripts/N5TC_sols_seed.npy")
print("fibre size", len(sols))

corners = [g0 + 0.6 * (rng.normal(size=n) + 1j * rng.normal(size=n)) for _ in range(4)]
loops = [[g0, corners[0], corners[1], g0], [g0, corners[2], corners[3], g0]]


def move(t, path):
    cur = t
    for a, b in zip(path[:-1], path[1:]):
        def Gs(s, a=a, b=b):
            return (1 - s) * a + s * b

        def Hf(t, s):
            A, B = coeffs(Gs(s))
            return Fsys(t, A, B, patch)

        def HJ(t, s):
            A, B = coeffs(Gs(s))
            return Jsys(t, A, B, patch)

        def Hs(t, s, eps=1e-7):
            return (Hf(t, s + eps) - Hf(t, s - eps)) / (2 * eps)
        cur = track(cur, Hf, HJ, Hs, hmin=1e-10)
        if cur is None:
            return None
    A, B = coeffs(g0)
    cur, cond = refine(cur, A, B, patch)
    return cur


def index_of(t):
    d = np.linalg.norm(sols - t[None, :], axis=1) / np.linalg.norm(t)
    j = int(np.argmin(d))
    return j if d[j] < 1e-6 else -1


orbit = [0]
seen = {0}
edges = []
qi = 0
fails = 0
while qi < len(orbit) and len(seen) < LIMIT:
    i = orbit[qi]
    qi += 1
    for L, path in enumerate(loops):
        e = move(sols[i], path)
        j = -1 if e is None else index_of(e)
        if j < 0:
            fails += 1
            continue
        edges.append((L, i, j))
        if j not in seen:
            seen.add(j)
            orbit.append(j)
    print(f"processed {qi}, orbit size so far {len(seen)}, failed tracks {fails}", flush=True)
fixed = sum(1 for L, i, j in edges if i == j)
print(f"orbit of solution 0 under the two loops reaches >= {len(seen)} elements "
      f"({len(edges)} tracked edges, {fixed} fixed, {fails} failed)")
