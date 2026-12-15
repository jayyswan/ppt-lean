"""N5TC_monodromy2.py -- circular loops g0 + R (e^{i th} - 1) d in g-space (8 chords each).
Stage 1: for each loop, how many of 20 sample solutions move.  Stage 2: BFS orbit of solution 0
under the loops that move something.  Uses N5TC_count.py's saved fibre.  [numerical]"""
import sys
import numpy as np
sys.path.insert(0, "notes/algebraic/scripts")
from N5TC_count import coeffs, Fsys, Jsys, track, refine
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 40
rng = np.random.default_rng(5)
n = 9
gp = np.load("notes/algebraic/scripts/N5TC_g_seed.npy"); g0, patch = gp[:n], gp[n:]
sols = np.load("notes/algebraic/scripts/N5TC_sols_seed.npy")
def circle(R, d, m=10):
    return [g0 + R * (np.exp(2j*np.pi*k/m) - 1) * d for k in range(m)] + [g0]
def move(t, path):
    cur = t
    for a, b in zip(path[:-1], path[1:]):
        Gs = lambda s, a=a, b=b: (1 - s) * a + s * b
        Hf = lambda t, s: Fsys(t, *coeffs(Gs(s)), patch)
        HJ = lambda t, s: Jsys(t, *coeffs(Gs(s)), patch)
        Hs = lambda t, s, e=1e-7: (Hf(t, s + e) - Hf(t, s - e)) / (2 * e)
        cur = track(cur, Hf, HJ, Hs, hmin=1e-11)
        if cur is None:
            return None
    return refine(cur, *coeffs(g0), patch)[0]
def idx(t):
    d = np.linalg.norm(sols - t[None, :], axis=1) / np.linalg.norm(t); j = int(np.argmin(d))
    return j if d[j] < 1e-6 else -1
loops = []
for R in [1.0, 2.0, 4.0]:
    for _ in range(2):
        d = rng.normal(size=n) + 1j * rng.normal(size=n); d /= np.linalg.norm(d) / np.linalg.norm(g0)
        loops.append((R, circle(R, d)))
sample = rng.choice(len(sols), 20, replace=False)
useful = []
for R, path in loops:
    imgs = [idx(move(sols[i], path)) if True else None for i in sample]
    moved = sum(1 for i, j in zip(sample, imgs) if j >= 0 and j != i)
    lost = sum(1 for j in imgs if j < 0)
    print(f"loop R={R}: moved {moved}/20, lost {lost}", flush=True)
    if moved:
        useful.append(path)
seen, orbit, qi = {0}, [0], 0
while qi < len(orbit) and len(seen) < LIMIT and useful:
    i = orbit[qi]; qi += 1
    for path in useful:
        j = idx(move(sols[i], path))
        if j >= 0 and j not in seen:
            seen.add(j); orbit.append(j)
    print(f"BFS processed {qi}, orbit >= {len(seen)}", flush=True)
print(f"orbit of solution 0 reaches >= {len(seen)} (limit {LIMIT}) using {len(useful)} loops")
