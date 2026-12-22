"""N5TC_count.py -- exact-ish fibre count, monodromy and real-type test for the twisted-cubic
system of notes/algebraic/Nonic-five-twisted-cubic.md.

System in t in P^8 (split model, T = sum, c_i = 1/f'(g)_i):
   E_k  = sum_i c_i   g_i^k t_i^2 = 0   (k = 0, 1)
   E_k' = sum_i c_i^2 g_i^k t_i^3 = 0   (k = 0..5)
1. Total-degree homotopy (2*2*3^6 = 2916 paths, gamma trick, random patch) at a random complex g:
   count nonsingular endpoints with all t_i != 0.
2. Monodromy: parameter homotopy around two loops in g-space; orbit structure on the endpoints.
3. Real type: g with five real entries and two conjugate pairs (signature of a nonic with five
   real roots).  Count real-type solutions and test goodness of the resulting conic.
Backend: numpy, double precision, per-path adaptive predictor-corrector.  [numerical]
"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs, pop_force
SOLS_FILE = os.path.join(HERE, "N5TC_sols_seed.npy")
G_FILE = os.path.join(HERE, "N5TC_g_seed.npy")
if __name__ == "__main__":
    pop_force()
    guard_outputs(SOLS_FILE, G_FILE)

n = 9
DEG = [2, 2, 3, 3, 3, 3, 3, 3]
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)


def coeffs(g):
    fp = np.array([np.prod([g[i] - g[j] for j in range(n) if j != i]) for i in range(n)])
    c = 1 / fp
    A = np.array([c * g**k for k in range(2)])          # quadrics
    B = np.array([c**2 * g**k for k in range(6)])       # cubics
    # rescale rows for conditioning
    A /= np.linalg.norm(A, axis=1, keepdims=True)
    B /= np.linalg.norm(B, axis=1, keepdims=True)
    return A, B


def Fsys(t, A, B, patch):
    return np.concatenate([A @ t**2, B @ t**3, [patch @ t - 1]])


def Jsys(t, A, B, patch):
    return np.vstack([2 * A * t, 3 * B * t**2, patch[None, :]])


def Gstart(t):
    return np.array([t[k + 1]**DEG[k] - t[0]**DEG[k] for k in range(8)])


def JGstart(t):
    Jm = np.zeros((8, n), dtype=complex)
    for k in range(8):
        Jm[k, k + 1] = DEG[k] * t[k + 1]**(DEG[k] - 1)
        Jm[k, 0] = -DEG[k] * t[0]**(DEG[k] - 1)
    return Jm


def track(t, Hf, HJ, Hs, s0=0.0, s1=1.0, hmin=1e-9):
    """Track H(t,s)=0 from s0 to s1.  Hf(t,s), HJ(t,s) (8+1 rows incl. patch), Hs(t,s) = dH/ds."""
    s, h = s0, (s1 - s0) / 50
    while (s1 - s) * np.sign(s1 - s0) > 1e-14:
        h = np.sign(s1 - s0) * min(abs(h), abs(s1 - s))
        # Euler predictor
        try:
            dt = np.linalg.solve(HJ(t, s), -Hs(t, s))
        except np.linalg.LinAlgError:
            return None
        tp = t + h * dt
        sp = s + h
        ok = False
        for _ in range(4):
            try:
                corr = np.linalg.solve(HJ(tp, sp), -Hf(tp, sp))
            except np.linalg.LinAlgError:
                break
            tp = tp + corr
            if np.linalg.norm(corr) < 1e-10 * (1 + np.linalg.norm(tp)):
                ok = True
                break
        if ok and np.all(np.isfinite(tp)) and np.linalg.norm(tp) < 1e8:
            t, s = tp, sp
            h *= 1.6
        else:
            h /= 2
            if abs(h) < hmin:
                return None
    return t


def refine(t, A, B, patch, it=30):
    for _ in range(it):
        f = Fsys(t, A, B, patch)
        Jm = Jsys(t, A, B, patch)
        try:
            d = np.linalg.solve(Jm, -f)
        except np.linalg.LinAlgError:
            return t, np.inf
        t = t + d
        if np.linalg.norm(d) < 1e-14 * (1 + np.linalg.norm(t)):
            break
    cond = np.linalg.cond(Jsys(t, A, B, patch))
    return t, cond


def total_degree(g, patch):
    A, B = coeffs(g)
    gamma = np.exp(2j * np.pi * rng.random())
    roots = [np.exp(2j * np.pi * np.arange(d) / d) for d in DEG]
    starts = []
    idx = np.indices(DEG).reshape(8, -1).T
    for I in idx:
        z = np.concatenate([[1.0 + 0j], [roots[k][I[k]] for k in range(8)]])
        z = z / (patch @ z)
        starts.append(z)
    Hf = lambda t, s: np.concatenate([(1 - s) * gamma * Gstart(t) + s * np.concatenate([A @ t**2, B @ t**3]), [patch @ t - 1]])
    HJ = lambda t, s: np.vstack([(1 - s) * gamma * JGstart(t) + s * np.vstack([2 * A * t, 3 * B * t**2]), patch[None, :]])
    Hs = lambda t, s: np.concatenate([-gamma * Gstart(t) + np.concatenate([A @ t**2, B @ t**3]), [0]])
    ends = []
    fails = 0
    for z in starts:
        e = track(z, Hf, HJ, Hs)
        if e is None:
            fails += 1
            continue
        ends.append(e)
    return ends, fails


def classify(ends, g, patch):
    A, B = coeffs(g)
    good, sing, degen = [], 0, 0
    for e in ends:
        t, cond = refine(e, A, B, patch)
        if not np.isfinite(cond) or cond > 1e10:
            sing += 1
            continue
        if np.min(np.abs(t)) < 1e-7 * np.max(np.abs(t)):
            degen += 1
            continue
        if any(np.linalg.norm(t - u) < 1e-6 * np.linalg.norm(t) for u in good):
            continue
        good.append(t)
    return good, sing, degen


def param_track(sols, g0, g1, patch, via=None):
    """Move g from g0 to g1 (optionally through a random complex detour point)."""
    path = [g0] + ([via] if via is not None else []) + [g1]
    out = []
    for t in sols:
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
            cur = track(cur, Hf, HJ, Hs)
            if cur is None:
                break
        out.append(cur)
    return out


def match(ends, sols):
    perm = []
    for e in ends:
        if e is None:
            perm.append(-1)
            continue
        d = [np.linalg.norm(e - u) / np.linalg.norm(u) for u in sols]
        j = int(np.argmin(d))
        perm.append(j if d[j] < 1e-6 else -1)
    return perm


if __name__ == "__main__":
    g = rng.normal(size=n) + 1j * rng.normal(size=n)
    patch = rng.normal(size=n) + 1j * rng.normal(size=n)
    ends, fails = total_degree(g, patch)
    good, sing, degen = classify(ends, g, patch)
    print(f"paths 2916: failed {fails}, endpoints {len(ends)}, singular {sing}, "
          f"zero-coordinate {degen}, distinct nondegenerate {len(good)}")
    np.save(SOLS_FILE, np.array(good))
    np.save(G_FILE, np.concatenate([g, patch]))
