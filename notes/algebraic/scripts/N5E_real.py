"""N5E_real.py -- for each real-s Eckardt surface found by N5E_count.py: is the Eckardt point
real, and is some real line through it good?

Criterion (Nonic-five-cubic.md section 4): for a real line l on a smooth real cubic surface,
all 27 lines are real iff the residual-conic quintic det H(k) of the pencil of planes through l
has five real roots and each degenerate conic is a real line pair (ac - b^2 < 0).
A real Eckardt point always carries a real line (a real binary cubic has a real root).
If the surface and its (unique) Eckardt point are over F, such a line is over F by the degree-3
closure step, so 27 real lines are NOT needed: the test that matters is goodness of a real
line through the Eckardt point, which is what this script reports.
[numerical]"""
import numpy as np
from N5E_core import pack, _pieces
from N5E_target import target_family, x
u = x - 1

n = 9
G = np.load("N5E_G2.npy")
S = np.load("N5E_sols2.npy")
B0, B1 = target_family(np.array([1.0, 0.0, 0.0]))
D = 1 / np.linalg.norm(B0 + 0j, axis=0)   # chart of N5E_chart.py
B0, B1 = B0 * D, B1 * D


def T3(a, b, c):
    return np.sum(a * b * c)


def good(yv, zv):
    """Goodness of the line <yv, zv> (Nonic-five-cubic.md section 1): the plane <u, yv, zv> has a
    real smooth conic p2 = 0 on which p4 changes sign.  Returns (good, p4 range / |w|^4)."""
    basis = [u, yv, zv]
    Gm = np.array([[np.sum(a * b).real for b in basis] for a in basis])
    lam, Q = np.linalg.eigh(Gm)
    if np.min(np.abs(lam)) < 1e-12 * np.max(np.abs(lam)) or np.all(lam > 0) or np.all(lam < 0):
        return False, None
    lone = 0 if np.sum(lam > 0) == 2 else 2      # eigh sorts ascending: (-,+,+) or (-,-,+)
    others = [i for i in range(3) if i != lone]
    th = np.linspace(0, 2 * np.pi, 1441)[:-1]
    t = (np.outer(np.cos(th), Q[:, others[0]]) / np.sqrt(abs(lam[others[0]]))
         + np.outer(np.sin(th), Q[:, others[1]]) / np.sqrt(abs(lam[others[1]]))
         + Q[:, lone][None] / np.sqrt(abs(lam[lone])))
    W = t @ np.array(basis)                       # (points, 9) embedding vectors
    p2 = np.sum(W**2, axis=1).real
    p4 = (np.sum(W**4, axis=1).real) / np.sum(np.abs(W)**2, axis=1)**2
    assert np.max(np.abs(p2)) < 1e-8 * np.max(np.sum(np.abs(W)**2, axis=1))
    return bool(p4.min() < 0 < p4.max()), (round(p4.min(), 3), round(p4.max(), 3))


def analyse(z):
    s = z[5].real
    Bm = (B0 + s * B1)                          # 9 x 4, columns embeddings of real elements
    V = pack(B0, B1, np.ones(n), np.zeros(n))[None]
    *_, pi, Bj, P = _pieces(z[None], V, G, n)
    p = pi[0] / pi[0][np.argmax(np.abs(pi[0]))]
    imP = np.max(np.abs(p.imag))
    p = p.real
    grad = np.array([T3(Bm @ p, Bm @ p, Bm[:, i]) for i in range(4)]).real
    ns = np.linalg.svd(grad[None])[2][1:]       # basis of grad^perp (contains p)
    A = ns - np.outer(ns @ p, p) / (p @ p)
    t1, t2 = np.linalg.svd(A)[2][:2]
    P, T1, T2 = Bm @ p, Bm @ t1, Bm @ t2
    cone_err = max(abs(T3(a, b, c)) for a, b, c in
                   ((P, P, P), (P, P, T1), (P, P, T2), (P, T1, T1), (P, T1, T2), (P, T2, T2)))
    # binary cubic f(t1 + y t2) = sum_k C(3,k) T(T1^(3-k) T2^k) y^k
    cub = [T3(T2, T2, T2), 3 * T3(T1, T2, T2), 3 * T3(T1, T1, T2), T3(T1, T1, T1)]
    rr = [r.real for r in np.roots(np.real(cub)) if abs(r.imag) < 1e-7 * (1 + abs(r))]
    lines = []
    for y0 in rr:
        q = t1 + y0 * t2
        Pv, Qv = Bm @ p, Bm @ q
        line_err = max(abs(T3(Pv + a * Qv, Pv + a * Qv, Pv + a * Qv)) for a in (0.3, -1.1, 2.0))
        g, rng_ = good(Pv, Qv)
        lines.append((f"{line_err:.0e}", g, rng_))
    return dict(s=round(s, 6), imP=f"{imP:.0e}", cone_err=f"{cone_err:.0e}",
                real_lines_through_P=len(rr), lines=lines)


if __name__ == "__main__":
    real = [z for z in S if abs(z[5].imag) < 1e-8 * (1 + abs(z[5]))]
    print(f"{len(real)} real s values")
    for z in sorted(real, key=lambda z: z[5].real):
        d = analyse(z)
        print(d)
    print("sanity, certificate line <y, z> at s = 0:", good(B0[:, 1], B0[:, 2]))
