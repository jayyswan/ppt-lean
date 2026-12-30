"""Lines through a point of V(p1,p3,p5): the Witt pencil and its residual.

Note: notes/beyond-octics/D12-two-real.md, section 3.  Tag: [numerical].

For u in V(p1,p3,p5) (degree 12, signature (2,5)) a line <u,v> lies in V(p1,p3,p5) iff v lies in
  S = {T(v) = T(u^2 v) = T(u^4 v) = 0}                      (3 linear forms)
and
  Q1 = T(u v^2), Q3 = T(u^3 v^2)                           (pencil of two quadrics)
  C0 = T(v^3),   C2 = T(u^2 v^3)                           (two cubics)
  D1 = T(u v^4)                                            (quartic)
  F  = T(v^5)                                              (quintic)
all vanish.  u lies in the radical of Q1|S and Q3|S, so both descend to S' = S/u (dim 8).

For random real u with k positive real coordinates this script prints
  * the signatures of Q1 and Q3 on S',
  * the dimension of the largest Q3-isotropic subspace inside a maximal Q1-isotropic W1
    (what two successive Witt steps by square roots can reach),
  * how many random least-squares starts land on a real point of the curve C_u
    (real lines through u), and the residual of the full 12 conditions on that line.
"""
import numpy as np
from scipy.optimize import least_squares

R, S = 2, 5
rng = np.random.default_rng(1230)


def coords(v):
    return np.concatenate([v[:R].astype(complex), v[R::2] + 1j * v[R + 1::2]])


def T(c):
    return c[:R].real.sum() + 2 * c[R:].real.sum()


def mult(a, b):
    """product in K_R = R^2 x C^5, real coordinates"""
    ca, cb = coords(a), coords(b)
    c = ca * cb
    out = np.empty(12)
    out[:R] = c[:R].real
    out[R::2] = c[R:].real
    out[R + 1::2] = c[R:].imag
    return out


def p(v, k):
    return T(coords(v) ** k)


def find_u(k):
    """real u with p1=p3=p5=0 and exactly k positive real coordinates"""
    while True:
        x0 = rng.normal(size=12)
        x0[:R] = np.abs(x0[:R]) * np.array([1] * k + [-1] * (R - k))
        f = lambda x: [p(x, 1), p(x, 3), p(x, 5), x @ x - 1]
        sol = least_squares(f, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        u = sol.x
        if np.abs(f(u)).max() < 1e-13 and (u[:R] > 0).sum() == k and np.abs(u[:R]).min() > 1e-3:
            return u


def gram(w, basis):
    """Gram matrix of v -> T(w v^2) on the span of basis (columns)"""
    n = basis.shape[1]
    G = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            G[i, j] = T(coords(w) * coords(basis[:, i]) * coords(basis[:, j]))
    return G


def sig(G, tol=1e-9):
    ev = np.linalg.eigvalsh((G + G.T) / 2)
    sc = max(1.0, np.abs(ev).max())
    return int((ev > tol * sc).sum()), int((ev < -tol * sc).sum())


def max_isotropic(G):
    """basis (coefficients) of a maximal totally isotropic subspace of a nondegenerate form"""
    ev, V = np.linalg.eigh((G + G.T) / 2)
    pos = [V[:, i] / np.sqrt(ev[i]) for i in range(len(ev)) if ev[i] > 0]
    neg = [V[:, i] / np.sqrt(-ev[i]) for i in range(len(ev)) if ev[i] < 0]
    m = min(len(pos), len(neg))
    return np.array([pos[i] + neg[i] for i in range(m)]).T


def analyse(k, starts=60):
    u = find_u(k)
    one = np.zeros(12); one[:R] = 1; one[R::2] = 1
    u2 = mult(u, u); u3 = mult(u2, u); u4 = mult(u3, u)
    # linear functionals v -> T(a v) as row vectors
    rows = []
    for a in (one, u2, u4):
        rows.append([T(coords(a) * coords(e)) for e in np.eye(12)])
    A = np.array(rows)
    _, _, Vt = np.linalg.svd(A)
    Sb = Vt[3:].T                       # basis of S (12 x 9)
    # S' = complement of u inside S (orthogonal complement, Euclidean)
    cu = Sb.T @ u
    Q, _ = np.linalg.qr(np.column_stack([cu, np.eye(9)]))
    Sp = Sb @ Q[:, 1:9]                 # 12 x 8
    G1, G3 = gram(u, Sp), gram(u3, Sp)
    s1, s3 = sig(G1), sig(G3)
    W1 = max_isotropic(G1)              # coefficients in S'
    G3W = W1.T @ G3 @ W1
    s3w = sig(G3W)
    w2 = min(s3w) + (W1.shape[1] - sum(s3w))
    # real points of C_u
    def fC(c):
        v = Sp @ c
        cv, cu_ = coords(v), coords(u)
        return [T(cu_ * cv ** 2), T(cu_ ** 3 * cv ** 2), T(cv ** 3), T(cu_ ** 2 * cv ** 3),
                T(cu_ * cv ** 4), T(cv ** 5), c @ c - 1]
    hits, worst = 0, 0.0
    for _ in range(starts):
        sol = least_squares(fC, rng.normal(size=8), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
        if np.abs(fC(sol.x)).max() < 1e-11:
            hits += 1
            v = Sp @ sol.x
            res = max(abs(T(coords(u) ** a * coords(v) ** b)) for d in (1, 3, 5) for a in range(d + 1)
                      for b in [d - a])
            worst = max(worst, res)
    return s1, s3, W1.shape[1], s3w, w2, hits, worst


if __name__ == "__main__":
    for k in (0, 1, 2):
        for rep in range(3):
            s1, s3, w1, s3w, w2, hits, worst = analyse(k)
            print(f"k={k}: sig Q1|S'={s1} sig Q3|S'={s3} dim W1={w1} sig Q3|W1={s3w} "
                  f"doubly isotropic dim={w2}; real points of C_u: {hits}/60 starts, "
                  f"line residual {worst:.1e}")


def pencil_check(trials=5):
    """det(G1 - lam*G3) on S' has 8 distinct roots: the pencil is generic, so Q1=Q3=0 is a
    smooth complete intersection in P^7 and its linear subspaces have dimension at most 3."""
    for k in (0, 1, 2):
        for _ in range(trials):
            u = find_u(k)
            one = np.zeros(12); one[:R] = 1; one[R::2] = 1
            u2 = mult(u, u); u3 = mult(u2, u); u4 = mult(u3, u)
            A = np.array([[T(coords(a) * coords(e)) for e in np.eye(12)] for a in (one, u2, u4)])
            Sb = np.linalg.svd(A)[2][3:].T
            Q, _ = np.linalg.qr(np.column_stack([Sb.T @ u, np.eye(9)]))
            Sp = Sb @ Q[:, 1:9]
            G1, G3 = gram(u, Sp), gram(u3, Sp)
            lam = np.linalg.eigvals(np.linalg.solve(G3, G1))
            gap = min(abs(a - b) for i, a in enumerate(lam) for b in lam[i + 1:])
            print(f"  pencil k={k}: min gap between the 8 roots of det(G1 - lam G3) = {gap:.2e}")


if __name__ == "__main__":
    pencil_check()
