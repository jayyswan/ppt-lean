"""Exploratory search: N x 4 square arrays over Qbar(z) with Laurent-degree-2 entries (in w = z^2).

Coordinates (w^2, w, 1, 1/w, 1/w^2). An entry is a square iff it is
  even type: (p w + q + r/w)^2 = (p^2, 2pq, q^2+2pr, 2qr, r^2), or
  odd type : (b z + g/z)^2      = (0, b^2, 2bg, g^2, 0).
Columns s_1 = 0, s_2..s_4; rows free. Each entry gets a random type pattern
(column 1 forced even/odd at random); least squares from random starts.
A hit must have distinct rows, distinct columns, nonzero entries and
non-proportional shifts (s_3 not a scalar multiple of s_2 plus constant).
"""
import numpy as np, sys, itertools, time
from scipy.optimize import least_squares
rng = np.random.default_rng(int(sys.argv[1]))
N = int(sys.argv[2]); budget = float(sys.argv[3])

def sq_even(p, q, r): return np.array([p*p, 2*p*q, q*q + 2*p*r, 2*q*r, r*r])
def sq_odd(b, g):     return np.array([0, b*b, 2*b*g, g*g, 0])

def run(pattern):
    # unknowns: s2,s3,s4 (15), rows N*5, entry params
    npar = [3 if t == 'e' else 2 for t in pattern.flat]
    n = 15 + 5*N + sum(npar)
    def unpack(x):
        zc = x[0::2] + 1j*x[1::2]
        S = [np.zeros(5, complex)] + [zc[5*k:5*k+5] for k in range(3)]
        R = [zc[15+5*i:15+5*i+5] for i in range(N)]
        P = []; k = 15 + 5*N
        for m in npar: P.append(zc[k:k+m]); k += m
        return S, R, P
    def res(x):
        S, R, P = unpack(x); out = []; idx = 0
        for i in range(N):
            for j in range(4):
                t = pattern[i, j]; pr = P[idx]; idx += 1
                v = sq_even(*pr) if t == 'e' else sq_odd(*pr)
                out.append(R[i] + S[j] - v)
        # normalisation: fix scaling symmetries
        out.append(np.array([S[1][0] - 1, S[1][4] - 1]))
        o = np.concatenate(out)
        return np.concatenate([o.real, o.imag])
    x0 = rng.normal(size=2*n)
    sol = least_squares(res, x0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=600)
    if np.max(np.abs(sol.fun)) > 1e-9: return None
    S, R, P = unpack(sol.x)
    E = [[R[i] + S[j] for j in range(4)] for i in range(N)]
    if min(np.linalg.norm(e) for row in E for e in row) < 1e-4: return None
    if min(np.linalg.norm(a - b) for a, b in itertools.combinations(R, 2)) < 1e-4: return None
    if min(np.linalg.norm(a - b) for a, b in itertools.combinations(S, 2)) < 1e-4: return None
    # nonconstant ratio of shifts: s3 - c3 e and s2 - c2 e not proportional (ignore constant coordinate)
    A = np.array([np.delete(S[k], 2) for k in (1, 2, 3)])
    if np.linalg.matrix_rank(A, tol=1e-6) <= 1: return None
    return S, R

t0 = time.time(); tries = 0; hits = 0
while time.time() - t0 < budget:
    pattern = np.where(rng.random((N, 4)) < 0.8, 'e', 'o')
    tries += 1
    h = run(pattern)
    if h:
        hits += 1
        print('HIT', pattern.tolist()); print(np.round(h[0], 5).tolist()); print(np.round(h[1], 5).tolist(), flush=True)
        if hits >= 3: break
print('N', N, 'tries', tries, 'hits', hits, flush=True)
