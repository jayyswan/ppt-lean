# rank123.py (session 123): weighted-ideal dimension of the G3_{T6} coefficient locus at weights w0..w1,
# by rank of the weighted-monomial evaluation matrix mod p on the points in pts123.txt (from gen123.gp).
# Usage: python3 -u rank123.py w0 w1 > log
import sys, numpy as np
p = 1000003
P = np.loadtxt('pts123.txt', dtype=np.int64)

def wmon(w):
    out = []
    def rec(k, rem, cur):
        if k == 10:
            if rem == 0: out.append(tuple(cur))
            return
        for e in range(rem // k + 1):
            rec(k + 1, rem - k * e, cur + [e])
    rec(2, w, [])
    return out

def powtab(maxe):
    T = [np.ones((len(P), 8), dtype=np.int64)]
    for e in range(maxe):
        T.append(T[-1] * P % p)
    return T

def rank_mod_p(A):
    A = A.copy() % p
    n, m = A.shape
    r = 0
    for c in range(m):
        piv = np.nonzero(A[r:, c])[0]
        if len(piv) == 0: continue
        i = r + piv[0]
        if i != r: A[[r, i]] = A[[i, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = A[r] * inv % p
        col = A[:, c].copy(); col[r] = 0
        nz = np.nonzero(col)[0]
        if len(nz): A[nz] = (A[nz] - np.outer(col[nz], A[r]) % p) % p
        r += 1
        if r == n: break
    return r

w0, w1 = int(sys.argv[1]), int(sys.argv[2])
T = powtab(w1 // 2 + 1)
for w in range(w0, w1 + 1):
    M = wmon(w)
    n = len(M) + 40
    if n > len(P): print('w', w, 'too few points'); break
    A = np.ones((n, len(M)), dtype=np.int64)
    for j, e in enumerate(M):
        col = np.ones(n, dtype=np.int64)
        for k in range(8):
            if e[k]: col = col * T[e[k]][:n, k] % p
        A[:, j] = col
    rk = rank_mod_p(A)
    print('w', w, 'monomials', len(M), 'rank', rk, 'kernel', len(M) - rk, flush=True)
