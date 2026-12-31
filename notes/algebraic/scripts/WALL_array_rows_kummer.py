"""Laurent rows over the Kummer cover z = y^K for the columns of Array Five Rows §2.

Columns T_j(y) = t_j y^{2K} + c + 1/(t_j y^{2K}), t_j in mu_3, c = 2 sqrt3 - 2, plus T_1 = 0.
A row Z = L^2 with L in Qbar[y, 1/y] fits column j iff L = (T_j/A_j - A_j)/2 with
A_j = kappa y^m prod_{S}(y - rho). Choices are bucketed by the support of L (extreme
exponents, assuming the A and B parts do not cancel at the extremes) and paired
within buckets; each candidate is checked against all columns by a square test.
Rows that are old rows with z = y^K substituted are reported separately.
"""
import numpy as np, itertools, sys, collections
K = int(sys.argv[1]); MMAX = int(sys.argv[2])
om = np.exp(2j*np.pi/3); c = 2*np.sqrt(3) - 2; ts = [1, om**2, om]
D = 2*K; OFF = 6*K + 2*MMAX + 4; N = 2*OFF + 1
def lp(cl, low):
    v = np.zeros(N, complex); v[low+OFF: low+OFF+len(cl)] = cl; return v
def mul(a, b): return np.convolve(a, b)[OFF:OFF+N]
def Tcol(t):
    cl = np.zeros(2*D+1, complex); cl[0] = 1/t; cl[D] = c; cl[2*D] = t; return lp(cl, -D)
def is_square(Z):
    idx = np.where(np.abs(Z) > 1e-8)[0]
    if len(idx) == 0: return False
    poly = Z[idx[0]:idx[-1]+1][::-1]
    if (len(poly)-1) % 2: return False
    n = (len(poly)-1)//2; r = np.zeros(n+1, complex); r[0] = np.sqrt(poly[0])
    for k in range(1, n+1):
        r[k] = (poly[k] - np.dot(r[1:k], r[k-1:0:-1]))/(2*r[0])
    return np.linalg.norm(np.convolve(r, r) - poly) < 1e-6*max(1, np.abs(poly).max())
def choices(t):
    desc = np.zeros(2*D+1, complex); desc[0] = t; desc[D] = c; desc[2*D] = 1/t
    rts = np.roots(desc); out = collections.defaultdict(list)
    for r in range(len(rts)+1):
        for S in itertools.combinations(range(len(rts)), r):
            P = np.array([1+0j])
            for i in S: P = np.convolve(P, [1, -rts[i]])
            Q = np.array([t+0j])
            for i in set(range(len(rts))) - set(S): Q = np.convolve(Q, [1, -rts[i]])
            for m in range(-MMAX, MMAX+1):
                A = lp(P[::-1], m); B = lp(Q[::-1], -D-m)
                lo = min(m, -D-m); hi = max(m+len(S), D-m-len(S))
                out[(lo, hi)].append((A, B))
    return out
C2, C3 = choices(ts[0]), choices(ts[1])
T3, T4 = Tcol(ts[1]), Tcol(ts[2])
rows = []
def addrow(L):
    Z = mul(L, L)
    if any(np.linalg.norm(R - Z) < 1e-6 for R in rows): return
    rows.append(Z)
for key in C2:
    if key not in C3: continue
    for (A2, B2) in C2[key]:
        for (A3, B3) in C3[key]:
            M = np.stack([B2, -A2, -B3, A3], axis=1)
            M = M[np.abs(M).sum(axis=1) > 1e-12]
            U, s, Vh = np.linalg.svd(M)
            null = Vh[np.sum(s > 1e-9):].conj()
            cands = []
            if len(null) == 1:
                v = null[0]
                if abs(v[0]*v[1]) > 1e-12 and abs(v[0]*v[1] - v[2]*v[3]) < 1e-8*max(1, abs(v[0]*v[1])):
                    cands.append(v/np.sqrt(v[0]*v[1]))
            elif len(null) == 2:
                a, b = null
                p = np.array([b[0]*b[1]-b[2]*b[3], a[0]*b[1]+b[0]*a[1]-a[2]*b[3]-b[2]*a[3], a[0]*a[1]-a[2]*a[3]])
                if np.abs(p).max() > 1e-12:
                    for s_ in np.roots(p):
                        v = a + s_*b
                        if abs(v[0]*v[1]) > 1e-12: cands.append(v/np.sqrt(v[0]*v[1]))
            for v in cands:
                L = (B2*v[0] - A2*v[1])/2
                if np.linalg.norm(L) < 1e-9: continue
                if is_square(mul(L, L) + T4): addrow(L)
old = 0
for Z in rows:
    idx = np.where(np.abs(Z) > 1e-8)[0] - OFF
    if all(e % D == 0 for e in idx): old += 1
print('K', K, 'MMAX', MMAX, 'rows', len(rows), 'of which pulled back from z:', old)
for Z in rows:
    idx = np.where(np.abs(Z) > 1e-8)[0]
    print({int(i-OFF): complex(np.round(Z[i], 5)) for i in idx})
