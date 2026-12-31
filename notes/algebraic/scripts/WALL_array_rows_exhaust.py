"""All Laurent rows for the four columns of Array Five Rows §2.

A row Z = L^2 (column T_1 = 0) fits column k iff (L_k - L)(L_k + L) = T_k.
For Laurent L, L_k the factor A_k = L_k - L is a unit times a product of
roots of T_k: A_k = kappa z^m prod_{rho in S}(z - rho), and then
L = (T_k/A_k - A_k)/2. We enumerate (m, S) for columns 2,3,4 (|m| <= MMAX),
solve L_2 = L_3 for (kappa_2, kappa_3) numerically (linear system plus
kappa*kappa^{-1} = 1), and test column 4. Every Laurent row of the curve
Gamma over Qbar[z, 1/z] with |m| <= MMAX arises this way.
"""
import numpy as np, itertools, sys
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
om = np.exp(2j*np.pi/3); c = 2*np.sqrt(3) - 2
ts = [1, om**2, om]
OFF = 20  # coefficient vector index offset: entry e <-> z^(e-OFF)
def lp(coeffs_low, low):  # dict-free Laurent poly as array
    v = np.zeros(2*OFF+1, complex); v[low+OFF: low+OFF+len(coeffs_low)] = coeffs_low; return v
def mul(a, b):
    r = np.convolve(a, b)[OFF:OFF+2*OFF+1]; return r
def T(t):  # t z^2 + c + 1/(t z^2): numerator t z^4 + c z^2 + 1/t over z^2
    return lp([1/t, 0, c, 0, t], -2)
def roots(t):
    return np.roots([t, 0, c, 0, 1/t])
def choices(t):
    rts = roots(t); out = []
    num = np.array([t, 0, c, 0, 1/t])  # descending
    for r in range(5):
        for S in itertools.combinations(range(4), r):
            P = np.array([1+0j])
            for i in S: P = np.convolve(P, [1, -rts[i]])
            Q = np.array([t+0j])
            for i in set(range(4)) - set(S): Q = np.convolve(Q, [1, -rts[i]])
            for m in range(-MMAX, MMAX+1):
                # A = z^m P(z), T/A = z^{-2-m} Q(z)
                A = lp(P[::-1], m); B = lp(Q[::-1], -2-m)
                out.append((S, m, A, B))
    return out
C = [choices(t) for t in ts]
rows = []
def addrow(L):
    Z = mul(L, L)
    for R in rows:
        if np.linalg.norm(R - Z) < 1e-7: return
    rows.append(Z)
for (S2, m2, A2, B2) in C[0]:
    for (S3, m3, A3, B3) in C[1]:
        # L = (B2/k2 - k2 A2)/2 = (B3/k3 - k3 A3)/2 ; unknowns x=1/k2,y=k2,u=1/k3,v=k3
        M = np.stack([B2, -A2, -B3, A3], axis=1)
        nz = np.where(np.abs(M).sum(axis=1) > 1e-12)[0]
        M = M[nz]
        U, s, Vh = np.linalg.svd(M)
        null = Vh[np.sum(s > 1e-9):].conj()
        if len(null) == 0: continue
        cands = []
        if len(null) == 1:
            v = null[0]
            if abs(v[0]*v[1]) > 1e-12 and abs(v[2]*v[3]) > 1e-12:
                # scale lam: lam^2 v0 v1 = 1 and lam^2 v2 v3 = 1
                if abs(v[0]*v[1] - v[2]*v[3]) < 1e-8*max(1, abs(v[0]*v[1])):
                    lam = 1/np.sqrt(v[0]*v[1]); cands.append(lam*v)
        else:
            # 2-dim nullspace: solve two quadrics in P^1 numerically
            a, b = null[0], null[1]
            # (a0+s b0)(a1+s b1) = (a2+s b2)(a3+s b3) -> quadratic in s, then scale
            p = np.array([b[0]*b[1]-b[2]*b[3], a[0]*b[1]+b[0]*a[1]-a[2]*b[3]-b[2]*a[3], a[0]*a[1]-a[2]*a[3]])
            for s_ in (np.roots(p) if np.abs(p).max() > 1e-12 else []):
                v = a + s_*b
                if abs(v[0]*v[1]) > 1e-12:
                    cands.append(v/np.sqrt(v[0]*v[1]))
        for v in cands:
            x, y = v[0], v[1]
            L = (B2*x - A2*y)/2
            if np.linalg.norm(L) < 1e-9: continue
            # column 4: exists (S4,m4,k4) with L = (B4/k4 - k4 A4)/2: check L^2 + T4 is a square directly
            Z4 = mul(L, L) + T(ts[2])
            # square test: numerator polynomial has all roots of even multiplicity -> compare with square of sqrt series
            idx = np.where(np.abs(Z4) > 1e-9)[0]
            if len(idx) == 0: continue
            poly = Z4[idx[0]:idx[-1]+1][::-1]
            if (len(poly)-1) % 2: continue
            # polynomial square root by power series
            n = (len(poly)-1)//2; r = np.zeros(n+1, complex); r[0] = np.sqrt(poly[0])
            for k in range(1, n+1):
                r[k] = (poly[k] - sum(r[i]*r[k-i] for i in range(1, k)))/(2*r[0])
            if np.linalg.norm(np.convolve(r, r) - poly) < 1e-6*max(1, np.abs(poly).max()):
                addrow(L)
print('MMAX', MMAX, 'distinct rows Z found:', len(rows))
for Z in rows:
    idx = np.where(np.abs(Z) > 1e-9)[0]
    print({int(i-OFF): complex(np.round(Z[i], 6)) for i in idx})
