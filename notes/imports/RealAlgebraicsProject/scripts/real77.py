#!/usr/bin/env python3
"""Session 77: real feasibility of the D_K route for each nonic signature r.
Model K (x) R = R^r x C^s, s = (9 - r)/2; y = (x_1..x_r, z_1..z_s); Tr y^k = sum x^k + 2 Re sum z^k.
(a) real points of D_K = {p1 = Q4 = Q5 = 0} with distinct coordinates (damped min-norm Gauss-Newton);
(b) at a real point Q of Y = {p1 = Q4 = 0}: real directions v with Q + k v in Y (real points of S_Q),
    and for each, the number of real roots of Q5 along the line (always >= 1, odd degree 5).
Usage: python3 real77.py <r> <starts> <seed>
"""
import sys, numpy as np
r = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3])
s = (9 - r) // 2; rng = np.random.default_rng(seed)

def emb(w):  # 9 real parameters -> complex 9-vector of conjugates
    x = w[:r]; z = w[r:r + s] + 1j * w[r + s:]
    return np.concatenate([x, z, np.conj(z)])
def P(y, k): return np.sum(y**k).real
def Q4(y): return 6 * P(y, 4) - P(y, 2)**2
def Q5(y): return 18 * P(y, 5) - 5 * P(y, 2) * P(y, 3)

def gn(F, w, it=200):
    for _ in range(it):
        f = F(w)
        if np.linalg.norm(f) < 1e-13: return w, True
        J = np.zeros((len(f), len(w))); h = 1e-7
        for j in range(len(w)):
            e = np.zeros(len(w)); e[j] = h; J[:, j] = (F(w + e) - F(w - e)) / (2 * h)
        dw = np.linalg.lstsq(J, -f, rcond=None)[0]
        lam = 1.0
        while lam > 1e-4 and np.linalg.norm(F(w + lam * dw)) > np.linalg.norm(f): lam /= 2
        w = w + lam * dw
    return w, np.linalg.norm(F(w)) < 1e-10

def sep(y):
    d = np.abs(y[:, None] - y[None, :]) + np.eye(9) * 1e9
    return d.min()

def norm1(w): return w / np.linalg.norm(emb(w))
FD = lambda w: np.array([P(emb(w), 1), Q4(emb(w)), Q5(emb(w)), np.linalg.norm(emb(w))**2 - 1])
FY = lambda w: np.array([P(emb(w), 1), Q4(emb(w)), np.linalg.norm(emb(w))**2 - 1])

ok = 0
for _ in range(N):
    w, c = gn(FD, rng.standard_normal(9))
    if c and sep(emb(w)) > 1e-3: ok += 1
print('r = %d: real points of D_K with distinct coordinates: %d of %d starts' % (r, ok, N))

# (b) lines through real Q in Y
nl = 0; nq = 0; tally = {}
for _ in range(N):
    wQ, c = gn(FY, rng.standard_normal(9))
    if not (c and sep(emb(wQ)) > 1e-3): continue
    nq += 1; Qy = emb(wQ)
    def FL(wv):
        v = emb(wv)
        co = []
        for k in range(5):  # coefficients of Q4(Q + kappa v) via sampling kappa
            pass
        ks = np.array([0.0, 0.5, -0.5, 1.0, -1.0])
        vals = np.array([Q4(Qy + kk * v) for kk in ks])
        c = np.linalg.solve(np.vander(ks, 5, increasing=True), vals)
        return np.array([P(v, 1), np.sum(Qy * v).real, c[1], c[2], c[3], c[4], np.linalg.norm(v)**2 - 1])
    for _ in range(int(__import__("os").environ.get("VS", "4"))):
        wv, c = gn(FL, rng.standard_normal(9))
        if c:
            v = emb(wv); nl += 1
            ks = np.linspace(-2, 2, 6)
            co = np.polyfit(ks, [Q5(Qy + kk * v) for kk in ks], 5)
            nr = int(np.sum(np.abs(np.roots(co).imag) < 1e-7))
            tally[nr] = tally.get(nr, 0) + 1
            break
print('r = %d: real Q in Y: %d; real lines in Y through Q found: %d; real roots of Q5 on them: %s' % (r, nq, nl, tally))

# (c) joint search: real lines in Y with Q free (Q in Y, v as above)
if len(sys.argv) > 4:
    M = int(sys.argv[4]); found = 0; best = []
    def FJ(w):
        Qy = emb(w[:9]); v = emb(w[9:])
        ks = np.array([0.0, 0.5, -0.5, 1.0, -1.0])
        vals = np.array([Q4(Qy + kk * v) for kk in ks])
        c = np.linalg.solve(np.vander(ks, 5, increasing=True), vals)
        return np.array([P(Qy, 1), P(v, 1), np.sum(Qy * v).real, c[0], c[1], c[2], c[3], c[4],
                         np.linalg.norm(Qy)**2 - 1, np.linalg.norm(v)**2 - 1])
    for _ in range(M):
        w, c = gn(FJ, rng.standard_normal(18), it=400)
        best.append(np.linalg.norm(FJ(w)))
        if c and sep(emb(w[:9])) > 1e-3: found += 1
    print('r = %d: joint search, real lines in Y: %d of %d; smallest residuals %s' % (r, found, M, np.round(sorted(best)[:5], 6)))
    # degeneracy analysis of joint solutions
    rng2 = np.random.default_rng(seed + 7); stats = {}
    for _ in range(M):
        w, c = gn(FJ, rng2.standard_normal(18), it=400)
        if not c: continue
        Qy = emb(w[:9]); v = emb(w[9:])
        tags = []
        for i in range(9):
            if abs(Qy[i]) < 1e-6 and abs(v[i]) < 1e-6: tags.append('zero')
            for j in range(i + 1, 9):
                if abs(Qy[i] - Qy[j]) < 1e-6 and abs(v[i] - v[j]) < 1e-6: tags.append('equal')
                if abs(Qy[i] + Qy[j]) < 1e-6 and abs(v[i] + v[j]) < 1e-6: tags.append('pair')
        key = ','.join(sorted(set('%s%d' % (t, tags.count(t)) for t in tags))) or 'clean'
        stats[key] = stats.get(key, 0) + 1
    print('r = %d: degeneracy types of real lines in Y: %s' % (r, stats))
    # signature of the quadric 18 Tr Q^2 v^2 - P2 Tr v^2 on the real 6-space {Tr v = Tr Qv = Tr Q^3 v = 0}
    # at the Q of each clean real line (S77.3: hyperbolic (3,3) would make T_Q's quadric a Klein quadric over P)
    rng3 = np.random.default_rng(seed + 11); sig = {}
    E = np.eye(9)
    for _ in range(M):
        w, c = gn(FJ, rng3.standard_normal(18), it=400)
        if not c: continue
        Qy = emb(w[:9])
        Lin = np.array([[P(emb(E[j]), 1) for j in range(9)],
                        [np.sum(Qy * emb(E[j])).real for j in range(9)],
                        [np.sum(Qy**3 * emb(E[j])).real for j in range(9)]])
        Bs = np.linalg.svd(Lin)[2][3:].T  # 9 x 6 basis of the kernel
        P2 = P(Qy, 2)
        qf = lambda a: 18 * np.sum(Qy**2 * emb(a)**2).real - P2 * P(emb(a), 2)
        G = np.zeros((6, 6))
        for i in range(6):
            for j in range(6):
                G[i, j] = (qf(Bs[:, i] + Bs[:, j]) - qf(Bs[:, i] - Bs[:, j])) / 4
        ev = np.linalg.eigvalsh(G); key = (int(np.sum(ev > 1e-9)), int(np.sum(ev < -1e-9)))
        sig[key] = sig.get(key, 0) + 1
    print('r = %d: signatures (+, -) of the T_Q quadric at real-line Q: %s' % (r, sig))
