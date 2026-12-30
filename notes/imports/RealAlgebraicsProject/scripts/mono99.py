# Session 99: numerical monodromy of a real member (fibre tracking around the 3 finite branch points).
import numpy as np, pickle, sys
import util99 as U
R = pickle.load(open('real99.pkl','rb')); r = R[int(sys.argv[1])]
e = r['e'].astype(complex); g = r['g'].astype(complex); bs = r['br']
ex, ew, gx, gw = U.dx(e), U.dw(e), U.dx(g), U.dw(g)
def newt(p, t):
    for _ in range(30):
        F = np.array([U.ev(e,*p), U.ev(g,*p)-t])
        if np.linalg.norm(F) < 1e-13: break
        Jm = np.array([[U.ev(ex,*p), U.ev(ew,*p)], [U.ev(gx,*p), U.ev(gw,*p)]]); p = p - np.linalg.solve(Jm, F)
    return p
def track(pts, path, n=2000):
    pts = pts.copy()
    for s in range(1, n+1):
        t = path(s/n); pts = np.array([newt(p, t) for p in pts])
    return pts
t0 = -1 + 2j
F0 = U.fibre(e, g, t0)
assert len(F0) == 9
perms = []
for b in bs:
    rr = 0.08; c = b + rr*(t0-b)/abs(t0-b); ang0 = np.angle(t0-b)
    P = track(F0, lambda s: t0 + (c-t0)*s)
    P = track(P, lambda s: b + rr*np.exp(1j*(ang0 + 2*np.pi*s)), 3000)
    P = track(P, lambda s: c + (t0-c)*s)
    perm = [int(np.argmin(np.linalg.norm(F0 - q, axis=1))) for q in P]
    assert len(set(perm)) == 9; perms.append(perm)
print([ [k+1 for k in p] for p in perms ])
