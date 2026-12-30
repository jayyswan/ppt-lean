# Session 99: the (2,2,2,3) PSL(2,8) family in plane-cubic normal form E: e(x,w)=0, f = g(x,w) (e, g cubic).
# Start: C3-symmetric member e = w^3 - B(x), g = A(x) w from the dessin A^3 B - x C^2 = 1 (over Q(sqrt-3)).
# Continuation in the branch configuration t^3 + p t + q (critical values), gauge fixed by 8 random linear equations.
import numpy as np, sys, pickle
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 7)
def pmul(P, Q):
    R = np.zeros((P.shape[0]+Q.shape[0]-1, P.shape[1]+Q.shape[1]-1), complex)
    for i in range(P.shape[0]):
        for j in range(P.shape[1]):
            if P[i,j] != 0: R[i:i+Q.shape[0], j:j+Q.shape[1]] += P[i,j]*Q
    return R
def trunc(P, n=4):
    R = np.zeros((n,n), complex); a = min(n,P.shape[0]); b = min(n,P.shape[1]); R[:a,:b] = P[:a,:b]; return R
def compose(P, M, v):  # P(x,w) with x = M00 X + M01 W + v0, w = M10 X + M11 W + v1
    X = np.zeros((2,2),complex); X[0,0]=v[0]; X[1,0]=M[0,0]; X[0,1]=M[0,1]
    Wp = np.zeros((2,2),complex); Wp[0,0]=v[1]; Wp[1,0]=M[1,0]; Wp[0,1]=M[1,1]
    Xp = [np.ones((1,1),complex)]; Wq = [np.ones((1,1),complex)]
    for k in range(3): Xp.append(pmul(Xp[-1],X)); Wq.append(pmul(Wq[-1],Wp))
    R = np.zeros((4,4),complex)
    for i in range(4):
        for j in range(4):
            if i+j<=3 and P[i,j]!=0: R += P[i,j]*trunc(pmul(Xp[i],Wq[j]))
    return R
MON = [(i,j) for i in range(4) for j in range(4) if i+j<=3]
def vec(P): return np.array([P[i,j] for (i,j) in MON])
def mat(v):
    P = np.zeros((4,4),complex)
    for k,(i,j) in enumerate(MON): P[i,j] = v[k]
    return P
def ev(P, x, w): return sum(P[i,j]*x**i*w**j for (i,j) in MON)
def dx(P): R=np.zeros((4,4),complex); R[:3,:]=P[1:,:]*np.arange(1,4)[:,None]; return R
def dw(P): R=np.zeros((4,4),complex); R[:,:3]=P[:,1:]*np.arange(1,4)[None,:]; return R
# ---- symmetric start
sol = np.load('tree99.npy')[int(sys.argv[2]) if len(sys.argv) > 2 else 0]
a1,a0,b2,b1,b0,c3,c2,c1,c0 = sol
A = np.array([a0,a1,1]); B = np.array([b0,b1,b2,1]); C = np.array([c0,c1,c2,c3,1])  # low->high
e0 = np.zeros((4,4),complex); e0[0,3] = 1; e0[:4,0] -= B
g0 = np.zeros((4,4),complex); g0[:3,1] = A
crit = []
for xc in np.roots(C[::-1]):
    Bx = np.polyval(B[::-1], xc)
    for k in range(3):
        w = Bx**(1/3)*np.exp(2j*np.pi*k/3); crit.append((xc, w))
crit = np.array(crit)
om = np.exp(2j*np.pi/3)
def critvals(e, g, pts): return np.array([ev(g, x, w) for x, w in pts])
# random affine gauge
M = rng.normal(size=(2,2)) + 1j*rng.normal(size=(2,2)); v = rng.normal(size=2) + 1j*rng.normal(size=2)
Mi = np.linalg.inv(M)
# new coords (X,W): (x,w) = Mi((X,W) - v)
e1 = compose(e0, Mi, -Mi@v); g1 = compose(g0, Mi, -Mi@v)
crit1 = np.array([M@p + v for p in crit])
tv = critvals(e1, g1, crit1)
br0 = np.array([1, om, om**2])
grp = np.array([np.argmin(abs(br0 - t)) for t in tv])
assert np.max(abs(br0[grp] - tv)) < 1e-8, tv
# ---- system
L = rng.normal(size=(8,20)) + 1j*rng.normal(size=(8,20))
u0 = np.concatenate([vec(e1), vec(g1)]); rhs = L@u0
def unpack(z):
    e = mat(z[:10]); g = mat(z[10:20]); pts = z[20:44].reshape(12,2); return e, g, pts
def Fsys(z, br):
    e, g, pts = unpack(z); J = dx(g)*0
    gx, gw, ex, ew = dx(g), dw(g), dx(e), dw(e)
    out = []
    for k,(x,w) in enumerate(pts):
        out.append(ev(e,x,w)); out.append(ev(gx,x,w)*ev(ew,x,w) - ev(gw,x,w)*ev(ex,x,w))
        out.append(ev(g,x,w) - br[grp[k]])
    out.extend(L@z[:20] - rhs)
    return np.array(out)
def Jac(z, br, h=1e-8):
    f0 = Fsys(z, br); Jm = np.zeros((len(f0), len(z)), complex)
    for k in range(len(z)):
        dz = np.zeros(len(z), complex); dz[k] = h; Jm[:,k] = (Fsys(z+dz, br) - f0)/h
    return Jm
def newton(z, br, tol=1e-11, it=30):
    for _ in range(it):
        f = Fsys(z, br)
        if np.linalg.norm(f) < tol: return z, True
        z = z + np.linalg.lstsq(Jac(z, br), -f, rcond=None)[0]
    return z, np.linalg.norm(Fsys(z, br)) < tol
z0 = np.concatenate([u0, crit1.reshape(-1)])
print('start residual', np.linalg.norm(Fsys(z0, br0)))
def track(z, path, br_start, steps=400):
    br = br_start.copy()
    for s in range(1, steps+1):
        p, q = path(s/steps)
        r = np.roots([1, 0, p, q])
        # match roots to previous by proximity
        nb = np.empty(3, complex); used = set()
        for i in range(3):
            j = min((j for j in range(3) if j not in used), key=lambda j: abs(r[j]-br[i])); used.add(j); nb[i] = r[j]
        if np.max(abs(nb - br)) > 0.2: raise RuntimeError('step too big')
        z2, ok = newton(z, nb)
        if not ok: raise RuntimeError('newton failed at %d' % s)
        z, br = z2, nb
    return z, br
if __name__ == '__main__' and len(sys.argv) > 3:
    kappa = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    path = lambda tau: (-3*tau, (2*tau-1) + 1j*kappa*tau*(1-tau))
    # at tau=0: t^3 - 1 (roots 1, om, om^2)  OK
    z, br = track(z0, path, br0, steps=int(sys.argv[4]) if len(sys.argv) > 4 else 300)
    print('end branch points', np.round(br, 10), 'residual', np.linalg.norm(Fsys(z, br)))
    pickle.dump(dict(z=z, br=br, grp=grp, L=L, rhs=rhs), open('end_%s_%s_%s.pkl' % (sys.argv[1], sys.argv[2], sys.argv[3]), 'wb'))
