import numpy as np, itertools
MON = [(i,j) for i in range(4) for j in range(4) if i+j<=3]
def mat(v):
    P = np.zeros((4,4),complex)
    for k,(i,j) in enumerate(MON): P[i,j] = v[k]
    return P
def ev(P, x, w): return sum(P[i,j]*x**i*w**j for (i,j) in MON)
def dx(P): R=np.zeros((4,4),complex); R[:3,:]=P[1:,:]*np.arange(1,4)[:,None]; return R
def dw(P): R=np.zeros((4,4),complex); R[:,:3]=P[:,1:]*np.arange(1,4)[None,:]; return R
_rng = np.random.default_rng(5)
def fibre(e, g, t, n=9, scale=3.0):
    pts = []; ex, ew, gx, gw = dx(e), dw(e), dx(g), dw(g)
    for trial in range(6000):
        p = _rng.normal(size=2)*scale + 1j*_rng.normal(size=2)*scale
        for it in range(60):
            F = np.array([ev(e,*p), ev(g,*p)-t])
            if np.linalg.norm(F) < 1e-13: break
            Jm = np.array([[ev(ex,*p), ev(ew,*p)], [ev(gx,*p), ev(gw,*p)]])
            try: p = p - np.linalg.solve(Jm, F)
            except Exception: break
            if not np.all(np.isfinite(p)) or np.max(abs(p)) > 1e6: break
        if np.all(np.isfinite(p)) and np.linalg.norm([ev(e,*p), ev(g,*p)-t]) < 1e-10:
            if all(np.linalg.norm(p-q) > 1e-6 for q in pts): pts.append(p)
        if len(pts) == n: break
    return np.array(pts)
def find_sigma(F):
    cF = np.conj(F); res = []
    for (i,j,k) in itertools.permutations(range(len(F)), 3):
        S = np.array([[cF[0][0], cF[0][1], 1], [cF[1][0], cF[1][1], 1], [cF[2][0], cF[2][1], 1]])
        try: Aff = np.linalg.solve(S, np.array([F[i], F[j], F[k]]))
        except Exception: continue
        img = np.array([np.array([c[0], c[1], 1]) @ Aff for c in cF]); perm = []
        for q in img:
            d = np.linalg.norm(F - q, axis=1); m = np.argmin(d)
            if d[m] > 1e-6: break
            perm.append(m)
        if len(perm) == len(F) and len(set(perm)) == len(F): res.append((Aff, tuple(perm)))
    return res
def realinfo(e, g, br):
    bs = np.sort(br.real); ts = [bs[0]-1.0, (bs[0]+bs[1])/2, (bs[1]+bs[2])/2, bs[2]+1.0]
    sig = find_sigma(fibre(e, g, ts[1])); out = []
    for Aff, perm in sig:
        counts = []
        for t in ts:
            F = fibre(e, g, t); img = np.array([np.array([c[0], c[1], 1]) @ Aff for c in np.conj(F)])
            ok = all(np.min(np.linalg.norm(F - q, axis=1)) < 1e-6 for q in img)
            counts.append(int(sum(np.linalg.norm(img[k] - F[k]) < 1e-6 for k in range(len(F)))) if ok else -1)
        out.append(counts)
    return out
def invariant(e, g, t=0.0):
    F = fibre(e, g, t)
    ar = np.array([np.linalg.det(np.array([[a[0],a[1],1],[b[0],b[1],1],[c[0],c[1],1]])) for a,b,c in itertools.combinations(F,3)])
    return np.sum(ar**6)/np.sum(ar**2)**3
