# Session 99: numpy Newton for A^3 B - x C^2 = 1, then mpmath polish
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]))
def F(v):
    a1,a0,b2,b1,b0,c3,c2,c1,c0 = v
    A=np.array([1,a1,a0]); B=np.array([1,b2,b1,b0]); C=np.array([1,c3,c2,c1,c0])
    L=np.convolve(np.convolve(np.convolve(A,A),A),B); R=np.convolve([1,0],np.convolve(C,C))
    d=L-R; out=d[1:9].copy(); return np.append(out, d[9]-1)
def J(v,h=1e-7):
    f0=F(v); M=np.zeros((9,9),complex)
    for k in range(9):
        e=np.zeros(9,complex); e[k]=h; M[:,k]=(F(v+e)-f0)/h
    return M
sols=[]
for trial in range(int(sys.argv[2])):
    v=rng.normal(size=9)+1j*rng.normal(size=9)
    for it in range(100):
        f=F(v)
        if np.linalg.norm(f)<1e-13: break
        try: dv=np.linalg.solve(J(v),-f)
        except Exception: break
        lam=1.0
        while lam>1e-4 and np.linalg.norm(F(v+lam*dv))>np.linalg.norm(f): lam/=2
        v=v+lam*dv
        if not np.all(np.isfinite(v)): break
    if np.all(np.isfinite(v)) and np.linalg.norm(F(v))<1e-12:
        key=np.round(v[0]**9,6)
        if all(abs(key-s[0])>1e-4 for s in sols):
            sols.append((key,v)); print(len(sols), key, np.round(v,6), flush=True)
np.save('tree99.npy', np.array([s[1] for s in sols]))
