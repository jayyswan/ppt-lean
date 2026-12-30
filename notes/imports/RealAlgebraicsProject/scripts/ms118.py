import numpy as np, itertools
from numpy.polynomial import chebyshev as C
def analyze(n,sgn):
    c=np.zeros(n+1); c[n]=1; c[0]-=sgn   # T_n - sgn
    r=np.sort_complex(C.chebroots(c)).real
    # cluster double roots
    used=[False]*n; dbl=[]; smp=[]
    for i in range(n):
        if used[i]: continue
        js=[j for j in range(i+1,n) if not used[j] and abs(r[j]-r[i])<1e-5]
        if js: used[js[0]]=True; dbl.append((r[i]+r[js[0]])/2)
        else: smp.append(r[i])
        used[i]=True
    d=len(dbl); ks=range(1,n-1)
    L=np.array([[k*b**(k-1) for b in dbl]+[-k*(k-1)*b**(k-2) for b in dbl]+[k*s**(k-1) for s in smp] for k in ks])
    rk=np.linalg.matrix_rank(L,tol=1e-9)
    _,_,Vh=np.linalg.svd(L); K=Vh[rk:].T
    T=K[d:2*d,:]
    dimT=K.shape[1]
    m=min(abs(np.linalg.det(T[list(c)])) for c in itertools.combinations(range(d),dimT))
    print(f"n={n} T_n-({sgn}): double roots d={d}, simple {len(smp)}; W rank {rk}/{n-2}, dim T_W={dimT}; min minor={m:.3e}; discrepancy 3-d={3-d}")
for n in (9,10,11,13):
    for s in (1,-1): analyze(n,s)
