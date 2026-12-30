import numpy as np
import scipy.linalg as sla
import mpmath as mp
from pathlib import Path
import sys,json
sys.path.insert(0,"outputs")
from check_seven import equations,matrices
n=17
a,w=np.load("work/base17.npy").reshape((2,n))
p,y,v,u=np.load("work/seed17.npy")
x=np.array([a,w,p,y,v,u]).T.copy()
def jc(x):
    ans=[]
    for i in range(6):
        t=x.astype(complex);t[:,i]+=1j*1.e-25
        ans.append(np.array(equations(*t.T)).imag/1.e-25)
    return np.stack(ans,axis=-1).reshape((49,-1))
J=jc(x)
cols=sla.qr(J,pivoting=True)[2][:49].tolist()
M=np.array([matrices(*r)[0] for r in x]).T
rank=sla.qr(M,pivoting=True)[2][:13].tolist()
print('cond',np.linalg.cond(J[:,cols]),np.linalg.cond(M[:,rank]))
mp.mp.dps=85
t=[mp.mpf(z) for z in x.flatten()]
def eq(t):
    return mp.matrix([sum(r) for r in zip(*(equations(*t[6*i:6*i+6]) for i in range(n)))])
for _ in range(4):
    f=eq(t)
    print(max(map(abs,f)))
    dm=mp.matrix(49,49)
    h=mp.mpf('1e-48')
    for i,k in enumerate(cols):
        q=t[k];t[k]=q+h*1j
        rr=equations(*t[k//6*6:k//6*6+6])
        t[k]=q
        for j,r in enumerate(rr):dm[j,i]=mp.im(r)/h
    diff=mp.lu_solve(dm,f)
    for i,k in enumerate(cols): t[k]-=diff[i]
Path('outputs/seven-seed.json').write_text(json.dumps(dict(coordinates=[[mp.nstr(z,57) for z in t[6*i:6*i+6]] for i in range(n)],minor=cols,rank=rank),indent=2))
