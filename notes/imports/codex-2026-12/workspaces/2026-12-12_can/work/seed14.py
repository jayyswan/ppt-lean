import numpy as np
import scipy.linalg as sla
import mpmath as mp
from pathlib import Path
import sys,json
sys.path.insert(0,"outputs")
from c14 import eq as equations
n=14
x=np.load("work/c14.npy")
def jc(x):
    ans=[]
    for i in range(5):
        t=x.astype(complex);t[:,i]+=1j*1.e-25
        ans.append(np.array(equations(*t.T)).imag/1.e-25)
    return np.stack(ans,axis=-1).reshape((44,-1))
J=jc(x)
cols=sla.qr(J,pivoting=True)[2][:44].tolist()
a,w,p,v,u=x.T
M=np.array([np.ones(n),p,p**2,p**3,p**4,p**5,p**6,a*a*(p*p+1)])
rank=sla.qr(M,pivoting=True)[2][:8].tolist()
print('cond',np.linalg.cond(J[:,cols]),np.linalg.cond(M[:,rank]))
mp.mp.dps=95
t=[mp.mpf(z) for z in x.flatten()]
def eq(t):
    return mp.matrix([sum(r) for r in zip(*(equations(*t[5*i:5*i+5]) for i in range(n)))])
for _ in range(4):
    f=eq(t)
    print(max(map(abs,f)))
    dm=mp.matrix(44,44)
    h=mp.mpf('1e-54')
    for i,k in enumerate(cols):
        q=t[k];t[k]=q+h*1j
        rr=equations(*t[k//5*5:k//5*5+5])
        t[k]=q
        for j,r in enumerate(rr):dm[j,i]=mp.im(r)/h
    diff=mp.lu_solve(dm,f)
    for i,k in enumerate(cols): t[k]-=diff[i]
Path('outputs/seven-14.json').write_text(json.dumps(dict(coordinates=[[mp.nstr(z,90) for z in t[5*i:5*i+5]] for i in range(n)],minor=cols,rank=rank),indent=2))
