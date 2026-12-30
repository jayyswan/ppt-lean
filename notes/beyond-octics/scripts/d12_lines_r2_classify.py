"""Classify the real lines of d12_lines_r2.py by coordinate relations (zero coordinates, pairs
sigma_i = -sigma_j, equal pairs) along the whole line.  Note D12-two-real.md section 2. [numerical]"""
import numpy as np, importlib.util,sys
sys.path.insert(0,'.')
import d12_lines_r2 as m
from scipy.optimize import least_squares
rng=np.random.default_rng(5)
def allcoords(x):
    y,z=m.coords(x[:12]),m.coords(x[12:])
    Y=np.concatenate([y,np.conj(y[2:])]); Z=np.concatenate([z,np.conj(z[2:])])
    return np.stack([Y,Z],1)  # 12 x 2
from collections import Counter
cnt=Counter()
for t in range(200):
    sol=least_squares(m.fun,rng.normal(size=24),xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
    x=sol.x
    if np.abs(m.fun(x)).max()>1e-10: continue
    C=allcoords(x)
    zero=sum(np.linalg.norm(C[i])<1e-6 for i in range(12))
    neg=sum(np.linalg.norm(C[i]+C[j])<1e-6 for i in range(12) for j in range(i+1,12))
    eq=sum(np.linalg.norm(C[i]-C[j])<1e-6 for i in range(12) for j in range(i+1,12))
    odd=np.abs(m.eqs(x,m.DEG_HI)).max()
    rk,_=m.jac_rank(x)
    cnt[(zero,neg,eq,odd<1e-8,rk)]+=1
for k,v in sorted(cnt.items()): print("zero=%d negpairs=%d eqpairs=%d allodd=%s rank=%d : %d"%(k+(v,)))
