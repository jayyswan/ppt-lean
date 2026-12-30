import numpy as np
import scipy.linalg as sla
from scipy.optimize import least_squares
import sys
n=int(sys.argv[1])
np.set_printoptions(precision=5,suppress=True)
a=np.cos(np.pi*np.arange(n)/n);a[0]=0
w=a*a-1;w[0]=1
from math import comb
def hs(t):
    aa,ww=t.reshape((2,n))
    return np.array([sum(comb(k,2*l)*(aa**(k-2*l)@ww**l) for l in range(k//2+1))/k for k in range(1,8)])
t=least_squares(hs,np.r_[a,w]+0.09*np.random.default_rng(563).normal(size=2*n),gtol=1e-14,xtol=1e-14,ftol=1e-14,max_nfev=150)
a,w=t.x.reshape((2,n))
print('base',a,w,hs(t.x))
np.save('work/base%d'%n,t.x)
one=np.ones(n)
j=a*(w+a*a)
c=a*(w*w+(10/3)*a*a*w+a**4)
f=a*(w+5/3*a*a)
q=w+3*a*a
g=w*w+10*a*a*w+5*a**4
L=np.stack([one,a,j,c])
B=sla.null_space(L)
def equations(x):
    p,y=B@x.reshape(2,-1).T if False else x.reshape(2,-1)@B.T
    sq=np.array([p*p,p*y,y*y])
    return np.r_[sq@a,sq@f,np.array([p**3,p*p*y,p*y*y,y**3])@a, [p@p-1,p@y,y@y-1]]
def jacpy(x):
    p,y=x.reshape(2,-1)@B.T
    z=np.zeros(n)
    def dj(b):
        return [[2*b*p,z],[b*y,b*p],[z,2*b*y]]
    return np.array(dj(a)+dj(f)+[[3*a*p*p,z],[2*a*p*y,a*p*p],[a*y*y,2*a*y*p],[z,3*a*y*y]]+dj(one)).reshape(13,2,n).__matmul__(B).reshape(13,-1)
def solve(seed):
    rng=np.random.default_rng(seed)
    init=sla.orth(rng.normal(size=(n-4,2))).T.flatten()
    res=least_squares(equations,init,jac=jacpy,gtol=1e-14,ftol=1e-14,xtol=1e-14,max_nfev=100)
    if np.linalg.norm(res.fun)>1e-7:return None
    p,y=res.x.reshape(2,-1)@B.T
    LA=np.array([one,a,j,f*p,a*p,a*y,a*p*p,a*p*y,a*y*y,p,y])
    M=sla.null_space(LA)
    def vu(x):
        v,u=x.reshape(2,-1)@M.T
        sq=np.array([v*v,v*u,u*u])
        return np.r_[sq@a,sq@(a*p),[v@v-1,v@u,u@u-1]]
    def jacvu(x):
        v,u=x.reshape(2,-1)@M.T
        z=np.zeros(n)
        def dj(b):
            return [[2*b*v,z],[b*u,b*v],[z,2*b*u]]
        return ((np.array(dj(a)+dj(a*p)+dj(one)))@M).reshape(9,-1)
    init=sla.orth(rng.normal(size=(M.shape[1],2))).T.flatten()
    t=least_squares(vu,init,jac=jacvu,gtol=1e-14,ftol=1e-14,xtol=1e-14,max_nfev=100)
    if np.linalg.norm(t.fun)>1e-7:return None
    v,u=t.x.reshape(2,-1)@M.T
    ranks=[np.linalg.svd(x,compute_uv=False)[-1] for x in [jacpy(res.x),jacvu(t.x),LA,np.array([one,a,a*p,a*y,a*p*p,a*p*y,a*y*y,a*v,a*p*v,a*u,a*p*u,j,f*p]),np.array([v,u])@np.array([c,f*y]).T,np.array([p,y])@np.array([q,g]).T]]
    return min(ranks),ranks,np.array([p,y,v,u])
if __name__=='__main__':
    best=0
    for i in range(int(sys.argv[2])):
        rr=solve(i)
        if rr is not None and rr[0]>best:
            print(i,rr[:2],flush=True)
            best=rr[0]
            np.save('work/seed%d'%n,rr[-1])

