from check_seven import equations,matrices
import numpy as np
import scipy.linalg as sla
from scipy.optimize import least_squares
import itertools,sys
n=int(sys.argv[1])
def jac(x):
    x=x.reshape((n,6))
    ans=[]
    for i in range(2,6):
        t=x.astype(complex);t[:,i]+=1j*1.e-24
        ans.append(np.array(equations(*t.T)[7:]).imag/1.e-24)
    return np.stack(ans,axis=-1).reshape((42,-1))
def run(x):
    a,w,p,y,v,u=x.T
    r=x[:,2:]
    j=jac(x)
    jm=r.T@r
    inds=np.triu_indices(4)
    v1=jm[inds]-np.eye(4)[inds]
    jnorm=np.array([(r[:,i,None]*np.eye(4)[k]+r[:,k,None]*np.eye(4)[i]).flatten() for i,k in zip(*inds)])
    return np.r_[np.array(equations(*x.T)[7:]).sum(1),v1],np.vstack([j,jnorm])
def test(i):
    base=np.load('work/base%d.npy'%n).reshape(2,n).T
    x0=np.hstack([base,sla.orth(np.random.default_rng(i).normal(size=(n,4)))])
    def full(x):
        return np.hstack([base,x.reshape((n,4))])
    t=least_squares(lambda x:run(full(x))[0],x0[:,2:].flatten(),jac=lambda x:run(full(x))[1],gtol=1.e-13,ftol=1.e-14,xtol=1.e-14,max_nfev=100)
    if np.linalg.norm(t.fun)>1e-6:return
    x=full(t.x)
    a,w,p,y,v,u=x.T
    M,T,N=zip(*(matrices(*row) for row in x))
    M=np.array(M).T
    z=np.sum(T,0).reshape(2,2)
    zz=np.sum(N,0).reshape(2,2)
    ranks=[sla.svdvals(q)[-1] for q in [M[:9],np.c_[M[:7],np.zeros(7)],z,zz,t.jac]]
    L=M[:7]
    LM=[[0,0,0,0,1,0,0],[0,0,0,0,0,0,0]]
    D=sla.null_space(np.vstack((np.column_stack((L,np.zeros(7))),np.r_[p,0],np.r_[y,0])))
    f=3*a*w+5*a**3
    Q=np.block([[np.diag(a),M[-2,:,None]],[M[-2,None,:],np.zeros((1,1))]])
    C=np.block([[np.diag(3*a*p),M[-1,:,None]],[M[-1,None,:],np.zeros((1,1))]])
    q=D.T@Q@D;c=D.T@C@D
    ev=sla.eigvals(c,q)
    ranks.append(np.min(np.abs(ev[:,None]-ev[None,:]+np.eye(len(ev)))))
    ranks.append(sla.svdvals(q)[-1])
    return min(ranks),ranks,x
best=0
for i in range(int(sys.argv[2])):
    r=test(i)
    if r and r[0]>best:
        print(i,r[:2],flush=True)
        best=r[0]
        np.save('work/seed%d'%n,r[-1][:,2:].T)
