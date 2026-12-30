from check_seven import equations,matrices
import numpy as np
import scipy.linalg as sla
from scipy.optimize import least_squares
import sys
n=14
def eq(a,w,p,v,u):
    y=p*p-1
    j=a*w+a**3
    f=3*a*w+5*a**3
    c=3*a*w*w+10*a**3*w+3*a**5
    rows=equations(a,w,p,y,v,u)[:7]+[p,y]+[a*p**i for i in range(1,7)]
    rows += [j*p,j*y,c*p,c*y,f*p*p,f*p*y,f*y*y]
    for d in (v,u):
        rows.extend([d,a*d,a*p*d,a*p*p*d,a*p**3*d,a*p**4*d,j*d,f*p*d])
    for d in (v*v,v*u,u*u):
        rows.extend([a*d,a*p*d])
    return rows
def calc(x):
    a,w,p,v,u=x.T
    y=p*p-1
    return np.array(eq(a,w,p,v,u)+[p*y,v*p,v*y,u*p,u*y,v*v-1,u*u-1,u*v])
def jac(x):
    ans=[]
    for i in range(5):
        t=x.astype(complex);t[:,i]+=1j*1.e-24
        ans.append(calc(t).imag/1.e-24)
    return np.stack(ans,axis=-1).reshape((52,-1))
def test(i):
    rng=np.random.default_rng(i)
    a=np.cos(np.pi*np.arange(n)/n);a[0]=0
    w=a*a-1;w[0]=1
    p=np.sqrt(2)*np.cos(np.pi*(np.arange(n)+0.5)/n)[rng.permutation(n)]
    x0=np.column_stack([a,w,p,rng.normal(size=(n,2))])
    lim=np.full((n,5),np.inf)
    ub=lim.copy();ub[1:,1]=-.012
    lb=-lim;lb[0,1]=.25
    t=least_squares(lambda x:calc(x.reshape(n,5)).sum(1),x0.flatten(),jac=lambda x:jac(x.reshape(n,5)),bounds=(lb.flatten(),ub.flatten()),gtol=1e-13,xtol=1e-14,ftol=1e-14,max_nfev=400)
    if np.linalg.norm(t.fun)>1e-6:return
    x=t.x.reshape(n,5)
    a,w,p,v,u=x.T
    y=p*p-1
    M,T,N=zip(*(matrices(*row) for row in np.column_stack([a,w,p,y,v,u])))
    M=np.array(M).T
    z=np.sum(T,0).reshape(2,2)
    zz=np.sum(N,0).reshape(2,2)
    ranks=[sla.svdvals(q)[-1] for q in [np.array([1+0*p,p,p**2,p**3,p**4,p**5,p**6,a*a*(p*p+1)]),z,zz,t.jac]]
    L=np.array([1+0*p,a,a*p,a*p*p,a*p**3,a*p**4])
    D=sla.null_space(np.vstack((np.column_stack((L,np.zeros(6))),np.r_[p,0],np.r_[y,0])))
    f=3*a*w+5*a**3
    Q=np.block([[np.diag(a),M[-2,:,None]],[M[-2,None,:],np.zeros((1,1))]])
    C=np.block([[np.diag(3*a*p),M[-1,:,None]],[M[-1,None,:],np.zeros((1,1))]])
    q=D.T@Q@D;c=D.T@C@D
    ev=sla.eigvals(c,q)
    ranks.append(np.min(np.abs(ev[:,None]-ev[None,:]+np.eye(len(ev)))))
    ranks.append(sla.svdvals(q)[-1])
    return min(ranks),ranks,x
if __name__=='__main__':
    best=0
    for i in range(int(sys.argv[1])):
        r=test(i)
        if r and r[0]>best:
            print(i,r[:2],abs(r[2]).max(),flush=True)
            best=r[0]
            np.save('work/c14.npy',r[-1])
