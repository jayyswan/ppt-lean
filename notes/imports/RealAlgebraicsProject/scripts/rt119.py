# Session 119: PGammaL(2,8) covers phi = k x prod(x-b)^2/prod(x-a)^2 in ROOT coordinates (better conditioned than sys118).
# Branch values: 0 (2^4 1, simple point x=0), oo (2^4 1, simple point x=oo), m (3^2 1^3, triple points t1=1, t2), 1 (3^2 1^3, t3, t4).
# Unknowns z = (a1..a4, b1..b4, t2, t3, t4, k); equations l(t_j)=0, l'(t_j)=0 (l = phi'/phi), phi(t1)=phi(t2)=m, phi(t3)=phi(t4)=1.
import numpy as np
def unpack(z): return z[0:4],z[4:8],np.array([1.0+0j,z[8],z[9],z[10]]),z[11]
def phi(z,x):
    a,b,t,k=unpack(z); x=np.asarray(x,complex)
    return k*x*np.prod((x[...,None]-b)**2,axis=-1)/np.prod((x[...,None]-a)**2,axis=-1)
def H(z,m):
    a,b,t,k=unpack(z)
    l=1/t+2*np.sum(1/(t[:,None]-b),1)-2*np.sum(1/(t[:,None]-a),1)
    lp=-1/t**2-2*np.sum(1/(t[:,None]-b)**2,1)+2*np.sum(1/(t[:,None]-a)**2,1)
    ph=phi(z,t)
    return np.concatenate([l,lp*t,[ph[0]/m-1,ph[1]/m-1,ph[2]-1,ph[3]-1]])
def J(z,m):
    f=H(z,m); Jm=np.empty((12,12),complex)
    for j in range(12):
        h=1e-7*(abs(z[j])+1e-3); e=np.zeros(12,complex); e[j]=h; Jm[:,j]=(H(z+e,m)-f)/h
    return f,Jm
def newton(z,m,it=12,tol=1e-13):
    for i in range(it):
        f,Jm=J(z,m); D=np.abs(z)+1e-12; d=np.linalg.solve(Jm*D[None,:],-f)*D; z=z+d
        if np.linalg.norm(d)<tol*(1+np.linalg.norm(z)): return z,True
    return z,False
def corr(z,m,it=6):
    ds=[]
    for i in range(it):
        f,Jm=J(z,m)
        D=np.abs(z)+1e-12
        try: d=np.linalg.solve(Jm*D[None,:],-f)*D
        except np.linalg.LinAlgError: return z,False
        z=z+d; ds.append(np.linalg.norm(d/(np.abs(z)+1e-3)))
        if ds[-1]<1e-12: break
    ok=ds[-1]<1e-10 and (len(ds)<2 or ds[1]<0.05*ds[0]+1e-13)
    return z,ok
def spread(z):
    a,b,t,k=unpack(z); r=np.concatenate([a,b,t,[0]])
    return min(abs(r[i]-r[j])/(abs(r[i])+abs(r[j])) for i in range(len(r)) for j in range(i))
def follow(z,path,h0=1/200):
    s=0.0; h=h0; nit=0
    while s<1-1e-15:
        nit+=1
        if nit>20000: raise RuntimeError('too many steps at s=%g'%s)
        h=min(h,1-s); m0=path(s); m1=path(s+h)
        f,Jm=J(z,m0); fm=(H(z,m0*(1+1e-7))-f)/(m0*1e-7)
        D=np.abs(z)+1e-12; dz=np.linalg.solve(Jm*D[None,:],-fm)*D*(m1-m0)
        zn,ok=corr(z+dz,m1)
        rel=np.linalg.norm((zn-z)/(np.abs(z)+1e-3))
        if ok and rel<0.05: z=zn; s+=h; h=min(h*1.4,h0)
        else:
            h/=2
            if h<1e-12: raise RuntimeError("step too small at s=%g"%s)
    return newton(z,path(1.0))[0]
def from118(c):
    # sys118 coefficient vector (a0..a3,b0..b3,u0,u1,v0,v1), phi = x B^2/A^2 monic -> root coordinates with t1 = 1
    A=np.array([c[0],c[1],c[2],c[3],1]); B=np.array([c[4],c[5],c[6],c[7],1])
    Q1=np.array([c[8],c[9],1]); Q2=np.array([c[10],c[11],1])
    P=np.polynomial.polynomial
    a=P.polyroots(A); b=P.polyroots(B); t12=P.polyroots(Q1); t34=P.polyroots(Q2)
    s=t12[0]   # scale x -> s x so that t1 = 1: new phi(x) = old phi(s x) = s x B(sx)^2/A(sx)^2 -> k = s
    return np.concatenate([a/s,b/s,[t12[1]/s,t34[0]/s,t34[1]/s],[s]])
def key(z):
    a,b,t,k=unpack(z); u=sorted([k,k*t[1]],key=lambda c:(round(c.real,7),round(c.imag,7)))
    return tuple(complex(round(c.real,7),round(c.imag,7)) for c in u)
