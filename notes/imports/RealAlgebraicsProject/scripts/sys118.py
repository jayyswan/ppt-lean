# Session 118: system for genus-0 PGammaL(2,8) covers phi = x B^2/A^2 (A, B monic quartics),
# branch: lambda=0 (2^4 1, simple point x=0), lambda=oo (2^4 1, simple point x=oo), lambda=m and lambda=1 (3^2 1^3, triple points = roots of Q1, Q2)
import sympy as sp, numpy as np
x=sp.symbols('x')
V=sp.symbols('a0 a1 a2 a3 b0 b1 b2 b3 u0 u1 v0 v1'); m=sp.symbols('m')
a0,a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1=V
A=x**4+a3*x**3+a2*x**2+a1*x+a0
B=x**4+b3*x**3+b2*x**2+b1*x+b0
Q1=x**2+u1*x+u0; Q2=x**2+v1*x+v0
W=sp.expand(A*B+2*x*(A*sp.diff(B,x)-sp.diff(A,x)*B))
eqs=[c for c in sp.Poly(sp.expand(W-(Q1*Q2)**2),x).all_coeffs() if c!=0]
def rem(P,Q):
    c=sp.Poly(sp.rem(sp.expand(P),Q,x),x).all_coeffs(); return [0]*(2-len(c))+c
for Q,p in ((Q1,m),(Q2,1)):
    eqs+= [sp.expand(c) for c in rem(x*B**2-p*A**2,Q)]
F=sp.lambdify([V,m],eqs,'numpy')
J=sp.lambdify([V,m],sp.Matrix(eqs).jacobian(V),'numpy')
dFm=sp.lambdify([V,m],[sp.diff(e,m) for e in eqs],'numpy')
def esolve(Jm,b):
    r=1/np.linalg.norm(Jm,axis=1); Jr=Jm*r[:,None]; c=1/np.linalg.norm(Jr,axis=0)
    return np.linalg.solve(Jr*c[None,:],b*r)*c
def newton(z,mval,it=20,tol=1e-12):
    for k in range(it):
        f=np.array(F(z,mval),dtype=complex); d=esolve(np.array(J(z,mval),dtype=complex),-f); z=z+d
        if np.linalg.norm(d)<tol*(1+np.linalg.norm(z)): return z,True
    return z,False
def cond(z,mm):
    sv=np.linalg.svd(np.array(J(z,mm),dtype=complex),compute_uv=False); return sv[0]/sv[-1]
def corr(z,mm,it=6):
    ds=[]
    for k in range(it):
        f=np.array(F(z,mm),dtype=complex); d=esolve(np.array(J(z,mm),dtype=complex),-f); z=z+d
        ds.append(np.linalg.norm(d)/(1+np.linalg.norm(z)))
        if ds[-1]<1e-11: break
    ok=ds[-1]<1e-9 and (len(ds)<2 or ds[1]<0.1*ds[0]+1e-12)
    return z,ok
def follow(z,path,nsteps=400):
    s=0.0; h=1.0/nsteps
    while s<1-1e-15:
        h=min(h,1-s); m0=path(s); m1=path(s+h)
        dz=esolve(np.array(J(z,m0),dtype=complex),-np.array(dFm(z,m0),dtype=complex))*(m1-m0)
        zn,ok=corr(z+dz,m1)
        if ok and np.linalg.norm(zn-z)<0.02*(1+np.linalg.norm(z)):
            z=zn; s+=h; h=min(h*1.3,1.0/nsteps)
        else:
            h/=2
            if h<1e-10: raise RuntimeError("step too small at s=%g"%s)
    return newton(z,path(1.0),it=30,tol=1e-14)[0]
def critvals(z):
    A,B,Q1,Q2=polys(z)
    N=Pn.polymulx(Pn.polymul(B,B)); D=Pn.polymul(A,A)
    Wr=Pn.polysub(Pn.polymul(Pn.polyder(N),D),Pn.polymul(N,Pn.polyder(D)))
    cr=Pn.polyroots(Wr); return Pn.polyval(cr,N)/Pn.polyval(cr,D)
def genuine(z,mm,tol=1e-4):
    cv=critvals(z); big=np.sum(abs(cv)>1e6); c0=np.sum(abs(cv)<tol); c1=np.sum(abs(cv-1)<tol); cm=np.sum(abs(cv-mm)<tol)
    return big==4 and c0==4 and c1==4 and cm==4
def polys(z):
    a0,a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1=z
    return np.array([a0,a1,a2,a3,1]),np.array([b0,b1,b2,b3,1]),np.array([u0,u1,1]),np.array([v0,v1,1])
from numpy.polynomial import polynomial as Pn
def good(z,tol=1e-6):
    A,B,Q1,Q2=polys(z)
    allr=list(Pn.polyroots(A))+list(Pn.polyroots(B))+list(Pn.polyroots(Q1))+list(Pn.polyroots(Q2))+[0]
    return min(abs(allr[i]-allr[j]) for i in range(len(allr)) for j in range(i))>tol
def from_old(z11,p1,p2):
    a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1=z11; al=p2
    return np.array([1/al**4,a1/al**3,a2/al**2,a3/al,b0/al**4,b1/al**3,b2/al**2,b3/al,u0/al**2,u1/al,v0/al**2,v1/al])
