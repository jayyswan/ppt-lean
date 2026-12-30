# Session 120: the genus-0 PGammaL(2,8) family in a REAL normal form.
# phi(x) = x B(x)^2 / A(x)^2, A, B real monic quartics (k = 1 by real x-scaling);
# inv branch values 0, oo (fibres 2^4 1), outer pair e^{+-i alpha} (fibres 3^2 1^3, triple points t1, t2 over e^{i alpha}).
# Unknowns (12 real): A0..A3, B0..B3, t1, t2 (complex). Equations (6 complex): l(t)=0, l'(t)=0 at t1, t2; phi(t1)=phi(t2)=e^{i alpha}.
# Usage: python3 real120.py search <alpha> <starts> <seed>   (random real starts, prints distinct genuine solutions, saves real120_<alpha>.npy)
import numpy as np, sys
P=np.polynomial.polynomial
def polys(u):
    A=np.r_[u[0:4],1.0]; B=np.r_[u[4:8],1.0]; return A,B
def F(u,al):
    A,B=polys(u); t=np.array([u[8]+1j*u[9],u[10]+1j*u[11]])
    Av=P.polyval(t,A); Bv=P.polyval(t,B); A1=P.polyval(t,P.polyder(A)); B1=P.polyval(t,P.polyder(B))
    A2=P.polyval(t,P.polyder(A,2)); B2=P.polyval(t,P.polyder(B,2))
    l=1/t+2*B1/Bv-2*A1/Av
    lp=-1/t**2+2*(B2/Bv-(B1/Bv)**2)-2*(A2/Av-(A1/Av)**2)
    ph=t*Bv**2/Av**2
    e=np.exp(1j*al)
    out=np.concatenate([l*t,lp*t*t,ph/e-1])
    return np.concatenate([out.real,out.imag])
def Jac(u,al):
    f=F(u,al); Jm=np.empty((12,12))
    for j in range(12):
        h=1e-7*(abs(u[j])+1e-3); e=np.zeros(12); e[j]=h; Jm[:,j]=(F(u+e,al)-f)/h
    return f,Jm
def solve(u,al,it=60):
    lam=1e-3
    for i in range(it):
        f,Jm=Jac(u,al); n0=np.linalg.norm(f)
        if not np.all(np.isfinite(Jm)): return u,False
        try: d=np.linalg.lstsq(Jm.T@Jm+lam*np.eye(12),-Jm.T@f,rcond=None)[0]
        except Exception: return u,False
        un=u+d; fn=F(un,al)
        if np.all(np.isfinite(fn)) and np.linalg.norm(fn)<n0: u=un; lam=max(lam/3,1e-12)
        else: lam*=5
        if np.linalg.norm(fn)<1e-13: return un,True
        if lam>1e8: return u,False
    return u,np.linalg.norm(F(u,al))<1e-11
def genuine(u):
    A,B=polys(u); a=P.polyroots(A); b=P.polyroots(B); t=np.array([u[8]+1j*u[9],u[10]+1j*u[11]])
    r=np.concatenate([a,b,t,np.conj(t),[0]])
    sep=min(abs(r[i]-r[j]) for i in range(len(r)) for j in range(i))
    return sep>1e-6 and min(abs(t.imag))>1e-8, sep
def realcount(u,ell):
    A,B=polys(u)
    pol=P.polysub(P.polymul([0,1],P.polymul(B,B)),ell*P.polymul(A,A))
    r=P.polyroots(pol); return int(np.sum(abs(r.imag)<1e-7*(1+abs(r))))
if __name__=='__main__':
    al=float(sys.argv[2]); N=int(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4]))
    sols=[]
    for s in range(N):
        u=rng.normal(size=12)*rng.choice([0.5,1,3])
        u,ok=solve(u,al)
        if not ok: continue
        g,sep=genuine(u)
        if not g: continue
        if any(np.linalg.norm(u-v)<1e-6 for v in sols): continue
        # also identify t1<->t2 swap
        w=u.copy(); w[8:10],w[10:12]=u[10:12],u[8:10]
        if any(np.linalg.norm(w-v)<1e-6 for v in sols): continue
        sols.append(u)
        A,B=polys(u)
        ra=P.polyroots(A); rb=P.polyroots(B)
        rc=[realcount(u,l) for l in (-10,-2,-0.5,-0.1,0.1,0.5,2,10)]
        print("sol %d (start %d): sep %.2e  real roots A %d B %d  real fibre counts at ell=-10,-2,-.5,-.1,.1,.5,2,10: %s"%(len(sols),s,sep,np.sum(abs(ra.imag)<1e-8),np.sum(abs(rb.imag)<1e-8),rc),flush=True)
    np.save('real120_%s.npy'%sys.argv[2],np.array(sols))
    print("distinct genuine real solutions:",len(sols))
