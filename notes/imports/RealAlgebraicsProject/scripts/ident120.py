# Session 120: real normal form of the genus-0 PGammaL(2,8) family by a polynomial identity.
#   x B(x)^2 - e^{i al} A(x)^2 = Q(x)^3 C(x),  A, B real monic quartics, Q = x^2+q1 x+q0, C = x^3+c2x^2+c1x+c0 complex,
#   disc(Q) * w = 1 (forces two distinct triple points).  Inv branch values 0, oo; outer pair e^{+-i al} (conjugate fibre automatic).
# Usage: python3 ident120.py <alpha> <starts> <seed> [out.npy]
import numpy as np, sys
P=np.polynomial.polynomial
def unpack(v):
    A=np.r_[v[0:4],1.0]; B=np.r_[v[4:8],1.0]
    q=v[8:12:2]+1j*v[9:12:2]; c=v[12:18:2]+1j*v[13:18:2]; w=v[18]+1j*v[19]
    return A,B,np.r_[q,1.0],np.r_[c,1.0],w
def F(v,al):
    A,B,Q,C,w=unpack(v); e=np.exp(1j*al)
    L=P.polysub(P.polymul([0,1],P.polymul(B,B)),e*P.polymul(A,A))
    R=P.polymul(P.polymul(P.polymul(Q,Q),Q),C)
    d=(L-R)[:9]
    dq=(Q[1]**2-4*Q[0])*w-1
    out=np.r_[d,dq]
    return np.r_[out.real,out.imag]
def Jac(v,al):
    f=F(v,al); n=len(v); Jm=np.empty((len(f),n))
    for j in range(n):
        h=1e-7*(abs(v[j])+1e-3); e=np.zeros(n); e[j]=h; Jm[:,j]=(F(v+e,al)-f)/h
    return f,Jm
def solve(v,al,it=600,tol=1e-13):
    lam=1e-3
    for i in range(it):
        f,Jm=Jac(v,al); n0=np.linalg.norm(f)
        if n0<tol: return v,True
        d=np.linalg.solve(Jm.T@Jm+lam*np.eye(len(v)),-Jm.T@f)
        vn=v+d; fn=F(vn,al)
        if np.all(np.isfinite(fn)) and np.linalg.norm(fn)<n0: v=vn; lam=max(lam/4,1e-14)
        else: lam*=6
        if lam>1e10: break
    return v,np.linalg.norm(F(v,al))<1e-9
def info(v,al):
    A,B,Q,C,w=unpack(v)
    a=P.polyroots(A); b=P.polyroots(B); t=P.polyroots(Q); c=P.polyroots(C)
    r=np.concatenate([a,b,t,c,[0]]); sep=min(abs(r[i]-r[j]) for i in range(len(r)) for j in range(i))
    return a,b,t,c,sep
def realcount(v,ell):
    A,B,Q,C,w=unpack(v)
    pol=P.polysub(P.polymul([0,1],P.polymul(B,B)),ell*P.polymul(A,A))
    r=P.polyroots(pol); return int(np.sum(abs(r.imag)<1e-7*(1+abs(r))))
def start(rng):
    sc=rng.choice([0.3,1,3])
    pts=np.sort(-rng.uniform(0.05,1,8)*sc)
    b=pts[0::2]; a=pts[1::2]
    A=P.polyfromroots(a).real; B=P.polyfromroots(b).real
    t=rng.uniform(-sc,0.2*sc,2)+1j*rng.uniform(0.05,1,2)*sc
    Q=P.polyfromroots(t)
    al=0.0
    return A,B,Q
if __name__=='__main__':
    al=float(sys.argv[1]); N=int(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
    out=sys.argv[4] if len(sys.argv)>4 else 'ident120_%s.npy'%sys.argv[1]
    sols=[]
    for s in range(N):
        A,B,Q=start(rng)
        L=P.polysub(P.polymul([0,1],P.polymul(B,B)),np.exp(1j*al)*P.polymul(A,A))
        C,_=P.polydiv(L,P.polymul(P.polymul(Q,Q),Q)); C=C/C[-1]
        w=1/(Q[1]**2-4*Q[0])
        v=np.r_[A[:4],B[:4],Q[0].real,Q[0].imag,Q[1].real,Q[1].imag,C[0].real,C[0].imag,C[1].real,C[1].imag,C[2].real,C[2].imag,w.real,w.imag]
        v,ok=solve(v,al)
        if not ok: continue
        a,b,t,c,sep=info(v,al)
        if sep<1e-5: continue
        if any(np.linalg.norm(v[:8]-u[:8])<1e-7 for u in sols): continue
        sols.append(v)
        rc=[realcount(v,l) for l in (-10,-2,-0.5,-0.1,0.1,0.5,2,10)]
        print("sol %d start %d sep %.2e realA %d realB %d counts %s"%(len(sols),s,sep,np.sum(abs(a.imag)<1e-9),np.sum(abs(b.imag)<1e-9),rc),flush=True)
    np.save(out,np.array(sols)); print("total",len(sols))
