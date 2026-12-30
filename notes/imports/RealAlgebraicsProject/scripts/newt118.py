# Session 118: numerical search for genus-0 PGammaL(2,8) covers phi = x*B^2/A^2
# branch: lambda=0 (2^4 1, fixed pt x=0), lambda=oo (2^4 1, fixed pt x=oo), p1,p2 (3^2 1^3), p1 = m*p2
import sympy as sp, numpy as np, sys, time
x=sp.symbols('x')
a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1,m,p1,p2=sp.symbols('a1 a2 a3 b0 b1 b2 b3 u0 u1 v0 v1 m p1 p2')
A=x**4+a3*x**3+a2*x**2+a1*x+1
B=x**4+b3*x**3+b2*x**2+b1*x+b0
Q1=x**2+u1*x+u0; Q2=x**2+v1*x+v0
W=sp.expand(A*B+2*x*(A*sp.diff(B,x)-sp.diff(A,x)*B))
E=sp.Poly(sp.expand(W-(Q1*Q2)**2),x).all_coeffs()
eqs=list(E)
def rem(P,Q):
    r=sp.Poly(sp.rem(sp.expand(P),Q,x),x)
    c=r.all_coeffs(); c=[0]*(2-len(c))+c
    return c  # [c1,c0]
al=[rem(x*B**2,Q) for Q in (Q1,Q2)]
be=[rem(A**2,Q) for Q in (Q1,Q2)]
for k,pk in ((0,p1),(1,p2)):
    eqs.append(sp.expand(al[k][0]-pk*be[k][0])); eqs.append(sp.expand(al[k][1]-pk*be[k][1]))
eqs.append(p1-m*p2)
eqs=[e for e in eqs if e!=0]
V=[a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1,p1,p2]
print(len(eqs),"eqs",file=sys.stderr)
F=sp.lambdify([V,m],eqs,'numpy')
J=sp.lambdify([V,m],sp.Matrix(eqs).jacobian(V),'numpy')
import pickle
def solve(mval,ntries,seed=0):
    rng=np.random.default_rng(seed); sols=[]
    for t in range(ntries):
        z=(rng.normal(size=11)+1j*rng.normal(size=11))*rng.choice([0.5,1,2,4])
        ok=False
        for it in range(150):
            f=np.array(F(z,mval),dtype=complex)
            if not np.all(np.isfinite(f)): break
            Jm=np.array(J(z,mval),dtype=complex)
            try: dz=np.linalg.lstsq(Jm,-f,rcond=None)[0]
            except Exception: break
            s=1.0
            if np.linalg.norm(dz)>5*(1+np.linalg.norm(z)): s=5*(1+np.linalg.norm(z))/np.linalg.norm(dz)
            z=z+s*dz
            if np.linalg.norm(dz)<1e-13*(1+np.linalg.norm(z)): ok=True;break
        if ok: sols.append(z)
    return sols
if __name__=="__main__":
    th=float(sys.argv[1]); n=int(sys.argv[2]); seed=int(sys.argv[3])
    mval=np.exp(2j*th)
    t0=time.time(); S=solve(mval,n,seed)
    pickle.dump((th,S),open(f"sols_{seed}.pkl","wb"))
    print(len(S),"converged",time.time()-t0,file=sys.stderr)
