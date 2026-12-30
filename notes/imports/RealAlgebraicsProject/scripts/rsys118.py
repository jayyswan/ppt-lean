# Session 118: real form. psi(y) = y*B(y)^2/A(y)^2, A,B real monic quartics, branch values 0 (2^4 1), oo (2^4 1),
# e^{i th} and e^{-i th} (3^2 1^3), triple points = roots of Q and conj(Q), Q = y^2 + (u1+i v1) y + (u0+i v0).
import sympy as sp, numpy as np, sys, time, pickle
y=sp.symbols('y',real=True); c,s=sp.symbols('c s',real=True)   # c = cos th, s = sin th
R=sp.symbols('a0 a1 a2 a3 b0 b1 b2 b3 u0 u1 v0 v1',real=True)
a0,a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1=R
A=y**4+a3*y**3+a2*y**2+a1*y+a0; B=y**4+b3*y**3+b2*y**2+b1*y+b0
Q=y**2+(u1+sp.I*v1)*y+(u0+sp.I*v0); Qb=y**2+(u1-sp.I*v1)*y+(u0-sp.I*v0)
W=sp.expand(A*B+2*y*(A*sp.diff(B,y)-sp.diff(A,y)*B))
eqs=[sp.expand(e) for e in sp.Poly(sp.expand(W-sp.expand(Q*Qb)**2),y).all_coeffs()]
eqs=[e for e in eqs if e!=0]
r=sp.Poly(sp.rem(sp.expand(y*B**2-(c+sp.I*s)*A**2),sp.expand(Q),y),y).all_coeffs()
for e in r:
    re_,im_=sp.expand(e).as_real_imag(); eqs+=[sp.expand(re_),sp.expand(im_)]
assert not any(e.has(sp.I) for e in eqs)
print(len(eqs),"real eqs",file=sys.stderr)
F=sp.lambdify([R,c,s],eqs,'numpy'); J=sp.lambdify([R,c,s],sp.Matrix(eqs).jacobian(R),'numpy')
pickle.dump(eqs,open('reqs118.pkl','wb'))
def rnewton(z,th,it=100):
    cc,ss=np.cos(th),np.sin(th)
    for k in range(it):
        f=np.array(F(z,cc,ss),dtype=float); Jm=np.array(J(z,cc,ss),dtype=float)
        try: d=np.linalg.lstsq(Jm,-f,rcond=None)[0]
        except Exception: return z,False
        nd=np.linalg.norm(d); lim=2*(1+np.linalg.norm(z))
        if nd>lim: d*=lim/nd
        z=z+d
        if not np.all(np.isfinite(z)): return z,False
        if nd<1e-13*(1+np.linalg.norm(z)): return z,True
    return z,False
if __name__=="__main__":
    th=float(sys.argv[1]); n=int(sys.argv[2]); seed=int(sys.argv[3])
    rng=np.random.default_rng(seed); out=[]; t0=time.time()
    for k in range(n):
        z0=rng.normal(size=12)*rng.choice([0.5,1,2,4])
        z,ok=rnewton(z0,th)
        if ok:
            out.append(z)
            pickle.dump((th,out),open(f'rs_{seed}.pkl','wb'))
        if time.time()-t0>600: break
    print(k+1,"starts",len(out),"converged",time.time()-t0)
