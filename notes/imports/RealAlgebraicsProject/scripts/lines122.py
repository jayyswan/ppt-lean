# Session 122: real lines on the D_K hypersurfaces Q4 = 6p4 - p2^2 and Q5 = 18p5 - 5p2p3 (trace-zero real 9-space, split real form).
# Test (can fail): S122 lemma says every real line on Q4 = 0 has z = u + iv (u, v orthonormal) with all |z_i| equal and
# char poly of z a polynomial in x^3 (e1=e2=e4=e5=e7=e8=0). For Q5: dimension of the real line family near random solutions (expected 6).
import numpy as np, sys
from scipy.optimize import least_squares
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
n=9
Bz=np.linalg.qr(np.vstack([np.ones(n),np.eye(n)[:n-1]]).T)[0][:,1:]   # orthonormal basis of the trace-zero hyperplane
def coeffs(F,u,v,deg):
    # binary form coefficients of F(s u + t v) by sampling
    th=np.linspace(0,np.pi,deg+1,endpoint=False); s,t=np.cos(th),np.sin(th)
    vals=np.array([F(si*u+ti*v) for si,ti in zip(s,t)])
    M=np.array([[si**(deg-k)*ti**k for k in range(deg+1)] for si,ti in zip(s,t)])
    return np.linalg.solve(M,vals)
p=lambda y,k: np.sum(y**k)
Q4=lambda y: 6*p(y,4)-p(y,2)**2
Q5=lambda y: 18*p(y,5)-5*p(y,2)*p(y,3)
def res(x,F,deg):
    u=Bz@x[:8]; v=Bz@x[8:]
    nrm=[p(u,2)-1,p(v,2)-1,u@v]      # orthonormal gauge
    return np.concatenate([coeffs(F,u,v,deg),nrm])
def elem(z):
    return np.poly(z)   # monic, e_k with signs
out={}
for name,F,deg in (("Q4",Q4,4),("Q5",Q5,5)):
    sols=[]
    for trial in range(60):
        x0=rng.normal(size=16)
        r=least_squares(res,x0,args=(F,deg),xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
        if np.max(np.abs(r.fun))<1e-11: sols.append(r.x)
    print(name,": converged",len(sols),"of 60")
    for x in sols[:60]:
        u=Bz@x[:8]; v=Bz@x[8:]; z=u+1j*v
        if name=="Q4":
            c=elem(z); bad=max(abs(c[k]) for k in (1,2,4,5,7,8)); mods=np.abs(z)
            out.setdefault("Q4",[]).append((np.ptp(mods),bad))
        else:
            # tangent dimension: Jacobian of the 6 coefficient equations + 3 gauge, wrt 16 coords; family dim = 16 - rank - 1 (rotation)
            J=np.zeros((9,16)); h=1e-7
            for k in range(16):
                e=np.zeros(16); e[k]=h; J[:,k]=(res(x+e,F,deg)-res(x-e,F,deg))/(2*h)
            sv=np.linalg.svd(J,compute_uv=False); rk=np.sum(sv>1e-6*sv[0])
            q4=coeffs(Q4,u,v,4); roots=np.roots(q4[::-1]) if abs(q4[-1])>1e-12 else np.roots(q4[::-1])
            nreal=sum(1 for r_ in np.roots(q4) if abs(r_.imag)<1e-9)
            cc=elem(z); imprim=max(abs(cc[k]) for k in (1,2,4,5,7,8))
            out.setdefault("Q5",[]).append((16-rk-1,nreal,np.ptp(np.abs(z)),imprim))
if "Q4" in out:
    a=np.array(out["Q4"]); print("Q4 lines: max spread of |z_i| = %.2e, max |e_k| (k=1,2,4,5,7,8) = %.2e over %d lines"%(a[:,0].max(),a[:,1].max(),len(a)))
if "Q5" in out:
    a=np.array(out["Q5"]); print("Q5 lines: family dimension at solutions:",sorted(set(a[:,0].astype(int))),
      "; real roots of Q4 on the line (counts):",np.bincount(a[:,1].astype(int),minlength=5),
      "; spread of |z_i| min %.3f; imprimitivity defect: min %.2e, median %.3f, #(<1e-6) = %d"%(a[:,2].min(),a[:,3].min(),np.median(a[:,3]),np.sum(a[:,3]<1e-6)))
