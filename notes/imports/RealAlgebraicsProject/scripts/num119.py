# num119.py (audit 119): numerical sanity checks.
# (1) random complex points on V_k: Jacobian rank = k (smoothness at sampled points).
# (2) lines through a random point y of V_k: solve coefficient equations of p_i(y + t v), i<=k, j=1..i.
import numpy as np
from scipy.optimize import least_squares
rng=np.random.default_rng(119)
def P(x,i): return np.sum(x**i)
def point_on_V(n,k):
  while True:
    x=_pv(n,k)
    if max(abs(P(x,i)) for i in range(1,k+1))<1e-12*max(1,np.linalg.norm(x))**k: return x
def _pv(n,k):
    # fix last coords random, solve first k coords by Newton (complex)
    x=rng.normal(size=n)+1j*rng.normal(size=n)
    for it in range(200):
        F=np.array([P(x,i) for i in range(1,k+1)])
        J=np.array([[i*xj**(i-1) for xj in x[:k]] for i in range(1,k+1)])
        dx=np.linalg.solve(J,-F); x[:k]+=dx
        if np.linalg.norm(F)<1e-13: break
    return x
print("(1) Jacobian rank at random points of V_k")
for n,k in [(6,3),(9,3),(9,4),(10,4),(12,5),(15,5)]:
    rk=[]
    for s in range(20):
        x=point_on_V(n,k); x/=np.linalg.norm(x)
        assert max(abs(P(x,i)) for i in range(1,k+1))<1e-10
        J=np.array([[i*xj**(i-1) for xj in x] for i in range(1,k+1)])
        sv=np.linalg.svd(J,compute_uv=False); rk.append(sv[-1])
    print(f"  n={n} k={k}: min smallest singular value over 20 points = {min(rk):.3e} (rank k)")
def line_eqs(y,v,k):
    # p_i(y+tv) = sum_j C(i,j) t^j sum y^{i-j} v^j ; need j=1..i coefficients zero
    from math import comb
    return np.array([comb(i,j)*np.sum(y**(i-j)*v**j) for i in range(1,k+1) for j in range(1,i+1)])
def find_line(n,k,tries=30):
    y=point_on_V(n,k); y/=np.linalg.norm(y)
    best=np.inf
    for s in range(tries):
        v0=rng.normal(size=2*n)
        def f(w):
            v=w[:n]+1j*w[n:]
            r=line_eqs(y,v,k)
            nv=np.sum(np.abs(v)**2)-1; ov=np.vdot(y,v)   # normalise, v orthogonal to y
            return np.concatenate([r.real,r.imag,[nv],[ov.real,ov.imag]])
        sol=least_squares(f,v0,xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
        best=min(best,np.linalg.norm(sol.fun))
        if best<1e-10: break
    return best
print("(2) lines through a random point of V_k (residual ~0 means a line exists)")
for n,k in [(9,3),(10,3),(8,3),(10,4)]:
    print(f"  n={n} k={k} (sum deg {k*(k+1)//2}, n-2={n-2}): best residual {find_line(n,k):.2e}")
