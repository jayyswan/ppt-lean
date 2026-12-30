# Local analysis of Y = {p_k(z)=p_{-k}(z)=0, k=1..p-2}/C^* at z = (mu_p each doubled)
import numpy as np, itertools
def analyze(p):
    n=2*p; ks=[k for k in range(1,p-1)]+[-k for k in range(1,p-1)]
    a=np.exp(2j*np.pi*np.arange(p)/p); z=np.repeat(a,2)
    res=max(abs(np.sum(z**k)) for k in ks)
    J=np.array([[k*zi**(k-1) for zi in z] for k in ks])
    rk=np.linalg.matrix_rank(J,tol=1e-9)
    # pair coords: z=a_j(1+u), z'=a_j(1+v); sigma=u+v, tau=uv. Linear part of p_k in (sigma_j,tau_j):
    # (1+u)^k+(1+v)^k = 2 + k sigma + C(k,2)(sigma^2-2tau)+...  -> linear: k sigma - k(k-1) tau
    L=np.array([[k*a[j]**k for j in range(p)]+[-k*(k-1)*a[j]**k for j in range(p)] for k in ks])
    rkL=np.linalg.matrix_rank(L,tol=1e-9)
    # kernel of L = T_W (dim 2p-rkL), quotient by scaling direction (sigma=1,tau=0)
    U,S,Vh=np.linalg.svd(L); K=Vh[rkL:].conj().T  # columns span kernel
    sc=np.concatenate([np.ones(p),np.zeros(p)]); 
    # forms tau_j restricted to kernel
    T=K[p:,:]  # p x dimker : tau_j(Kx)
    # tau_j vanish on scaling, so rank of T is <= dimker-1
    dimker=K.shape[1]
    mins=[abs(np.linalg.det(T[list(c)][:, :] @ np.linalg.pinv(T)[:, :] if False else 0)) for c in []]
    # reduce T to 3 columns: project onto complement of scaling in kernel
    s_in=np.linalg.lstsq(K,sc,rcond=None)[0]; s_in/=np.linalg.norm(s_in)
    Q,_=np.linalg.qr(np.column_stack([s_in,np.eye(dimker)[:, :]]))
    B=Q[:,1:dimker]   # basis of complement
    T3=T@B           # p x 3
    m=min(abs(np.linalg.det(T3[list(c)])) for c in itertools.combinations(range(p),3))
    sv=np.linalg.svd(T3,compute_uv=False)
    print(f"p={p} n={n}: on Y? max|p_k|={res:.1e}; Jacobian rank {rk} (codim {2*p-4}); W linear rank {rkL} (need {2*p-4}); "
          f"dim T_W/scaling={dimker-1}; min |3x3 minor| of tau_j forms={m:.3e}; sv={np.round(sv,3)}; discrepancy 5-p={5-p}")
for p in range(5,10): analyze(p)
