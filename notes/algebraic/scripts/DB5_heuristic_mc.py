import numpy as np
rng=np.random.default_rng(1)
def est(n,trace0=True,N=4_000_000,eps=0.01):
    hits=0;tot=0
    for _ in range(10):
        y=rng.standard_normal((N//10,n))
        if trace0: y-=y.mean(1,keepdims=True)
        y/=np.linalg.norm(y,axis=1,keepdims=True)
        p3=(y**3).sum(1);p5=(y**5).sum(1)
        hits+=np.sum((abs(p3)<eps)&(abs(p5)<eps));tot+=len(y)
    from math import gamma,pi
    d=n-1 if trace0 else n
    area=2*pi**(d/2)/gamma(d/2)
    return area*hits/tot/(4*eps*eps), hits
for eps in (0.02,0.01,0.005):
    print(eps, est(10,eps=eps))
