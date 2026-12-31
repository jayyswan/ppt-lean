#!/usr/bin/env python3
"""Wall-C2-Induction.md §5: initial terms of circuit forms under monomial valuations v(Y_i)=-M_i, v(z_j)=-N_j.
initial(): assignment problem on the complement graph; a form dies iff det of the 0/1 matrix of edges in some optimal assignment is 0.
Main: random weights vs. random circuits (dead counts, tropical rank)."""
import random, sys
sys.path.insert(0,'.')
import numpy as np, sympy
from scipy.optimize import linear_sum_assignment
from WALL_canonical_map_rank_det import circuits
BIG=1e18
def initial(n,r0,S,M,N):
    """Return exponent vector (x2) of the initial monomial of P_G, or None if the signed count of optimal placements vanishes."""
    m=n-2;k=m-r0;Sset=set(S)
    G=[(i,j) for i in range(n) for j in range(m) if (i,j) not in Sset]
    nb=[[i for (i,j) in G if j==r0+a] for a in range(k)]
    C=np.array([[sum(max(M[i],N[r0+l]) for i in nb[a]) for l in range(k)] for a in range(k)])
    r,c=linear_sum_assignment(C); opt=C[r,c].sum()
    T=np.zeros((k,k),dtype=int)
    for a in range(k):
        for l in range(k):
            C2=C.copy(); C2[a,:]=BIG; C2[:,l]=BIG; C2[a,l]=C[a,l]
            r2,c2=linear_sum_assignment(C2)
            if abs(C2[r2,c2].sum()-opt)<1e-6*max(1,abs(opt)): T[a,l]=1
    if T.sum()>k:
        if sympy.Matrix(T).det()==0: return None,True
    pos={a:c[a] for a in range(k)}
    v=[0]*(n+m)
    for (i,j) in G:
        jj=j if j<r0 else r0+pos[j-r0]
        if jj==0 or M[i]>N[jj]: v[i]+=1
        else: v[n+jj]+=1
    return v, T.sum()>k
def rank_of(vecs):
    if len(vecs)<2: return 0
    return sympy.Matrix([[a-b for a,b in zip(x,vecs[0])] for x in vecs[1:]]).rank()
if __name__=="__main__":
    rng=random.Random(3)
    for n in range(6,13):
      for r0 in (1,2,3):
        m=n-2; Sl=circuits(n,r0,3*(n+m),rng)
        M=[rng.uniform(0,1e6) for _ in range(n)]; N=[-1e9]+[rng.uniform(0,1e6) for _ in range(m-1)]
        res=[initial(n,r0,S,M,N) for S in Sl]
        vecs=[v for v,t in res if v]; dead=sum(1 for v,t in res if v is None); tied=sum(1 for v,t in res if v and t)
        print(n,r0,"forms",len(Sl),"dead",dead,"tied-but-alive",tied,"rank",rank_of(vecs),"target",n+m-2,flush=True)
