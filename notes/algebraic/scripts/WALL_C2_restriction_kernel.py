#!/usr/bin/env python3
"""[exact mod p] Wall-C2-Induction.md §6, No-go 6.1 test: restrictions of random circuit forms to Z={w_vu=0} stay linearly independent."""
import random, sys
sys.path.insert(0,'.')
from WALL_canonical_map_rank_modp import point, sqrt_mod, rank_modp, p as P
from WALL_canonical_map_rank_det import circuits
from WALL_C2_factorization_check import form_value
rng=random.Random(41)
def zpoint(n,m):
    # point of X_{n+1,m+1} with w_{v,u}=0 : v=n, u=m (last helper column)
    Y,z,W=point(n,m,rng)
    while True:
        zu=rng.randrange(1,P)
        cu=[sqrt_mod(Y[i]+zu) for i in range(n)]; cv=[sqrt_mod(z[j]-zu) for j in range(m)]
        if all(cu) and all(x for x in cv[1:]) and cv[0] is not None and cv[0]!=0: break
    return [W[i][:]+[cu[i]] for i in range(n)]+[cv+[0]]
def xpoint(n,m): return point(n,m,rng)[2]
for n1 in (7,8,9):
  for r0 in (1,2,3):
    m1=n1-2; n,m=n1-1,m1-1
    Sl=circuits(n1,r0,40,rng)
    Gs=[sorted(set((i,j) for i in range(n1) for j in range(m1))-set(S)) for S in Sl]
    pts=[zpoint(n,m) for _ in range(len(Gs)+5)]
    MZ=[[form_value(n1,m1,r0,G,W) for G in Gs] for W in pts]
    pts2=[xpoint(n1,m1) for _ in range(len(Gs)+5)]
    MX=[[form_value(n1,m1,r0,G,W) for G in Gs] for W in pts2]
    print(n1,r0,"forms",len(Gs),"rank on X'",rank_modp(MX),"rank of restrictions to Z",rank_modp(MZ),flush=True)
