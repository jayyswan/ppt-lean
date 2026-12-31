#!/usr/bin/env python3
"""Wall-C2-Induction.md §5: tropical rank of D-chain families under random or escalating weights (args: rnd|esc restrict(0/1) NMAX seed)."""
import random, sys
sys.path.insert(0,'.'); pass
import WALL_monomial_forms as mf, WALL_circuit_forms as cf
from WALL_C2_tropical import initial, rank_of
def moveD_r(n,m,G,r0,rng,restrict):
    G=set(G); deg={j:sum(1 for (i,jj) in G if jj==j) for j in range(m)}
    cols=list(range(r0)) if restrict else list(range(m))
    rng.shuffle(cols)
    for y1 in cols:
        N1=[i for (i,j) in G if j==y1]
        if len(N1)<3: continue
        for _ in range(20):
            x1,x2,x3=rng.sample(N1,3)
            Y2=[j for (i,j) in G if i==x2 and j!=y1 and (not restrict or j<r0 or deg[j]>=6)]
            if not Y2: continue
            y2=rng.choice(Y2); v,u=n,m
            H=(G-{(x1,y1),(x2,y2)})|{(v,y1),(v,y2),(v,u),(x1,u),(x2,u),(x3,u)}
            return sorted(H)
    return None
mode=sys.argv[1]; restrict=sys.argv[2]=='1'; NMAX=int(sys.argv[3]); rng=random.Random(int(sys.argv[4]))
for r0 in (1,2,3):
    M={i:rng.random() for i in range(6)}; N={0:-1e9}
    for j in range(1,4): N[j]=rng.random()
    W=1.0
    for t in range(6,NMAX):
        if mode=='esc': W*=10; N[t-2]=W*(1+rng.random()); M[t]=W*(3+rng.random())
        else: N[t-2]=rng.random(); M[t]=rng.random()
    fam=[]
    while len(fam)<40:
        G=mf.random_graph(6,r0,4-r0,rng)
        if G and cf.conditions(6,r0,4-r0,G): fam.append(sorted(G))
    for n in range(6,NMAX+1):
        m=n-2; Ml=[M[i] for i in range(n)]; Nl=[N[j] for j in range(m)]
        vecs=[];dead=0
        for G in fam:
            S=tuple((i,j) for i in range(n) for j in range(m) if (i,j) not in set(G))
            v,t=initial(n,r0,S,Ml,Nl)
            if v is None: dead+=1
            else: vecs.append(v)
        print(f"{mode} restrict={restrict} r0={r0} n={n}: {len(fam)} circuits, dead {dead}, rank {rank_of(vecs)}/{n+m-2}",flush=True)
        if n==NMAX: break
        new=[]
        for G in fam:
            for _ in range(3):
                H=moveD_r(n,m,G,r0,rng,restrict)
                if H: new.append(H)
        rng.shuffle(new); fam=new[:max(40,3*(n+m))]
        if not fam: print("no moves"); break
