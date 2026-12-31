# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import sys, os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); from WALL_quadratic_completion_lib import *
F=P('x^3-4*x+1')   # totally real S3, disc 229
nfK=P.nfinit(P.subst(F,'x',y))
def construct(F,c,cp,D_roots_ok,delta,mu):
    pass
def first_layer(F,c,cp,delta,mu):
    e=P(cp)/P(c)
    t=P.subst(F,'x',delta)/cp
    if t==0 or not P.issquare(t): return None
    b0=P.sqrtint(P.numerator(t))/P.sqrtint(P.denominator(t))
    D=(x-delta)/(2*P(c))
    B=b0+mu*D
    qq,r=P.divrem(F/c-e*B**2,D)
    assert r==0
    A=(qq-D)/2; Q=A+D; g=Q**2-F/c
    assert g==A**2-e*B**2
    return g,Q,e
def ktype(p):
    return [(int(q[2]),int(q[3])) for q in P.idealprimedec(nfK,p)]
seen=set(); stats={}
for c in [1,-1,2,-2,3,-3,5,-5]:
  for cp in [1,-1,2,-2,3,-3,5,-5,6,-6,7,-7,10,-10,11,-11,13,-13]:
    for dn in range(1,4):
     for dd in range(-15,16):
      delta=P(dd)/dn
      for mu in [0,1,-1,2,-2,P(1)/2,3,-3,P(1)/3]:
        out=first_layer(F,c,cp,delta,mu)
        if out is None: continue
        g,Q,e=out
        if not P.polisirreducible(g) or P.polsturm(g)!=4: continue
        key=str(P.polredabs(g))
        if key in seen: continue
        seen.add(key)
        ram=[int(p) for p in P.factor(abs(P.nfdisc(g)))[0]]
        inert=all(ktype(p)==[(1,3)] for p in ram)
        sqs=[]
        for nf,a,z,d in build(F,g):
            sqs.append(issq(nf,P(c)*(z-a)))
        k=(inert, tuple(sqs))
        stats[k]=stats.get(k,0)+1
        if inert or any(sqs): print(c,cp,delta,mu,key,ram,[ktype(p) for p in ram],sqs,flush=True)
print(stats)
