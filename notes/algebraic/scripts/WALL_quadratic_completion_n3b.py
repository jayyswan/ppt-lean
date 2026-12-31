# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import sys, os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); from WALL_quadratic_completion_lib import *
F=P('x^3-2')
nfK=P.nfinit(P.subst(F,'x',y))
def first_layer(F,c,cp,delta,mu):
    e=P(cp)/P(c)
    t=P.subst(F,'x',delta)/cp
    if t==0 or not P.issquare(t): return None
    b0=P.sqrtint(P.numerator(t))/P.sqrtint(P.denominator(t))
    D=(x-delta)/(2*P(c))
    B=b0+mu*D
    qq,r=P.divrem(F/c-e*B**2,D)
    A=(qq-D)/2; Q=A+D; g=Q**2-F/c
    return g,Q,e
def ktype(p): return [(int(q[2]),int(q[3])) for q in P.idealprimedec(nfK,p)]
seen=set(); tab={}
import itertools
for c in [1,-1,2,-2,3,-3,6,-6]:
  for cp in [1,-1,2,-2,3,-3,6,-6]:
    for dn in range(1,5):
     for dd in range(-20,21):
      delta=P(dd)/dn
      for mu in [0,1,-1,2,-2,P(1)/2,P(-1)/2,3,-3,P(1)/3,P(2)/3,4]:
        out=first_layer(F,c,cp,delta,mu)
        if out is None: continue
        g,Q,e=out
        if not P.polisirreducible(g): continue
        key=str(P.polredabs(g))
        if key in seen: continue
        seen.add(key)
        ram=[int(p) for p in P.factor(abs(P.nfdisc(g)))[0]]
        inert=all(ktype(p)==[(1,3)] for p in ram)
        if not inert: 
            tab['notinert']=tab.get('notinert',0)+1; continue
        for nf,a,z,d in build(F,g):
            b=P(c)*(z-a)
            s=issq(nf,b); l2=locsq(nf,b,2); l3=locsq(nf,b,3)
            loc=all(l2) and all(l3)
            k=(d,s,loc); tab[k]=tab.get(k,0)+1
            print(c,cp,delta,mu,ram,d,"square",s,"loc2",l2,"loc3",l3,flush=True)
print(tab)
