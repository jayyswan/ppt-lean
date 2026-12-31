# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import sys, os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); from WALL_quadratic_completion_lib import *
exec(open(os.path.join(HERE,'WALL_quadratic_completion_n3b.py')).read().split("seen=set()")[0])
from collections import Counter
seen=set(); tab=Counter(); found=0
bases=[]
for c in [1,-1,5,-5,13,-13,17,-17,29,-29,37,-37]:
  for cp in [1,-1,5,-5,13,-13,17,-17]:
    for dn in range(1,4):
      for dd in range(-12,13):
        delta=P(dd)/dn; t=P.subst(F,'x',delta)/cp
        if t!=0 and P.issquare(t): bases.append((c,cp,delta))
print(len(bases),flush=True)
for (c,cp,delta) in bases:
  for q in range(1,25):
    for p in range(-60,61):
      if P.gcd(p,q)!=1: continue
      mu=P(p)/q
      g,Q,e=first_layer(F,c,cp,delta,mu)
      if not P.polisirreducible(g): continue
      key=str(P.polredabs(g))
      if key in seen: continue
      seen.add(key)
      ram=[int(r) for r in P.factor(abs(P.nfdisc(g)))[0]]
      if not all(ktype(r)==[(1,3)] for r in ram): continue
      for nf,a,z,d in build(F,g):
        b=P(c)*(z-a)
        s=issq(nf,b); l2=locsq(nf,b,2); l3=locsq(nf,b,3)
        loc=all(l2) and all(l3)
        tab[(d,s,loc)]+=1
        print(c,cp,delta,mu,d,"sq",s,"l2",l2,"l3",l3,flush=True) if (all(l2) or s) else None
print(len(seen),tab)
