# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import cypari2; P=cypari2.Pari(); P.allocatemem(2*10**9)
from collections import defaultdict
F=P('x^7-8*x^5+19*x^3-12*x+1')
cls=defaultdict(list)
for q in range(1,40):
  for p in range(-120,121):
    if P.gcd(p,q)!=1: continue
    xv=P(p)/q; v=P.subst(F,'x',xv)
    if v==0: continue
    num=P.numerator(v)*P.denominator(v)
    sf=P.core(num)
    cls[int(sf)].append(xv)
good={k:v for k,v in cls.items() if len(v)>=3}
print(len(cls), len(good))
for k in sorted(good, key=lambda k:abs(k))[:30]: print(k, [str(t) for t in good[k]])
