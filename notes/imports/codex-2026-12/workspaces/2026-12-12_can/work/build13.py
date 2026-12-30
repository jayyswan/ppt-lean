exec(open("work/scan13.py").read().split("best=0")[0])
t=S.Rational(31,63)
D=S.Poly(R.subs(q,t),r,domain=S.QQ).clear_denoms()[1].primitive()[1]
print(t,count(float(t)),D.count_roots(-S.oo,S.oo),D.is_irreducible,flush=True)
z=(-V.subs(q,t)*S.invert(U.subs(q,t),D.as_expr(),r)).as_poly(r,domain=S.QQ).rem(D).as_expr()
def red(h):
 return S.Poly(h.subs({q:t,s:z}),r,domain=S.QQ).rem(D).as_expr()
assert red(f)==0 and red(g)==0
G=sum(red(S.sympify(H[i]))*x**(9-i) for i in range(10))
P=S.Poly(S.resultant(D.as_expr(),G,r),x,domain=S.QQ).clear_denoms()[1].primitive()[1]
print('P',P.degree(),P.is_sqf, len(str(P)),flush=True)
open("work/P72.txt","w").write(str(P.as_expr()))
print('real count',len(P.intervals()),flush=True)
from sympy.polys.galoistools import gf_factor
def pat(F,p):
 fs=gf_factor([int(c)%p for c in F.all_coeffs()],p,S.ZZ)[1]
 if any(e>1 for u,e in fs):return ()
 return tuple(sorted(len(u)-1 for u,e in fs))
found=set()
def out(label,v):
 if label not in found:
  print(label,v,flush=True)
  found.add(label)
for p in S.primerange(11,5000):
 if P.LC()%p==0 or D.LC()%p==0: continue
 j=pat(D,p)
 if j in [(8,),(1,7),(1,2,5)]:out(j,p)
 if 1 in j:
  if len(found)<7:
   for a in range(p):
    if D.eval(a)%p!=0:continue
    l=pat(S.Poly(G.subs(r,a),x).clear_denoms()[1],p)
    if l in [(9,),(1,8),(2,7)]:out(l,(p,a))
  if sum(i%2==0 for i in j)==0 and 'single' not in found:
   h=pat(P,p)
   if sum(i%2==0 for i in h)==1 and 2 in h:out('single',(p,j,h))
 if len(found)==7:break
