exec(open("work/proj.py").read().split("for n in range")[0])
import numpy as N
n=13
f,g=H[n-3:n-1]
R=S.resultant(f,g,s)
a,b=S.Poly(f,s).all_coeffs()[:2]
d=S.Poly(g,s).LC()
J=S.Poly(S.expand(a*g-d*f),s)
U,V=J.all_coeffs()
lp=S.lambdify(q,S.Poly(R,r).all_coeffs(),'numpy')
ls=S.lambdify((q,r),-V/U,'numpy')
A=S.lambdify((q,r,s),H[n-1],'numpy')
B=S.lambdify((q,r,s),H[n]-H[n-1],'numpy')
def count(t):
 c=[]
 for w in N.roots(lp(t)):
  if abs(w.imag)>1e-6:continue
  y=w.real
  z=ls(t,y)
  l=A(t,y,z)
  k=B(t,y,z)
  nf=3 if l>0 and abs(k)<12*(l/13)**(13/12) else 1
  nq=sum(abs(j.imag)<1e-6 for j in N.roots([1,-1,t,-y,z]))
  c.append((nf,nq))
 return c
best=0
seen=set()
for t in N.r_[N.linspace(-5,5,5001),[-100,-10,10,100]]:
 if abs(t-2)<1e-7:continue
 c=count(t)
 k=sum(u-v for u,v in c)
 if tuple(sorted(c)) not in seen:
  print(t,k,c)
  seen.add(tuple(sorted(c)))
 best=max(k,best)
print(best)
