import mpmath as m, sympy as s
from itertools import combinations
def match(a):
 if not a:yield ();return
 x=a[0]
 for i,y in enumerate(a[1:]):
  for r in match(a[1:i+1]+a[i+2:]):yield ((x,y),)+r
M=list(match(list(range(10))))
def vals(a,b):
 roots=m.polyroots([1]+[0]*8+[a,b],maxsteps=200,extraprec=100)
 def init(x,y):
  t=x+y;u=x*y
  return [u,u*t,u*t*t,u*u,u*t**3,u*u*t]
 z={(i,j):init(roots[i],roots[j]) for i,j in combinations(range(10),2)}
 for pairs in M:
  U,V,W,X,Y,Z=[sum(row) for row in zip(*(z[p] for p in pairs))]
  yield U,V,W,X,U*U,Y,Z,U*V
def norm(d,fs,prec):
 m.mp.dps=prec
 n=945*d
 a0=n%10*9%10;b0=n%9
 h=(n-9*a0-10*b0)//90
 # a^10=1 b^9=w
 import time
 vv=[]
 for k in range(h//2+1):
  b=m.expjpi(m.mpf(2)*k/(9*(h+1)))
  v=[b**(-b0) for f in fs]
  for row in vals(1,b):
   for j,f in enumerate(fs):v[j]*=f(*row)
  vv.append(v)
  print(k,flush=True)
 if h%2==1:
  b=m.expjpi(m.mpf(1)/9)
  v=[b**(-b0) for f in fs]
  for row in vals(1,b):
   for j,f in enumerate(fs):v[j]*=f(*row)
  vv.append(v)
 vv.extend([[m.conj(x) for x in row] for row in vv[h//2:0:-1]])
 assert len(vv)==h+1
 w=s.Symbol('w')
 for v in zip(*vv):
  c=[m.fsum(t*m.expjpi(m.mpf(-2)*i*k/(h+1)) for k,t in enumerate(v))/(h+1) for i in range(h+1)]
  e=max(abs(x-m.nint(x.real)) for x in c)
  print('err',float(e),flush=True)
  if e>1e-6: continue
  poly=s.Poly.from_list([int(m.nint(x.real)) for x in c[::-1]],w)
  fac=poly.factor_list()[1]
  print([(p.degree(),j) for p,j in fac],flush=True)
  print([str(p.as_expr()) for p,j in fac if p.degree()<=12],flush=True)
if __name__=='__main__':
 norm(3,[lambda u,v,*r:v],520)
