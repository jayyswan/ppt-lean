from norm import *
import numpy as np
def rows(n):
 v=np.exp(2j*np.pi*np.arange(n)/n).tolist()+[0]*(10-n)
 def init(x,y):
  t=x+y;u=x*y
  return [u,u*t,u*t*t,u*u,u*t**3,u*u*t]
 z={(i,j):init(v[i],v[j]) for i,j in combinations(range(10),2)}
 for pairs in M:
  U,V,W,X,Y,Z=[sum(row) for row in zip(*(z[p] for p in pairs))]
  yield U,V,W,X,U*U,Y,Z,U*V
for a in [2,5]:
 r=np.array(list(rows(9))+list(rows(10)))[:,a:a+3]
 import itertools,math
 def gcd(t):return math.gcd(*t)
 l=[t for t in itertools.product(range(-20,21),repeat=3) if t>(0,0,0) and gcd(t)==1]
 def count(t):
  s=abs(r@t)<1e-6
  return (s[:945].sum(),s[945:].sum())
 print(sorted([(sum(c),c,t) for t in l for c in [count(t)]],reverse=True)[:15])
