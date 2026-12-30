from alt9 import *
T=np.array([0,1,-3,1,3,0,-3,3])
z=np.array([-11,-7,-5,1,1,3,3,2])
s=-18
a=(s-T@z)//9
print(a,T@z)
v=np.r_[a,z]@B
print(v)
t=S.symbols("t")
u=sum(int(c)*x**j for j,c in enumerate(v))/125
f=S.resultant(p,t-u,x)
print(f)
print(S.expand(f*(t+s)))
print(S.factorint(S.discriminant(p,x)))
seen={}
for m in S.primerange(3,500):
 a=S.Poly(p,x,modulus=m).factor_list()[1]
 if any(k>1 for _,k in a):continue
 kind=tuple(sorted(g.degree() for g,k in a));seen.setdefault(kind,m)
print(seen)
