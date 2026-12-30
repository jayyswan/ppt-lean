from psl import *
s=S.symbols('s')
import random
a=np.array([S.Integer(random.randint(-20,20)) for i in U])
b=np.array([S.Integer(random.randint(-20,20)) for i in U])
x=a+b*s
def forms(x):
 M0=np.rint(M*2).astype(int)
 y=[8*F(x)]+[F(M0@(x*v)) for v in D]
 y=[S.Poly(v,s) for v in y]
 return [sum(v**k for v in y) for k in range(2,6)]
p,q,r,v=forms(x)
for H in [p,q,6*r-p*p,18*v-5*p*q]:
 print([f.degree() for f,m in H.factor_list()[1]])
