from sympy import *
t=Symbol('t')
D=1+t*t
X=t*((t*t-3)*D+30)
Y=t*t*D+10
for k in [1,2,3,4,-1,-2,-3,-4,5,7,9,11,13,23,29]:
 W=(X+50*(Y-7*D))*(X+40*(Y-10*D))+k*X*D
 f=Poly(cancel(W/t),t)
 if not f.is_irreducible or f.count_roots()!=9: continue
 print(k,f)
 pat={}
 for p in primerange(5,200):
    if f.discriminant()%p:
        s=tuple(sorted(g.degree() for g,m in f.set_modulus(p).factor_list()[1]))
        if s in [(1,8),(2,7)]:pat.setdefault(s,p)
 print(pat)
 if len(pat)==2:break
