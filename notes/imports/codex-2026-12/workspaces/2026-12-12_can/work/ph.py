import sympy as S
t,c=S.symbols('t c')
D=1+t*t
X=t*((t*t-3)*D+3*c)
Y=t*t*D+c
for k in [2,3,4,5,6,8,10,13,16,20,25,36,49,64,100]:
 for b in range(2,k+1):
  if b*b<=4*k-4:continue
  L=X+50*(Y-b*D)
  P=S.Poly(L.subs(c,k),t)
  if P.count_roots()==5: print(k,b);break
