import sympy as S
x,u,v,s,p,q=S.symbols('x u v s p q')
D=(x**2-x+p)*(x**2+x+p)*(x**2-s*x+q)*(x**2+s*x+q)
F=S.integrate(315*D,x)
r=S.factor(S.rem(F,x**2-x+p,x).coeff(x,1))
b=S.factor(S.rem(F,x**2-s*x+q,x).coeff(x,1))
print(r,b)
r=S.cancel(r/(4*p-1));b=S.cancel(b/(4*q-s**2))
r=S.expand(r).subs(s**2,u);b=S.expand(b).subs(s**2,u)
print(r,b)

k,l,d,m=S.symbols('k l d m')
def aff(r):
 return S.expand((1+d)**3*r.subs({p:(l+d*k)/(1+d),q:(l-d*k)/(1+d),u:(1-d)/(1+d)}).cancel()).collect(d)
a=aff(r)
print(a)
e=a.coeff(d,0)+a.coeff(d,2)*m
o=a.coeff(d,1)+a.coeff(d,3)*m
L=S.factor(S.resultant(e,o,m))
print(L)
L=L.expand().coeff(l,3)*l + L.expand().coeff(l,0) # fix
ell=(-52*k**3+102*k**2-57*k+10)/(8*k**3-6*k**2-30*k+13)
mu=S.factor((-o.coeff(m,0)/o.coeff(m,1)).subs(l,ell))
print('l,m',S.factor(ell),mu)
G=S.rem(S.expand(((x*x+l+d*k)**2-(1+d)*x**2)*((x*x+l-d*k)**2-(1-d)*x**2)),d*d-m,d)
g=S.Poly(S.integrate(9*G,x),x)
C=[S.factor(z.subs(l,ell).subs(m,mu)) for z in g.all_coeffs()[::2]]
print(C)
