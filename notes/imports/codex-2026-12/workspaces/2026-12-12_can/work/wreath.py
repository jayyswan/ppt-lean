import sympy as S
x=S.symbols('x')
f=16*x**9-576*x**7+6264*x**5-20496*x**3+16641*x
def shape(f,p):
 fs=S.Poly(f,x,modulus=p).factor_list()[1]
 if any(v>1 for _,v in fs):return ()
 return tuple(sorted(g.degree() for g,v in fs))
T={}
for p in S.primerange(5,3000):
 if p in (37,151,613):continue
 for t in S.Poly(f-x,x,modulus=p).ground_roots():
    d=shape(f-t,p)
    if d in [(1,1,7),(1,3,5),(1,1,1,3,3)] and d not in T:
        print(p,t,d,[(j,shape(f-j,p)) for j in S.Poly(f-t,x,modulus=p).ground_roots()])
        T[d]=p,t
 if (1,1,7) in T and (1,3,5) in T:break
print([(S.Rational(a,2),f.subs(x,S.Rational(a,2))) for a in range(0,11)])
