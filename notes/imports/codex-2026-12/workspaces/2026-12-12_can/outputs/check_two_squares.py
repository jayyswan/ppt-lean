from sympy import *
t=symbols('t')
q3=t**9-4*t**8-148*t**7+461*t**6+6268*t**5-13296*t**4-81715*t**3+88440*t**2+151202*t+1
psl=t**9-3*t**8-12000*t**7-295072*t**6+27805575*t**5+1157871573*t**4+7683210630*t**3-82305140040*t**2-848281897593*t-1186350537195
def get(f,a):
 F=Poly((t-a)*f,t)
 r=Poly(t**5,t,domain=QQ)
 for j in range(4,-1,-1):r+=Poly((F-r*r).nth(5+j)*t**j/2,t)
 q=r*r-F
 assert q.degree()<=4
 return r,q
def good(q):
 return q.degree()==4 and q.LC()>0 and q.discriminant()!=0 and q.count_roots()==0
if __name__=='__main__':
 r,q=get(t**9,1)
 assert good(q) and (q*65536).as_expr()==2688*t**4+768*t**3+324*t**2+140*t+49
 assert q.discriminant()==Rational(3**5*7**9,2**71)
 assert (r.eval(0)*256,r.eval(1)*256)==(-7,63)

 def jet(p,x,m):
    b=[int((q*65536).shift(x).nth(j)) for j in range(m)]
    h=[int(r.eval(x)*256)%p]
    assert (h[0]**2-b[0])%p==0
    for j in range(1,m):
        h.append((b[j]-sum(h[k]*h[j-k] for k in range(1,j)))*pow(2*h[0],-1,p)%p)
    return sum(h[j]*t**j for j in range(m))
 for p,m in [(11,3),(31,2)]:
    u,v=jet(p,0,m),jet(p,1,m)
    A=[]
    for a,b in [(t**j,0) for j in range(m+1)]+[(0,t**j) for j in range(m-1)]:
        L=Poly(a+b*u,t)
        R=Poly(sympify(a).subs(t,t+1)-sympify(b).subs(t,t+1)*v,t)
        A.append([int(L.nth(j)) for j in range(m)]+[int(R.nth(j)) for j in range(m)])
    print('jet matrix',p,A)
    assert Matrix(A).det()%p==0
 for f,p in [(q3,41),(psl,17)]:
    g=Poly(f,t,modulus=p)
    assert g.is_irreducible
    y=Poly(t,t,modulus=p)
    A=[]
    for i in range(9):
        A.append([int(y.nth(j)) for j in range(9)])
        y=(y**p).rem(g)
    assert Matrix(A).det()%p
    d=11*31*p
    e=Rational(d,1000000001)
    assert gcd(d,e.q)==1
    z=Poly(expand(f.subs(t,t/e)*e**9),t)
    r1,q1=get(z.as_expr(),1)
    assert good(q1) and z.count_roots()==9
    print('normal basis prime',p,'epsilon',e,'disc sign',sign(q1.discriminant()))

 # A split real test of the two independent rank conditions.
 # Each rounded column entry has absolute error at most 1/N.
 # Expand the determinant by permutations and use a telescoping bound.
 N=10**80
 def ranktest(M):
    n=M.rows
    A=M.applyfunc(lambda x:floor(N*x))
    H=max(map(abs,A))+1
    assert abs(A.det())>factorial(n)*n*H**(n-1)
 C=Matrix([[Rational(j)/(i*i+j)**Rational(3,2) for j in range(1,7)] for i in range(1,7)])
 B=Matrix([[1,Rational(1,i)]+[Rational(j)/sqrt(i*i+j) for j in range(1,7)] for i in range(1,9)])
 ranktest(C)
 ranktest(B)
 print('rank witnesses verified')
