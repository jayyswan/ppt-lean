from sympy import *
h,t,x,r=symbols('h t x r')
def lift(f):
    f=Poly(f,t).monic()
    g=Poly(f.as_expr().subs(t,t-f.nth(8)/9),t)
    s=Poly(g.as_expr().subs(t,t+h),t)
    a=s.nth(8)/3
    b=expand(s.nth(7)/3-a*a)
    u=expand(s.nth(6)-a**3-6*a*b)
    v=expand(s.nth(5)-3*a*a*b-3*b*b-2*a*u)
    w=expand(s.nth(4)-3*a*b*b-(a*a+2*b)*u-a*v)
    j=expand(s.nth(3)-b**3-2*a*b*u-b*v)
    k=expand(s.nth(2)-b*b*u-a*j)
    H=expand(s.nth(1)-b*j)
    X=t**3+a*t**2+b*t
    G=x**3+u*x**2+j*x+s.nth(0)
    assert expand(s.as_expr()-G.subs(x,X)-(v*X+k)*t**2-w*t**4-H*t)==0
    assert degree(H,h)<=4
    return H,v,w,expand(4*w*G-(v*x+k)**2)
def test(f):
    H,v,w,R=lift(f)
    assert gcd(H,w)==1
    disc=discriminant(R-4*w*r,x)
    levels=Poly(resultant(H,disc,h),r).primitive()[1]
    print('H',degree(H,h),Poly(H,h).count_roots(),'levels',levels.degree(),levels.count_roots(),'zero',levels.eval(0)==0)
    return levels
if __name__=='__main__':
    X=t**3-3*t
    for m in (0,1):
        Y=m*X/20+t*t/50+t/40+Rational(1,5)
        z=expand(X**3+X**2-Y**2)
        assert Poly(z,t).count_roots()==9
        H,v,w,R=lift(z)
        assert H.subs(h,-Rational(5,8))==0 and H.diff(h).subs(h,-Rational(5,8))!=0
        assert w.subs(h,-Rational(5,8))==-Rational(1,2500)
        assert test(z).eval(0)==0
    q3=t**9-4*t**8-148*t**7+461*t**6+6268*t**5-13296*t**4-81715*t**3+88440*t**2+151202*t+1
    psl=t**9-3*t**8-12000*t**7-295072*t**6+27805575*t**5+1157871573*t**4+7683210630*t**3-82305140040*t**2-848281897593*t-1186350537195
    for f in (q3,psl):
        L=test(f)
        print('factor degrees:', [z.degree() for z,m in L.factor_list()[1]])
        P=Poly(L.as_expr().subs(r,f),t).primitive()[1]
        print('composition real',len(P.intervals()))
        print('real counts',[len(Poly(f-Rational(a+b,2),t).intervals()) for (a,b),m in L.intervals(eps=1)])
        print('Frobenius data')
        res={}
        for p in primerange(11,1400):
            if P.LC()%p==0:continue
            try:fp=Poly(f,t,modulus=p)
            except:continue
            for alpha in Poly(L.as_expr(),r,modulus=p).ground_roots():
                if L.diff().eval(alpha)%p==0:continue
                fac=Poly(f-alpha,t,modulus=p).factor_list()[1]
                if any(m>1 for fac0,m in fac):continue
                shape=tuple(sorted(u.degree() for u,_ in fac))
                if shape in [(9,),(1,8),(2,7)]:res.setdefault(shape,(p,alpha))
            if (9,) in res and (1,8) in res and (2,7) in res:break
        print(res)
