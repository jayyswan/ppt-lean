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
    assert degree(gcd(H,w),h)==0
    disc=discriminant(R-4*w*r,x)
    levels=Poly(resultant(H,disc,h),r).primitive()[1]
    print('H',degree(H,h),Poly(H,h).count_roots(),'levels',levels.degree(),levels.count_roots(),'zero',levels.eval(0)==0)
    return levels
def signs(q):
 f=prod(t-c for c in q)
 H,v,w,R=lift(f)
 L=resultant(H,discriminant(R-4*w*r,x),h)
 D=discriminant(f-r,t)
 return [sign(y) for y in (discriminant(H,h),discriminant(L,r),resultant(L,D,r))]
def cert(f,scale):
    H,v,w,R=lift(f)
    D=discriminant(R-4*w*r,x)
    L=Poly(resultant(H,D,h),r).primitive()[1].set_domain(ZZ)


    det=Poly(discriminant(f-r,t),r)
    du=scale**9
    Ls=Poly(L.as_expr().subs(r,r*du),r).primitive()[1]
    Ds=Poly(det.as_expr().subs(r,r*du),r).primitive()[1]
    regions=sorted([(a,b,0) for (a,b),m in Ls.intervals(eps=Rational(1,10000000000))]+[(a,b,1) for (a,b),m in Ds.intervals(eps=Rational(1,10000000000))])
    assert len(regions)==16 and all(i[1]<j[0] for i,j in zip(regions,regions[1:]))
    print('order',[(round(float(a),10),k) for a,b,k in regions])
    print('counts',[9-2*abs(sum(1 for aa,bb,kk in regions if kk and aa<a)-4) for a,b,k in regions if not k])
    tests={}
    res={}
    # certify by one Frobenius in wreath C2 wr S4 and cycle tests
    for p in primerange(13,1500):
        if not L.LC()%p:continue
        g=L.set_modulus(p)
        fa=g.factor_list()[1]
        if any(m!=1 for _,m in fa):continue
        typ=tuple(sorted(b.degree() for b,m in fa))
        if typ in [(8,),(1,1,6),(1,1,1,1,1,1,2)]:res.setdefault(('lvl',typ),p)
        if typ==(8,):
            Rn=int(resultant(g.as_expr(),det.set_modulus(p).as_expr(),r))%p
            if Rn: tests.setdefault(pow(Rn,(p-1)//2,p)==1,p)
        for b,m in fa:
            if b.degree()!=1:continue
            a=-int(b.nth(0))
            n=Poly(f-a,t,modulus=p).factor_list()[1]
            shape=tuple(sorted(u.degree() for u,_ in n))
            if shape in [(9,),(1,8),(2,7)] and all(m==1 for _,m in n):res.setdefault(shape,(p,a))
        if len(res)==6 and len(tests)==2:break
    print(res,tests)

    assert len(res)==6 and len(tests)==2
    assert Poly(H,h).degree()==4 and degree(gcd(H,w),h)==0 and L.degree()==8 and L.nth(0)!=0
    assert len(Poly(f,t).intervals())==9
    counts=[9-2*abs(sum(1 for aa,bb,kk in regions if kk and aa<a)-4) for a,b,k in regions if not k]
    assert counts==[1,3,9,9,9,9,1,1]
    assert all(b<0 for a,b,k in regions[:8]) and all(a>0 for a,b,k in regions[8:])
    assert sign(resultant(L.as_expr(),det.as_expr(),r))==-1

def check_normalization():
    q=[-144801096,-109882503,-86323776,-48902358,-15899886,49515441,81669641,133349376,141275162]
    f=prod(t-Rational(a,10**8) for a in q)
    H,v,w,R=lift(f)
    L=Poly(resultant(H,discriminant(R-4*w*r,x),h),r)
    D=Poly(discriminant(f-r,t),r)
    assert len(L.intervals())==8 and Poly(H,h).count_roots()==4
    lo,hi=Rational(26,1000),Rational(29,1000)
    assert D.count_roots(0,hi)==0 and L.count_roots(lo,hi)==1
    assert L.count_roots(-oo,lo)==5
    a,b=Poly(H,h).intervals(eps=Rational(1,10**20))[3][0]
    assert a>Rational(1,2) and max(w.subs(h,a),w.subs(h,b))<0
    # Bound the cubic and its first two derivatives over a small rectangle.
    def bounds(P,y,z):
        p=Poly(P,x,h)
        lower=upper=0
        for (i,j),c in p.terms():
            u,v=c*y**i*a**j,c*z**i*b**j
            lower+=min(u,v)
            upper+=max(u,v)
        return lower,upper
    y,z=Rational(123400,100000),Rational(123405,100000)
    assert bounds(diff(R,x),y,y)[0]>0 and bounds(diff(R,x),z,z)[1]<0
    assert bounds(diff(R,x,2),y,z)[1]<0
    assert bounds(R-4*w*lo,y,z)[1]<0 and bounds(R-4*w*hi,y,z)[0]>0


if __name__=='__main__':
    check_normalization()
    X=t**3-3*t
    for m in (0,1):
        Y=m*X/20+t*t/50+t/40+Rational(1,5)
        z=expand(X**3+X**2-Y**2)
        assert Poly(z,t).count_roots(-2,2)==9
        H,v,w,R=lift(z)
        assert H.subs(h,-Rational(5,8))==0 and H.diff(h).subs(h,-Rational(5,8))!=0
        assert w.subs(h,-Rational(5,8))==-Rational(1,2500)
        assert test(z).eval(0)==0
    q3=t**9-4*t**8-148*t**7+461*t**6+6268*t**5-13296*t**4-81715*t**3+88440*t**2+151202*t+1
    psl=t**9-3*t**8-12000*t**7-295072*t**6+27805575*t**5+1157871573*t**4+7683210630*t**3-82305140040*t**2-848281897593*t-1186350537195

    for f in (q3,psl):
        L=test(f)
        assert L.degree()==8 and L.eval(0)!=0 and L.is_irreducible
    for q,expect in [
        ([-15,-13,-12,-7,-4,3,6,12,13],[1,-1,1]),
        ([-10,-4,-2,2,3,5,6,8,13],[-1,1,1]),
        ([-10,-6,-1,1,3,5,8,10,12],[1,1,1])]:
        assert signs(q)==expect
    # Coefficients from low to high. Everything below is exact integer arithmetic.
    for base,scale,c in [
        (psl,9*10**28,[-101203740474440699264234892384,-90341751246064455519263784960,-1462581283157772317522657280,1113464697338291281320738816,39137118385813220361240576,-219027164183452333375488,-15742269996582602539008,-18939804068859035904,1332874655373498336]),
        (q3,9*10**20,[-143096851903415836342,321015287431194587136,11716830930498050304,-12979085446627130880,-394571056236863040,307559979028442196,3297284888475114,-2088868070661705,6940935176634])]:
        y=sum(a*t**i for i,a in enumerate(c))
        f=Poly(resultant(base,x-y,t),x)
        assert f.nth(8)==0 and f.is_sqf
        cert(f.as_expr().subs(x,t),scale)
    print('All exact checks passed')

