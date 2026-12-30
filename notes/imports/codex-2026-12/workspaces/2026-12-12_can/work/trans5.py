exec(open('work/finallev.py').read().split('    for f in (q3,psl)')[0])
from mpmath import mp
mp.dps=60
target=[-144801096,-109882503,-86323776,-48902358,-15899886,49515441,81669641,133349376,141275162]
def ch(f,d):
    roots=[mp.mpf(str(a)) for a in nroots(f,n=55,maxsteps=500)]
    M=mp.matrix([[a**i for i in range(9)] for a in roots])
    coeff=mp.lu_solve(M,mp.matrix(target))
    c=[round(a*10**d) for a in coeff]
    c[0]=0
    y=sum(a*t**i for i,a in enumerate(c))
    g=Poly(resultant(f,x-y,t),x)
    l=g.nth(8)
    y=9*y+l
    return y,Poly(resultant(f,x-y,t),x).as_expr().subs(x,t)
def cert(f,scale):
    H,v,w,R=lift(f)
    D=discriminant(R-4*w*r,x)
    L=Poly(resultant(H,D,h),r).primitive()[1].set_domain(ZZ)
    print('digits',len(str(L.LC())),len(str(L.nth(0))))

    det=Poly(discriminant(f-r,t),r)
    du=scale**9
    Ls=Poly(L.as_expr().subs(r,r*du),r).primitive()[1]
    Ds=Poly(det.as_expr().subs(r,r*du),r).primitive()[1]
    regions=sorted([(a,b,0) for (a,b),m in Ls.intervals(eps=Rational(1,10000000000))]+[(a,b,1) for (a,b),m in Ds.intervals(eps=Rational(1,10000000000))])
    print(len(regions));assert len(regions)==16 and all(i[1]<j[0] for i,j in zip(regions,regions[1:]))
    print('order',[(round(float(a),7),k) for a,b,k in regions])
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
for base,d in [(psl,20),(q3,12)]:
    y,f=ch(base,d)
    print(y,flush=True)
    cert(f,9*10**(8+d))
