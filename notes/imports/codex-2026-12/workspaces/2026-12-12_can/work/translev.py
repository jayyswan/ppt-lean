exec(open('work/finallev.py').read().split('    for f in (q3,psl)')[0])
from mpmath import mp
mp.dps=60
target=[-147682641,-108064558,-96573958,-29914872,-19171619,57167812,68995469,134916167,140328199]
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
def cert(f):
    H,v,w,R=lift(f)
    D=discriminant(R-4*w*r,x)
    L=Poly(resultant(H,D,h),r).primitive()[1].set_domain(ZZ)
    print('digits',len(str(L.LC())),len(str(L.nth(0))))
    print('H/L degree real counts',H.as_poly(h).count_roots(),len(L.intervals()))
    det=Poly(discriminant(f-r,t),r)
    regions=sorted([(a,0) for (a,b),m in L.intervals(eps=1)]+[(a,1) for (a,b),m in det.intervals(eps=1)])
    print('order',[(str(a)[:6],k) for a,k in regions])
    print('counts',[len(Poly(f-a,t).intervals()) for a,k in regions if not k])
    res={}
    # certify by one Frobenius in wreath C2 wr S4 and cycle tests
    for p in primerange(13,1500):
        if not L.LC()%p:continue
        g=L.set_modulus(p)
        fa=g.factor_list()[1]
        if any(m!=1 for _,m in fa):continue
        typ=tuple(sorted(b.degree() for b,m in fa))
        if typ in [(8,),(1,1,6),(1,1,1,1,1,1,2)]:res.setdefault(('lvl',typ),p)
        for b,m in fa:
            if b.degree()!=1:continue
            a=-int(b.nth(0))
            n=Poly(f-a,t,modulus=p).factor_list()[1]
            shape=tuple(sorted(u.degree() for u,_ in n))
            if shape in [(9,),(1,8),(2,7)] and all(m==1 for _,m in n):res.setdefault(shape,(p,a))
        if len(res)==6:break
    print(res)
for base,d in [(psl,16),(q3,10)]:
    y,f=ch(base,d)
    print(y,flush=True)
    cert(f)
