a=open('work/translev.py').read().replace('def cert(f):','def cert(f,scale):').replace('cert(f)\n','cert(f,9*10**(8+d))\n')
a=a[:a.index("    print('H/L")]+"""
    det=Poly(discriminant(f-r,t),r)
    du=scale**9
    Ls=Poly(L.as_expr().subs(r,r*du),r).primitive()[1]
    Ds=Poly(det.as_expr().subs(r,r*du),r).primitive()[1]
    regions=sorted([(a,b,0) for (a,b),m in Ls.intervals(eps=Rational(1,1000000))]+[(a,b,1) for (a,b),m in Ds.intervals(eps=Rational(1,1000000))])
    assert len(regions)==16 and all(i[1]<j[0] for i,j in zip(regions,regions[1:]))
    print('order',[(round(float(a),7),k) for a,b,k in regions])
    print('counts',[len(Poly(f-a*du,t).intervals()) for a,b,k in regions if not k])
    tests={}
"""+a[a.index("    res={}"):].replace('        for b,m in fa:',"""        if typ==(8,):
            Rn=int(resultant(g.as_expr(),det.set_modulus(p).as_expr(),r))%p
            if Rn: tests.setdefault(pow(Rn,(p-1)//2,p)==1,p)
        for b,m in fa:""").replace('if len(res)==6:break','if len(res)==6 and len(tests)==2:break').replace('print(res)','print(res,tests)')
open('work/trans2.py','w').write(a)
