s=open('outputs/check_nonic_levels.py').read().split('    for f in (q3,psl)')[0]
data=open('work/trans5.py').read()
signs=open('work/signs.py').read()
s=s[:s.index("if __name__")]+signs[signs.index("def signs"):signs.index("for q in")]+data[data.index("def cert"):data.index("for base,d")]+"""
    assert len(res)==6 and len(tests)==2
    assert Poly(H,h).degree()==4 and gcd(H,w)==1 and L.degree()==8 and L.nth(0)!=0
    assert len(Poly(f,t).intervals())==9
    counts=[9-2*abs(sum(1 for aa,bb,kk in regions if kk and aa<a)-4) for a,b,k in regions if not k]
    assert counts==[1,3,9,9,9,9,1,1]
    assert all(b<0 for a,b,k in regions[:8]) and all(a>0 for a,b,k in regions[8:])
    assert sign(resultant(L.as_expr(),det.as_expr(),r))==-1

"""+s[s.index("if __name__"):]
s+="""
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
"""
s=s.replace("    print(len(regions));assert","    assert").replace("    print('digits',len(str(L.LC())),len(str(L.nth(0))))","").replace("round(float(a),7)","round(float(a),10)")
open('outputs/check_nonic_levels.py','w').write(s)
