from sympy import *
t,h,x,r=symbols('t h x r')
exec(open('outputs/check_nonic_levels.py',encoding='utf-8-sig').read().split("if __name__")[0])
q=[-144801096,-109882503,-86323776,-48902358,-15899886,49515441,81669641,133349376,141275162]
f=prod(t-Rational(a,10**8) for a in q)
H,v,w,R=lift(f)
L=Poly(resultant(H,discriminant(R-4*w*r,x),h),r)
D=Poly(discriminant(f-r,t),r)
print(H,w)
print([(float(a),float(b)) for (a,b),m in L.intervals(eps=Rational(1,10**12))])
print([(float(a),float(b)) for (a,b),m in D.intervals(eps=Rational(1,10**12))])
print(Poly(H,h).intervals(eps=Rational(1,10**12)))
