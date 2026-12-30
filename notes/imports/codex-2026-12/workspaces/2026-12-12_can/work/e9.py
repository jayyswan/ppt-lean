from sympy import *
t,h=symbols("t h")
X=t**3-3*t
Y=X/20+t*t/50+t/40+Rational(1,5)
f=expand(X**3+X**2-Y**2)
exec(open('work/m1s.py').read().split('z=')[0].split('f=t')[0])
A,I,B,J,C,D,E,F=[f.coeff(t,j) for j in range(7,-1,-1)]
exec('z='+open('work/m1s.py').read().split('z=')[1].split('print')[0])
print(f,factor(H),w,nroots(H))
print(nroots(f))
