from sympy import *
x=symbols('x')
f=x**9-3*x**8-12000*x**7-295072*x**6+27805575*x**5+1157871573*x**4+7683210630*x**3-82305140040*x**2-848281897593*x-1186350537195
print(nroots(f))
for p in [3,37,2977717]:print(p,factor(f,modulus=p))
print(factorint(discriminant(f,x)))
print([factorint(abs(a)) for a in Poly(f,x).all_coeffs()])
