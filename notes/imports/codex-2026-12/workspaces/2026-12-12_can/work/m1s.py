from sympy import *
h,t=symbols('h t')
A,B,C,D,E,F,I,J=symbols('A B C D E F I J')
f=t**9+A*t**7+B*t**5+C*t**3+D*t**2+E*t+F+I*t**6+J*t**4
z=Poly(f.subs(t,t+h),t)
f0,f1,f2,f3,f4,f5,f6,f7,f8,_9=[z.nth(i) for i in range(10)]
a=f8/3;b=f7/3-a*a
u=expand(f6-a**3-6*a*b)
v=expand(f5-3*a*a*b-3*b*b-2*a*u)
w=expand(f4-3*a*b*b-(a*a+2*b)*u-a*v)
j=expand(f3-b**3-2*a*b*u-b*v)
k=expand(f2-b*b*u-a*j)
H=expand(f1-b*j)
print('a b u v w j k H')
for g in [a,b,u,v,w,j,k,H]:
 print(collect(g,h))
