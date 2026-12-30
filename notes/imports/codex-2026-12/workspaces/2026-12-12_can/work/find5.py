import numpy as np, itertools as it, sympy as s
x=s.Symbol('x')
best=10**7
for a,b,c,d,e in it.product([0,-1,-2],range(-9,-2),range(-6,7),range(-1,10),[-2,-1,1,2]):
 f=[1,a,b,c,d,e]
 if any(abs(i.imag)>0.0000001 for i in np.roots(f)):continue
 F=s.Poly(f,x)
 D=F.discriminant()
 if 0<D<best and F.is_irreducible and s.polys.numberfields.galois_group(F)[0].order()==120:
  print(F,D);best=D
