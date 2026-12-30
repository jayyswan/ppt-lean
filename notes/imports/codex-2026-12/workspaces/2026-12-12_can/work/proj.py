import sympy as S
x,p,q,r,s=S.symbols('x p q r s')
H=[1]
for i in range(1,18): H.append(S.expand(sum(c*H[i-j] for j,c in enumerate([0,1,-q,r,-s]) if 1<=j<=i)))
for n in range(9,16):
 f,g=H[n-3:n-1]
 print(n,'r,s degrees',[(S.degree(h,r),S.degree(h,s)) for h in [f,g]])
 for a,b in [(r,s),(s,r)]:
  R=S.resultant(f,g,b)
  print(a,S.degree(R,a),S.factor(S.LC(S.Poly(R,a))),S.factor_list(R)[0],[(S.degree(h,a),e) for h,e in S.factor_list(R)[1]])
