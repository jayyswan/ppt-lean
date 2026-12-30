exec(open("work/scan13.py").read().split("best=0")[0])
for t in [S.Rational(1,2),S.Rational(123,250)]:
 D=S.Poly(R.subs(q,t),r).clear_denoms()[1].primitive()[1]
 print(t,count(float(t)),D,D.count_roots(-S.oo,S.oo),D.is_irreducible)
