from audit_flags import *
from check_seven import equations14
Y=p**2-1
new=equations14(a,w,p,v,u)
old=equations(a,w,p,Y,v,u)
def row(k):
    return s.Poly(k,a,w,p,v,u)
all_monomials=sorted(set().union(*(set(row(k).monoms()) for k in old+new)))
def mat(rows):
    return s.Matrix([[row(k).coeff_monomial(m) for m in all_monomials] for k in rows])
X=mat(new)
O=mat(old)
print("ranks", X.rank(), O.rank(), X.col_join(O).rank())
assert X.rank()==44 and X.col_join(O).rank()==44
eq((3*a*w+5*h*a**3)*p*p-3*(a*w+h*a**3)*Y,3*a*w+h*a**3+2*h*a**3*(p**2+1))
assert X.col_join(mat([a**3*(p**2+1)])).rank()==44
assert max(row(k).total_degree() for k in new)==7
print("All original equations and the extra cubic follow. Homogeneous identity verified.")
