"""Exact proof checks for ORIENTATION-SEARCH.md. Requires SymPy.

No cutoff on the heights or orders is inferred from these controls.
"""
from itertools import product
import sympy as s


def zero(a):
    assert s.cancel(a) == 0, a


def same(P, Q):
    assert all(s.simplify(x-y) == 0 for x,y in zip(P,Q)), (P,Q)


def neg(P):
    return -P[0],P[1],P[2]


def add(P, Q, m):
    x,y,z = P
    X,Y,Z = Q
    den = 1-m*x*x*X*X
    return tuple(s.factor(v/den) for v in (x*Y*Z+X*y*z,y*Y-x*X*z*Z,z*Z-m*x*X*y*Y))


def twice(P,m):
    return add(P,P,m)


m, x,y,z = s.symbols("m x y z")
P = (x,y,z)
O = (0,1,1)
turn = (0,-1,1)
sheet = (0,1,-1)
same(add(P,turn,m),(-x,-y,z))
same(add(neg(P),sheet,m),(x,y,-z))
same(twice(turn,m),O)
same(twice(sheet,m),O)
print("exact: orientation reversal, sheet involution and both torsion translations")

r,h = s.symbols("r h")
c,a = (1-h*h)/(1+h*h),2*h/(1+h*h)
u = (c+s.I*a)**2
lam = (1-r)/(1+r)
Z = (1+s.I*x)/(1-s.I*x)
q = (c-x*a)**2+r**2*(a+x*c)**2
zero(q/(1+x*x) - (1+r)**2/4*(1+lam*u*Z)*(1+lam/(u*Z)))


def direction(v):
    return (1+s.I*v)/(1-s.I*v)


def recover(v):
    # v is the smaller-modulus Cayley zero
    l = s.sqrt(s.simplify(v*s.conjugate(v)))
    assert 0<l<1
    return s.simplify((1-l)/(1+l)),s.simplify(-l/v)


def arm(C,A,R):
    w = (C+s.I*A)**2
    poly = (C-x*A)**2+R**2*(A+x*C)**2
    roots = s.solve(poly,x)
    assert len(roots)==2
    inner, = [s.simplify(direction(v)) for v in roots if s.im(v)>0]
    same(recover(inner),(R,w))
    return s.expand(poly)


R = s.Rational(2,3)
q1 = arm(s.Rational(3,5),s.Rational(4,5),R)
q2 = arm(s.Rational(5,13),s.Rational(12,13),R)
for g in (q1*q2,q1*(1+x*x)):
    poly = s.Poly(g,x)
    assert poly.discriminant()!=0
    assert poly.monoms()==[(4,),(3,),(2,),(1,),(0,)]
    print("exact: branch product support",poly.monoms())

# Local valuation step. An odd valuation at every target is impossible
# if more targets than branches reduce distinctly. At a hit, the
# determinant between colliding branches has at least the common depth.
def pays(row):
    return 2*int(row[0]>0) <= row[0]+sum(min(row[0],j) for j in row[1:])


assert not pays((1,0,0,0))
assert pays((1,1,0,0))
for row in product(range(5),repeat=4):
    if sum(row)%2==0:
        assert pays(row)
assert 2*(11-2)-(11+2*4-2)==1
assert 2*(10-2)-(10+2*4-2)==0
print("exact: local count with simple-failure control and height gap")

# Check the trace elimination nontrivially in Q(sqrt(2),sqrt(41))
# over Q(sqrt(2)), using the involution on sqrt(41).
half = s.Rational(1,2)
P = (s.Rational(3,5),s.Rational(4,5),s.sqrt(82)/10)
conjP = (P[0],P[1],-P[2])
reference = (1,0,s.sqrt(2)/2)
Q = add(twice(P,half),reference,half)
conjQ = add(twice(conjP,half),reference,half)
same(add(P,conjP,half),sheet)
same(add(Q,conjQ,half),twice(reference,half))


def minus_trace(point,other):
    return add(twice(point,half),neg(add(point,other,half)),half)


AP,AQ = minus_trace(P,conjP),minus_trace(Q,conjQ)
assert s.simplify(AP[0])!=0
same(twice(AP,half),AQ)
same(add(twice(P,half),neg(Q),half),neg(reference))
print("exact: two nonzero trace-adjusted points, relation, recovered fixed reference")

# Two coefficient fields. A relation over a larger real scalar
# field is detected by cancelling the off-field components.
e1,e2 = 1+s.sqrt(41),s.sqrt(2)-2*s.sqrt(41)
mat = s.Matrix([[1,-2]])
row, = mat.nullspace()
assert s.simplify(e1*row[0]+e2*row[1]-(2+s.sqrt(2)))==0
print("exact: linear descent of the additive correction")

# Orthogonality budget for the prime-to-conductor step in Lemma 4.
B,p,k,M = s.symbols("B p k M")
zero(2*((M+(k-1)/2)*(p-k)-(p-1)*M) - (k-1)*(p-k-2*M))
for coeffs in ([0,0,0,0,0,0,0,0,0,1,2],[0,0,-1,0,0,2,0,0,0,0,0]):
    n = len(coeffs)
    pair = sum((a-b)**2 for i,a in enumerate(coeffs) for b in coeffs[:i])
    assert pair == n*sum(a*a for a in coeffs)-sum(coeffs)**2
print("exact: cyclotomic trace budget and pairwise difference identity")
