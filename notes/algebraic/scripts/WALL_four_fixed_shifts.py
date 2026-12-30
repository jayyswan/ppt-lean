"""Exact identities used in Wall-Four-Fixed-Shifts.md."""
from sympy import symbols, expand, cancel, simplify

a,b,c,d = symbols('a b c d')
x,y,u,v = symbols('x y u v')


def wedge(p,q):
    return p[0]*q[1]-p[1]*q[0]


def cr(p,q,r,s):
    return wedge(p,r)*wedge(q,s)/(wedge(p,s)*wedge(q,r))


def transformation(t):
    return a*t+b,c*t+d


def value(t):
    num,den = transformation(t)
    return num/den


assert expand(wedge(transformation(x),transformation(y))-(a*d-b*c)*(x-y))==0
assert cancel(cr(*(transformation(t) for t in (x,y,u,v)))-cr(*((t,1) for t in (x,y,u,v))))==0
assert cancel(value(x)/value(y) * (a*y+b)*(c*y+d)/((a*x+b)*(c*x+d)) -
              ((c*y+d)/(c*x+d))**2)==0
print("exact: diagonal determinant, cross-ratio invariance, projective square identity")

H,g,R,n,m = symbols("H g R n m")
ram = H+(m*H-R)/2
assert simplify(2*(ram-(2*H+2*g-2)) - ((m-2)*H-R+4-4*g))==0
assert simplify((2*(H+H)-2*ram.subs({m:4,R:2*H})))==0
assert simplify(2*(n-2)*H-(n+2)*H-(n-6)*H)==0
# At m=3 the lower bound on R is only H, so the equality proof does not apply.
assert simplify(2*ram.subs({m:3,R:H})-4*H)==0
assert 1+2**3*(4-2)==17
print("exact: four-shift saturation and genus-one seven-slot bound; three-shift failure control")
