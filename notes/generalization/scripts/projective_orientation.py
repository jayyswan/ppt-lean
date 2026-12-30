"""Exact checks for ORIENTATION-SEARCH.md §8. Requires SymPy."""
import sympy as s


def zero(expr):
    assert s.cancel(expr) == 0, expr


q, b, z, v, w, h, k, r, x = s.symbols("q b z v w h k r x")

# Upper half-plane locus: |(p-c)/(p-conj(c))|^2=lambda^2.
lam = (1-r)/(1+r)
center_height = v*(1+lam**2)/(1-lam**2)
radius = 2*v*lam/(1-lam**2)
zero(center_height**2-radius**2-v**2)
zero(h**2+(k-v)**2-lam**2*(h**2+(k+v)**2)
     -(1-lam**2)*(h**2+(k-center_height)**2-radius**2))


def norm_numerator(v):
    return (v-h)**2+k**2


def norm_denominator(v):
    return (1-v*h)**2+(v*k)**2


zero(norm_numerator(q)*norm_denominator(-q)-norm_numerator(-q)*norm_denominator(q)
     +4*h*q*(1-q**2)*(1-h**2-k**2))
print("exact: circular point recovery and bisector, including the boundary factors")


def phi(w):
    return (w-b)/(1+b*w)


D = (1-b*b*q*q)/(q*q-b*b)
zero(phi(q)*phi(q).subs(b,-b)-1/D)


def cube(x,D):
    return x*(x-1)*(x-D)


def double_x(x,D):
    return (x**2-D)**2/(4*cube(x,D))


dsq = (1+r)**2/4*(1-lam**2*x)*(1-1/x)
zero(-4*x**2*dsq/((1+r)*lam)**2-cube(x,1/lam**2))
zero(double_x(-1/lam,1/lam**2))
print("exact: Jacobi to Legendre, identity maps to four-torsion")

common = (z-b)/((1+b*z)*(q**2-b**2))
slopes = []
for v in (q,-q):
    zero(phi(1/v)-D*phi(v))
    xv = phi(z)/phi(v)
    mult = (1+b**2)*(1+b*v)/((1+b*z)*(v-b))
    zero(cube(xv,D)-v*(z-v)*(z-1/v)*mult**2*common)
    zero(xv.subs(b,z))
    slopes.append(s.diff(xv,b).subs(b,z))
ratio = s.cancel(slopes[0]/slopes[1])
zero(ratio-(1+z*q)*(-q-z)/((q-z)*(1-z*q)))
num, den = s.fraction(ratio)
assert s.degree(num,z)==s.degree(den,z)==2
print("exact: common radical and squared tangent ratio")
res = s.resultant(num,den,z)
zero(res-4*q**2*(1+q**2)**2)
print("tangent resultant:", s.factor(res))

# The homogeneous duplication pair stays coprime exactly at smooth fibres.
T = s.symbols("T")
res = s.resultant((x**2-T)**2,4*cube(x,T),x)
zero(res-256*T**4*(T-1)**4)
print("exact: quartic duplication resultant",s.factor(res))
