"""Proof checks for PAIRED-LENGTHS.md. Python 3, SymPy and mpmath."""

import sympy as S
import mpmath as mp

t, x, m, r, u, v = S.symbols("t x m r u v")


def zero(expr):
    assert S.cancel(expr) == 0, S.factor(expr)


# Work in the basis dt/w for w^2=P.
P = (1+t**2)**2-4*m*t**2


def d(a):
    """d(a*w) in this basis."""
    return S.diff(a,t)*P + a*S.diff(P,t)/2


X = 2*t/(1+t**2)
zero(2*P/(1+t**2)**2 - d(t/(1+t**2)) - (1-t**2))
zero(P - d(t/3) - S.Rational(2,3)*(1+(1-2*m)*t**2))
zero(S.diff(X,t)**2*P - 4*(1-X**2)*(1-m*X**2))
zero(P - d(t/3 - S.Rational(2,3)*(2*m-1)*t/(1+t**2))
     - S.Rational(4,3)*((1-m)+(2*m-1)*(1-m*X**2)))

# Descending Landen, expressed entirely in x=sin(phi).
# Z = (1+r)*x*(1-x^2)/y where y^2=B, z=sin(psi).
B = (1-x**2)*(1-(1-r**2)*x**2)
A = (1+r)*x*(1-x**2)
z2 = A**2/B
M = (1-r)**2/(1+r)**2
dz = S.diff(A,x)-A*S.diff(B,x)/(2*B)  # y dz/dx
zero(dz**2 - (1+r)**2*(1-z2)*(1-M*z2))
zero(1-(1-r**2)*x**2 + r - (1+r)**2*(1-M*z2)/2 - (1-r)*dz/2)
zero(r**2-r*(1-2*r**2)-r*(r+1)*(2*r-1))
print("exact: both period reductions, Landen pullback and matching equation")

# Check the final identity again without composing the preceding reductions.
p = P.subs(m,S.Rational(3,4))
a = 3*t*(1-t**2)/(1+t**2)
b = (1-4*t**2+t**4)/(1+t**2)
zero((a**2+b**2)/p-1)
zprime = S.diff(a,t)-a*S.diff(p,t)/(2*p)
zero(zprime**2 - 9*(1-a**2/p)*(1-a**2/(9*p)))
boundary = t**3/(3*(1+t**2))+a/(12*p)
zero(p-d(boundary).subs(m,S.Rational(3,4))
     -S.Rational(3,4)*(1-a**2/(9*p)))
print("exact: ellipse coordinates, oriented derivative at zero and endpoint correction")
assert zprime.subs(t,0)==3 and boundary.subs(t,0)==0
delta_num = 1-X**2/2
zero(delta_num**2*(1+t**2)**2/p-(1-a**2/(9*p)))
aa, bb = S.symbols("a b")
transverse = S.Poly((aa*t+bb)**2*(1+t**2)**2*p - 9*t**2*(1-t**2)**2,t)
degrees = [k for (k,) in transverse.monoms()]
print("exact: generic transverse support",degrees)
assert degrees == [10,9,8,7,6,4,3,2,1,0]

# Riccati equation for both period averages, including the second cycle.
def h(U):
    return (2*(1-m)*U-(1-m)-U**2)/(2*m*(1-m))


zero(h(1-u)-h(u).subs(m,1-m))
for c in [S.Integer(0), (1-m)/(2*m-1)]:
    R = (v+c)/(u+c)
    derivative = S.diff(R,m)+h(u)*S.diff(R,u)+h(v)*S.diff(R,v)
    zero(2*m*(1-m)*(u+c)**2*derivative -
         (u-v)*(u*v-(1-m)+c*(u+v-2*(1-m))+2*m*(1-m)*S.diff(c,m)))
print("exact: two derivative factorizations")

mp.mp.dps = 60
def averages(m):
    U = mp.ellipe(m)/mp.ellipk(m)
    V = 1-mp.ellipe(1-m)/mp.ellipk(1-m)
    return U,V


U,V = averages(mp.mpf(3)/4)
u0,v0 = averages(mp.mpf(1)/9)
assert abs(v0/u0-(1+2*V)/(1+2*U)) < mp.mpf('1e-56')
for t0 in map(mp.mpf,['-0.73','0.33','0.8','1.2']):
    w = lambda a: mp.sqrt(1-a*a+a**4)
    phi = 2*mp.atan(t0)
    psi = phi+mp.atan2(mp.sin(phi)/2, mp.cos(phi))
    wave = mp.quad(w,[0,t0])
    ellipse = mp.quad(lambda a: mp.sqrt(1-mp.sin(a)**2/9),[0,psi])
    diff = wave-ellipse/4-t0**3*w(t0)/(3*(1+t0*t0))-mp.sin(psi)/12
    assert abs(diff)<mp.mpf('1e-55')
print("numerical: both period ratios and four signed endpoint integrals")

# Section 9. Work with squared sine u, and fixed angles in taking d/dm.
Q = 1-m*u
zero((1-m)*(Q**(-S.Rational(1,2))+2*m*S.diff(Q**(-S.Rational(1,2)),m))
     -(1-m)*Q**(-S.Rational(3,2)))
den = 1-m*u**2
cos2 = (1-2*u+m*u**2)/den
sn2sq = 4*u*(1-u)*Q/den**2
dn2 = (1-2*m*u+m*u**2)/den
zero(1-cos2**2-sn2sq)
zero(1-m*sn2sq-dn2**2)
defect = u**3*(1-u)/(Q*(1-2*m*u+m*u**2)**2)
zero(S.diff(cos2,m)**2/(sn2sq*dn2**2)-defect)
fixed = defect.subs(m,S.Rational(1,2))
assert fixed.subs(u,S.Rational(1,2))==S.Rational(16,75)
poly = S.Poly(S.cancel((fixed-S.Rational(16,75))/(2*u-1)).as_numer_denom()[0],u)
assert poly.degree()==4
quartic = u**4-43*u**3+32*u**2-8*u+16
assert poly.as_expr()==-8*quartic and poly.count_roots(S.Rational(969,1000),S.Rational(971,1000)) == 1
assert poly.count_roots(0,1)==1
assert S.cancel(dn2.subs({m:S.Rational(1,2),u:S.Rational(1,2)})) == S.Rational(5,7)
assert S.Poly((1-u+u**2/2)-S.Rational(9,10)*(1-u**2/2),u).count_roots(
    S.Rational(969,1000),S.Rational(971,1000))==0
assert ((1-u+u**2/2)-S.Rational(9,10)*(1-u**2/2)).subs(u,S.Rational(97,100))>0
print("exact: duplication defect, contact quartic, second root and speed bounds")

# Replay the four-arm contact by independent signed curvature integration.
v0 = mp.findroot(lambda a:a**4-43*a**3+32*a*a-8*a+16,mp.mpf('0.97'))
def pair(arg):
    sn = mp.sqrt(arg)
    cn = mp.sqrt(1-arg)
    return mp.asin(sn),mp.atan2(2*sn*cn*mp.sqrt(1-arg/2),1-2*arg+arg**2/2)


angles = pair(mp.mpf('0.5'))+pair(v0)
weights = (2,-1,-2,1)
def rad(angle):
    return mp.mpf('0.5')/(1-mp.sin(angle)**2/2)**mp.mpf('1.5')


def total(theta):
    return sum(n*rad(angle+theta) for n,angle in zip(weights,angles))


def length(angle):
    return mp.quad(rad,[0,angle])


def signed(theta):
    return sum(n*length(angle+theta) for n,angle in zip(weights,angles))


assert abs(signed(0))<mp.mpf('1e-52') and total(0)<-1
assert abs(2*length(angles[0])-length(angles[1]))>mp.mpf('0.2')
start = -mp.atan(mp.mpf(1)/100)
assert abs(signed(start)-mp.quad(lambda x:-total(x),[start,0]))<mp.mpf('1e-52')
print("numerical: nonzero two-arm residual, four-arm mark and signed speed",mp.nstr(total(0),10))

# Section 10. Use two ordinary relations with *different* derivative errors.
# Recover a zero-level mark in their span by rational linear algebra.
defects = [-S.sqrt(fixed.subs(u,w)) for w in [S.Rational(1,2),S.Rational(2,3)]]
row = S.Matrix([[S.simplify(e/S.sqrt(3)) for e in defects]])
assert all(q.is_Rational and q != 0 for q in row)
kernel, = row.nullspace()
kernel *= S.ilcm(*[q.q for q in kernel])
assert (S.Matrix([defects])*kernel)[0].simplify()==0
arms = S.Matrix([[2,0],[-1,0],[0,2],[0,-1]])*kernel
assert list(arms) in [[6,-3,-4,2],[-6,3,4,-2]]
print("exact: two independent input rows, projected errors",row,"recovered weights",list(arms))
angles = pair(mp.mpf('0.5'))+pair(mp.mpf(2)/3)
weights = tuple(map(int,arms))
assert abs(signed(0))<mp.mpf('1e-52') and abs(total(0))>mp.mpf('0.01')
print("numerical: recovered mark, signed speed",mp.nstr(total(0),12))

# Verify the group operation with the two input angles frozen and the
# *modulus* varied. The three coordinates have no symbolic square-root
# branch ambiguity near 1/2, where all dn's are positive.
def plus(P1,P2):
    s,c,d = P1
    S1,C,D = P2
    den = 1-m*s**2*S1**2
    return ((s*C*D+S1*c*d)/den, (c*C-s*S1*d*D)/den, (d*D-m*s*S1*c*C)/den)


for arg,err in zip([S.Rational(1,2),S.Rational(2,3)],defects):
    s,c = S.sqrt(arg),S.sqrt(1-arg)
    point = (s,c,S.sqrt(1-m*arg))
    ss = S.sqrt(sn2sq.subs({u:arg,m:S.Rational(1,2)}))
    cc = cos2.subs({u:arg,m:S.Rational(1,2)})
    neg = (-ss,cc,S.sqrt(1-m*ss**2))
    triple = plus(plus(point,point),neg)
    for entry,base,der in zip(triple,[0,1,1],[err,0,0]):
        assert S.simplify(entry.subs(m,S.Rational(1,2))-base)==0
        assert S.simplify(S.diff(entry,m).subs(m,S.Rational(1,2))-der)==0

# Support-normal parametrization in axes of one ellipse.
z = S.symbols("z",real=True)
hh = S.sqrt(1-m*S.sin(z)**2)
for coord,tangent in [(S.cos(z)/hh,-S.sin(z)),((1-m)*S.sin(z)/hh,S.cos(z))]:
    assert S.trigsimp(S.diff(coord,z)*hh**3-(1-m)*tangent)==0
assert S.trigsimp(S.diff(-m*S.sin(z)*S.cos(z)/hh,z)*hh**3-(1-m)+hh**4)==0
print("exact: both frozen-angle jets by direct addition, normal velocities and exact differential")
