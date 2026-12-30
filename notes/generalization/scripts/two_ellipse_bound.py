"""Exact identities in TWO-ELLIPSE-BOUND.md. Python and SymPy only.

There are no numerical root, sampling or floating-point tests.
"""
import sympy as s


def zero(expr):
    assert s.cancel(expr) == 0, expr


def f(x, m):
    return x*(1-x)*(1-m*x)


def add_x(x, u, yy, m):
    return (x*(1-u)*(1-m*u)+u*(1-x)*(1-m*x)+2*yy)/(1-m*x*u)**2


def addition():
    x, y, u, v, m = s.symbols("x y u v m")
    # d/dz at P=(x,y) is 2y d/dx + f'(x) d/dy.
    def deriv(expr):
        return 2*y*s.diff(expr, x)+s.diff(f(x,m),x)*s.diff(expr, y)

    def on_curve(expr):
        num = s.cancel(expr).as_numer_denom()[0]
        zero(s.rem(num, y*y-f(x,m), y))

    on_curve(deriv(m*y/(1-m*x))-((1-m*x)-(1-m)/(1-m*x)))
    on_curve(deriv((x*v+u*y)/(1-m*x*u))-(add_x(x,u,y*v,m)-x))
    # The sign of the full d-coordinate is multiplicative.
    zero((1-m*x)-m*(1-x)-(1-m))
    # Quarter-turn complement, X -> (1-X)/(1-mX).
    zero(1-m*(1-x)/(1-m*x)-(1-m)/(1-m*x))
    print("exact: length correction, Jacobi cocycle, sheet sign and complement")


def tripling():
    # Fixed sum a=3,b=1,V=(1,0). P=W, Q=V-3W. Use m=3/4.
    x = s.symbols("X")
    m = s.Rational(3,4)
    ff = f(x,m)
    x2 = s.cancel(4*ff/(1-m*x*x)**2)
    y2_over_y = s.cancel(s.diff(x2,x)/2)
    zero(ff*y2_over_y**2-f(x2,m))
    x3 = s.cancel(add_x(x2,x,ff*y2_over_y,m))
    zero(ff*(s.diff(x3,x)/3)**2-f(x3,m))
    assert max(s.degree(g,x) for g in s.fraction(x3))==9
    # R=H(3W)-3H(W)-J(3W) at this V. The J(3W) terms cancel.
    R_over_y = s.cancel(m*(2*x/(1-m*x*x)+(x2+x*y2_over_y)/(1-m*x*x2)
                           -3/(1-m*x)))
    xq = s.cancel((1-x3)/(1-m*x3))
    zero(2*ff*s.diff(R_over_y,x)+s.diff(ff,x)*R_over_y
         -3*(1-m)*(1/(1-m*x)-1/(1-m*xq)))
    num, den = s.fraction(s.cancel(ff*R_over_y**2))
    assert s.gcd(num,den).is_number
    assert max(s.degree(g,x) for g in (num,den))==10
    # Test the fibre R=1. The Y coordinate is then recovered rationally.
    poly = s.Poly(num-den,x)
    assert poly.is_sqf and poly.degree()==10
    assert s.gcd(poly, s.Poly(ff,x)).degree()==0
    print("exact: 3:1, V=(1,0); degrees of numerator/denominator of R^2:",
          s.degree(num,x),s.degree(den,x))
    print("exact: R=1 auxiliary support", [i for i, in poly.monoms()])


def wronskian():
    # T=cos(t), C=cos(alpha). Use X=TC+sin(t) sin(alpha), Y=TC-sin(t) sin(alpha).
    T,C,A,B,j,l,k,d,z = s.symbols("T C A B j l k d z")
    X,Y = T*C+A*B,T*C-A*B
    def trig(expr):
        out = s.rem(s.expand(expr), A*A-1+T*T,A)
        zero(s.rem(out,B*B-1+C*C,B))

    def product(j):
        return T*T+2*j*T*C+j*j-1+C*C

    trig((j+X)*(j+Y)-product(j))
    trig((T*B-A*C)*(j+Y)-(-T*B-A*C)*(j+X)-2*B*(j*T+C))
    N = 2*(k*T+C)*product(l)-3*(l*T+C)*product(k)
    assert s.Poly(N,T).LC()==2*k-3*l
    delta = 1-k*k
    # Use an independent variable A for sin(alpha)*sqrt(1-k^2) below.
    upper = -k*C+A
    p = C*delta+k*A
    def at_root(expr):
        zero(s.rem(s.expand(expr),A*A-delta*(1-C*C), A))

    at_root(product(k).subs(T,upper))
    at_root((C*delta-k*A)*(C*delta+k*A)-delta*(C*C-k*k))
    shifted = s.Poly(N.subs({l:k+d,T:upper+z}),z)
    quad = C*(7*k*d-delta)-3*(k+3*d)*A
    lin = -A*(p+3*d*upper)+d*k*(2*k*(1-C*C)+2*C*A+d)+2*d*C*p
    at_root(shifted.nth(2)-quad)
    at_root(shifted.nth(1)-2*lin)
    zero(quad+3*(k+3*d)*upper+C*(1+2*k*(k+d)))
    zero(quad.subs(A,2*C*d)-C*(k*d-delta-18*d*d))
    print("exact: ratio derivative, cubic endpoints, shift and Descartes coefficients")


def mirror():
    m,U,k,w,h = s.symbols("m U k w h")
    # w and h here denote sin^2(w) and sin^2(h) in the text.
    k0 = (2-m-2*(1-m)/U)/m
    zero(k0.subs(U,1-m/2)-m/(2-m))
    zero((k/(1+2*k)).subs(k,m/(2-m))-m/(2+m))
    M = (1-U)*k*h/w
    B2 = (1-U)**2*(1-w)/w*4*h*(1-h)
    zero(B2/M-4*(1-U)*(1-w)*(1-h)/k)
    zero((B2/M-1-M).subs(h,w).subs(w,(1-k)/2)*k-((1-U)*(1+2*k)-k))
    a,b = s.symbols("a b")
    zero((b-a)*(1+a+b)-(b+a)*(1+a-b)-2*(b*b-a*(1+a)))
    print("exact: weighted-mean endpoint and mirror comparison factors")


if __name__=="__main__":
    addition()
    tripling()
    wronskian()
    mirror()
