"""Exact identity checks for OFFSET-LENGTH-CANCELLATION.md (SymPy)."""
import sympy as sp


def zero(f):
    assert sp.cancel(f) == 0, f


def polynomial_graphs():
    x, s = sp.symbols("x s")
    for m in (3, 5):
        # Real and radical parts of (x + sqrt(1+x^2))^m.
        q, v = sp.reduced((x+s)**m, [s*s-1-x*x], s, x)[1].as_poly(s).all_coeffs()[::-1]
        zero(1+q*q-(1+x*x)*v*v)
        A = 0
        for j in [m+1, m-1]:
            A += sp.reduced((x+s)**j, [s*s-1-x*x], s, x)[1].coeff(s)/(2*j)
        zero((1+x*x)*sp.diff(A,x)+x*A-(1+x*x)*v)
        J2 = sp.Poly((1+x*x)*A**2,x)
        assert J2.degree() == 2*(m+1)
        assert all(j%2==0 for j, in J2.monoms())
        print("slope", q, "primitive multiplier", A.factor(),
              "squared support in x^2", [j//2 for j, in J2.monoms()])


def cubic():
    t, u, v, a, c, k = sp.symbols("t u v a c k")
    m = 2*t/(t*t-1)
    zero((1+m*m)-(1+t*t)**2/(t*t-1)**2)
    zero(sp.diff(m,t)*(t*t-1)**2/(t*t+1)**3+2/(1+t*t)**2)
    Q = (1-t*t)**2+4*u*t*(1-t*t)+4*v*t*t
    zero(sp.series(sp.sqrt(Q),t,0,4).removeO().coeff(t,3)-4*u*(u*u-v))
    R = t**4+2*a*t*t+1
    U = t/3+c*t/(t*t+1)
    err = (R*sp.diff(U,t)+sp.diff(R,t)*U/2-R*(1+k/(1+t*t)**2))*(1+t*t)**2
    eqs = sp.Poly(sp.cancel(err),t).all_coeffs()
    G = sp.groebner(eqs,c,k,a)
    assert G.reduce(a*a-1)[1]==0
    print("parallel cubic",list(G))


def wave_and_ellipse():
    q,w,l,k,z,m,r,d,b = sp.symbols("q w l k z m r d b")
    zero((q+l*w)**2+1-l*l-(w+l*q)**2-(1-l*l)*(1+q*q-w*w))
    Q = 1+m*m
    R = m*m+r
    M = ((l+1)*z+(l-1)/z)/2
    zero(M.subs(z,(l-1)/(l+1)/z)-M)
    zero(M.subs(z,sp.I)-sp.I)
    zero(sp.diff(M,z).subs(z,sp.I)-l)
    zero(4*z*z*(((z-1/z)/2)**2+k*k)-(z**4+(4*k*k-2)*z*z+1))
    P = (m*m-1)**2+4*k*k*m*m
    zero(sp.diff((m*m-1)/sp.sqrt(P),m)*P**sp.Rational(3,2)-4*k*k*m*Q)
    zero(sp.diff(-4/sp.sqrt(Q),m)-4*m/Q**sp.Rational(3,2))
    # For the circle, eliminate q from m=(x+l)/sqrt(1-x^2).
    x = (-l+m*sp.sqrt(R))/Q
    zero((m*m*(1-x*x)-(x+l)**2).subs(r,1-l*l))
    J = m*sp.sqrt(R)/Q+d*m/sp.sqrt(R)
    zero(sp.diff(J,m)*Q**2*R**sp.Rational(3,2)
         -(((2-r)*m*m+r)*R+d*r*Q**2))
    zero(sp.diff(b*m/sp.sqrt(Q*R),m)*(Q*R)**sp.Rational(3,2)-b*(r-m**4))
    f = sp.Poly(((2-r)*m*m+r)*R+d*r*Q**2-b*(r-m**4),m)
    G = sp.groebner(f.all_coeffs(),b,d,r)
    assert G.reduce(r*(r-1)**2)[1]==0
    print("circle slide",list(G))


def glyph():
    z, a, b, A, B = sp.symbols("z a b A B")
    d = sp.Symbol("d", positive=True)
    v1 = d*(1+z**4)+a*z+A*z**3
    v2 = b*z+B*z**3
    speed = sp.series(sp.sqrt(v1**2+v2**2),z,0,3).removeO()
    zero(speed-d-a*z-b**2*z**2/(2*d))
    print("bilinear ellipse residue",b**2/(2*d*sp.I))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    polynomial_graphs()
    cubic()
    wave_and_ellipse()
    glyph()
