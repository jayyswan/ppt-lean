"""Two positive runs of ELLIPSE-ROUNDTRIP.md. Python, SymPy and mpmath.

The drawing side takes a recipe. It never receives the polynomial,
an approximate root, the quotient witness, or an unknown endpoint.
"""
from typing import NamedTuple
from math import gcd
import mpmath as mp
import sympy as s

from orientation_filter import orientation_graph, x


class Recipe(NamedTuple):
    r: object
    cos_alpha: object
    sin_alpha: object
    first_weight: int  # second weight is +1
    cos_beta: object
    correction: object
    max_slope: object


def zero(a):
    assert s.cancel(a) == 0, a


def check_identities():
    m, p, r, D = s.symbols("m p r D", positive=True)
    # At a quarter-turn sum, sin(u)sin(v)=p, cos(u)cos(v)=rp,
    # but differentiate at fixed u,v before specializing the modulus.
    M = 1-r**2
    d_squared = 1-m*(1+M*p**2)+m**2*p**2
    zero(d_squared.subs(m, M)-r**2)
    dc = -p*s.diff(d_squared,m).subs(m,M)/(2*r*(1-M*p**2))
    zero(-2*M*r*dc+(1-r)*(1+r)*p)

    # For the difference, compare direct subtraction with the simplified
    # reference and its derivative. Test in the quotient D^2=1-m+m^2p^2.
    diff = -p*(1-D)/(1-m*p**2)
    C = -m*p/(1+D)
    dD = (2*m*p**2-1)/(2*D)
    for expr in [diff-C, s.diff(diff-C,m)+s.diff(diff-C,D)*dD,
                 1-C**2-(2-m+2*D)/(1+D)**2,
                 1-m*(1-C**2)-(1-m+D)**2/(1+D)**2]:
        num = s.cancel(expr).as_numer_denom()[0]
        zero(s.rem(num,D**2-(1-m+m**2*p**2),D))

    # Recover the actual inverse support before any use of a numerical root.
    h = s.Symbol("h")
    zero((1+x*x)**2-(h+2)*x*x-(x**4-h*x*x+1))
    assert [2*(1+j*j) for j in (1,2,3)] == [4,10,20]


def independent_check(f):
    """Closed formulas in §1, used solely to cross-check the selected recipe."""
    poly = s.Poly(f,x,domain=s.QQ)
    if not poly.is_irreducible:
        raise ValueError("expected an irreducible input")
    if poly.degree()==2:
        A,B,neg = poly.monic().all_coeffs()
        if not (0 < A < -neg and B > 0):
            raise ValueError("not a quarter-turn sum input")
        r,a = -A/neg,B/(A-neg)
        c = 1/s.sqrt(1+a*a)
        sn = a*c
        zero((r*x**2+(1+r)*a*x-1)-r*poly.monic().as_expr())
        # Direct Jacobi cosine test in the original quotient.
        q0 = 1+r*r*x*x
        q1 = (c-sn*x)**2+r*r*(sn+c*x)**2
        zero(s.rem(q0*q1-r*r*(1+x*x)**2,poly.as_expr(),x))
        zero(s.rem(c-sn*x-r*x*(sn+c*x),poly.as_expr(),x))
        assert poly.count_roots(0,1/a)==1
        recipe = Recipe(r,c,sn,1,s.Integer(0),-(1-r)*c,1/a)
    elif poly.degree()==4:
        h = -poly.monic().nth(2)
        if not (h>2 and poly.monic().as_expr()==x**4-h*x**2+1):
            raise ValueError("not a reciprocal difference input")
        r = s.Rational(1,2)
        m = 1-r**2
        p = 1/s.sqrt(h+2)
        zero(s.rem((1+x*x)**2*p**2-x*x,poly.as_expr(),x))
        D = s.sqrt(1-m+m*m*p*p)
        C = -m*p/(1+D)
        Dprime = (2*m*p*p-1)/(2*D)
        Cprime = -p/(1+D)+m*p*Dprime/(1+D)**2
        sin_beta = s.sqrt(2-m+2*D)/(1+D)
        d_beta = (1-m+D)/(1+D)
        e = -2*m*r*r*Cprime/(sin_beta*d_beta)
        # A rational upper bound from the input, strictly short of slope 1.
        end = s.Rational(3,4)
        while poly.eval(end) > 0:
            end = (1+end)/2
        assert poly.count_roots(0,end)==1
        recipe = Recipe(r,s.Integer(0),s.Integer(1),-1,C,e,end)
    else:
        raise ValueError("outside the two positive templates")
    return recipe


def prepare(f):
    """Same finite search for both inputs. No target evaluation or degree cases."""
    poly = s.Poly(f,x,domain=s.QQ).monic()
    cap = s.Rational(3,4)
    if not poly.is_irreducible or poly.count_roots(0,cap)!=1:
        raise ValueError("expected an irreducible input with one root in (0,3/4)")
    angles = [(s.Rational(i,h),s.Rational(j,h))
              for h in range(1,6) for i in range(h+1) for j in range(h+1)
              if i*i+j*j==h*h and gcd(i,j)==1]
    angles.sort(reverse=True)
    assert angles[0] == (1,0)
    turns = [(c*c-sn*sn,2*c*sn) for c,sn in angles]
    ratios = [s.Rational(a,b) for b in range(2,4) for a in range(1,b) if gcd(a,b)==1]
    inv = s.invert(s.Poly((1+x*x)**2,x,domain=s.QQ),poly)
    candidates = []
    for r in ratios:
        m = 1-r*r
        marks,edges = orientation_graph(f,r,turns)
        for i,(c,sn) in enumerate(angles[1:],1):
            if (0,i) not in edges:
                continue
            rem = (s.Poly((x*(sn+c*x))**2,x,domain=s.QQ)*inv)%poly
            if rem.degree()!=0 or rem.nth(0)<=0:
                continue
            p = s.sqrt(rem.nth(0))
            W = 1-c*c+2*c*p
            D = s.sqrt(1-m*W+m*m*p*p)
            dD = (2*m*p*p-W)/(2*D)
            for weight in (-1,1):
                den = 1-m*p*p
                C = s.simplify((c-p-weight*p*D)/den)
                dC = (p*p*C-weight*p*dD)/den
                e = -2*m*r*r*dC/(s.sqrt(1-C*C)*s.sqrt(1-m+m*C*C))
                priority = (int(C!=0),int(r.q),weight,i)
                recipe = Recipe(r,c,sn,weight,C,e,cap)
                candidates.append((priority,recipe,edges[0,i],(0 in marks,i in marks)))
    if not candidates:
        raise ValueError("no result in this restricted search")
    _,recipe,edge,marks = min(candidates,key=lambda row: row[0])
    print("  rows retained",len(candidates),"of",2*len(ratios)*(len(angles)-1),
          "selected pair",edge,"individual marks",marks,flush=True)
    return recipe


def number(a):
    return mp.mpf(str(a.evalf(mp.mp.dps+6)))


def rotate(pt,c,sn):
    a,b = pt
    return c*a-sn*b,sn*a+c*b


def outward(tangent):
    a,b = tangent
    speed = mp.hypot(a,b)
    return b/speed,-a/speed


def shift(pt,normal,distance):
    return tuple(a+distance*b for a,b in zip(pt,normal))


def frame_offset(pt, tangent, r, c, sn, distance):
    # Inverse frame, actual unit normal offset, forward frame.
    px,py = rotate(pt,c,sn)
    vx,vy = rotate(tangent,c,sn)
    px,py = shift((px,py/r),outward((vx,vy/r)),distance)
    return rotate((px,r*py),c,-sn)


def draw(recipe):
    """Numerical model of arc_of_length followed by the two boxes."""
    r,c,sn = map(number,recipe[:3])
    weight = recipe.first_weight
    alpha = mp.atan2(sn,c)
    beta = mp.acos(number(recipe.cos_beta))
    end = mp.atan(number(recipe.max_slope))
    m = 1-r*r
    guard = mp.ceil(2/r)+1

    def ellipse_arc(u):
        # Physical ellipse parametrization. Convert a known normal to
        # eccentric anomaly, then measure the arc by quadrature.
        phi = mp.atan2(r*mp.sin(u),mp.cos(u))
        return mp.quad(lambda q: mp.hypot(mp.sin(q),r*mp.cos(q)), [0,phi])

    length = ellipse_arc(beta)-ellipse_arc(alpha)+number(recipe.correction)

    def B(u):
        # Independent primitive used only to simulate the length mark.
        a = mp.sin(u)
        return mp.ellipe(u,m)-m*a*mp.cos(u)/mp.sqrt(1-m*a*a)

    def travelled(u):
        return weight*B(u)+B(u+alpha)-B(alpha)

    if not 0 < length < travelled(end):
        raise ValueError("requested length outside the available arc")
    lo,hi = mp.mpf(0),end
    for _ in range(mp.mp.prec+2):
        mid = (lo+hi)/2
        if travelled(mid) < length:
            lo = mid
        else:
            hi = mid
    stop = (lo+hi)/2

    def curve(u):
        normal = mp.cos(u),mp.sin(u)
        # The common oriented tangent is preserved at each guarded step.
        tangent = -normal[1],normal[0]
        pt = tuple(guard*v for v in normal)
        pt = frame_offset(pt,tangent,r,1,0,weight)
        pt = frame_offset(pt,tangent,r,c,sn,1)
        return shift(pt,outward(tangent),-guard)

    def tangent_at(u):
        return tuple(mp.diff(lambda q: curve(q)[i],u) for i in (0,1))

    def unit_parallel(u):
        return shift(curve(u),outward(tangent_at(u)),1)

    def box_corner(arc):
        # The endpoint extrema are justified by §1.3, no sampled grid.
        start,finish = arc(0),arc(stop)
        assert start[0]>finish[0] and start[1]<finish[1]
        return min(start[0],finish[0]),max(start[1],finish[1])

    # Independently integrate the speed of the transformed planar curve.
    measured = mp.quad(lambda u: mp.hypot(*tangent_at(u)),[0,stop])
    assert abs(measured-length)<mp.mpf("1e-44")
    a,b = box_corner(curve),box_corner(unit_parallel)
    dx,dy = b[0]-a[0],b[1]-a[1]
    assert abs(dx*dx+dy*dy-1)<mp.mpf("1e-44")
    return length, a, b, dy/dx, abs(measured-length)


def run(f):
    print("Input",f,flush=True)
    recipe = prepare(f)
    # Search is complete. Independently compare the two closed identities.
    expected = independent_check(f)
    for a,b in zip(recipe[:-1],expected[:-1]):
        assert s.simplify(a-b)==0, (a,b)
    if s.degree(f,x)==2:
        assert all(a.is_Rational for a in recipe if not isinstance(a,int))
    else:
        # Norm of 1+r^2+2D down from Q(sqrt(46)), see §3.
        norm = s.Rational(25,16)-s.Rational(32,23)
        assert norm == s.Rational(63,368) and not s.sqrt(norm).is_Rational
    print("  weights", (recipe.first_weight,1), "r", recipe.r,
          "cos(alpha)",recipe.cos_alpha,"cos(beta)",mp.nstr(number(recipe.cos_beta),16),
          "correction",mp.nstr(number(recipe.correction),16),flush=True)
    evaluate = s.lambdify(x,f,"mpmath")
    length,a,b,t,err = draw(recipe)
    print("  length",mp.nstr(length,20),"direct check error",mp.nstr(err,4))
    print("  box corners",mp.nstr(a,18),mp.nstr(b,18))
    print("  slope",mp.nstr(t,24),"absolute residual",mp.nstr(abs(evaluate(t)),4))
    assert 0<t<number(recipe.max_slope) and abs(evaluate(t))<mp.mpf("1e-44")
    bad = recipe._replace(correction=s.Integer(0))
    try:
        wrong = draw(bad)[3]
    except ValueError as exc:
        if str(exc)!="requested length outside the available arc":
            raise
        # The missing correction can put the mark beyond the whole window.
        # For a positive sum the longer arc up to v=pi/2 is also monotone.
        assert bad.first_weight==1 and bad.cos_alpha/bad.sin_alpha>bad.max_slope
        print("  omitted correction exceeds the window, extending to v=pi/2")
        wrong = draw(bad._replace(max_slope=bad.cos_alpha/bad.sin_alpha))[3]
    print("  omitted correction: slope",mp.nstr(wrong,12),
          "absolute residual",mp.nstr(abs(evaluate(wrong)),8),flush=True)
    assert abs(evaluate(wrong))>mp.mpf("0.01")


if __name__=="__main__":
    mp.mp.dps = 55
    check_identities()
    for f in (4*x**2+9*x-8,4*x**4-15*x**2+4):
        run(f)
