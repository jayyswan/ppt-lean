"""Proof controls for Wall-Square-Sections.md. Python 3.12, python-flint, SymPy.
All polynomial coefficient lists are in increasing order.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, isqrt, gcd
from pathlib import Path
import json
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pptlib.galois import inverse_mod_poly, rational_reconstruction
from flint import fmpz_poly as Z, nmod_poly, nmod_mat
from WALL_reciprocal_towers import mq_mul, mq_norm, certify_SN
from sympy import isprime

X, ONE, ZERO = Z([0, 1]), Z([1]), Z([])
B = [6**(4*i) for i in range(4)]
QX = [X+b for b in B]
P = prod(QX)
M = 2**61-1
HERE = Path(__file__).resolve().parent
assert isprime(M)


def primitive(f):
    return f // (f.content() * (1 if f.leading_coefficient() > 0 else -1))


def conic(a, scale):
    # P*(scale*(Y-1)*(Y-2) + U), U=x*(sum a_i/(b_i*w_i))^2.
    u = [v*(B[-1]//b) for v,b in zip(a,B)]
    s = B[-1]**2 * scale
    t = {0: 2*s*P}
    for i in range(4):
        t[0] += (s*a[i]**2 + X*u[i]**2)*(P//QX[i])
        t[1<<i] = -3*s*a[i]*(P//QX[i])
    for i,j in combinations(range(4),2):
        t[(1<<i)+(1<<j)] = 2*(s*a[i]*a[j] + X*u[i]*u[j])*(P//(QX[i]*QX[j]))
    return primitive(mq_norm(t,4,QX,ZERO))


# f(T)=(T+3)^3-4(T+3)+1. For the conjugate slots the elementary symmetric
# functions of (x-alpha_j) are p,q,r. The cubic block eliminates the v_j.
r = (X+3)**3-4*(X+3)+1
q = r.derivative()
p = q.derivative()//2


def auxiliary(a,c):
    assert len(r.factor()[1]) == 1 and r.discriminant() == 229
    assert [int(r(x)) > 0 for x in (-6,-4,-2,0)] == [False,True,False,True]
    assert all(r(-b) for b in B)
    def sq(u):
        return mq_mul(u,u,QX,ZERO)
    l = {0:c*ONE, **{1<<i:t*ONE for i,t in enumerate(a)}}
    t = sq(l)
    w = dict(t)
    w[0] -= p
    z = sq(w)
    z[0] -= 4*q
    y = sq(z)
    for m,d in t.items():
        y[m] -= 64*r*d
    return primitive(mq_norm(y,4,QX,ZERO))


def field_squares(g):
    # Purely polynomial input. A degree-N factor of g(T^2-b) is
    # even(T^2)+T odd(T^2). Evaluate at T^2=x+b.
    ws = []
    for b in B:
        h = g(X**2-b)
        _, factors = h.factor()
        assert len(factors)==2 and all(m==1 and u.degree()==64 for u,m in factors)
        u = factors[0][0]
        v = -Z(u.coeffs()[0::2])(X+b)
        d = Z(u.coeffs()[1::2])(X+b)
        assert d != 0 and (v**2-(X+b)*d**2)%g == 0
        ws.append((v,d))
    return ws


def mod(u):
    return nmod_poly([int(x)%M for x in u.coeffs()],M)


def invert(d,g):
    return inverse_mod_poly(d,g)


def rank_checks(g,ws):
    g = mod(g)
    x,t = mod(X),mod(ONE)
    assert g.degree()==64 and g.gcd(g.derivative())==1
    w = [mod(v)*invert(mod(d),g)%g for v,d in ws]
    z = [invert(u,g) for u in w]
    def matrix(cols):
        return nmod_mat([[int(y[i]) for y in cols] for i in range(64)],M)
    cols = [t]+z+[u*u%g for u in z]
    for i,j in combinations(range(4),2):
        u = z[i]*z[j]%g
        cols.extend([u,x*u%g])
    # Full space L(2E), multiplied by P. A sign character S contributes
    # x^j * w_S with 2j+|S|<=8.
    full = []
    for mask in range(16):
        u = prod((w[i] for i in range(4) if mask>>i&1), start=t)%g
        for j in range((8-mask.bit_count())//2+1):
            full.append(u*x**j%g)
    assert len(full)==60
    a = matrix(cols)
    kernel,n = a.nullspace()
    ranks = [matrix([t]+w+z).rank(),a.rank(),matrix(full).rank()]
    print("ranks (9,21,60 columns):",ranks,flush=True)
    assert ranks[0]==9 and ranks[-1]==59
    # Last three columns carry all four indices. Exact upper bounds
    # come from the displayed relations and the lower bounds from minors.
    if n==0:
        assert matrix(full[:-3]).rank()==57
    if not n:
        return None
    assert n==1 and ranks[1]==20
    return [int(kernel[i,0]/kernel[0,0]) for i in range(len(cols))]


def rational_lift(v):
    # Recover a short representative and subsequently check the entire
    # proposed relation over Q, independently of this prime.
    r = rational_reconstruction(v,M)
    assert r is not None
    return r


def recover(g,ws,kernel):
    # First recover the unknown origin lambda and B0/A from the mixed
    # coefficient pairs. This calculation also works without a linear part.
    ratios = {}
    for n,(i,j) in enumerate(combinations(range(4),2)):
        v,u = kernel[9+2*n:11+2*n]
        ratios[i,j] = ratios[j,i] = v*pow(u,-1,M)%M
    slopes = []
    for i in range(4):
        j,k,l = [j for j in range(4) if j!=i]
        slopes.append((ratios[i,j]-ratios[i,k])*pow(B[j]-B[k],-1,M)%M)
        assert (ratios[i,k]-ratios[i,l]-slopes[-1]*(B[k]-B[l]))%M==0
    rho = (slopes[0]-slopes[1])*pow(B[0]-B[1],-1,M)%M
    origin = rational_lift(slopes[0]*pow(rho,-1,M)-B[0])
    assert origin==0
    # The reduced constant includes delta*sum(l_i/b_i)^2 because
    # x/(x+b_i) = 1-b_i/(x+b_i). Undo this after fitting the diagonal.
    d = [v*pow(aa,-2,M)%M for v,aa in zip(kernel[5:9],kernel[1:5])]
    delta = (d[1]-d[0])*pow(1-pow(B[1],-1,M),-1,M)%M
    c0 = (1-delta*sum((u*pow(b,-1,M))**2 for u,b in zip(kernel[1:5],B)))%M
    a = [rational_lift(v*pow(c0,-1,M)) for v in kernel[1:5]]
    beta,delta = rational_lift((d[0]+delta)*c0),rational_lift(delta*c0)
    print("recovered 1+Y+beta*Y^2+delta*U:",a,beta,delta,flush=True)
    assert beta==Q(2,9) and delta>0 and beta/delta==rational_lift(rho)
    aa = [-v*Q(2,3) for v in a]
    sc = beta/delta
    assert all(v.denominator==1 for v in aa+[sc])
    aa,sc = list(map(int,aa)),int(sc)
    # Exact identity in Q[x]/g, no divisions in the number field.
    den = prod(v for v,_ in ws)
    vals = [d*(den//v)*u for (v,d),u in zip(ws,aa)]
    y = sum(vals)
    hh = sum(h*(B[-1]//b) for h,b in zip(vals,B))
    assert ((y-den)*(y-2*den)*(B[-1]**2*sc)+X*hh**2)%g==0
    assert conic(aa,sc)==g
    # The ordinate is primitive. A modular basis minor suffices because
    # all the fractions in this calculation are units at this prime.
    gm = mod(g)
    ym = mod(y)*invert(mod(den),gm)%gm
    col,cols = mod(ONE),[]
    for _ in range(g.degree()):
        cols.append([int(col[i]) for i in range(g.degree())])
        col=col*ym%gm
    assert nmod_mat(cols,M).rank()==64
    return list(map(abs,aa)),sc


def certificate(g,ws,a,c):
    # v(T)=(e3-L*(x-T))/(x-T+e2) with v(T)^2=x-T mod f(T).
    # Verify it without any approximation, by the identity
    # (e3-L*z)^2-z*(z+e2)^2=-(z^3-p*z^2+q*z-r).
    den = prod(d for _,d in ws)
    for signs in product((1,-1),repeat=4):
        u = c*den+sum(e*t*v*(den//d) for (v,d),e,t in zip(ws,signs,a))
        gm = mod(g)
        um,dm = mod(u)%gm,mod(den)%gm
        if (((um**2-mod(p)*dm**2)**2-4*mod(q)*dm**4)**2-64*mod(r)*um**2*dm**6)%gm != 0:
            continue
        if (((u**2-p*den**2)**2-4*q*den**4)**2-64*r*u**2*den**6)%g == 0:
            break
    else:
        raise AssertionError("no compatible signs")
    # e2=A/B0, e3=C/D0, L=u/den, checked by clearing denominators.
    A,B0 = u**2-p*den**2,2*den**2
    C,D0 = -(A**2-4*q*den**4),8*u*den**3
    assert D0%g!=0 and (C**2-r*D0**2)%g==0
    assert ((u**2-p*den**2)*B0-2*A*den**2)%g==0
    assert ((A**2-q*B0**2)*D0*den+2*C*u*B0**2)%g==0
    assert (A**3+p*A**2*B0+q*A*B0**2+r*B0**3)%g!=0
    print("cubic projective square certificate verified",flush=True)


def y_bounds(x,weights):
    lo,hi = Q(0),Q(0)
    for b,a in zip(B,weights):
        v = x+b
        m = 10**16
        z = isqrt(v.numerator*m*m//v.denominator)
        lower,upper = Q(a*m,z+1),Q(a*m,z)
        lo += min(lower,upper)
        hi += max(lower,upper)
    return lo,hi


def windows(a,scale):
    # For x=t^2 the arc has coordinates (-t*sum a_i/(b_i*w_i), sum a_i/w_i).
    # U/scale is uniformly smaller than 3/16, so Y between 5/4 and 7/4
    # puts the drawn point strictly inside the ellipse.
    assert 16*sum(Q(u,b) for b,u in zip(B,a))**2 < 3*scale
    knots = list(map(Q,B+[(4*sum(a))**2]))
    arcs = []
    for sig in product((1,-1),repeat=4):
        w = [s*v for s,v in zip(sig,a)]
        high = [s==1 for s in sig]+[False]
        for x,plus in zip(knots,high):
            lo,hi = y_bounds(x,w)
            assert (lo>2 if plus else hi<1)
        for i in range(4):
            if high[i]==high[i+1]:
                continue
            l,rgt = knots[i:i+2]
            for _ in range(100):
                mid = (l+rgt)/2
                lo,hi = y_bounds(mid,w)
                if lo>Q(5,4) and hi<Q(7,4):
                    break
                assert lo>Q(3,2) or hi<Q(3,2)
                if (lo>Q(3,2))==high[i]:
                    l = mid
                else:
                    rgt = mid
            else:
                raise AssertionError("interior point not certified")
            for low,up in [(knots[i],mid),(mid,knots[i+1])]:
                arcs.append(dict(signs=list(sig), x_left=str(low),x_right=str(up)))
    assert len(arcs)==64
    # R exceeds (1+t^2)^(3/2) sum a_i/b_i^(3/2) with t<=4 sum a_i.
    guard = 1+(1+4*sum(a))**3*sum(a)
    print("ellipse: 64 isolated crossings, guard",guard,flush=True)
    return dict(weights=a,ellipse_scale=scale,guard=guard,arcs=arcs)


def auxiliary_windows(a,c):
    # alpha_j in (-6,0), so each |v_j| is at most ceil(sqrt(x+6)).
    for x,direction in [(90,-1),(110,1)]:
        other = sum(t*(1+isqrt(x+b)) for t,b in zip(a[1:],B[1:]))
        other += 3*(1+isqrt(x+6))
        assert -c > other
        assert direction*(a[0]**2*(x+B[0])-(-c+direction*other)**2)>0
    print("auxiliary: 64 sign branches in (90,110)",flush=True)


def main():
    a = [6**(5+i)//3 for i in range(4)]
    b,c = [10**6,3,5,7],-10**7
    out = dict(shifts=B, coefficient_order="constant first")
    for kind,g in [('ellipse',conic(a,60000000)),('auxiliary',auxiliary(b,c))]:
        print(kind,g.degree(),g.height_bits(),flush=True)
        assert g.degree()==64
        sn=certify_SN(g,64)
        print(sn,flush=True)
        assert len(sn)==3
        out[kind] = dict(polynomial=[str(x) for x in g.coeffs()], frobenius=sn)
        ws=field_squares(g)
        ker=rank_checks(g,ws)
        if kind=='ellipse':
            assert ker is not None
            weights,scale=recover(g,ws,ker)
            assert weights==a and scale==60000000
            out[kind].update(windows(weights,scale))
        else:
            assert ker is None
            certificate(g,ws,b,c)
            auxiliary_windows(b,c)
            out[kind].update(source=[int(z) for z in r.coeffs()],weights=b,constant=c)
    # The only nontrivial common quotient of S_64 and S_3 can be C_2.
    # Compare signs of unramified Frobenius with the cubic discriminant.
    for prime,degrees in out['auxiliary']['frobenius'].values():
        if prime==229:
            continue
        sign=(-1)**(64-len(degrees))
        if (pow(229,(prime-1)//2,prime)-sign)%prime:
            print("different discriminant characters at",prime,flush=True)
            break
    else:
        raise AssertionError("check a different unramified prime")
    (HERE/"WALL_square_sections_out.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("All checks passed.")


def from_coefficients(coeffs):
    """Read only the 65 coefficients, using the fixed shift list B."""
    g = Z([int(t) for t in coeffs])
    assert g.degree()==64 and len(certify_SN(g,64))==3
    ws = field_squares(g)
    weights,scale = recover(g,ws,rank_checks(g,ws))
    return windows(weights,scale)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--read"]:
        obj=json.loads((HERE/"WALL_square_sections_out.json").read_text(encoding="utf-8"))
        result=from_coefficients(obj["ellipse"]["polynomial"])
        assert all(obj["ellipse"][key]==v for key,v in result.items())
        print("Coefficient-only replay passed.")
    else:
        assert len(sys.argv)==1
        main()
