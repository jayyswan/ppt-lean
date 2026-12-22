"""Exact controls for Wall-Double-Offsets.md. Run with Python 3.12 -B, python-flint and SymPy."""
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt
from pathlib import Path
import hashlib
import json
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pptlib.galois import inverse_mod_poly

import sympy as sp
from flint import fmpz_poly as Z, nmod_poly, nmod_mat
from WALL_reciprocal_towers import mq_mul, mq_norm, cycle_type_mod_p

X, Y, U, V, t, h = sp.symbols("X Y U V t h")
z, one, zero = Z([0, 1]), Z([1]), Z([])
B = [4**(4*i) for i in range(4)]
C = B[:2]
QX = [z+b for b in B] + [z]
P = prod(QX[:4])
N = 512
HERE = Path(__file__).resolve().parent


def equation(c, scale, den):
    # The two-radical tangent intercept, then its envelope. Remove the
    # components through singular points by taking the degree-eight factor.
    q, r = [a*a*(1+t*t/b) for a,b in zip(c,C)]
    j = (h*h-q-r)**2-4*q*r
    disc = sp.discriminant(j.subs(h,V-t*U),t)
    fac = [f for f,m in sp.factor_list(disc,U,V)[1] if sp.Poly(f,U,V).total_degree()==8 and m==1]
    assert len(fac)==1
    f = sp.Poly(fac[0].subs({U:scale*(Y-1),V:1+(X+Y-1)/den}),X,Y)
    return f.clear_denoms(convert=True)[1].primitive()[1]


def mul(u,v):
    return mq_mul(u,v,QX,zero)


def section(a,f):
    # Multiply F(X,Y) by P^4. In both coordinates clear the denominator
    # W=w1 w2 w3 w4 before evaluating the homogeneous degree-eight form.
    y = {15^(1<<i):one*v for i,v in enumerate(a)}
    x = {31^(1<<i):one*(-v*(B[-1]//b)) for i,(v,b) in enumerate(zip(a,B))}
    w = {15:one}
    def powers(q):
        out = [{0:one}]
        for _ in range(8):
            out.append(mul(out[-1],q))
        return out
    xp,yp,wp = map(powers,(x,y,w))
    out = {}
    for (i,j),v in f.terms():
        scale = int(v)*B[-1]**(8-i)
        for mask,p in mul(mul(xp[i],yp[j]),wp[8-i-j]).items():
            out[mask] = out.get(mask,zero)+p*scale
    assert out[31] and all(2*p.degree()+m.bit_count()<=32 for m,p in out.items())
    return out


def norm(a,f):
    g = mq_norm(section(a,f),5,QX,zero)
    assert g.degree()==N
    return g//(g.content()*(1 if g.leading_coefficient()>0 else -1))


def control():
    a,c = [4**(4+i) for i in range(4)],[16,64]
    scale,den = 64,2048
    f = equation(c,scale,den)
    return a,c,scale,den,f,norm(a,f)


def seek(g):
    found = {}
    for p in sp.primerange(5,50000):
        ct = cycle_type_mod_p(g,p)
        if not ct:
            continue
        if ct==[N]:
            key = "transitive"
        elif ct==[1,N-1]:
            key = "primitive"
        elif ct.count(2)==1 and all(j==2 or j%2 for j in ct):
            key = "swap"
        else:
            continue
        if key not in found:
            found[key] = p
            print(key,p,ct,flush=True)
            if len(found)==3:
                break
    assert len(found)==3
    return found


def inverse(d,g):
    return inverse_mod_poly(d,g)


def recover(g,p):
    """A modular proposal from the input with fixed shifts, a_1=256
    up to sign, and placement U=L(Y-1), V=1+(X+Y-1)/d.
    All proposed data are certified by recomputing the primitive Z-norm.
    """
    def mod(poly):
        return nmod_poly([int(v)%p for v in poly],p)
    gm = mod(g)
    x,u = mod(z),mod(one)
    w = []
    for b in B+[0]:
        # Work over an inert prime so there are only two square roots.
        _,fac = gm(x*x-b).factor()
        assert len(fac)==2 and all(q.degree()==N and m==1 for q,m in fac)
        q = fac[0][0]
        a0,a1 = (nmod_poly(q.coeffs()[r::2],p)(x+b) for r in (0,1))
        v = -a0*inverse(a1,gm)%gm
        assert v*v%gm==x+b
        w.append(v)
    print("split squares recovered",flush=True)

    def kernel(cols):
        mat = nmod_mat([[int(v[i]) for v in cols] for i in range(N)],p)
        ker,nullity = mat.nullspace()
        assert nullity==1
        return [int(ker[i,0]) for i in range(len(cols))]

    cols,masks = [],[]
    for mask in range(32):
        v = prod((w[i] for i in range(5) if mask>>i&1),start=u)%gm
        for _ in range((32-mask.bit_count())//2+1):
            cols.append(v)
            masks.append(mask)
            v = x*v%gm
    hvec = kernel(cols)
    assert any(v for v,m in zip(hvec,masks) if m==31)
    low = masks.index(31)
    print("ranks after dropping full mask and overall",low,len(cols)-1,flush=True)
    # Read the constant and linear terms at w_1=0 reduced modulo s^2=-b_1.
    def residue(m):
        return int(nmod_poly([v for v,i in zip(hvec,masks) if i==m],p)(-B[0]))
    rows = []
    r = [pow(b,-1,p) for b in B]
    for shift in (0,16):
        d = [8*residue(shift)]+[(b-B[0])*residue(shift+1+(1<<i)) for i,b in enumerate(B[1:],1)]
        for j in (2,3):
            row = [d[0]*(r[1]-r[j]),d[1]*(r[j]-r[0]),0,0]
            row[j] = d[j]*(r[0]-r[1])
            rows.append([v%p for v in row])
    ker,n = nmod_mat(rows,p).nullspace()
    assert n==1
    def small(v):
        return (int(v)+p//2)%p-p//2
    a = [256*small(ker[0,0]/ker[j,0]) for j in range(4)]
    print("weights",a,flush=True)
    inv = [inverse(v,gm) for v in w[:4]]
    y = sum(v*b for v,b in zip(inv,a))%gm
    xx = -w[-1]*sum(v*((b*rj)%p) for v,b,rj in zip(inv,a,r))%gm
    ij = [(i,j) for i in range(9) for j in range(9-i)]
    fvec = kernel([xx**i*y**j%gm for i,j in ij])
    # The sign of s can reflect X. Normalize the X^8 term and use X^7Y.
    co = {pair:v*pow(fvec[-1],-1,p)%p for pair,v in zip(ij,fvec)}
    refl = small(co[7,1]*pow(8,-1,p))
    assert abs(refl)==1
    co = {(i,j):v*refl**i%p for (i,j),v in co.items()}
    eight = pow(8,-1,p)
    den = 1+co[7,0]*eight%p
    ld2 = (co[6,2]-28)*pow(2*sum(C),-1,p)%p
    scale = min(sp.sqrt_mod(ld2*pow(den,-2,p),p,all_roots=True))

    # Center in U,V. The two branches at each direction at infinity
    # have opposite limiting intercepts with known squared value.
    rinv = pow(int(scale),-1,p)
    fc = sp.Poly(sum(v*(den*V-den-rinv*U)**i*(1+rinv*U)**j
                     for (i,j),v in co.items()),U,V,modulus=p)
    c = [0,0]
    for i,b in enumerate(C):
        # Evaluate [U^6] F(U, tU+H), t^2=-b. The roots in H are
        # +/- c_{1-i} sqrt(1-b/b_{1-i}).
        intercept = [0,0,0]
        for (l,j),v in fc.terms():
            r0 = l+j-6
            if r0<0 or r0>j or int(v)%p==0:
                continue
            assert (j-r0)%2==0
            intercept[r0] += int(v)*int(sp.binomial(j,r0))*(-b)**((j-r0)//2)
        assert intercept[1]%p==0
        square = -intercept[0]*pow(intercept[2],-1,p)*C[1-i]*pow(C[1-i]-b,-1,p)%p
        c[1-i] = int(sp.sqrt_mod(square,p))
    a = list(map(abs,a))
    print("second weights and placement",c,scale,den,flush=True)
    assert norm(a,equation(c,scale,den))==g
    return a,c,scale,den,dict(columns=len(cols),rank=len(cols)-1,lower_rank=low)


def windows(weights,shifts,margin):
    knots = shifts+[(4*sum(weights))**2]
    arcs = []
    guard = 1+(1+knots[-1])**2*sum(weights)
    for sig in product((-1,1),repeat=len(weights)):
        high = [e>0 for e in sig]+[False]
        for k,positive in zip(knots,high):
            lo,hi = Q(0),Q(0)
            for a,b,e in zip(weights,shifts,sig):
                d = 10**10
                v = isqrt(d*d*(k+b))
                l,r = Q(e*a*d,v+1),Q(e*a*d,v)
                lo += min(l,r)
                hi += max(l,r)
            assert (lo>1+margin if positive else hi<1-margin)
        for i in range(len(sig)):
            if high[i]!=high[i+1]:
                arcs.append(dict(signs=sig,lower=knots[i],upper=knots[i+1]))
    assert 2*len(arcs)==len(weights)*2**len(weights)
    return dict(guard=guard,shifts=shifts,weights=weights,arcs=arcs,slope_signs=[-1,1])


def tangent_test(f,c,scale,den):
    """Test the general second-curve inverse too. Propose the monic
    degree-four intercept by interpolating the simple discriminant factors.
    Check the recovered affine forms by the exact forward construction.
    """
    rows = []
    for slope in range(5):
        disc = sp.Poly(sp.discriminant(f.as_expr().subs(Y,slope*X+h),X),h)
        j, = [v.monic() for v,m in disc.sqf_list()[1] if m==1]
        assert j.degree()==4
        rows.append(j.all_coeffs())
    j = sum(sp.interpolate(list(enumerate(col)),t)*h**(4-i)
            for i,col in enumerate(zip(*rows)))
    center = -j.coeff(h,3)/4
    assert center==1+den*t
    centered = sp.expand(j.subs(h,h+center))
    assert centered.coeff(h,1)==centered.coeff(h,3)==0
    # J = h^4-2(Q1+Q2) h^2+(Q1-Q2)^2 after centering.
    total = -centered.coeff(h,2)/2
    pair = (total**2-centered.coeff(h,0))/4
    q = sp.solve(h*h-total*h+pair,h)
    expected = [a**2*((1+t)**2/(scale**2*b)+den**2*t**2) for a,b in zip(c,C)]
    assert len(q)==2 and set(map(sp.expand,q))==set(map(sp.expand,expected))
    return dict(center=str(center),quadratics=[str(sp.expand(v)) for v in expected])


def trace_tests():
    # At the leftmost pole x=-25 choose shifts 9,16,25, s=5i,
    # w1=+/-4i, w2=+/-3i. Hidden squares have roots 1,2,4.
    hidden = [a+2*b+4*c for a,b,c in product((-1,1),repeat=3)]
    values = {}
    for a,b in product((-1,1),repeat=2):
        imag = 5+4*a+3*b
        r = prod((3+j)**2+imag**2 for j in hidden)
        values[imag**2] = r
    assert len(values)==4
    assert [values[v] for v in sorted(values)]==sorted(set(values.values()))
    # For moving V, verify the cubic hidden block with no specialization
    # of its coefficients. The trace readout uses the sum U of the roots.
    p,q,r,z0 = sp.symbols("p q r z")
    e2 = (U*U-p)/2
    e3 = (e2**2-q)/(2*U)
    jf = ((U**2-p)**2-4*q)**2-64*r*U**2
    v = (U*z0+e3)/(z0+e2)
    err = (z0+e2)**2*(v**2-z0)+(z0**3-p*z0**2+q*z0-r)
    assert sp.cancel(err-jf/(64*U**2))==0
    # Independent sign product for the same norm.
    roots = sp.symbols("a b c")
    norm0 = prod(U-sum(j*k for j,k in zip(sig,roots)) for sig in product((-1,1),repeat=3))
    a,b,c = [j*j for j in roots]
    assert sp.expand(norm0-jf.subs({p:a+b+c,q:a*b+b*c+c*a,r:a*b*c}))==0
    # Orbit bound at the smallest permitted orbit. Each further increase
    # multiplies the lower bound by two and adds one to the comparison.
    assert 2**(9-5)>9
    return dict(squared_pole_moduli=sorted(values.items()),cubic_identity=True)


def certify(g):
    primes = [16183,379,941]
    types = [cycle_type_mod_p(g,p) for p in primes]
    assert types==[[512],[1,511],[2,205,305]]
    a,c,scale,den,ranks = recover(g,primes[0])
    # On each box the first equation has opposite signs on the x faces,
    # the second on the u faces. Bound the off-axis terms uniformly.
    m1 = sum(Q(v,b) for v,b in zip(c,C))/scale
    m2 = (1+sum(Q(v,b)+Q(v,isqrt(b)) for v,b in zip(a,B)))/den
    first,second = windows(a,B,m1),windows(c,C,m2)
    count = 4*len(first["arcs"])*len(second["arcs"])
    assert count==N
    digest = hashlib.sha256(",".join(hex(int(v)) for v in g).encode()).hexdigest()
    tangent = tangent_test(equation(c,scale,den),c,scale,den)
    out = dict(degree=N,sha256_comma_separated_hex_constant_first=digest,
               tangent=tangent,trace=trace_tests(),
               frobenius=dict(zip(primes,types)),ranks=ranks,scale=scale,den=den,
               margins=[str(m1),str(m2)],first=first,second=second,crossings=count)
    (HERE/"WALL_double_offsets_out.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("norm rebuilt and all",count,"crossings verified")


if __name__=="__main__":
    a,c,scale,den,f,g = control()
    print("degree, maximum bits",g.degree(),max(abs(int(v)).bit_length() for v in g),flush=True)
    if "--seek" in sys.argv:
        print(seek(g))
    else:
        certify(g)
