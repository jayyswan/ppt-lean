"""Polynomial-only inverse on B_0 + delta*T, and evaluation over the base.
See Wall-Reciprocal-Sections.md section 6.4. Requires SymPy and python-flint.
"""
from math import factorial, prod, isqrt
import json
import sys
from pathlib import Path
from flint import fmpq as Q, fmpq_poly as Poly, nmod_poly
from WALL_reciprocal_sections import norm_polynomial

x = Poly([0,1])
one = x**0


def trace_function(B):
    # s[j] = sum of j-th powers of the roots of the monic B.
    k = B.degree()
    s = [Q(k)]
    for j in range(1,k):
        s.append(-j*B[k-j]-sum(B[k-i]*s[j-i] for i in range(1,j)))
    return lambda h: sum((c*t for c,t in zip((h % B).coeffs(),s)),Q(0))


def forward(B,H):
    """The norm for conjugate shifts. Uses rational arithmetic in the input."""
    k = B.degree()
    assert B[k]==1 and H.degree()<k and B.gcd(B.derivative()).degree()==0
    m = 2**(k-1)
    trace = trace_function(B)
    # R(T,X)=H(T)(B(X)-B(T))/(X-T), modulo B(T), by ascending powers of X.
    R = [(H*Poly(B.coeffs()[j+1:]))%B for j in range(k)]
    power = [one]
    logarithms = [Poly([])]
    cosh = [Q(1,factorial(2*j)) for j in range(m+1)]
    logcosh = [Q(0)]
    moments, elementary = [one], [one]
    for j in range(1,m+1):
        prodpol = [Poly([]) for _ in range(len(power)+k-1)]
        for r,u in enumerate(power):
            for s,v in enumerate(R):
                prodpol[r+s] = prodpol[r+s] + u*v
        power = [u%B for u in prodpol]
        logcosh.append(cosh[j]-sum((i*logcosh[i]*cosh[j-i]
                                    for i in range(1,j)),Q(0))/j)
        logarithms.append(Poly([trace(u) for u in power])*logcosh[j])
        moments.append(sum(i*logarithms[i]*moments[j-i] for i in range(1,j+1))/j)
        elementary.append(sum((-1)**(i-1)*m*factorial(2*i)*moments[i]*elementary[j-i]
                              for i in range(1,j+1))/j)
    return sum((-1)**j*elementary[j]*B**(m-j) for j in range(m+1))


def template(k):
    bs = [6**(4*i) for i in range(k)]
    B = prod(x+b for b in bs)
    H = sum(6**(2*(k+i))*(B//(x+b))/B.derivative()(-b) for i,b in enumerate(bs))
    assert H.degree()==k-1
    return B,H,bs


def inverse(f):
    # Only f and the fixed family rule. No supplied shift polynomial,
    # weight values at its roots, factorization, or tangent space.
    n = f.degree()
    k = next(k for k in range(3,n.bit_length()+1) if n==k*2**(k-1))
    B0,H,_ = template(k)
    m = 2**(k-1)
    delta = (f[n-1]/m-B0[k-1]+trace_function(B0)(H))/((k-1)*H[k-1])
    B = B0+delta*x
    assert forward(B,H)==f
    return B,H,delta


def degrees(f,p):
    g=nmod_poly([int(v.p)*pow(int(v.q),-1,p)%p for v in f],p)
    assert g.degree()==f.degree()
    parts=g.factor()[1]
    assert all(e==1 for h,e in parts)
    return sorted(h.degree() for h,e in parts)


def bound(value):
    d=10**20
    v=isqrt(int(value.p)*d*d//int(value.q))
    return Q(v,d),Q(v+1,d)


def reality(B,H,delta):
    k = B.degree()
    B0,_,bs = template(k)
    intervals = []
    for b in bs:
        radius=abs(2*delta*b/B0.derivative()(-b))
        assert 0<radius<1 and B(-b-radius)*B(-b+radius)<0
        h=H(x-b)
        error=sum(abs(h[j])*radius**j for j in range(1,k))
        assert h[0]>error
        intervals.append((b-radius,b+radius,h[0]-error,h[0]+error))
    knots=bs+[(2*sum(6**(k+i) for i in range(k)))**2]
    for i,t in enumerate(knots):
        bounds=[(bound(lo/(t+v))[0],bound(hi/(t+u))[1]) for u,v,lo,hi in intervals]
        bounds.append((1,1))
        assert bounds[i][0]>sum(z for j,(_,z) in enumerate(bounds) if i!=j)
    print("All five real shifts isolated. All 80 signed crossings certified.")


def generate():
    B0,H0,bs = template(5)
    # Compare the rational norm algorithm with the independent split recursion.
    base = norm_polynomial(bs,[6**(5+i) for i in range(5)],1)
    assert forward(B0,H0)==Poly([int(c) for c in reversed(base.all_coeffs())])
    f=forward(B0+(1153*53*173)*x,H0)
    assert f.degree()==80 and f[80]==1
    path=Path(__file__).with_name("WALL_reciprocal_input.json")
    data=dict(coefficients_descending=[str(v) for v in reversed(f.coeffs())])
    path.write_text(json.dumps(data,indent=2)+"\n", encoding="utf-8", newline="\n")
    return path


def check(path):
    # The listed local and interval checks pertain to the distributed example.
    raw=json.loads(path.read_text(encoding="utf-8"))["coefficients_descending"]
    given=Poly([Q(c) for c in reversed(raw)])
    assert len(raw)==81 and given.degree()==80 and given[80]==1
    B,H,delta=inverse(given)
    print("Recovered parameter",delta,"and shift equation",B)
    assert [degrees(B,p) for p in (7,5,67)]==[[5],[1,4],[2,3]]
    assert degrees(B,1153)==[1]*5
    assert [degrees(given,p) for p in (1153,53,173)]==[[80],[1,79],[1,2,77]]
    print("S_5 and S_80 certificates passed. The discriminant classes differ.")
    reality(B,H,delta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(Path(sys.argv[1]) if len(sys.argv)>1 else generate())
