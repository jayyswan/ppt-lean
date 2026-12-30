"""Replay coordinate tests on the Legendre critical squares."""

from math import comb, factorial
from fractions import Fraction
import sys
from pathlib import Path
import sympy as sp
from flint import nmod_poly, nmod_mat
from power_inversion import polynomial, c

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"beyond-octics"/"scripts"))
from odd_traces import triples, macaulay


def critical(n):
    h = polynomial(n)
    H = sp.Poly.from_list(h.all_coeffs()[::2], c, domain=sp.QQ)
    assert H.as_expr().subs(c, c*c).expand() == h.as_expr()
    return H


def test(n, p):
    H = critical(n)
    f = nmod_poly([int(a.p)*pow(int(a.q), -1, p) % p
                   for a in reversed(H.all_coeffs())], p)
    x = nmod_poly([0, 1], p)
    fp = f.derivative()
    assert f.degree() == 11 and f.gcd(fp).degree() == 0
    def tr(a):
        return int(((a*fp) % f)[10])
    def inv(a):
        g, b, _ = a.xgcd(f)
        assert g == 1
        return b
    def rank(vec, padded):
        hs = []
        for d in (3, 5, 7):
            h = {}
            for u in triples(d):
                v = x*0+1
                spare = 1
                for e, a in zip(u, vec):
                    if padded:
                        spare = spare*pow(-tr(a), e, p) % p
                    else:
                        a = a*11-tr(a)
                    v = (v*a.pow_mod(e, f)) % f
                h[u] = (tr(v)+padded*spare)*comb(d,u[0])*comb(d-u[0],u[1]) % p
            hs.append(h)
        return nmod_mat(macaulay(hs, 13), p).rank()
    w = inv(fp)
    assert [tr(w*x**i) for i in range(11)] == [0]*10+[1]
    a = (1-x)*fp % f
    b = inv(a)
    assert sp.isprime(p) and tr(w**3)
    print("[exact mod p] n", n, "prime", p, "tr(w^3)", tr(w**3))
    for label, v in [
            ("cubic", [x, x*x, x**3]), ("Lagrange", [w, x*w, x*x*w]),
            ("critical", [a, x*a, x*x*a]), ("reciprocal", [b, x*b, x*x*b]),
            ("split", [x, a, b])]:
        assert rank(v, False) == rank(v, True) == 105, label
    print("all ten ranks 105")


def v2(x):
    return (x & -x).bit_length()-1


def hooks(k):
    # Leg reaches down to integer k-b >= 1. For a>=2k, bound
    # by v_2((k+a)!) <= k+a-1 < 3*(a+1)/2.
    bound = max((Fraction(sum(v2(t) for t in range(k-b,k+a+1)),a+b+1),a,b)
                for b in range(k) for a in range(2*k))
    assert bound[0] <= Fraction(3, 2)
    print("[exact] k", k, "max over short hooks", bound)


def local(n):
    h = critical(n)
    assert h.is_irreducible and h.count_roots(0, 1) == 11
    g = sp.Poly(h.as_expr().subs(c, 1+c), c, domain=sp.QQ)
    m = h.degree()
    def val(x):
        return v2(abs(int(x.p)))-v2(int(x.q))
    v = [val(b) for b in g.all_coeffs()]
    assert v == [k+v2(factorial(m+1)//factorial(m+1-k))+v2(comb(m,k))
                 for k in range(m+1)]
    assert min(Fraction(v[k], k) for k in range(1,m+1)) == Fraction(15,8)
    print("[exact]", n, "shifted valuations", v)
    coeff = list(map(int, h.clear_denoms()[1].primitive()[1].all_coeffs()[::-1]))
    for p, r, zero in ([(41,3,False), (43,2,False), (19,10,True)] if n==23
                       else [(41,4,False), (43,3,False), (17,8,True)]):
        assert sp.isprime(p)
        f = nmod_poly(coeff,p)
        if zero:
            f = f.reverse(11)
        assert coeff[0 if zero else -1] % (p*p) != 0
        assert f.degree() == 11-r and f(0) and f(1)
        assert f.gcd(f.derivative()).degree() == 0
        print("[exact mod p]", p, "zero" if zero else "pole", r,
              "other degrees", sorted(k.degree() for k,e in f.factor()[1]))
    # The reciprocal polynomial in t at cos(2 theta)=(t+t^-1)/2.
    circ = sp.Poly(sum(a*(c+1)**(2*j)*(4*c)**(11-j)
                       for j,a in enumerate(coeff)), c)
    assert len(circ.terms()) == 23 and circ.gcd(circ.diff()).degree()==0
    assert len(h.terms()) == 12
    print("[exact] supports of f and circle polynomial",len(h.terms()),len(circ.terms()))


if __name__ == "__main__":
    for k in (5,11,22):
        hooks(k)
    for n in (23, 24):
        local(n)
        for p in (1000003, 1000033):
            test(n, p)
