"""Exact boundary, degree and size checks for MUTUAL-GRAPHS §5."""

from fractions import Fraction as Q
from math import comb
import sympy as sp
from mutual_graphs import seed


def verify():
    z = sp.Symbol("z")
    a,b,c = sp.symbols("a b c")
    U = a*z**4+b*z**5+c*z**6
    h = (z-U+U*sp.diff(U,z)-22*a**3*z**10).expand()
    truncate = lambda P: sp.Poly(P,z).rem(sp.Poly(z**11,z,domain="EX")).as_expr()
    h = truncate(h)
    assert h.coeff(z,7) == 4*a*a and h.coeff(z,9) == 10*a*c+5*b*b
    x = sp.Poly(z+U,z,domain="EX")
    w = sp.Poly(0,z,domain="EX")
    mod = sp.Poly(z**11,z,domain="EX")
    for i in reversed(range(11)):
        w = (w*x+h.coeff(z,i)).rem(mod)
    assert sp.expand(w.as_expr()-z)==0
    print("[exact] boundary inverse",h)
    g = z+z**6
    # Columns ordered by outer H then inner G coefficients.
    cols = [truncate(g**i) for i in range(7)]
    cols += [truncate((1-6*g**5)*z**j) for j in range(2,6)]
    J = sp.Matrix(11,11,lambda i,j:cols[j].coeff(z,i))
    assert abs(J.det()) == 8*9*10*11 and J.inv().norm(1) <= 2
    print("[exact] rescaled Jacobian inverse norm",J.inv().norm(1))
    h = [1,0,0,0,0]
    for j in range(1,7):
        for i in range(1,5):
            h[i] += j*h[i-1]
    assert h[4]==22827
    print("[exact] degree bound on isolated tuples",2*h[4])
    T = 2**5000
    eps = Q(1,2**1000)
    assert T*eps**5==1
    # Truncated substitution matrix and its perturbation.
    K = 4**10+1
    assert sum(K**j for j in range(4)) < 2**64
    assert 6**10+2*10*6**9 < 2**30
    assert 2*2**128*2**30*eps < Q(1,2**800)
    assert Q(1,2**800)+10*Q(1,2**400)<5*Q(1,2**396)
    # Low matrix / coefficient norm near z+z^6.
    E = 3**6*eps+6*3**5*Q(1,2**195)
    assert 8*E < Q(1,2**150)
    # Simultaneous derivative variation for outer and inner.
    assert 3**6 + 2*6*3**5 + 3*6*5*3**4 < 2**16
    assert 2*2**16*(Q(1,2**100)+eps) < Q(1,2)
    assert 2*2**15*2 < T
    print("[exact] isolation bounds passed")


if __name__=="__main__":
    verify()
    for n in (23,24):
        seed(n)
