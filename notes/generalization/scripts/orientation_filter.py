"""Exact projective square test and a first filter for rational ellipse settings.

Use orientation_graph(f, r, turns), with f a polynomial expression in x,
r the minor / major axis ratio, and turns a list of (cos(2a),sin(2a)).
Supply exact integer / rational coefficients. Returns (marks, edges) indexed
by positions in turns. See ORIENTATION-SEARCH.md §§2,7 for the scope.
"""
from itertools import combinations, count
from sympy import Poly, QQ, Rational, symbols, factorint, divisors, prod, invert, integer_nthroot


x,z = symbols("x z")


def polynomial(expr):
    return Poly(expr, x, domain=QQ)


def scalar_classes(f, g):
    """All possible positive rational square classes for g=b*w^2."""
    norm = f.resultant(g)
    if norm < 0:
        return
    if f.degree()%2:
        yield norm
        return
    if not all(integer_nthroot(int(a),2)[1] for a in norm.as_numer_denom()):
        return
    bad = set()
    for coeff in f.all_coeffs()+g.all_coeffs():
        bad.update(factorint(coeff.q))
    for a in (norm,f.discriminant()):
        for b in a.as_numer_denom():
            bad.update(factorint(abs(b)))
    yield from divisors(prod(bad), generator=True)


def square_witness(f, g):
    """Return b,w with g=b*w^2 modulo the validated monic f, or None."""
    g = polynomial(g) % f
    if g.is_zero:
        raise ValueError("branch product must be a unit modulo the input")
    for b in scalar_classes(f,g):
        q = g.mul_ground(Rational(1,b))
        for k in count():
            equation = Poly((z-k*x)**2-q.as_expr(),x,domain=QQ[z])
            # The monic normalization removes any resultant order sign.
            norm_poly = Poly(f.set_domain(QQ[z]).resultant(equation),z,domain=QQ).monic()
            if norm_poly.is_sqf:
                break
        factors = norm_poly.factor_list()[1]
        if len(factors)==1:
            continue
        assert len(factors)==2 and all(h.degree()==f.degree() and e==1 for h,e in factors)
        a0,a1 = polynomial(0), polynomial(0)
        kt = polynomial(k*x)
        for coeff in factors[0][0].all_coeffs():
            a0,a1 = (a0*kt+a1*q+polynomial(coeff))%f, (a0+a1*kt)%f
        witness = (-a0*invert(a1,f))%f
        assert (witness**2).mul_ground(b)%f == g
        return b,witness.as_expr()
    return None


def orientation_graph(f, r, turns):
    """Over Q. Arithmetic graph only; isolated unmarked vertices are ruled
    out for the alternating/symmetric targets of Theorem A. A surviving
    vertex need not yield an elliptic relation.
    """
    f = polynomial(f)
    if f.degree()<2 or not f.is_irreducible:
        raise ValueError("expected an irreducible rational polynomial of degree >=2")
    f = f.monic()
    r = Rational(r)
    if not 0<r<1:
        raise ValueError("expected 0 < r < 1")
    turns = [(Rational(c),Rational(s)) for c,s in turns]
    if len(set(turns))!=len(turns) or any(c*c+s*s!=1 for c,s in turns):
        raise ValueError("doubled directions must be distinct rational unit points")
    forms = [((1+r*r)*(1+x*x)+(1-r*r)*(c*(1-x*x)-2*s*x))/2 for c,s in turns]
    marks,edges = {},{}
    for i,p in enumerate(forms):
        cert = square_witness(f,p*(1+x*x))
        if cert:
            marks[i] = cert
    for i,j in combinations(range(len(forms)),2):
        cert = square_witness(f,forms[i]*forms[j])
        if cert:
            edges[i,j] = cert
    return marks,edges


if __name__=="__main__":
    # Only a check of the arithmetic in §7.1. This quartic is not a wall target.
    f = 4*x**4-15*x**2+4
    marks,edges = orientation_graph(f,Rational(1,2),[(1,0),(-1,0)])
    assert not marks and list(edges)==[(0,1)]
    b,w = edges[0,1]
    assert b==2 and w in [x,-x]
    print("exact: control marks",marks,"paired witness",edges)
    odd = polynomial(x**3-3*x+1)
    assert odd.is_irreducible
    assert square_witness(odd,3*(1+x+x**2)**2)
    assert square_witness(odd,-x) is None  # norm +1, mixed signs
    print("exact: odd-degree norm class and nonsquare control")
