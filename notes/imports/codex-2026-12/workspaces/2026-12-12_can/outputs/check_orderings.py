"""Run with Python 3 and SymPy, without -O. Only exact polynomial arithmetic."""
from pathlib import Path
import sympy as S
from sympy.polys.galoistools import gf_factor

x, q, r, s = S.symbols("x q r s")
H = [S.S.One]
for k in range(1, 14):
    H.append(S.expand(sum(c * H[k-j] for j, c in enumerate((0, 1, -q, r, -s))
                          if 1 <= j <= k)))

def residual(n):
    return sum(H[j] * x**(n-4-j) for j in range(n-3))

Q = x**4 - x**3 + q*x**2 - r*x + s
for n, deg, lead in [(11, 6, 1), (12, 7, 27), (13, 8, -18*(6*q+1))]:
    f, g = H[n-3:n-1]
    R = S.resultant(f, g, s)
    assert S.degree(R, r) == deg and S.expand(S.Poly(R, r).LC()-lead) == 0
    assert S.degree(f, s) <= 2 and S.degree(g, s) <= 2
    rem = S.Poly(S.expand(x**n - Q*residual(n)), x)
    assert rem.nth(3) == f and S.expand(rem.nth(2)-g+f) == 0
    # Check the complete formula for the last two coefficients too.
    assert S.expand(rem.nth(1) - (H[n-1]-g+q*f)) == 0
    assert S.expand(rem.nth(0) - (H[n]-H[n-1]+q*g-r*f)) == 0
    print("degree", n, "gives resultant degree", deg, "and leading coefficient", lead)

# n=13. Recover the common root s using a linear combination.
t = S.Rational(31, 63)
a, b = (S.Poly(h, s).nth(2) for h in (f, g))
U, V = S.Poly(S.expand(a*g-b*f), s).all_coeffs()
def primitive(h, y):
    return S.Poly(h, y, domain=S.QQ).clear_denoms()[1].primitive()[1]

D = primitive(R.subs(q, t), r)
def mod_D(h):
    return S.Poly(h, r, domain=S.QQ).rem(D).as_expr()

z = mod_D(-V.subs(q, t)*S.invert(U.subs(q, t), D.as_expr(), r))
def reduce_coeff(h):
    return mod_D(h.subs({q: t, s: z}))

assert reduce_coeff(f) == reduce_coeff(g) == 0
G = sum(reduce_coeff(H[i])*x**(9-i) for i in range(10))
P = primitive(S.resultant(D.as_expr(), G, r), x)
assert D.degree() == 8 and P.degree() == 72
assert D.is_sqf and P.is_sqf
assert len(D.intervals()) == 8 and len(P.intervals()) == 14
print("D has eight distinct real roots. P has 14 real roots and is squarefree.")
assert str(-P.as_expr()) == Path(__file__).with_name("polynomial72.txt").read_text().strip()

def pattern(h, p):
    assert S.isprime(p) and h.LC() % p
    factors = gf_factor([int(c) % p for c in h.all_coeffs()], p, S.ZZ)[1]
    assert all(e == 1 for _, e in factors)
    return sorted(len(v)-1 for v, _ in factors)

for p, cycles in [(17,[1,2,5]), (23,[1,7]), (67,[8])]:
    assert pattern(D,p) == cycles
    print("D modulo",p,cycles)

den = S.Poly(G,x,r,domain=S.QQ).clear_denoms()[0]
for p, root, cycles in [(29,12,[9]), (53,29,[1,8]), (103,101,[2,7])]:
    assert 1 in pattern(D,p) and D.eval(root) % p == 0 and den % p
    assert pattern(primitive(G.subs(r,root),x),p) == cycles
    print("G modulo",p,"at r =",root,cycles)
assert pattern(P,881) == [1,1,1,1,2,3,7,7,49]
print("P modulo 881 has cycle pattern 1^4 2 3 7^2 49.")
print("All exact checks passed.")
