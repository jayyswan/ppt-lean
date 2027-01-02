"""Exact controls for Wall-Cosine-Square-Products, using python-flint."""
from itertools import product
from math import gcd, prod
from flint import fmpq_poly, fmpq, nmod_poly

X = fmpq_poly([0, 1])
c = fmpq(1, 23)
a, b = X**0 * 2, X
for j in range(2, 13):
    a, b = b, X*b-a
h = b+c*a
P = X**6 + c/2*X**5 + 1
E = h-P**2
H = h.numer()
assert E.degree() == 10 and E.numer().discriminant()

# Include all possible bad places of h, as well as 2.
L = int(16*23*H.discriminant())
roots = [(i+fmpq(1, L))**2 for i in range(3, 8)]
A = -prod(X-r for r in roots)/2
s = fmpq(10**12*L**18+1, L**18)
g = P+s*s*A
f = (h-g**2)/(s*s)
F = f.numer()
assert f.degree() == 11 and f[11] == 1
assert (h-g**2) % f == 0 and (f+(g/s)**2) % h == 0
assert gcd(int(s.p), int(E[10].p)) == 1
assert gcd(int(s.p), int(E.numer().discriminant())) == 1
assert all(A(r) == 0 and h(r)*E(r) for r in roots)
assert h.gcd(E).degree() == 0
assert roots[0]-1 > 2 and all(t-r > 2 for r, t in zip(roots, roots[1:]))
for r in roots:
    z = r-g(r)/g.derivative()(r)
    assert r-1 < z < r+1
    assert f(r-1) < 0 < f(z) and f(r+1) < 0


def strip(x, y):
    x = abs(int(x))
    assert x
    while (d := gcd(x, y)) > 1:
        x //= d
    return x


# All common factors of disc(F) and the derivative in the
# constant coefficient. Work with resultants at 0, ..., 10.
def possible_bad(F):
    row = [(F+i).resultant(F.derivative()) for i in range(11)]
    delta, slope = row[0], fmpq(0)
    for i in range(1, 11):
        row = [b-a for a, b in zip(row, row[1:])]
        slope += fmpq((-1)**(i-1)*row[0], i)
    assert delta and slope.q == 1
    return gcd(int(delta), int(slope.p))


def mod(F, p):
    return nmod_poly([int(x % p) for x in F.coeffs()], p)


def pattern(poly):
    return sorted(t.degree() for t, r in poly.factor()[1] for _ in range(r))


# Projective degree-11 discriminant is of degree <=40 in t.
def critical_polynomial():
    row = [(h-(P+j*A)**2).discriminant() for j in range(1, 42)]
    result, B = 0, X**0
    for j in range(1, 42):
        result += row[0]*B
        B *= (X-j)/j
        row = [b-a for a, b in zip(row, row[1:])]
    assert result(0) == E[10]**2 * E.discriminant()
    return result


# Normalized chart at p | L, including the two Hensel equations.
# Verify the changes of variable and the valuations used in the note.
u = [(i*L+1)**2 for i in range(3, 8)]
V = prod(X-z for z in u)
q = 2/(s*s*L**2)
Hstar = L**24*h(X/L**2)
Pstar = L**12*P(X/L**2)
assert V-q*Pstar == -q*L**12*g(X/L**2)
assert Hstar.denom() == Pstar.denom() == 1
assert (Hstar-X**12).numer().content() % L == 0
assert all(gcd(w, L) == 1 for w in u)
assert L % 16 == 0 and gcd(L, 15) == 1
for i, w in enumerate(u):
    # v_p(V'(w)) <= 4 v_p(L) + 7 v_p(2)
    d = int(abs(V.derivative()(w)))
    assert gcd(d, L**20) == gcd(d, 2**7*L**4)
assert q.p == 2*L**34 and gcd(int(q.q), L) == 1
assert f[10] == E[10]/s**2-2*(P*A)[10]-s**2/4
assert (L**12*(f[10]+s**2/4)).q.gcd(L) == 1
print("Two norms, 11 separated real roots and the local charts verified.")
print("Nonzero input degrees:", [i for i in range(12) if F[i]])

D = critical_polynomial()
d = mod(D.numer(), 1000003)
assert d.degree() == D.degree() == 30 and d.gcd(d.derivative()).degree() == 0
print("Finite branch values: 30, simple, away from zero.")
assert strip(possible_bad(F), L*int(s.p)) == 1
assert strip(F[11], L*int(s.p)) == 1
assert pattern(mod(F, 17)) == [11]
print("Resultant gcd supported on the treated primes. Irreducible mod 17.")

p = 151
u, v = mod(F, p), mod(H, p)
assert u.gcd(u.derivative()).degree() == v.gcd(v.derivative()).degree() == 0
assert u.gcd(v).degree() == 0
assert pattern(u) == [1, 1, 9] and pattern(v) == [1, 1, 3, 7]
assert u(106) == v(105) == v(13) == 0
assert [pow(106-z, 75, p) for z in (105, 13)] == [1, 150]
print("At 151 both residue degrees in the splitting fields are odd.")
print("Opposite square classes at 106 for the shifts 105 and 13.")


# Z/4[w] with w^2+w+1=0, checking every lift by representative.
# The residue fixes the square modulo 4.
ring = list(product(range(4), repeat=2))
representatives = list(product(range(2), repeat=2))


def add(x, y):
    return tuple((a+b) % 4 for a, b in zip(x, y))


def mul(x, y):
    a, b = x
    c, d = y
    return ((a*c-b*d) % 4, (a*d+b*c-b*d) % 4)


def unit(x):
    return any(a % 2 for a in x)


sq = {mul(x, x) for x in ring}
assert sq == {mul(x, x) for x in representatives} and len(sq) == 4
counts = {}
for a, b in product(ring, repeat=2):
    if not (unit(a) or unit(b)) or (0, 0) in [a, b]:
        continue
    n = sum(add(a, mul(b, t)) in sq for t in sq)
    assert n <= 2
    counts[n] = counts.get(n, 0)+1
assert counts[2] and sum(counts.values()) == 216
# A=1, B=4 vanishes in its second coefficient modulo 4.
assert all(add((1, 0), mul((0, 0), t)) in sq for t in sq)
# Over Z/16 even a nonconstant integral expression 1+8t^2 is square.
assert all((1+8*t*t) % 16 in {x*x % 16 for x in range(16)} for t in range(16))
print("Residue counts modulo 4 for all normalized, nonzero pairs:", counts)
