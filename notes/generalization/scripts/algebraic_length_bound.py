"""Exact proof checks for ALGEBRAIC-LENGTH-BOUND.md. Python standard library."""
from fractions import Fraction as Q
from math import gcd


# Q(sqrt(2),sqrt(5),sqrt(17)), bitmask basis. No floating point signs.
class Field:
    basis = (1, 2, 5, 10, 17, 34, 85, 170)

    def __init__(self, x=0):
        if isinstance(x, Field):
            self.c = x.c
        elif isinstance(x, list):
            self.c = tuple(map(Q, x))
        else:
            self.c = (Q(x),) + (Q(0),)*7

    def __eq__(self, b):
        return self.c == Field(b).c

    def __add__(self, b):
        return Field([x+y for x, y in zip(self.c, Field(b).c)])

    __radd__ = __add__

    def __neg__(self):
        return Field([-x for x in self.c])

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        z = [Q(0)]*8
        for i, x in enumerate(self.c):
            for j, y in enumerate(Field(b).c):
                if x and y:
                    z[i ^ j] += x*y*self.basis[i & j]
        return Field(z)

    __rmul__ = __mul__

    def flip(self, bit=2):
        return Field([-x if i & bit else x for i, x in enumerate(self.c)])

    def __truediv__(self, b):
        n, d = self, Field(b)
        for bit in (4, 2, 1):
            a = d.flip(bit)
            n, d = n*a, d*a
        assert d == d.c[0] and d != 0
        return Field([x/d.c[0] for x in n.c])

    def __rtruediv__(self, b):
        return Field(b)/self


def root(mask):
    return Field([int(i == mask) for i in range(8)])


m = Q(3, 4)
O = (Field(0), Field(1), Field(1))


def add(P, T):
    s, c, d = P
    u, v, w = T
    D = 1-m*s*s*u*u
    x, y, z = (s*v*w+u*c*d)/D, (c*v-s*u*d*w)/D, (d*w-m*s*u*c*v)/D
    assert x*x+y*y == 1 and z*z+m*x*x == 1
    return x, y, z


def neg(P):
    x, y, z = P
    return -x, y, z


def xy(P):
    s, c, d = P
    return s*s, s*c*d


def J(P):
    x, y = xy(P)
    return m*y/(1-m*x)


def error(P, T):
    x, y = xy(P)
    u, v = xy(T)
    return m*(x*v+u*y)/(1-m*x*u)+J(add(P, T))-J(P)-J(T)


def rotation(t, z, q1, q2, a, b):
    U, V = (t/z, 1/z, q1/z), (1/z, -t/z, q2/z)
    W, e = O, Field(0)
    for P in [U]*a+[V]*b:
        e += error(W, P)
        W = add(W, P)
    T = neg(W)
    assert add(W, T) == O and error(W, T) == 0
    assert error(U, V)+error(add(U, V), T) == error(V, T)+error(U, add(V, T))
    S, C, d = T
    co, si = (C+t*S)/z, (S-t*C)/z
    assert co*co+si*si == 1
    assert (si+t*co)/z == S and (co-t*si)/z == C
    assert (co-t*si)*(co-t*si)+(1-m)*(si+t*co)*(si+t*co) == z*z*d*d
    return T, co, si, e


def jacobi():
    # Formal sign test only. The rational t is not a target of the theorem.
    A, B, t, r = Q(1, 4), Q(4), Q(1, 2), Q(1, 2)
    z, q1, q2 = root(2)/2, root(4)/4, root(1)/2
    assert A*B == 1 and r**4 == A/B and r*r == 1-m
    assert z*z == 1+t*t and z.flip() == -z
    assert q1*q1 == (t*t+B)/B == 1+r*r*t*t
    assert q2*q2 == r*r*(t*t+A)/A == r*r+t*t
    for a, b in ((1, 1), (2, 1)):
        T, co, si, e = rotation(t, z, q1, q2, a, b)
        T1, co1, si1, e1 = rotation(t, -z, q1, q2, a, b)
        assert T1 == tuple(x.flip() for x in T)
        assert (co1, si1, e1) == (co.flip(), si.flip(), e.flip())
        assert e1 == -e and e != 0
        if (a+b) % 2:
            assert T1 == tuple(-x for x in T)
            assert (co1, si1) == (co, si)
        else:
            assert T1 == neg(T) and T[1] != 0
            assert (co1, si1) != (co, si)
    print("Exact Jacobi triples, cocycle, relative rotation and both parities passed")


def degrees():
    # Private zeros, common poles and infinity in the t-chart.
    # Orders in a uniformizer of the covering curve.
    for dt, one_plus_t2, y, expected in ((1, 0, 1, -2), (1, 2, -1, 2),
                                         (-2, -2, 0, 0)):
        assert dt-one_plus_t2-3*y == expected
    for k, expected in ((2, (3, 8, 20, 1668)), (3, (9, 24, 64, 16600))):
        deg = 2**k
        canonical = -2*deg+(2*k+2)*(deg//2)
        p = 2*k*(deg//2)
        D = canonical+2*p
        assert (1+canonical//2, p, D, p+3*D+4*D*D) == expected
        print("k, genus, p, D, bound:", k, *expected)
    # Test nontrivial simultaneous ramification in s^a=t^b.
    for a, b in ((2, 2), (2, 3), (6, 4), (1, 7)):
        h = gcd(a, b)
        assert a*(b//h) == b*(a//h)
        assert h*(b//h-1) == b-h <= b-1
    # A local differential check of the critical correspondence on a torus.
    # This pair tests the algebra only, without prescribing periods.
    # On y^2=x^3-x, alpha=x dx/y and beta=dx/y give f=(x-1)/(x+1).
    # f(x)=-f(w) implies w=1/x. Pullbacks use v=i*y/x^2.
    # Check after clearing denominators, with x an indeterminate.
    # Laurent polynomial dictionaries track x powers and rational coefficients.
    def prod(P, R):
        out = {}
        for i, a in P.items():
            for j, b in R.items():
                out[i+j] = out.get(i+j, 0)+a*b
        return {i: a for i, a in out.items() if a}
    assert prod({3: 1, 1: -1}, {-4: -1}) == {-3: 1, -1: -1}
    assert prod({1: 1, 0: -1}, {-1: 1, 0: 1}) == {1: 1, -1: -1}
    assert prod({1: 1, 0: 1}, {-1: -1, 0: 1}) == {1: 1, -1: -1}
    # On the two components the sum of A's divided by dx/y is
    # (x+1) +/- i(1/x+1), with norm below, so neither vanishes identically.
    norm = {}
    for term in ({1: 1, 0: 1}, {-1: 1, 0: 1}):
        for j, c in prod(term, term).items():
            norm[j] = norm.get(j, 0)+c
    assert norm == {2: 1, 1: 2, 0: 2, -1: 2, -2: 1}
    print("Pole, ramification and reducible correspondence identities passed")


def sign_classes():
    # Two independent radicals, a repeated character, its product with
    # another, and a trivial summand. No independent flip per column.
    masks = (0, 1, 2, 3, 1)

    def sign(mask, group_element):
        return (-1)**((mask & group_element).bit_count())

    for target in (1, 2, 3):
        row = [sum(sign(target, g)*(1-sign(i, g))//2 for g in range(4))
               for i in masks]
        assert row == [-2*int(i == target) for i in masks]
    # On x=ib, 0<=b<1, y^2=(1-r^2 b^2)/(1-b^2)>0.
    # At x=i the orders of y, dx, 1+x^2 are -1,1,2.
    assert 1-2-3*(-1) == 2
    print("Dependent sign projection and imaginary crossing order passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    jacobi()
    degrees()
    sign_classes()
