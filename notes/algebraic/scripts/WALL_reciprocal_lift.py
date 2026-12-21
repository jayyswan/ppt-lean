"""Exact controls for Wall-Reciprocal-Lift.md. Python 3.12 and SymPy."""
from itertools import combinations
from math import comb, prod

from sympy import Poly, QQ, Rational, symbols, resultant, sqrt

Z, T = symbols("Z T")


def extension_checks():
    # Work with the strict bound on d/h. Check both sides of the cutoff.
    assert 9 * (4 * 12 - 14) < 2 * (26 - 8) * (12 - 1)
    assert 9 * (4 * 46 - 14) == 2 * (25 - 8) * (46 - 1)
    for m in range(4, 201):
        a = (m - 1) * 2 ** (m - 3)
        h = (m - 1) * a
        assert 2 * h - 9 * Rational((4 * m - 14) * a, 18) == 5 * a
        assert (2 * 18 * h - 9 * (4 * m - 14) * a) == 90 * a
        assert Rational(90 * a, 9 * (26 - 12)) == Rational(5 * a, 7)
    # Sign of the adjunction residue. The six-subsets separate each pair.
    for n in (9, 10, 26):
        full = (1 << n) - 1
        meet = [full] * n
        count = 0
        for I in combinations(range(n), 6):
            monomial = full ^ sum(1 << i for i in I)
            character = full ^ monomial
            assert monomial.bit_count() == n - 6
            for i in I:
                meet[i] &= character
            count += 1
        assert meet == [1 << i for i in range(n)] and count == comb(n, 6)
    # The reciprocal singularity equations in the plane with L=(X,Y,Z,X+Y+Z).
    # w=(1,2,2,3), c=(-1,-8,-8,27) and X=1,Y=4,Z=4.
    rows = ((1,0,0),(0,1,0),(0,0,1),(1,1,1))
    w = (1,2,2,3)
    c = (-1,-8,-8,27)
    assert [sum(u * v for u,v in zip(row,(1,4,4))) for row in rows] == [a*a for a in w]
    assert sum(Rational(a,b) for a,b in zip(c,w)) == 0
    assert all(sum(Rational(a * row[i], b**3) for a,b,row in zip(c,w,rows)) == 0
               for i in range(3))
    print("Extension threshold, six-subsets and singularity controls passed.")


def poly(expr):
    return Poly(expr, Z, domain=QQ)


def prepare(D, H, c):
    k = (D.degree() + H.degree()) // 2
    assert D.is_monic and H.is_monic and D.degree() + H.degree() == 2*k
    R = poly(Z**k + c)
    for j in range(k - 1, 0, -1):
        R += poly((D*H - R**2).nth(k+j) * Z**j / 2)
    return R, R**2 - D*H


def prepare_input(f, u, c):
    """One rational trial. Pass Poly objects in T and a rational constant c.

    The return values are s, rho, D, H, R, G from §4. A trial need not
    have positive shifts or the required splitting group. The input f is
    assumed irreducible and totally real.
    """
    A = f.set_domain(QQ).monic()
    n = A.degree()
    if n < 9 or A.gens != (T,) or u.gens != (T,):
        raise ValueError("need input degree >= 9 and polynomials in T")
    p = n % 2
    k = n-3-p
    H = poly(Z**p * prod((Z-i)**2 for i in range(1,(2*k-n-p)//2+1)))
    u = u.set_domain(QQ).rem(A)
    inv = u.invert(A)
    s = (u-inv).mul_ground(Rational(1,2))
    rho = s + inv
    assert (rho**2-s**2-1).rem(A).is_zero
    X = (s**2).rem(A).as_expr()
    D = poly(resultant(A.as_expr(),Z-X,T))
    if D.degree() != n or D.gcd(D.diff()).degree() != 0:
        raise ValueError("squared slope does not generate")
    R, G = prepare(D,H,c)
    return s, rho, D, H, R, G


def hermite_box(n, k):
    p = n % 2
    r = (2*k-n-p)//2
    e = n-k
    h = poly(prod(Z-i for i in range(1, r+1)))
    H = h**2 * poly(Z**p)
    L = poly(prod(Z-4-i for i in range(e)))
    # Both possible sample sites a and a+1 have rational square values.
    a = 1-p
    shifts = [(v-1/v)**2/4-a for v in map(Rational, range(6,6+k))]
    assert min(shifts) > 1
    g = poly(prod(Z+t for t in shifts))
    V = poly(0)
    for x in range(a,r+1):
        Q = poly((Z-x)**(2 if x else 1))
        B = H.exquo(Q)
        value = sqrt(g.eval(x)) * (-1 if L.eval(x)>0 else 1)
        slope = g.diff().eval(x)/(2*value)
        V += B * (poly(value+slope*(Z-x))*B.invert(Q)).rem(Q)
    assert V.degree() < H.degree() and (V**2-g).rem(H).is_zero
    eps = Rational(1,10**14)
    R, G = H*L + V.mul_ground(eps), g.mul_ground(eps**2)
    D = (R**2-G).exquo(H)
    assert D.degree() == n and D.count_roots(0,100) == n and D.eval(0) != 0
    assert prepare(D,H,R.nth(0)) == (R,G)
    for t in shifts:
        assert (-1)**n * D.eval(-t) == t**p * (R.eval(-t)/(t**p*h.eval(-t)))**2
    print(f"n={n}: Hermite real box, all {k} norms and reverse match passed.")
    return H


def algebra_checks():
    for n in (9, 10, 11):
        k = n - 4 + (n % 2 == 0)
        H = hermite_box(n,k)
        if n > 10:
            continue

        # Independent quotient-algebra replay. Construct D without any slots.
        f = prod(T-5*i for i in range(1,n+1))-5
        A = Poly(f,T,domain=QQ)
        assert A.count_roots(1,5*n+2) == n
        s, rho, D, trial_H, R, G = prepare_input(A,Poly(T,T,domain=QQ),3)
        assert H == trial_H
        X = (s**2).rem(A).as_expr()
        assert G.degree() == k and not R.rem(D).is_zero
        assert G.rem(D) == (R**2).rem(D)
        def sub(P):
            return Poly(P.as_expr().subs(Z,X),T,domain=QQ).rem(A)
        assert sub(G) == (sub(R)**2).rem(A)
        print(f"n={n}, k={k}: real box and independent algebra replay passed.")


def parity_checks():
    for k in (5,7,9):
        # Multiply witnesses after swaps, including cancellation of even powers.
        for I in range(1,(1 << k)-1):
            first = next(j for j in range(k) if I >> j & 1)
            other = next(j for j in range(k) if not (I >> j & 1))
            swapped = I ^ (1 << first) ^ (1 << other)
            assert I ^ swapped == (1 << first) | (1 << other)
            for i in range(k):
                vector = (1 << k)-1
                for j in range(k):
                    if i != j:
                        vector ^= (1 << i) | (1 << j)
                assert vector == 1 << i
    # Even size is a genuine failure for this parity prescription.
    assert (0b111111 ^ 0b000011 ^ 0b000101 ^ 0b001001 ^ 0b010001 ^ 0b100001) == 0
    n, k = 3, 5
    untouched = 0
    for a in range(1 << (n*k)):
        row = [(a >> (i*k)) & ((1 << k)-1) for i in range(n)]
        boring = all(v ^ row[0] in (0, (1 << k)-1) for v in row)
        hit = False
        for j in range(1,k):
            diff = [(v ^ (v >> j)) & 1 for v in row]
            if 0 < sum(diff) < n:
                hit = True
                break
        assert boring != hit
        untouched += boring
    assert untouched == 2 ** (n+k-1)
    print("Odd orbit and rectangle tests passed.")


def collision_control():
    p = 101
    xs = [4,5,13,16,19,20,21,22,23]
    zz = [6,26,72,76,88]
    R = Z**5+80*Z**4+30*Z**3+35*Z**2+65*Z+40
    G = R**2-Z*prod(Z-x for x in xs)
    a = int(poly(G).nth(5)) % p
    assert a != 0 and Poly(G-a*prod(Z-z for z in zz),Z,modulus=p).is_zero
    for x in xs:
        assert pow(x,50,p) == pow(x+1,50,p) == 1
        assert pow(a*prod(x-z for z in zz),50,p) == 1
    rectangle = prod((x-z) for x in xs[:2] for z in zz[:2])
    assert pow(rectangle,50,p) == p-1
    for z in zz:
        assert pow((-z)*prod(x-z for x in xs),50,p) == 1
    print("All row/column identities passed, first rectangle nonsquare mod 101.")


if __name__ == "__main__":
    extension_checks()
    algebra_checks()
    parity_checks()
    collision_control()
