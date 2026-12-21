"""Exact checks and search routines for Wall-Elliptic-Shifts.md (SymPy).

Inputs f are irreducible totally real polynomials in X. The theorem for
twist_candidates assumes group S_n. Work only in the power basis of f.
"""
from itertools import count, product
from math import gcd, prod

from sympy import (
    Matrix, Poly, QQ, Rational, cancel, factorint, isprime, oo,
    legendre_symbol, nextprime, resultant, symbols
)
from WALL_orbit_test import recover

X, Z, T = symbols("X Z T")


def px(expr):
    return Poly(expr, X, domain=QQ)


def pz(expr):
    return Poly(expr, Z, domain=QQ)


def twist_candidates(f, b=None):
    """Use any two different Frobenius signs. A supplied integer b must
    include both chosen primes. Otherwise take their product.
    """
    integral = f.clear_denoms(convert=True)[1]
    disc = int(integral.discriminant())
    assert disc
    primes = {}
    q = 3
    while len(primes) < 2:
        q = nextprime(q)
        if disc % q and integral.LC() % q:
            primes.setdefault(int(legendre_symbol(disc, q)), int(q))
    l0, l1 = primes[1], primes[-1]
    if b is None:
        b = l0*l1
    if not isinstance(b, int) or b <= 1 or b % (l0*l1):
        raise ValueError(f"need positive multiple of {l0*l1}")
    bad = set(factorint(6*b*(b-1)))
    for m in (1, l0, l1, l0*l1):
        modulus = 8*prod(int(r) for r in bad if r > 2 and m % r)
        q = pow(m, -1, modulus)
        while not isprime(q) or disc % q == 0 or q in bad:
            q += modulus
        d = m*q
        assert d % modulus == 1
        yield m, q, d, b*d


def evaluate(poly, elem, f):
    y = px(0)
    for c in poly.all_coeffs():
        y = (y*elem + c).rem(f)
    return y


def square_data(f, A, B, coord):
    """Try one elliptic abscissa, recovering the ordinate by factorization.
    Return s, r_A, r_B, D and the inverse polynomial in Y=s^2.
    A missed trial (including nonprimitive cubic value) returns None.
    """
    f = f.set_domain(QQ).monic()
    x = coord.set_domain(QQ).rem(f)
    n = f.degree()
    cubic = (x*(x+A)*(x+B)).rem(f)
    if cubic.degree() <= 0:
        return None
    char = pz(resultant(f.as_expr(), Z-cubic.as_expr(), X))
    if not char.is_sqf:
        return None
    root = recover(char)
    if root is None:
        return None
    y = evaluate(root, cubic, f)
    assert (y*y).rem(f) == cubic
    inv = (y*2).invert(f)
    s, ra, rb = [(((x-e)**2 - (e-l)*(e-r))*inv).rem(f)
                 for e,l,r in [(0,-A,-B), (-A,0,-B), (-B,0,-A)]]
    Y = (s*s).rem(f)
    assert (ra*ra).rem(f) == Y+A and (rb*rb).rem(f) == Y+B
    powers = [px(1)]
    for _ in range(n-1):
        powers.append((powers[-1]*Y).rem(f))
    mat = Matrix(n, n, lambda i, j: powers[j].nth(i))
    if not mat.det():
        return None
    inverse = pz(sum(c*Z**i for i,c in enumerate(mat.inv()[:,1])))
    assert evaluate(inverse, Y, f) == px(X)
    D = pz(resultant(f.as_expr(), Z-Y.as_expr(), X))
    assert D.degree() == n and D.is_sqf and evaluate(D,Y,f).is_zero
    return s, ra, rb, D, inverse


def search(f, candidates=None, abscissae=None):
    """Dovetail the four twists. With default parameters this is an
    unbounded existence algorithm. No practical height bound is known.
    Returned D need not belong to the real box of §3. Continue iterating
    to impose extra open conditions. Custom abscissae are Poly objects.
    """
    def rational_vectors(n):
        for h in count(1):
            for den in range(1,h+1):
                for row in product(range(-h,h+1), repeat=n):
                    if max(den,*map(abs,row)) == h and gcd(den,*row) == 1:
                        yield px(sum(Rational(a,den)*X**i for i,a in enumerate(row)))
    if abscissae is None:
        abscissae = rational_vectors(f.degree())
    if candidates is None:
        candidates = [(a,b) for _,_,a,b in twist_candidates(f)]
    candidates = list(candidates)
    for x in abscissae:
        for a,b in candidates:
            ans = square_data(f,a,b,x)
            if ans is not None:
                yield a,b,x,ans


def family(D, k):
    n = D.degree()
    assert D.is_monic and (n+1)//2 <= k <= n-3 and (n % 2 or k % 2)
    p = n % 2
    h = pz(prod(Z-i for i in range(1,k-(n+1)//2+1)))
    H = h**2 * pz(Z**p)
    R0 = pz(Z**k)
    for j in range(k-1,-1,-1):
        R0 += pz((D*H-R0**2).nth(k+j)*Z**j/2)
    E = R0**2-D*H
    assert E.degree() <= k-1
    return h, H, R0, E


def helper(D, k, u):
    """Return R,G in Z. The positive shifts are roots of G(-T).
    Check the degrees, splitting groups and local hypotheses separately.
    """
    h, H, R0, E = family(D,k)
    a = Rational(u)**(2*k)
    assert a and E.degree() == k-1
    R = R0+a/2
    G = E+R0*a+a**2/4
    assert G.LC() == a and R**2-D*H == G
    return R,G


def norm_checks(D,k,u):
    p = D.degree() % 2
    h,H,R0,E = family(D,k)
    R,G = helper(D,k,u)
    a = G.LC()
    # In the helper ring Z=-t and in the target ring Z=Y, respectively.
    assert not G.nth(0) == 0 and h.gcd(G).degree() == 0
    N_J = pz((-Z)**(p*D.degree())*(-1)**D.degree())*D
    rootJ = (pz((-Z)**(p*((D.degree()-1)//2)))*R*h.invert(G)).rem(G)
    assert (rootJ**2-N_J).rem(G).is_zero
    N_K = G.mul_ground((G.nth(0)/a)**p/a)
    rootK = R.mul_ground((R.nth(0)/u**k)**p/u**k)
    assert (rootK**2-N_K).rem(D).is_zero
    return R,G


def _cycle_type(P, q):
    """Squarefree Frobenius cycle lengths over F_q, or () at bad reduction."""
    if P.degree() < 1 or not P.is_sqf:
        return ()
    x = Poly(Z, Z, modulus=q)
    z = x
    result = []
    for i in range(1,P.degree()+1):
        # z <- z^q mod P
        w = Poly(1,Z,modulus=q)
        for bit in bin(q)[2:]:
            w = w.sqr().rem(P)
            if bit == "1":
                w = (w*z).rem(P)
        z = w
        fixed = (z-x).gcd(P).degree()
        new = fixed-sum(j for j in result if i%j == 0)
        assert new >= 0 and new % i == 0
        result.extend([i]*(new//i))
        if sum(result) == P.degree():
            return tuple(result)
    raise ArithmeticError("inconsistent cycle type")


def _reduce(P,q):
    co = [int(c.p)*pow(int(c.q),-1,q) % q for c in P.all_coeffs()]
    return Poly.from_list(co,Z,modulus=q)


def _bad_multiple(D,R0,E,extra):
    M = 2*prod(extra)
    for c in [D.discriminant(),D.nth(0),E.LC()]:
        assert c
        M *= abs(int(c.p))*int(c.q)
    for f in (D,R0,E):
        M *= int(f.clear_denoms()[0])
    return M


def certified_helper(D,k,center,*,extra=(),avoid=(),split_over=None,symmetric_target=False):
    """One specialization of §3 with prescribed local splitting in §4.

    Assumes Lemma 3's open condition and a rational parameter center
    giving simple negative roots. By default certify independence over
    the splitting field of D. Add prior helpers to the list as needed.
    If D has known group S_n, set symmetric_target=True to replace the
    splitting test for D by one Frobenius sign check. In that mode
    split_over lists just the earlier helpers, independent of D.
    An empty list without symmetric_target certifies S_k over Q only.
    """
    center = Rational(center)
    h,H,R0,E = family(D,k)
    if not center or D.eval(0)==0 or not D.is_sqf or E.degree()!=k-1:
        raise ValueError("degenerate family or center")
    C = helper(D,k,center)[1]
    if not C.is_sqf or C.count_roots(-oo,0)!=k or not C.eval(0):
        raise ValueError("need simple strictly negative roots at the center")
    # Sign changes at k separators certify the real box much faster than
    # a rational polynomial gcd after the CRT denominator has grown.
    for bits in count(1):
        boxes = [pair for pair,_ in C.intervals(eps=Rational(1,2**bits))]
        if all(i[1] < j[0] for i,j in zip(boxes,boxes[1:])):
            break
    cuts = [boxes[0][0]-1]+[(i[1]+j[0])/2 for i,j in zip(boxes,boxes[1:])]+[0]
    assert all(C.eval(c)*(-1)**(k-i)>0 for i,c in enumerate(cuts))
    if split_over is None:
        split_over = [] if symmetric_target else [D]
    M = _bad_multiple(D,R0,E,extra)
    disc = D.discriminant()
    transposition = (1,)*(k-2)+(2,)
    wanted = {(k,), (1,k-1), transposition}
    residues = {}
    q = max(3,k)
    while wanted:
        q = int(nextprime(q))
        if M%q == 0:
            continue
        if any(not L.LC() or int(L.clear_denoms(convert=True)[1].LC()) % q == 0
               or int(L.clear_denoms()[0]) % q == 0
               or _cycle_type(_reduce(L,q),q) != (1,)*L.degree() for L in split_over):
            continue
        e,r = _reduce(E,q),_reduce(R0,q)
        seen = set()
        for v in range(1,q):
            a = pow(v,2*k,q)
            if a in seen:
                continue
            seen.add(a)
            shape = _cycle_type((e+r.mul_ground(a)).add_ground(a*a*pow(4,-1,q)),q)
            if (symmetric_target and shape == transposition
                    and legendre_symbol(disc.p*disc.q,q) != 1):
                continue
            if shape in wanted:
                wanted.remove(shape)
                residues[q] = v,shape
                break
    # Denominator M^j. The numerator is 1 mod M. At every q in the
    # certificate impose u=v mod q. The resulting mesh tends to zero.
    for j in count(3):
        den = M**j
        num,step = 1,M
        for q,(v,_) in residues.items():
            num += step*((v*den-num)*pow(step,-1,q)%q)
            step *= q
        num += step*((center*den-num)//step)
        u = Rational(num,den)
        if not u:
            continue
        R,G = helper(D,k,u)
        if (all(G.eval(-b) for b in avoid) and
                all(G.eval(c)*(-1)**(k-i)>0 for i,c in enumerate(cuts))):
            assert gcd(num,M)==1
            for q,(_,shape) in residues.items():
                assert _cycle_type(_reduce(G,q),q)==shape
            return u,R,G,residues


def elliptic_checks():
    for n in (9,10,11,12):
        assert {(i^j,(i*n+j*(n-1))%2) for i,j in product(range(2),repeat=2)} == set(product(range(2),repeat=2))
    # A planted power-basis point with a dense defining polynomial.
    A,B = 3,17
    R = px(prod(X-12*i for i in range(1,6)))
    f = R**2-px(X*(X+A)*(X+B))
    assert f.count_roots(0,100) == 10 and f.is_irreducible and len(f.terms()) == 11
    twists = list(twist_candidates(f))
    assert len(twists) == 4
    for m,q,d,bd in twists:
        assert d == m*q and d%8 == 1 and bd%d == 0
        assert all(d % r == 1 for r in factorint(6*(bd//d)*(bd//d-1))
                   if m%r and r>2)
    # The chosen control point is planted, not predicted by a twist rank.
    assert square_data(f,A,B,px(X+1)) is None
    _,_,coord,data = next(search(f,[(A,B)],[px(X+1),px(X)]))
    assert coord == px(X)
    s,ra,rb,D,inv = data
    assert D.count_roots(0,10**12) == 10
    assert (s**2-((px(X**2-A*B))*(R*2).invert(f))**2).rem(f).is_zero
    norm_checks(D,5,Rational(7,13))
    print("Twist congruences, doubled point, primitive inverse, rejected shift and both norms passed.")


def sign_box(n,k):
    # Exact real box with rational interpolation. Controls have r<=1.
    p = n%2
    r = k-(n+1)//2
    assert r in (0,1)
    h = pz((Z-1)**r)
    H = h**2*pz(Z**p)
    L = pz(prod(Z-i-4 for i in range(n-k)))
    # All shifts and shifts plus one are rational squares.
    ts = [((j-1/j)/2)**2 for j in map(Rational,range(4,4+k))]
    g = pz(prod(Z+t for t in ts))
    V = pz(0)
    for x in range(1-p,r+1):
        M = pz((Z-x)**(2 if x else 1))
        C = H.exquo(M)
        y = prod((j+(1 if x else -1)/j)/2 for j in map(Rational,range(4,4+k)))
        if L.eval(x) > 0:
            y = -y
        assert y*y == g.eval(x)
        V += C*(pz(y+g.diff().eval(x)*(Z-x)/(2*y))*C.invert(M)).rem(M)
    u = Rational(1,10**3)
    R = H*L + V*u**k
    G = g*u**(2*k)
    D = (R**2-G).exquo(H)
    assert D.degree() == n and D.count_roots(0,100) == n and D.eval(0)
    assert norm_checks(D,k,u) == (R,G)
    assert family(D,k)[-1].degree() == k-1
    if (n,k) == (10,5):
        # The 7th power of (1,2,7) is a transposition. Together these
        # types prove S_10, authorizing the fast independence test.
        for q,shape in [(23,(10,)),(107,(1,9)),(43,(1,2,7))]:
            assert _cycle_type(_reduce(D,q),q) == shape
        v,_,G1,cert = certified_helper(D,k,u,extra=(3,5,17),symmetric_target=True)
        q = next(q for q,(_,shape) in cert.items() if shape == (1,1,1,2))
        assert len(_cycle_type(_reduce(D,q),q))%2 == 0
        assert v != u and G1.degree() == k
        assert all(local_certificate(D,k,v,q) for q in (2,3,5,17))
        print("CRT cycles and independence over S_10:",cert)
    print(f"n={n}, k={k}: matched real box, reverse match and both norms passed.")

def rescaling(D,k,u):
    # For negative v(u), normalize to 4G(-u^2*T)/u^(4k).
    a = u**(2*k)
    G = helper(D,k,u)[1]
    return Poly(4*G.as_expr().subs(Z,-u**2*T)/a**2, T, domain=QQ)


def valuation(x,p):
    if x == 0:
        return float("inf")
    a,b = map(int,Rational(x).as_numer_denom())
    v = 0
    while a%p == 0:
        a //= p
        v += 1
    while b%p == 0:
        b //= p
        v -= 1
    return v


def local_certificate(D,k,u,p):
    """Sufficient exact inequalities for splitting at every place over p.

    Newton bounds for T=t/u^2 use |4|: 0 >= v(T) >= -v(4)/k.
    Control the error in 4*(-1)^(k+1)*T^k=1+error.
    """
    G = rescaling(D,k,u)
    e = valuation(4,p)
    error = G - Poly(1+4*(-T)**k,T,domain=QQ)
    if any(valuation(c,p) <= e+e for c in error.all_coeffs()):
        return False
    # Roots Y have v(Y) >= min(0,min valuation of coefficients).
    bound = min(valuation(c,p) for c in D.all_coeffs())
    return bound-2*valuation(u,p) > e


def finite_checks():
    # Border case n-k=3. Hermite interpolation using the inverse of H.
    H = pz((Z-1)**2*(Z-2)**2)
    M = pz((Z-3)**2*(Z-4)**2)
    assert H.invert(M).degree() == 3
    # Degree n-3 with two double sites, check the moving leading term
    # and both norms without requiring this control to be in a real box.
    D = pz(prod(Z-(i+5)**2 for i in range(10)))
    assert family(D,7)[1] == H
    norm_checks(D,7,Rational(3,19))
    for n,k in [(9,5),(10,5),(11,6),(12,7)]:
        sign_box(n,k)
        D = pz(prod(Z-(i+1)**2 for i in range(n)))
        h,H,R0,E = family(D,k)
        assert E.degree() == k-1
        for p in (2,3,5,17):
            u = Rational(1,p**16)
            assert local_certificate(D,k,u,p)
        assert not local_certificate(D,k,Rational(2),2)
        # Find a prime away from (8). Test the leading tie and the
        # denominator branch, without any finite field factor inference.
        bad = D.discriminant()*D.nth(0)*int(E.LC().p)
        q = 101
        while bad%q == 0:
            q = int(nextprime(q))
        for v in [1,2]:
            u = Rational(q**v)
            G = helper(D,k,u)[1]
            assert valuation(G.nth(k-1),q) == 0 and valuation(G.LC(),q) == 2*k*v
            reduced = rescaling(D,k,1/u)-Poly(1+4*(-T)**k,T,domain=QQ)
            assert all(valuation(c,q) > 0 for c in reduced.all_coeffs())
    # Distinct residue roots matter: the product can have even valuation
    # with two different odd factors if the discriminant is not a unit.
    assert [valuation(t,7) for t in (7,14,7*14)] == [1,1,2]
    l,b,h,Y = symbols("l b h Y")
    z = (Y+l)/(Y+h)
    assert cancel(z+(b-l)/(h-b)-(h-l)*(Y+b)/((h-b)*(Y+h))) == 0
    assert cancel((h*z-l)/(1-z)-Y) == 0
    print("Large local inputs at 2,3,5,17, leading ties, collision and slope controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    elliptic_checks()
    finite_checks()
