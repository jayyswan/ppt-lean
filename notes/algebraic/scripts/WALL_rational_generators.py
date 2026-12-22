"""Recover and verify x = A(y)/B(y) or y = A(x)/B(x) from rational f alone.

Run with Python 3 and python-flint. See Wall-Rational-Generators.md sections 1, 3 and 4.
The search is sufficient only. Return None if the specified primes and bound fail.
All accepted certificates are checked again over Q, independent of any finite field.
"""
import os, sys
from math import gcd, isqrt
from flint import (fmpq, fmpz, fmpq_poly as Poly, fmpq_mat as Mat, fmpz_mod_poly_ctx,
                   fq_default_ctx, fq_default_poly_ctx, nmod_mat)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pptlib.galois import rational_reconstruction

X = Poly([0, 1])


def cheb(n, v, c, b):
    """C_n(t,v) + c*t + b, monic. No square root needed."""
    a, t = Poly([2]), X
    for _ in range(2, n + 1):
        a, t = t, X*t - a*v
    return t + X*c + b


def reduce_q(q, m):
    return int(q.numerator) * pow(int(q.denominator), -1, m) % m


def mod_poly(f, m):
    return fmpz_mod_poly_ctx(m)([reduce_q(q, m) for q in f.coeffs()])


def powers(y, F, k):
    a = y**0
    for _ in range(k):
        yield a
        a = (a*y) % F


def columns(ps, n):
    return Mat([[col[i] for col in ps] for i in range(n)])


def evaluate(f, y, F):
    out = 0*y
    for a in reversed(f.coeffs()):
        out = (out*y + a) % F
    return out


def image(F, A, B):
    g, bi, _ = B.xgcd(F)
    if g != 1:
        raise ValueError("nonunit denominator")
    r = (A*bi) % F
    n = F.degree()
    return columns([(r*t) % F for t in powers(X, F, n)], n).charpoly(), r


def verify(f, A, B, v, c, b, direct=False):
    """Return the polynomial h(x)=y only for certified all-real readout."""
    n = f.degree()
    v, c, b = map(fmpq, (v, c, b))
    if v <= 0 or A.gcd(B).degree() != 0 or f.gcd(f.derivative()) != 1:
        return None
    # |c| sqrt(v) + |b|/2 < v^(n/2), squared twice with sign checked.
    diff = v**n - c*c*v - b*b/4
    if diff <= 0 or diff**2 <= c*c*v*b*b:
        return None
    F = cheb(n, v, c, b)
    if direct:
        if f.gcd(B) != 1:
            return None
        test, h = image(f, A, B)
        if test != F or evaluate(F, h, f) != 0:
            return None
        return h if (h*B) % f == A % f else None
    if F.gcd(B) != 1:
        return None
    test, r = image(F, A, B)
    if test != f:
        return None
    basis = columns(list(powers(r, F, n)), n)
    sol = basis.solve(columns([X], n))
    h = Poly([sol[i, 0] for i in range(n)])
    if evaluate(F, h, f) != 0 or evaluate(r, h, f) != X:
        return None
    if evaluate(A, h, f) != (X*evaluate(B, h, f)) % f:
        return None
    if columns([(h*t) % f for t in powers(X, f, n)], n).charpoly() != F:
        return None
    return h


def modular_seeds(f, d, p, direct=False, complete=False):
    """Try both scale classes. Use irreducible good reduction for the input."""
    n = f.degree()
    fp = mod_poly(f, p)
    if not fp.is_irreducible():
        return
    E = fq_default_ctx(modulus=fp)
    R = fq_default_poly_ctx(E)
    x = E.gen()
    nonsquare = next(i for i in range(2, p) if pow(i, (p-1)//2, p) != 1)
    for v in ([1, nonsquare, 0] if complete else [1, nonsquare]):
        C = mod_poly(cheb(n, v, 0, 0), p)
        for c in range(p):
            for b in range(p):
                F = C + fp.context().gen()*c + b
                if not F.is_irreducible():
                    continue
                for y in R([int(i) for i in F.coeffs()]).roots(multiplicities=False):
                    u, t = (x, y) if direct else (y, x)
                    V = [u**i for i in range(d+1)]
                    rows = [w.to_list() for w in V + [-t*w for w in V]]
                    mat = nmod_mat([[int(i) for i in row] for row in rows], p)
                    ker, dim = mat.transpose().nullspace()
                    fix = 1 if direct else d+2
                    if dim == 0:
                        continue
                    if dim != 1 or not ker[d+1, 0] or not ker[fix, 0]:
                        if complete:
                            yield None  # outside the available chart
                        continue
                    # Fix B_0 and either A_1 (direct) or B_1 (inverse) to one.
                    k = pow(int(ker[d+1, 0]), -1, p)
                    scale = (int(ker[fix, 0])*k) % p
                    if direct:
                        scale = pow(scale, -1, p)
                    ab = []
                    for i in range(2*d+2):
                        exponent = int(i <= d) if direct else -(i % (d+1))
                        value = int(ker[i, 0])*k*pow(scale, exponent, p) % p
                        if i in (d+1, fix):
                            assert value == 1
                        else:
                            ab.append(value)
                    yield ([int(i)*scale % p for i in y.to_list()]
                           + ab
                           + [v*scale**2 % p, c*pow(scale, n-1, p) % p,
                              b*pow(scale, n, p) % p])


def unpack(pars, d, P, direct):
    if direct:
        return P([pars[0], 1] + pars[1:d]), P([1] + pars[d:-3])
    return P(pars[:d+1]), P([1, 1] + pars[d+1:-3])


def equations(f, d, values, mod, jacobian=False, direct=False):
    """Two identities in (Z/mod)[x]/f. Differentiate over the prime field only."""
    n = f.degree()
    fp = mod_poly(f, mod)
    P = fp.context()
    x, y = P.gen(), P(values[:n])
    A, B = unpack(values[n:], d, P, direct)
    v, c, b = values[-3:]
    F = mod_poly(cheb(n, v, c, b), mod)
    err = [evaluate(F, y, fp), (A-y*B) % fp if direct else
           (evaluate(A, y, fp)-x*evaluate(B, y, fp)) % fp]

    def vector(pair):
        return [int(col[i]) for col in pair for i in range(n)]

    if not jacobian:
        return vector(err)
    fy = evaluate(F.derivative(), y, fp)
    gy = -B if direct else (evaluate(A.derivative(), y, fp)
                            - x*evaluate(B.derivative(), y, fp)) % fp
    dz = [((fy*t) % fp, (gy*t) % fp) for t in powers(x, fp, n)]
    yp = list(powers(x if direct else y, fp, d+1))
    zero = P([0])
    if direct:
        dz += [(zero, t) for t in yp[:1]+yp[2:]] + [(zero, (-y*t) % fp) for t in yp[1:]]
    else:
        dz += [(zero, t) for t in yp] + [(zero, (-x*t) % fp) for t in yp[2:]]
    # Differentiate the recurrence, including at the boundary v=0.
    prev, curr, dp, dv = P([2]), x, zero, zero
    for _ in range(2, n+1):
        prev, curr, dp, dv = curr, x*curr-v*prev, dv, x*dv-prev-v*dp
    dz += [(evaluate(dv, y, fp), zero), (y, zero), (yp[0], zero)]
    assert not any(vector(err))
    return nmod_mat([vector(pair) for pair in dz], mod).transpose()


def residue_one_excluded(f, d, p, direct=False):
    """True certifies no such map over any number field with a residue-F_p place.

    False is inconclusive. Every exceptional case deliberately fails closed.
    """
    n = f.degree()
    if (d < 2 or n < 2*d+3 or not fmpz(n).is_prime() or p == n or
            p < 3 or not fmpz(p).is_prime()):
        return False
    f = f / f.leading_coefficient()
    if any(int(q.denominator) % p == 0 for q in f.coeffs()):
        return False
    if not mod_poly(f, p).is_irreducible():
        return False
    for z in modular_seeds(f, d, p, direct, complete=True):
        if z is None:
            return False
        J = equations(f, d, z, p, True, direct)
        if J.rank() != len(z):
            return False
        err = equations(f, d, z, p*p, direct=direct)
        if any(v % p for v in err):
            return False
        aug = nmod_mat([[int(J[i, j]) for j in range(len(z))] + [-err[i]//p]
                        for i in range(2*n)], p)
        if aug.rank() == len(z):
            return False
    return True


def reconstruct(a, m):
    """Rational reconstruction with numerator and denominator below sqrt(m/2)."""
    r = rational_reconstruction(int(a), int(m))
    return None if r is None else fmpq(r.numerator, r.denominator)


def lift(f, d, p, z, digits, direct=False):
    n, size = f.degree(), len(z)
    J = equations(f, d, z, p, True, direct)
    if J.rank() != size:
        return None
    power = p
    for _ in range(1, digits):
        err = equations(f, d, z, power*p, direct=direct)
        assert all(v % power == 0 for v in err)
        aug = nmod_mat([[int(J[i, j]) for j in range(size)] + [-err[i]//power]
                        for i in range(2*n)], p)
        rr, rank = aug.rref()
        if rank != size:
            return None
        z = [a + power*int(rr[j, size]) for j, a in enumerate(z)]
        power *= p
        pars = [reconstruct(a, power) for a in z[n:]]
        if None in pars:
            continue
        A, B = unpack(pars, d, Poly, direct)
        h = verify(f, A, B, *pars[-3:], direct=direct)
        if h is not None:
            return A, B, *pars[-3:], h
    return None


def recover(f, d, primes=(3, 5, 7, 11, 13), digits=24, direct=False):
    """Return (A,B,v,c,b,h) over Q with h(x)=y, or None for no certified hit."""
    f = f / f.leading_coefficient()
    if f.degree() < 2*d+3 or d < 2:
        raise ValueError("need d>=2 and n>=2d+3")
    for p in primes:
        if any(int(q.denominator) % p == 0 for q in f.coeffs()):
            continue
        for seed in modular_seeds(f, d, p, direct):
            hit = lift(f, d, p, seed, digits, direct)
            if hit is not None:
                return hit
    return None


def back_map(f, h):
    """Solve x=g(y) in the power basis, y=h(x)."""
    n = f.degree()
    sol = columns(list(powers(h, f, n)), n).solve(columns([X], n))
    g = Poly([sol[i, 0] for i in range(n)])
    if evaluate(g, h, f) != X:
        raise ArithmeticError("reverse identity failed")
    return g


def support(F):
    return [i for i, a in enumerate(F.coeffs()) if a]


def tangent_check(f, cert, direct):
    A, B, v, c, b, h = cert
    n = f.degree()
    d = max(A.degree(), B.degree())
    F = cheb(n, v, c, b)
    if direct:
        modulus = f
        row = evaluate(F.derivative(), h, f).xgcd(f)[1]*B % f
    else:
        modulus = F
        W = A.derivative()*B - A*B.derivative()
        row = F.derivative().xgcd(F)[1]*W % F
    tests = list(powers(X, modulus, 3*d+1)) + [
        (row*w) % modulus for w in [A, X*A, B, X*B]]
    assert columns(tests, n).rank() == 3*d+5
    assert evaluate(h, back_map(f, h), F) == X
    print("direct" if direct else "inverse", "n", n, "d", d, "rank", 3*d+5,
          "deg h", h.degree(), "endpoint powers", support(F))


def symmetric_check(f, primes):
    """Transitive, then doubly transitive, with a single transposition."""
    n = f.degree()
    shapes = []
    for p in primes:
        assert fmpz(p).is_prime()
        fp = mod_poly(f, p)
        factors = fp.factor()[1]
        assert fp.degree() == n and all(e == 1 for _, e in factors)
        shapes.append(sorted(g.degree() for g, _ in factors))
    assert shapes[0] == [n] and shapes[1] == [1, n-1]
    assert [a for a in shapes[2] if a % 2 == 0] == [2]
    print("S_%d witnesses" % n, list(zip(primes, shapes)))


def self_test():
    # Check the two count factors independently by truncated multiplication.
    from math import comb
    for d in range(3, 41):
        for weights, expected in [
                ([1]*(d+1), comb(d+2, 2)),
                (list(range(d+1))*2, ((d*(d+1))**2+d*(d+1)*(2*d+1)//3)//2)]:
            linear, square = 0, 0
            for w in weights:
                linear += w
                square += w*linear
            assert square == expected
    # Three exact lower-edge instances of the inverse rank test.
    for d, n, p, c, b in [(2, 11, 5, 2, 2), (3, 14, 5, 2, 3), (4, 17, 11, 2, 2)]:
        A = Poly([3, 2]+[1]*(d-1))
        B = Poly([1, 1]+[2]*(d-1))
        v = 2
        f, r = image(cheb(n, v, c, b), A, B)
        assert len(support(f)) == n+1 and mod_poly(f, p).is_irreducible()
        cert = recover(f, d, [p])
        assert cert and cert[:5] == (A, B, v, c, b)
        assert back_map(f, cert[-1]) == r
        tangent_check(f, cert, False)
        symmetric_check(f, {11: (5, 29, 73), 14: (3, 19, 97), 17: (11, 53, 5)}[n])
        assert mod_poly(f+p, p) == mod_poly(f, p)
        assert recover(f+p, d, [p]) is None
        assert verify(f+p, A, B, v, c, b) is None
        if n in (11, 17):
            assert not residue_one_excluded(f, d, p)
            assert not residue_one_excluded(f+p*p, d, p)
            assert residue_one_excluded(f+p, d, p)
            assert residue_one_excluded(f, d, p, direct=True)
            print("Residue-degree-one exclusion at", p, "for perturbed inverse and original direct")
    # Direct control from y = -(t^2 - 4)/4 and x=(t+2)/(t+3).
    f, _ = image(cheb(11, 2, 0, -4), X+2, X+3)
    assert len(support(f)) == 12 and mod_poly(f, 23).is_irreducible()
    cert = recover(f, 2, [23], direct=True)
    assert cert and cert[:5] == (X-5*X**2/4, (X-1)**2, fmpq(1, 4), 0, fmpq(-255, 262144))
    tangent_check(f, cert, True)
    assert verify(f+23, *cert[:5], direct=True) is None
    print("Exact bidirectional, rank, coefficient, endpoint and rejection checks passed.")


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coeffs", help="Rational coefficients in ascending powers, comma separated")
    parser.add_argument("--degree", type=int, help="Degree d of the rational map")
    parser.add_argument("--direct", action="store_true", help="Search y=R(x) instead of x=R(y)")
    parser.add_argument("--primes", default="3,5,7,11,13", help="Comma separated odd primes")
    parser.add_argument("--digits", type=int, default=24)
    args = parser.parse_args()
    if args.coeffs is None:
        self_test()
        return
    if args.degree is None:
        parser.error("--degree is required for an input polynomial")
    f = Poly([fmpq(s.strip()) for s in args.coeffs.split(",")])
    if f.degree() < 2*args.degree+3 or args.degree < 2:
        parser.error("require n >= 2d+3 and d >= 2")
    f = f / f.leading_coefficient()
    primes = [int(s) for s in args.primes.split(",")]
    if any(p < 3 or not fmpz(p).is_prime() for p in primes):
        parser.error("expected odd primes")
    cert = recover(f, args.degree, primes, args.digits, args.direct)
    if not cert:
        for p in primes:
            if residue_one_excluded(f, args.degree, p, args.direct):
                print("No map over any number field with a residue-degree-one place at", p)
                return
        print("No certificate in this search. Inconclusive.")
        return
    A, B, v, c, b, h = cert
    print("y=A(x)/B(x)" if args.direct else "x=A(y)/B(y)")
    print("A =", A, "\nB =", B, "\n(v,c,b) =", (v, c, b))
    print("y=h(x), h =", h)
    print("x=g(y), g =", back_map(f, h))
    F = cheb(f.degree(), v, c, b)
    print("Endpoint in variable y (printed as x) =", F)
    print("Nonzero degrees =", support(F))
    print("All roots in the crossing interval certified.")


if __name__ == "__main__":
    main()
