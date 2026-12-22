"""Primes, polynomials mod p, and Frobenius certificates for full symmetric groups.  Uses python-flint."""
from fractions import Fraction
from math import gcd, isqrt

from flint import fmpq, nmod_poly


def primes_upto(n):
    """All primes <= n (n itself included)."""
    if n < 2:
        return []
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def poly_mod(f, p):
    """Reduce an integer polynomial (fmpz_poly, or integer coefficients low to high) mod p."""
    coeffs = f.coeffs() if hasattr(f, "coeffs") else f
    return nmod_poly([int(c) % p for c in coeffs], p)


def inverse_mod_poly(u, g):
    """Inverse of u modulo g, for flint polynomials over a field; error if u is not a unit."""
    d, s, _ = u.xgcd(g)
    if d != 1:
        raise ZeroDivisionError("not a unit modulo g")
    return s % g


def squarefree_degrees(g):
    """Increasing tuple of factor degrees of an nmod_poly, or None if it is not squarefree."""
    if g.degree() < 1 or g.gcd(g.derivative()).degree() > 0:
        return None
    return tuple(sorted(h.degree() for h, _ in g.factor()[1]))


def frobenius_cycle_type(f, p):
    """Cycle type of Frobenius at p on the roots of the integer polynomial f.

    None if the degree drops mod p or f mod p is not squarefree.
    """
    g = poly_mod(f, p)
    return squarefree_degrees(g) if g.degree() == f.degree() else None


def symmetric_certificate(f, primes):
    """Look for Frobenius elements proving Gal(f/Q) = S_n, n = deg f, taking primes in order.

    Returns a dict with any of the keys
      "n"    an n-cycle (transitive),
      "n-1"  a fixed point and an (n-1)-cycle (then 2-transitive),
      "tr"   one 2-cycle and otherwise odd cycles (an odd power is a transposition),
    each holding (p, cycle type) at the first prime found.  All three present: proof that the
    group is S_n.  Any missing: nothing is proved.
    """
    n, found = f.degree(), {}
    for p in primes:
        ct = frobenius_cycle_type(f, p)
        if ct is None:
            continue
        if ct == (n,):
            found.setdefault("n", (p, ct))
        if ct == (1, n - 1):
            found.setdefault("n-1", (p, ct))
        if ct.count(2) == 1 and all(e % 2 for e in ct if e != 2):
            found.setdefault("tr", (p, ct))
        if len(found) == 3:
            break
    return found


def sturm_count(f, lo, hi):
    """Number of distinct real roots of the fmpq_poly f in (lo, hi]; lo, hi rational."""
    seq = [f, f.derivative()]
    while seq[-1].degree() > 0:
        r = seq[-2] % seq[-1]
        if r.degree() < 0:
            break
        seq.append(-r)

    def changes(x):
        x = Fraction(x)
        vals = [v for v in (s(fmpq(x.numerator, x.denominator)) for s in seq) if v != 0]
        return sum(1 for u, v in zip(vals, vals[1:]) if (u > 0) != (v > 0))
    return changes(lo) - changes(hi)


def rational_reconstruction(a, m):
    """The Fraction s/w = a mod m with |s|, w <= sqrt((m-1)/2), or None if there is none.

    A value is only a proposal unless a height bound is known: check it independently.
    """
    limit = isqrt((m - 1) // 2)
    r, s, u, w = m, a % m, 0, 1
    while s > limit:
        q = r // s
        r, s, u, w = s, r - q * s, w, u - q * w
    if not w or abs(w) > limit or gcd(w, m) != 1 or gcd(s, w) != 1:
        return None
    return Fraction(s, w)
