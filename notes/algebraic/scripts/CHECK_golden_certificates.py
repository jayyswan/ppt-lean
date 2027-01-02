"""Independent replay of the existing PR 43 table, not a new settings search.

Requires python-flint. All group tests use integer or finite-field arithmetic.
Real roots and angle enclosures are certified using Arb. To give each retained
setting a reproducible *new* crop use adjacent angle midpoints with denominator
10^8 and round down, then check containment and exclusion against all angles.
This does not assume PARI's choice of ordering of roots or bestappr endpoints.
"""
from fractions import Fraction
from math import gcd, lcm, isqrt
from collections import Counter

from flint import arb, ctx, fmpz_poly, nmod_poly

ctx.prec = 160


def primes(limit):
    ok = bytearray([1])*(limit+1)
    ok[0:2] = b'\x00\x00'
    for j in range(2, limit+1):
        if ok[j]:
            yield j
            for k in range(j*j,limit+1,j):
                ok[k] = 0


PRIMES = list(primes(20000))
VALID = set(PRIMES)


def jordan(f, disc, n):
    coeffs = list(map(int, f.coeffs()))
    for q in PRIMES:
        if not coeffs[-1] % q or not disc % q:
            continue
        _, factors = nmod_poly(coeffs, q).factor()
        for g, e in factors:
            p = g.degree()
            if p in VALID and n < 2*p and p < n-2:
                assert e == 1 and n-p < p
                return q, p
    return None


def certify_crop(f):
    roots = f.complex_roots()
    assert sum(e for _,e in roots) == f.degree()
    inside = []
    for z,e in roots:
        assert e == 1
        if z.imag == 0:
            if -2 < z.real < 2:
                inside.append(z.real)
            else:
                assert z.real < -2 or z.real > 2
        else:
            assert not z.imag.contains(0)
    if not inside:
        return False
    angles = sorted((x/2).acos() for x in inside)
    assert all(a < b for a,b in zip(angles,angles[1:]))
    t = angles[0]
    stop = angles[1] if len(angles) > 1 else arb.pi()
    d = 10**8
    lo = int((d*t/2).floor().unique_fmpz())
    hi = int((d*(t+stop)/2).floor().unique_fmpz())
    assert 0 < arb(lo)/d < t < arb(hi)/d < stop
    return True


def check():
    x = fmpz_poly([0,1])
    C = [fmpz_poly([2]), x]
    for _ in range(2,21):
        C.append(x*C[-1]-C[-2])
    rationals = sorted({Fraction(i,j) for i in range(-4,5) for j in range(1,5)
                        if gcd(i,j) == 1})
    counters = Counter()
    for n in range(11,21):
        for a in rationals:
            if a <= 0:
                continue
            for b in rationals:
                counters["tried"] += 1
                d = lcm(a.denominator,b.denominator)
                f = C[n]*d + C[n-1]*int(d*a) + int(d*b)
                assert f.content() == 1
                if f.factor()[1] != [(f,1)]:
                    counters["reducible"] += 1
                    continue
                disc = int(f.discriminant())
                assert disc
                if not jordan(f,disc,n):
                    counters["no prime witness"] += 1
                    continue
                if not certify_crop(f):
                    counters["outside"] += 1
                    continue
                group = "A_n" if disc > 0 and isqrt(disc)**2 == disc else "S_n"
                counters[group] += 1
    print(dict(counters))
    assert counters["tried"] == 2530
    assert counters["A_n"]+counters["S_n"] == 2025


if __name__ == "__main__":
    check()
