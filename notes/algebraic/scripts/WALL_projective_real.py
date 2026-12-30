"""Integer norm, polynomial-only recognition and 192 real readings.
Run with python-flint and SymPy. The JSON input is regenerated in memory.
Use --emit to save the polynomial and the drawing instructions, or
--input FILE to start from just the ascending coefficient array in that file.
"""
from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod
from pathlib import Path
import json
import sys
from flint import fmpz_poly, nmod_poly
from sympy import primerange, isprime, integer_nthroot
from sympy import Matrix, symbols, expand

X = fmpz_poly([0, 1])


def marked_lifts():
    """Check the affine interpolation and nonzero minors in section 6.1."""
    t, h, c, lam, u, v, d, e = symbols('t h c lam u v d e')
    w1, w2 = t+c, t+h+c+lam
    rows = []
    for r, q in [(u, d), (v, e)]:
        x = t+h*q
        row = [2*(r-q), r*r-q, 2*(q*(t+h)-r*x)]
        residual = (x+c+lam*r)**2-x*x-(1-q)*(w1*w1-t*t)-q*(w2*w2-(t+h)**2)
        assert expand(residual-lam*(row[0]*c+row[1]*lam-row[2])) == 0
        rows.append(row)
    m = Matrix(rows)
    det = expand(m[:, :2].det())
    num = expand(m[:, [0, 2]].det())
    assert det.coeff(u, 1).coeff(v, 2) == 2 and num != 0
    print('Four marked lifts: interpolation identity and both minors verified')


def norm(data):
    """Full sign product on all but the last term, then substitute its square."""
    terms = [((a*(X-p))**2, (X-p)**2+r*r) for p, r, a in data]
    h = [-terms[0][0], X*0, terms[0][1]]
    for num, den in terms[1:-1]:
        d = len(h)-1
        s = [num**i*den**(d//2-i) for i in range(d//2+1)]
        row = [sum((comb(j, i)*h[j]*s[(j-i)//2] for j in range(i, d+1)), X*0)
               for i in range(d+1)]
        out = [X*0 for i in range(2*d+1)]
        for i in range(d+1):
            for j in range(i % 2, d+1, 2):
                term = row[i]*row[j]
                if i % 2:
                    term, rem = divmod(-term*num, den)
                    assert not rem
                out[i+j] += term
        h = out
    num, den = terms[-1]
    d = (len(h)-1)//2
    return sum(h[2*i]*num**i*den**(d-i) for i in range(d+1))


def galois_and_signs(f):
    """Prove the group and supply congruences for recognizing a finite dictionary."""
    n = f.degree()
    bits = (1 << (n+1))-1
    examples, tests = {}, []
    for p in primerange(1009, 10000):
        g = nmod_poly([int(a) % p for a in f], p)
        if g.degree() != n or g.gcd(g.derivative()) != 1:
            continue
        _, fac = g.factor()
        d = sorted(h.degree() for h, e in fac)
        assert sum(d) == n
        old = bits
        possible = 1
        for j in d:
            possible |= possible << j
        bits &= possible
        if old != bits:
            examples[p] = d
        if (n-len(d)) % 2:
            examples.setdefault('odd', (p, d))
        if any(n//2 < j <= n-3 and isprime(j) for j in d):
            examples.setdefault('prime cycle', (p, d))
        rr = [int(-h[0]/h[1]) for h, e in fac if h.degree() == 1]
        if len(rr) >= 2:
            tests.append((p, rr))
        if bits == 1+(1 << n) and 'prime cycle' in examples and 'odd' in examples and len(tests) >= 32:
            break
    assert bits == 1+(1 << n) and 'prime cycle' in examples and 'odd' in examples
    print('Frobenius checks', examples)
    return tests


def identify(f, tests):
    # A finite, intentionally redundant grid. No weights, centres, or target roots.
    k = next(i for i in range(2, 20) if i*2**(i-1) == f.degree())
    groups = {}
    for p in range(-16, 17):
        for r in [c*6**(2*j) for c in range(1, 6) for j in range(1, 9)]:
            sig = tuple(pow(((t-p)**2+r*r) % l, (l-1)//2, l)
                        for l, rr in tests for t in rr)
            # All selected primes are 3 mod 4 and coprime to the radii.
            assert 0 not in sig
            groups.setdefault(sig, []).append((p, r))
    candidates = [v for v in groups.values() if len(v) >= k]
    assert len(candidates) == 1 and len(candidates[0]) == k
    pairs = candidates[0]
    q = [(X-p)**2+r*r for p, r in pairs]
    values = []
    for i, (p, r) in enumerate(pairs):
        u = f % q[i]
        v = ((X-p)**2*prod(t for t in q if t != q[i]))**(2**(k-2)) % q[i]
        t = next(j for j in (0, 1) if v[j])
        assert v*int(u[t]) == u*int(v[t])
        values.append((int(u[t]), int(v[t])))
    data = []
    for (p, r), (u, v) in zip(pairs, values):
        num, den = u*values[0][1], v*values[0][0]
        assert num % den == 0
        a, exact = integer_nthroot(num//den, 2**(k-1))
        assert exact
        data.append((p, r, int(a)))
    g = norm(data)
    assert f*int(g[g.degree()]) == g*int(f[f.degree()])
    print('Recovered before drawing:', data)
    p, r, _ = data[0]
    for l, rr in tests:
        signs = [pow((t-p)**2+r*r, (l-1)//2, l) for t in rr]
        if 1 in signs and l-1 in signs:
            print('Nonsquare ratio at', l, rr, signs)
            break
    else:
        raise AssertionError('no nonsquare certificate')
    return data


def refine(left, right, left_positive, data, signs):
    """Dyadic crop for both crossings. All scaled bounds are rounded outward."""
    scale = 10**60

    def radical(a, b):
        # floor(scale * a/sqrt(b)), a nonnegative
        u = Fraction((scale*a)**2, b)
        return isqrt(u.numerator//u.denominator)

    def slope_bounds(x, y):
        low = high = 0
        for e, (p, r, a) in zip(signs, data):
            u, v = (x-p)**2, (y-p)**2
            small = 0 if x <= p <= y else min(u, v)
            lo = radical(a*r*r, (max(u, v)+r*r)**3)
            hi = radical(a*r*r, (small+r*r)**3)+1
            low += lo if e > 0 else -hi
            high += hi if e > 0 else -lo
        return low, high

    x, y = Fraction(left), Fraction(right)
    for _ in range(256):
        if 1+x*y > 0:
            lo, hi = slope_bounds(x, y)
            if lo > 0 or hi < 0:
                assert (hi < 0) == left_positive
                return [str(x), str(y), *signs]
        t = (x+y)/2
        h = sum(e*(1 if t >= p else -1)*radical(a*abs(t-p), (t-p)**2+r*r)
                for e, (p, r, a) in zip(signs, data))
        assert abs(h) > len(data)
        if (h > 0) == left_positive:
            x = t
        else:
            y = t
    raise AssertionError('failed to isolate the second crossing')


def isolate(data):
    """Using rational bounds, certify all sign changes and a common guard."""
    k = len(data)
    knots = [r for _, r, _ in data]
    knots = [-t for t in reversed(knots)] + knots
    guard = 1+sum(a for p, r, a in data)
    assert all(0 < a < r for _, r, a in data)
    # Each positive or negative branch derivative has magnitude <= a/r.
    # R/(1+t^2)^(3/2) > sum(a/r) on every window.
    guard *= (1+max(knots)**2)**2
    boxes = []
    for tail in product([-1, 1], repeat=k-1):
        signs = (1, *tail)
        y = []
        for t in knots:
            # floor each normalized magnitude in units of 1/10000.
            u = [isqrt((10000*a*(t-p))**2//((t-p)**2+r*r)) for p, r, a in data]
            s = sum(e*c*(1 if t > p else -1) for (p, r, a), c, e in zip(data, u, signs))
            assert abs(s) > k
            y.append(s > 0)
        for i in range(1, len(y)):
            if y[i] != y[i-1]:
                boxes.append(refine(knots[i-1], knots[i], y[i-1], data, signs))
    assert len(boxes) == k*2**(k-1)
    print('Certified signed crossings and unique circle contacts', len(boxes), 'guard', guard)
    return dict(settings=data, guard=guard, rows=boxes)


def main():
    marked_lifts()
    if '--input' in sys.argv:
        path = Path(sys.argv[sys.argv.index('--input')+1])
        src = json.loads(path.read_text(encoding='utf-8'))
        f = fmpz_poly([int(x) for x in src['coefficients_ascending']])
    else:
        f = norm([(i+1, 6**(2*i+2), 6**i) for i in range(6)])
    f = f//int(f.content())
    if f[f.degree()] < 0:
        f = -f
    assert [j for j, c in enumerate(f) if c] == list(range(193))
    print('Support 0 through 192')
    tests = galois_and_signs(f)
    tests = [(l, rr) for l, rr in tests if l % 4 == 3]
    print('Sieve slots', sum(len(rr) for _, rr in tests))
    data = identify(f, tests)
    # Even if the sieve handed back the same settings for a perturbed polynomial,
    # the local test at a branch pair must reject this change.
    p, r, _ = data[0]
    q = (X-p)**2+r*r
    v = ((X-p)**2*prod((X-c)**2+b*b for c, b, _ in data[1:]))**16 % q
    u = (f+1) % q
    assert u[0]*v[1] != u[1]*v[0]
    print('Changed constant rejected by the branch test')
    result = isolate(data)
    if '--emit' in sys.argv:
        path = Path(__file__).with_suffix('.json')
        result['coefficients_ascending'] = [str(int(c)) for c in f]
        path.write_text(json.dumps(result, indent=1)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
