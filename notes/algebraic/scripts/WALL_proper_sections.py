"""Finite checks of Wall-Proper-Sections §§3–5. Python 3, standard library only."""
from itertools import permutations
from math import factorial, prod


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    b = list(a)
    for i, j in enumerate(a):
        b[j] = i
    return tuple(b)


def odd(a):
    return sum(x > y for i, x in enumerate(a) for y in a[i + 1:]) % 2


def real_lifts(m):
    identity = tuple(range(m))
    types = {}
    for a in permutations(identity):
        if mul(a, a) == identity:
            t = sum(i != x for i, x in enumerate(a)) // 2
            types.setdefault(t, set()).add(a)
    assert set(types) == set(range(m // 2 + 1))
    even = [a for a in permutations(identity) if not odd(a)]
    for t, targets in types.items():
        # First m-2 letters and the parity correction of §4.
        r = min(t, (m - 2) // 2)
        a = list(identity)
        for i in range(0, 2 * r, 2):
            a[i], a[i+1] = a[i+1], a[i]
        if (t-r) % 2:
            assert tuple(a) not in targets
            a[-2], a[-1] = a[-1], a[-2]
        orbit = {mul(mul(b, a), inv(b)) for b in even}
        assert orbit == targets
    # Exchanged labels, one representative of each sign and all targets.
    for a in permutations(identity):
        b = (1, 0, *identity[2:]) if odd(a) else identity
        u = mul(a, inv(b))
        assert not odd(u)
        assert mul(u, b) == a and mul(inv(b), inv(u)) == inv(a)
        wrong = mul((1, 0, *identity[2:]), a)
        assert odd(mul(wrong, inv(b)))
    print("m", m, "fixed-label counts", [len(types[t]) for t in sorted(types)],
          "exchanged-label targets", factorial(m))


def closure(gens):
    gens = list(gens)
    identity = tuple(range(len(gens[0])))
    result, todo = {identity}, [identity]
    while todo:
        a = todo.pop()
        for b in gens:
            c = mul(a, b)
            if c not in result:
                result.add(c)
                todo.append(c)
    return result


def inertia_series(n):
    # Normal closure of an n-cycle, then iterated commutators.
    cycle = (*range(1, n), 0)
    group = closure({mul(mul(g, cycle), inv(g)) for g in permutations(range(n))})
    sizes = [len(group)]
    while True:
        comm = closure({mul(mul(x, y), inv(mul(y, x))) for x in group for y in group})
        sizes.append(len(comm))
        if comm == group:
            return sizes
        group = comm


def multiply(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def roots(values):
    f = [1]
    for x in values:
        f = multiply(f, [-x, 1])
    return f


def alternating_checks():
    # The two local images may first be conjugated independently.
    def has_order(a, p):
        power = a
        for _ in range(1, p):
            power = mul(power, a)
        return power == identity and a != identity

    identity = tuple(range(5))
    group = [x for x in permutations(identity) if not odd(x)]
    fives = [x for x in group if has_order(x, 5)]
    threes = [x for x in group if has_order(x, 3)]
    assert (len(fives), len(threes)) == (24, 20)
    assert all(len(closure([x, y])) == 60 for x in fives for y in threes)
    # Using only the ramification test does not force a perfect image.
    assert len(closure([fives[0]])) == 5

    # Worst permitted group order, and both parities for the handle split.
    for h in (12, 13):
        assert 60**(h-8) > (h-1)*2**(h+1)
        assert 60**(4*(h//2)-5) > (h-1)*120**(h+1)
    for m in (5, 7, 8):
        shifted = (*range(1, m), 0) if m % 2 else (0, *range(2, m), 1)
        triple = (1, 2, 0, *range(3, m))
        assert len(closure([shifted, triple])) == factorial(m)//2
    print("A5: 480 pairs generate, single-cycle control order 5. Handle bounds pass.")


def field_test():
    # F = Q(sqrt(2)). Ascending coefficients (u,v) stand for u + v sqrt(2).
    # Set R large relative to the modulus to keep five real roots on both sides.
    modulus = 17**2 * 41 * 73 * 31
    R = 1000 * modulus
    base = roots(i*R for i in range(1, 6))
    # q=17 has roots +/-6 mod 17, lift +6 for the Eisenstein test.
    lift = 6 + 17*14
    assert (lift*lift-2) % (17*17) == 0
    split = roots(range(5))
    eis = [17, 0, 0, 0, 0, 1]
    # Residue degrees 5, 4+1 and 2+1+1+1, respectively.
    # x^5-2 over F41, x^4-5 over F73, x^2-3 over F31.
    profiles = {41: (17, 5, 2, []), 73: (32, 4, 5, [1]), 31: (8, 2, 3, [1, 2, 3])}
    targets = {p: multiply([-b] + [0]*(d-1) + [1], roots(xs))
               for p, (_, d, b, xs) in profiles.items()}

    def crt(congruences):
        return sum(a * (modulus//q) * pow(modulus//q, -1, q)
                   for q, a in congruences.items()) % modulus

    def build(other):
        f = []
        for i in range(5):
            a = (eis[i]+other[i]) * pow(2, -1, 289)
            b = (eis[i]-other[i]) * pow(2*lift, -1, 289)
            residues = {289: a, **{p: t[i] for p, t in targets.items()}}
            f.append((base[i]+crt(residues), crt({289: b})))
        return f+[(1, 0)]

    def reduce_at(f, z, q):
        return [(a+z*b) % q for a, b in f]

    f = build(split)
    assert all(a != 0 for a, _ in f)
    assert reduce_at(f, lift, 289) == eis
    assert reduce_at(f, -lift, 289) == [a % 289 for a in split]
    for p, (z, degree, b, xs) in profiles.items():
        assert (z*z-2) % p == 0 and len(set(xs)) == len(xs)
        assert reduce_at(f, z, p) == [a % p for a in targets[p]]
        # d-th roots of unity in the field. The class of b has order d.
        assert (p-1) % degree == 0
        h = pow(b, (p-1)//degree, p)
        assert all(pow(h, i, p) != 1 for i in range(1, degree))
    for j in range(6):
        x = (2*j+1)*R//2
        u, v = [sum(c*x**i for i, c in enumerate(row)) for row in zip(*f)]
        assert u*u > 2*v*v and (-1)**(5-j)*u > 0
    # Failure control. Specify Eisenstein at both primes. The resulting
    # polynomial is rational and its two conjugates have the same inertia.
    bad = build(eis)
    assert all(b == 0 for _, b in bad)
    assert reduce_at(bad, lift, 289) == reduce_at(bad, -lift, 289) == eis
    print("Q(sqrt(2)), q=17: Eisenstein / split, degrees 5 | 4+1 | 2+1+1+1,"
          " five real roots at both places. Symmetric control: no separation.")


if __name__ == "__main__":
    real_lifts(5)
    real_lifts(7)
    real_lifts(8)
    alternating_checks()
    field_test()
    assert inertia_series(5) == [60, 60]
    assert inertia_series(4) == [24, 12, 4, 1, 1]
    print("Inertia series:", inertia_series(5), "control:", inertia_series(4))
