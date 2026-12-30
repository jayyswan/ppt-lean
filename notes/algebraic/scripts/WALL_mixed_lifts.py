"""Finite controls for Wall-Mixed-Lifts §§2–4 and Wall-gln-Internals §1."""
from itertools import permutations, product


def compose(s, t):
    return tuple(s[i] for i in t)


def generated(gens):
    one = tuple(range(len(gens[0])))
    seen, todo = {one}, [one]
    while todo:
        x = todo.pop()
        for y in gens:
            z = compose(x, y)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    return seen


def block(s, t):
    return s + tuple(i + 5 for i in t)


def mixed_group():
    a, b = (1, 2, 0, 3, 4), (1, 2, 3, 4, 0)
    swap = tuple((i + 5) % 10 for i in range(10))
    group = generated([block(a, b), swap])
    assert len(group) == 2 * 60**2
    one = tuple(range(5))
    base = [block(a, one), block(b, one), block(one, a), block(one, b)]
    centralizer = {x for x in group if all(compose(x, y) == compose(y, x) for y in base)}
    assert centralizer == {tuple(range(10))}
    print("Exchange group order", len(group), "centralizer of base", len(centralizer))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % 5, (a*f+b*h) % 5, (c*e+d*g) % 5, (c*f+d*h) % 5)


def inv(x):
    a, b, c, d = x
    return d, -b % 5, -c % 5, a


def neg(x):
    return tuple(-v % 5 for v in x)


def bar(x):
    return min(x, neg(x))


def quaternion():
    sl = {(a, b, c, d) for a, b, c, d in product(range(5), repeat=4)
          if (a*d-b*c) % 5 == 1}
    one = (1, 0, 0, 1)
    psl = {bar(x) for x in sl}
    assert len(sl) == 120 and len(psl) == 60
    assert all(mul(x, inv(x)) == one for x in sl)
    assert {x for x in sl if mul(x, x) == one} == {one, neg(one)}
    invol = {x for x in psl if x != one and bar(mul(x, x)) == one}
    assert len(invol) == 15
    pairs = {(x, y) for x, y in permutations(invol, 2)
             if bar(mul(x, y)) == bar(mul(y, x))}
    klein = sorted({tuple(sorted([x, y, bar(mul(x, y))])) for x, y in pairs})
    assert len(klein) == 5 and len(pairs) == 30
    # Identify the projective group by its action on the five Klein four groups.
    def action(s):
        return tuple(klein.index(tuple(sorted(bar(mul(mul(s, x), inv(s))) for x in triple)))
                     for triple in klein)
    perms = {action(s) for s in psl}
    assert len(perms) == 60
    assert all(sum(i > j for k, i in enumerate(p) for j in p[k+1:]) % 2 == 0
               for p in perms)
    counts = {1: 0, 3: 0}
    for x, y in pairs:
        for tau, sigma in product((x, neg(x)), (y, neg(y))):
            assert mul(tau, tau) == mul(sigma, sigma) == neg(one)
            lhs = mul(mul(sigma, tau), inv(sigma))
            counts[1] += lhs == tau
            counts[3] += lhs == mul(mul(tau, tau), tau)
    assert counts == {1: 0, 3: 120}
    print("Klein groups", len(klein), "ordered bases", len(pairs),
          "tame relations satisfied by lifts for q mod 4", counts)


def count_and_lines():
    h, a = 12, 60
    assert a**(h-8) > 2*(h-1)*2**(h+1)
    assert a*(h-1) > 2*h  # persists for larger h
    print("Surface bound at h=12", a**(h-8), ">", 2*(h-1)*2**(h+1))
    # Quotient by constants by subtracting coordinate zero.
    for ell in (2, 3, 7):
        for n in (2, 3, 4, 5):
            lines = {tuple(sorted(tuple((r*((i == j)-(i == 0))) % ell for j in range(1, n))
                                  for r in range(1, ell))) for i in range(n)}
            assert len(lines) == (1 if n == 2 else n)
    print("Peripheral lines for n=2,3,4,5 over F_2, F_3, F_7: 1,3,4,5")


if __name__ == "__main__":
    mixed_group()
    quaternion()
    count_and_lines()
