"""Permutations of 0..n-1 as sequences p with p[i] the image of i.  Products apply right to left."""
from collections import Counter
from math import factorial, lcm


def compose(p, q):
    """(p q)(i) = p(q(i))."""
    return tuple(p[i] for i in q)


def inverse(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def cycles(p):
    """The cycles of p, fixed points included, each starting at its smallest point."""
    seen, out = [False] * len(p), []
    for i in range(len(p)):
        if not seen[i]:
            c, j = [], i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = int(p[j])
            out.append(c)
    return out


def cycle_type(p):
    """Cycle lengths in INCREASING order, fixed points included.  Sort again for other conventions."""
    return tuple(sorted(map(len, cycles(p))))


def order(p):
    return lcm(*map(len, cycles(p)))


def power(p, k):
    """p^k for any integer k."""
    out = [0] * len(p)
    for c in cycles(p):
        for i, x in enumerate(c):
            out[x] = c[(i + k) % len(c)]
    return tuple(out)


def closure(gens, identity, mul=compose):
    """The set of all products of gens: the generated group, if it is finite."""
    gens, seen, frontier = list(gens), {identity}, [identity]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


def centralizer_order(ctype):
    """Order of the centralizer in S_n of a permutation with this cycle type."""
    c = 1
    for length, mult in Counter(ctype).items():
        c *= length ** mult * factorial(mult)
    return c


class UnionFind:
    def __init__(self, n):
        self.parent = list(range(n))

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, x, y):
        self.parent[self.find(x)] = self.find(y)

    def class_sizes(self):
        """Class sizes, largest first."""
        return sorted(Counter(map(self.find, range(len(self.parent)))).values(), reverse=True)
