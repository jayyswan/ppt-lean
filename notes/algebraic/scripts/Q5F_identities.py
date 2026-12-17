"""Exact checks for Q5F-fano-scheme.md §2: on trace-zero z,
Q5 = 18 p5 - 5 p2 p3 = 30 (3 e5 - 2 e2 e3) and Q4 = 6 p4 - p2^2 = 8 (e2^2 - 3 e4);
both vanish identically on block vectors a 1_{B1} + b 1_{B2} + c 1_{B3}, a + b + c = 0."""
import random, itertools
from fractions import Fraction as Fr
from sympy import symbols, expand, Poly
def esym(z, k): return sum(Fr(1) * __import__("math").prod(c) for c in itertools.combinations(z, k))
random.seed(1)
for trial in range(5):
    z = [Fr(random.randint(-20, 20)) for _ in range(8)]; z.append(-sum(z))
    p = {k: sum(t ** k for t in z) for k in range(1, 6)}
    e = {k: esym(z, k) for k in range(1, 6)}
    assert 18 * p[5] - 5 * p[2] * p[3] == 30 * (3 * e[5] - 2 * e[2] * e[3])
    assert 6 * p[4] - p[2] ** 2 == 8 * (e[2] ** 2 - 3 * e[4])
a, b = symbols("a b"); c = -a - b
z = [a] * 3 + [b] * 3 + [c] * 3
p = {k: sum(t ** k for t in z) for k in range(1, 6)}
assert expand(18 * p[5] - 5 * p[2] * p[3]) == 0 and expand(6 * p[4] - p[2] ** 2) == 0
print("identities ok on 5 random trace-zero vectors; Q4, Q5 vanish identically on the block line")
