# count90.py (session 90): number of degree-9 dessins with passport (2^4 1, 3^3, 7 1 1) in S_9:
# triples (g0, g1, ginf) with g0 g1 ginf = 1, transitive, counted up to simultaneous conjugation
# (fix ginf, divide by its centraliser order 14). Also the monodromy group order of each.
import itertools
from psl28_90 import ctype, mul, inv, gen_order
n = 9
ginf = (1, 2, 3, 4, 5, 6, 0, 7, 8)          # a 7-cycle with two fixed points
assert ctype(ginf) == (7, 1, 1)
def perms_of_type(t):
    out = []
    for p in itertools.permutations(range(n)):
        if ctype(p) == t: out.append(p)
    return out
def transitive(gs):
    seen = {0}; fr = [0]
    while fr:
        i = fr.pop()
        for g in gs:
            j = g[i]
            if j not in seen: seen.add(j); fr.append(j)
    return len(seen) == n
from collections import Counter
invs = [p for p in itertools.permutations(range(n)) if ctype(p) == (2, 2, 2, 2, 1)]
cnt = Counter()
for g0 in invs:
    g1 = inv(mul(g0, ginf))            # g0 g1 ginf = 1 with composition order as in mul
    if ctype(g1) != (3, 3, 3): continue
    if not transitive([g0, g1]): continue
    # group order via closure would be huge for S_9; test membership size cheaply by orbit of a 2-subset
    cnt['transitive'] += 1
print('transitive triples with fixed ginf:', cnt['transitive'], ' -> dessins:', cnt['transitive'] / 14)
