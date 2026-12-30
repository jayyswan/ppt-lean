# actions90.py (session 90): the other primitive actions of PSL(2,8) (degrees 28, 36) in terms of the 9 points.
# Checks: (a) the orbit of an unordered pair has size 36, stabiliser D_14, which meets the point stabiliser
# (Borel, order 56) in C_7 of index 2 in D_14: so K is contained in a quadratic extension of the pair field F36;
# (b) the triple partition given by the C_3 inside a C_9 has orbit size 28, stabiliser of order 18 (D_18),
# transitive on the 9 points: over the 28-point field F28 the nonic becomes a D_18 (solvable) extension.
from psl28_90 import G, mul, order, ctype
pair = frozenset([0, 8])
orb = {frozenset(g[i] for i in pair) for g in G}
stab = [g for g in G if frozenset(g[i] for i in pair) == pair]
bor = [g for g in stab if g[0] == 0]
print('(a) pair orbit', len(orb), 'stabiliser order', len(stab), 'orders', sorted(set(order(g) for g in stab)),
      '; meets the point stabiliser in', len(bor), 'elements, orders', sorted(set(order(g) for g in bor)))
c9 = next(g for g in G if order(g) == 9)
c3 = mul(c9, mul(c9, c9))
parts = frozenset(frozenset([i, c3[i], c3[c3[i]]]) for i in range(9))
orb2 = {frozenset(frozenset(g[i] for i in T) for T in parts) for g in G}
st2 = [g for g in G if frozenset(frozenset(g[i] for i in T) for T in parts) == parts]
pts = {g[0] for g in st2}
print('(b) partition orbit', len(orb2), 'stabiliser order', len(st2), 'element orders', sorted(set(order(g) for g in st2)),
      'orbit of a point under the stabiliser:', len(pts))
