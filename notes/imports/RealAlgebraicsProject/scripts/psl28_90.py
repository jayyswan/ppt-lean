# psl28_90.py (session 90): PSL(2,8) on the 9 points of P^1(F_8); real one-parameter families.
# Usage: python3 psl28_90.py [kmax]
#  - builds PSL(2,8) = SL(2,8) as permutations of P^1(F_8), checks order 504, classes by cycle type;
#  - enumerates real branch data with all branch points real and a totally real interval:
#    h_0 = h_k = 1, h_1..h_{k-1} in {1} u involutions, g_i = h_{i-1} h_i != 1, <g_i> = G;
#    reports root-curve genus g_C (sum of indices = 16 + 2 g_C), Galois-closure genus,
#    unordered cycle-type data and real-point counts fix(h_i) on the k intervals.
import sys, itertools
from collections import Counter

# F_8 = F_2[w]/(w^3 + w + 1), elements 0..7 as bit vectors
def fmul(a, b):
    r = 0
    for i in range(3):
        if (b >> i) & 1:
            r ^= a << i
    for i in (4, 3):
        if (r >> i) & 1:
            r ^= 0b1011 << (i - 3)
    return r
def finv(a):
    for b in range(1, 8):
        if fmul(a, b) == 1:
            return b
    raise ZeroDivisionError
INF = 8
PTS = list(range(9))          # 0..7 = F_8, 8 = infinity
def mob(m, x):
    a, b, c, d = m
    if x == INF:
        return INF if c == 0 else fmul(a, finv(c))
    num = fmul(a, x) ^ b
    den = fmul(c, x) ^ d
    if den == 0:
        return INF
    return fmul(num, finv(den))
G = set()
for a, b, c, d in itertools.product(range(8), repeat=4):
    if fmul(a, d) ^ fmul(b, c) == 1:
        G.add(tuple(mob((a, b, c, d), x) for x in PTS))
G = sorted(G)
assert len(G) == 504, len(G)
ID = tuple(range(9))
def mul(p, q):            # apply q first, then p  (composition p∘q)
    return tuple(p[q[i]] for i in range(9))
def inv(p):
    r = [0] * 9
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)
def ctype(p):
    seen, t = set(), []
    for i in range(9):
        if i in seen: continue
        l, j = 0, i
        while j not in seen:
            seen.add(j); j = p[j]; l += 1
        t.append(l)
    return tuple(sorted(t, reverse=True))
def order(p):
    from math import lcm
    o = 1
    for l in ctype(p): o = lcm(o, l)
    return o
def ind(p):
    return 9 - len(ctype(p))
Gset = set(G)
def gen_order(gens):
    # closure (504 is small)
    S = {ID}; frontier = [ID]
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in S:
                    S.add(y); nf.append(y)
        frontier = nf
    return len(S)

if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    print('classes by cycle type:', dict(Counter(ctype(p) for p in G)))
    INV = [p for p in G if order(p) == 2]
    print('involutions:', len(INV), 'type', ctype(INV[0]))
    H = [ID] + INV
    for k in range(3, kmax + 1):
        found = Counter(); ex = {}
        cnt = 0
        for hs in itertools.product(H, repeat=k - 1):
            h = (ID,) + hs + (ID,)
            g = [mul(h[i - 1], h[i]) for i in range(1, k + 1)]
            if any(x == ID for x in g):
                continue
            s = sum(ind(x) for x in g)
            gc2 = s - 16
            if gc2 < 0 or gc2 % 2: continue
            gC = gc2 // 2
            if gC > 2: continue
            if gen_order(list(hs)) != 504: continue
            from fractions import Fraction as Fr
            chi = Fr(504) * (-2 + sum(1 - Fr(1, order(x)) for x in g))
            gX = int(chi / 2 + 1)
            key = (gC, gX, tuple(sorted(order(x) for x in g)))
            found[key] += 1
            if key not in ex:
                ex[key] = ([order(x) for x in g], [9 - 2 * (ctype(x).count(2)) if x != ID else 9 for x in h[:-1]])
            cnt += 1
        print('k = %d real branch points: %d tuples with a totally real interval and genus <= 2' % (k, cnt))
        for key in sorted(found):
            print('   g_C = %d, Galois-closure genus %d, orders %s: %d tuples; e.g. orders in order %s, real points per interval %s'
                  % (key[0], key[1], key[2], found[key], ex[key][0], ex[key][1]))
