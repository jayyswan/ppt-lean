# count96.py (session 96, S96.4): root curves of engine pencils along degree-m curves in the dial space.
# For each engine: genus g'(m) of the generic root curve, dimension of the family of root curves
# (dial polynomials of degree <= m in t, modulo PGL2 on t and the engine's own scaling), and the
# expected dimension of root curves admitting a degree-k map onto a FIXED curve C of genus g
# (Hurwitz codimension g' - 1 + k(2g - 2) in M_{g'}; heuristic: root curves are special in moduli).
# Only x-degree m >= 9 matters (S96.3: m <= 8 already gives C a P-pencil of degree <= 8).
from math import gcd

def pick_interior(area2, boundary):          # Pick: I = A - B/2 + 1, area given doubled
    return (area2 - boundary) // 2 + 1

def t1(d, m):        # x^d = sum_{i<=4} a_i(t) x^i, polygon (0,0),(d,0),(4,m),(0,m)
    g = pick_interior(m * (d + 4), d + m + 4 + gcd(d - 4, m))
    return g, 5 * m + 1          # 5(m+1) coefficients - 3 (PGL2) - 1 (x-scaling)

def t1proj(d, m):    # c(t) x^d = quartic in x, all six coefficients of degree m: smooth (d, m) curve
    return (d - 1) * (m - 1), 6 * (m + 1) - 1 - 3

def fact2(d, m):     # x^d + a(t) x + b(t), polygon (0,0),(d,0),(1,m),(0,m)
    g = pick_interior(m * (d + 1), d + m + 1 + gcd(d - 1, m))
    return g, 2 * (m + 1) - 3 - 1

def engS(d, m):      # Engine S (p, q), d = 2p: five linear dials, smooth (2p, m) curve on P1 x P1
    return (d - 1) * (m - 1), 5 * (m + 1) - 1 - 3

engines = [('T1', t1), ('T1 projective', t1proj), ('fact 2', fact2), ('Engine S', engS)]
print('check T1 d = 10 against mb96.gp (m = 1..7):', [t1(10, m)[0] for m in range(1, 8)])
for d in (10, 12, 18):
    print('\n== degree d = %d ==' % d)
    for name, fn in engines:
        if name == 'Engine S' and d % 2: continue
        rows = []
        worst = None
        for m in range(9, 61):
            gp, dim = fn(d, m)
            for g in (2, 6):
                for k in range(1, 200):
                    R = 2 * gp - 2 - k * (2 * g - 2)
                    if R < 0: break
                    if k == 1 and gp != g: continue     # birational: same genus (smooth models)
                    E = dim - (gp - 1 + k * (2 * g - 2))
                    if worst is None or E > worst[0]: worst = (E, m, g, k)
            if m in (9, 10, 20, 40): rows.append('m=%d: g\'=%d, dim=%d' % (m, gp, dim))
        print('  %-14s %s' % (name, '; '.join(rows)))
        print('  %-14s largest expected dimension over m in [9, 60], g in {2, 6}, all k: %s' % ('', worst))
