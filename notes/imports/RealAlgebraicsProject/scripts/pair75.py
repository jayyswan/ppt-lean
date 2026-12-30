# pair75.py -- session 75 (S75.3): over several random integer s*, along real scaling s = lam s*:
# factor degrees over Q of the cheapest pair condition {(1),(2)} (absorbed by rotation),
# and positive real roots of the single conditions (N) (quartic in lam^2) and (1) (degree n-1 in lam^2)
# against the number of negative coordinates of s*.
# Usage: python3 pair75.py <n> <seeds> [allpositive]
import sys, random
import sympy as sp
exec(open('sub75.py').read().split("\ndef main")[0])
n = int(sys.argv[1]); seeds = int(sys.argv[2]); pos = len(sys.argv) > 3
mu = sp.symbols('mu')
def q_of(coeffs):
    c = list(coeffs)
    while c and c[-1] == 0: c.pop()
    while c and c[0] == 0: c.pop(0)
    q = c[0::2]
    assert all(c[k] == 0 for k in range(1, len(c), 2))
    return sp.Poly(list(reversed(q)), mu)
for seed in range(1, seeds + 1):
    rng = random.Random(100 + seed); sv = []
    while len(sv) < n:
        v = rng.randint(1, 12) if pos else rng.randint(-12, 12)
        if v != 0 and v not in sv: sv.append(v)
    sj = [[(0, 0), (v, 0)] for v in sv]
    plus = [gadd(x, [(0, 1)]) for x in sj]; minus = [gadd(x, [(0, -1)]) for x in sj]
    Pp = gprod(plus)
    a1 = [(0, 0)]; a2 = [(0, 0)]
    for j in range(n):
        a1 = gadd(a1, gmul(plus[j], gprod([minus[k] for k in range(n) if k != j])))
        a2 = gadd(a2, gmul(gpow(plus[j], 2), gprod([gpow(minus[k], 2) for k in range(n) if k != j])))
    QN = q_of(impart(Pp)); Q1 = q_of(impart(gmul(a1, Pp)))
    Q12 = q_of(impart(gmul(gpow(gconj(a1), 2), a2)))
    fq = sorted([sp.Poly(f, mu).degree() for f, m in sp.factor_list(Q12.as_expr())[1] for _ in range(m)], reverse=True)
    neg = sum(1 for v in sv if v < 0)
    print(f'seed {seed}: #neg = {neg}, (N): deg {QN.degree()}, pos. roots {QN.count_roots(0, None)}; '
          f'(1): deg {Q1.degree()}, pos. roots {Q1.count_roots(0, None)}, real roots {Q1.count_roots()}; '
          f'{{(1),(2)}}: deg {Q12.degree()}, pos. roots {Q12.count_roots(0, None)}, factors over Q {fq}', flush=True)
