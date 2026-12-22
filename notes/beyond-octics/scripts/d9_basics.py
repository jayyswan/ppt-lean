"""D9 over P, session 1 checks (notes/beyond-octics/D9-session-1.md).

(A) [exact] Real-root counts allowed by the primitive groups of degree 9: complex
    conjugation is an involution (or 1) of the Galois group, and the number of real roots
    is its number of fixed points.  PSL(2,8) and PGammaL(2,8) on P^1(F_8), A9, S9.
(B) [exact] The D_K (cubic Bezier x y = x^3) normal form: a monic nonic is
    x(t)^3 - R(t) with x monic cubic, deg R <= 3, iff (after translating to e1 = 0)
    Q4 := e4 - e2^2/3 = 0 and Q5 := e5 - 2 e2 e3/3 = 0.  Printed in power sums.
(C) [numerical] X_K = {p1 = Q4 = Q5 = 0} has real points with 9 distinct real coordinates
    (totally real case), so D_K can be decisive for r = 9.
Run: python3 -I notes/beyond-octics/scripts/d9_basics.py
"""
import itertools, random
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# ---------- (A) ----------
# F_8 = F_2[a]/(a^3+a+1); elements as ints 0..7 (bit i = coeff of a^i)
def mul(x, y):
    r = 0
    for i in range(3):
        if (y >> i) & 1:
            r ^= x << i
    for d in (4, 3):
        if r >> d & 1:
            r ^= 0b1011 << (d - 3)
    return r
inv = {x: next(y for y in range(1, 8) if mul(x, y) == 1) for x in range(1, 8)}
INF = 8
def mobius(a, b, c, d):
    def f(z):
        if z == INF:
            return INF if c == 0 else mul(a, inv[c])
        num = mul(a, z) ^ b; den = mul(c, z) ^ d
        return INF if den == 0 else mul(num, inv[den])
    return Permutation([f(z) for z in range(9)])
gens = [mobius(1, 1, 0, 1), mobius(2, 0, 0, 1), mobius(0, 1, 1, 0)]
psl = PermutationGroup(gens)
frob = Permutation([mul(z, z) if z != INF else INF for z in range(9)])
pgl = PermutationGroup(gens + [frob])
def fixcounts(G):
    return sorted({9 - len(g.support()) for g in G.elements if (g**2).is_Identity})
print("(A) |PSL(2,8)| =", psl.order(), " r in", fixcounts(psl))
print("    |PGammaL(2,8)| =", pgl.order(), " r in", fixcounts(pgl))
print("    A9: r in [1, 5, 9] (involutions = 2 or 4 disjoint transpositions);"
      " S9: r in [1, 3, 5, 7, 9]")

# ---------- (B) ----------
t, b, c = sp.symbols('t b c')
R = sp.symbols('r0:4')
chi = sp.expand((t**3 + b*t + c)**3 - sum(R[i]*t**i for i in range(4)))
e = [sp.Integer(1)] + [(-1)**k * chi.coeff(t, 9 - k) for k in range(1, 10)]
assert e[1] == 0
Q4 = sp.simplify(e[4] - e[2]**2/3); Q5 = sp.simplify(e[5] - 2*e[2]*e[3]/3)
print("(B) on the D_K family: Q4 =", Q4, ", Q5 =", Q5)
p = sp.symbols('p1:10')
# Newton: e_k in terms of power sums with p1 = 0
E = {0: sp.Integer(1)}
for k in range(1, 6):
    E[k] = sp.expand(sum((-1)**(i - 1) * E[k - i] * p[i - 1] for i in range(1, k + 1)) / k)
sub = {p[0]: 0}
Q4p = sp.expand((E[4] - E[2]**2/3).subs(sub)); Q5p = sp.expand((E[5] - 2*E[2]*E[3]/3).subs(sub))
print("    in power sums (p1 = 0): Q4 =", Q4p, ",  Q5 =", Q5p)

# ---------- (C) ----------
import numpy as np
from scipy.optimize import least_squares, minimize
def F(y):
    P = [np.sum(y**k) for k in range(1, 6)]
    return [P[0], P[3] - P[1]**2/6, P[4] - 5/18*P[1]*P[2], P[1] - 1]
rng = np.random.default_rng(0); hits = []
for i in range(2000):
    r = least_squares(F, rng.normal(size=9), xtol=1e-15, ftol=1e-15, gtol=1e-15)
    if max(abs(np.array(F(r.x)))) < 1e-12:
        g = min(abs(a - b2) for a, b2 in itertools.combinations(r.x, 2))
        if g > 1e-3:
            hits.append((g, r.x))
hits.sort(key=lambda h: -h[0])
print("(C) totally real points on X_K (p2 = 1) with distinct coordinates:", len(hits), "of 2000 starts")
print("    widest-gap example:", np.round(hits[0][1], 6), " min gap", round(hits[0][0], 4))
f = lambda y: np.sum(y**4)/np.sum(y**2)**2
cons = {'type': 'eq', 'fun': lambda y: np.sum(y)}
print("    min of p4/p2^2 on {p1 = 0} (r = 9):",
      round(min(minimize(f, rng.normal(size=9), constraints=cons).fun for _ in range(50)), 6), "< 1/6")
