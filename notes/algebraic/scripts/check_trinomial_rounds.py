#!/usr/bin/env python3
"""Exact verification of the computational core of the MO-214693 disproof.

Source document: notes/imports/codex-2026-12/workspaces/2026-12-12_cont/outputs/trinomial-rounds.md
("An explicit separation", Sections 9-10 and the degree computation of Section 10).

What this verifies (all exact integer / polynomial arithmetic, no floats):

  1. f = X^27 + 2X^9 - 1 is irreducible over Q (so alpha = the unique real root has degree 27),
     and has a unique real root in (0,1).
  2. 1 + alpha is not a cube in Q(alpha): N(1+alpha) = -f(-1) = 4 is not a rational cube.
     Hence X^3 - (1+alpha) is irreducible over Q(alpha) (Capelli, prime degree 3), so
     beta = (1+alpha)^(1/3) has degree 81, with minimal polynomial
        fb = (X^3-1)^27 + 2(X^3-1)^9 - 1 = f(X^3 - 1),
     which has 28 nonzero terms (in particular is NOT a trinomial).
  3. Over Q_3: fb mod 3 is the 27th power of a single irreducible cubic, i.e. all 81 roots
     lie in one residue class over the unramified cubic D = Q_3(theta), theta = alpha^9,
     theta^3 + 2 theta - 1 = 0 (which is irreducible mod 3, so D/Q_3 is unramified of degree 3).
     Consistent with the paper's local degree 3 * 27 = 81.
  4. The Section 9 congruence computation in Z[theta]/(theta^3+2theta-1) modulo 9:
        theta^26 = 1 + 6 theta,   (1+theta)^26 = 7 + 6 theta + 3 theta^2   (mod 9),
     and the resulting additive characters l(a) = (a^26 - 1)/3 mod 3:
        l(theta) = 2 theta,   l(1+theta) = 2 + 2 theta + theta^2,
     the second not lying in span_F3{1, theta}: the two cubic characters are independent
     modulo the constants (as the paper asserts).
  5. Section 10's group-theoretic claim in W = (C_3)^9 rtimes C_9: with s the shift and
     a a rotation of order 3 in one block, s^3 and (a s)^3 do NOT commute; and (a s)^9 = the
     sum of all nine blocks (nontrivial). So the claimed obstruction really exists in W.

What this does NOT verify: the local wild-inertia bound for an arbitrary trinomial over Q_p
(Sections 1-5), the Frobenius/Kummer injectivity step (Sections 7-8), or the assertion that the
image of R on the 81 roots is all of W (Section 10, first half). Those remain [proof-review].

Run:  py notes/algebraic/scripts/check_trinomial_rounds.py
"""

import itertools

import sympy as sp
from sympy import Poly, factor_list, symbols

x = symbols('x')


def hdr(t):
    print()
    print('=' * 72)
    print(t)
    print('=' * 72)


# ---------------------------------------------------------------- 1. degree 27
hdr('1. alpha: f = X^27 + 2X^9 - 1, degree 27, unique real root')
f = x**27 + 2*x**9 - 1
print('f(0) =', f.subs(x, 0), '   f(1) =', f.subs(x, 1))
fl = factor_list(f)
print('factor_list(f) degrees:', [sp.degree(g, x) for g, m in fl[1]],
      ' multiplicities:', [m for g, m in fl[1]])
print('irreducible over Q:', len(fl[1]) == 1 and fl[1][0][1] == 1)
# f' = 9 x^8 (3 x^18 + 2) >= 0, and f(0) = -1 < 0 < f(1) = 2: exactly one real root, in (0,1).
fp = sp.expand(sp.diff(f, x))
print("f' =", sp.factor(fp), "  (>= 0 on R, >0 off 0)")

# ---------------------------------------------------------------- 2. degree 81
hdr('2. beta: 1+alpha not a cube, [Q(beta):Q] = 81')
N = -f.subs(x, -1)          # N_{Q(alpha)/Q}(1 + alpha) = prod (1+alpha_i) = -f(-1)
print('f(-1) =', f.subs(x, -1), '  N(1+alpha) =', N)
r = sp.integer_nthroot(int(N), 3)
print('is N a rational cube?', r[1])
fb = sp.expand((x**3 - 1)**27 + 2*(x**3 - 1)**9 - 1)
print('fb = f(X^3-1):', sp.expand(f.subs(x, x**3 - 1) - fb) == 0)
print('deg fb =', sp.degree(fb, x), '  nonzero terms =', len(Poly(fb, x).terms()))
print('=> [Q(beta):Q] = 27*3 = 81 and minpoly(beta) = fb, irreducible (Capelli, p = 3).')

# ---------------------------------------------------------------- 3. local at 3
hdr('3. fb mod 3: one residue class over the unramified cubic D = Q_3(theta)')
g = x**3 + 2*x - 1
print('g(0),g(1),g(2) mod 3 =', [int(g.subs(x, a)) % 3 for a in range(3)], '  => irreducible mod 3')
fl3 = factor_list(fb, modulus=3)
degs = [(sp.degree(h, x), m) for h, m in fl3[1]]
print('fb mod 3 factors (degree, multiplicity):', degs)
print('total degree:', sum(d * m for d, m in degs))

# ---------------------------------------------------------------- 4. mod 9
hdr('4. Section 9: characters l(a) = (a^26-1)/3 mod 3 in Z[theta]/(theta^3+2theta-1, 9)')

def mul9(a, b):
    """multiply in (Z/9)[theta]/(theta^3 + 2 theta - 1); a, b are length-3 coefficient lists."""
    prod = [0] * 5
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            prod[i + j] = (prod[i + j] + ai * bj) % 9
    p3, p4 = prod[3], prod[4]
    c0 = (prod[0] + p3) % 9                  # theta^3 = 1 - 2 theta
    c1 = (prod[1] + p4 - 2 * p3) % 9          # theta^4 = theta - 2 theta^2
    c2 = (prod[2] - 2 * p4) % 9
    return [c0, c1, c2]


def pow9(a, n):
    r, base = [1, 0, 0], list(a)
    while n:
        if n & 1:
            r = mul9(r, base)
        base = mul9(base, base)
        n >>= 1
    return r


def lchar(a):
    p = pow9(a, 26)
    diff = [(p[i] - [1, 0, 0][i]) % 9 for i in range(3)]
    assert all(v % 3 == 0 for v in diff), diff
    return [(v // 3) % 3 for v in diff], p


theta = [0, 1, 0]
one_plus = [1, 1, 0]
pt, pt1 = pow9(theta, 26), pow9(one_plus, 26)
print('theta^26 mod 9        =', pt, '   paper: [1, 6, 0]')
print('(1+theta)^26 mod 9    =', pt1, '   paper: [7, 6, 3]')
lt, _ = lchar(theta)
lt1, _ = lchar(one_plus)
print('l(theta)     =', lt, '   paper: [0, 2, 0] = 2 theta')
print('l(1+theta)   =', lt1, '   paper: [2, 2, 1] = 2 + 2 theta + theta^2')
print('theta^2 coefficient of l(1+theta) =', lt1[2], '-> independent modulo F_3:',
      lt1[2] != 0)

# ---------------------------------------------------------------- 5. group W
hdr('5. Section 10: s^3 and (a s)^3 do not commute in W = C_3^9 rtimes C_9')
n = 9


def mul(p, q):
    v, k = p
    w, l = q
    sw = [w[(i - k) % n] for i in range(n)]
    return (tuple((v[i] + sw[i]) % 3 for i in range(n)), (k + l) % 9)


e = ((0,) * n, 0)
s = ((0,) * n, 1)             # shift generator of C_9
a = ((1,) + (0,) * (n - 1), 0)  # rotation of order 3 in one block
s3 = e
for _ in range(3):
    s3 = mul(s3, s)
as3 = e
for _ in range(3):
    as3 = mul(as3, mul(a, s))
print('s^3        =', s3)
print('(a s)^3    =', as3)
print('commute?   ', mul(s3, as3) == mul(as3, s3))
print('order s^3 = 3:', mul(s3, mul(s3, s3)) == e)
p = e
for _ in range(9):
    p = mul(p, mul(a, s))
print('(a s)^9    =', p, '(nontrivial: all nine blocks)')
