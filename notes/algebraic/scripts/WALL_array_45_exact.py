"""Exact check of a 5x4 array of square sums over Qbar(z) (w = z^2).

Columns T_1 = 0, T_k = t_k w + 1/(t_k w) + c with t = 1, omega^2, omega and c = 2 sqrt3 - 2.
Rows Z = 4 - 2 sqrt3, -2 sqrt3, 2 - (t_j w + 1/(t_j w)).
Every Z_i + T_j is checked to be a nonzero square in Qbar(z) by exhibiting its root.
"""
import sympy as sp
z = sp.symbols('z')
w = z**2
om = sp.Rational(-1, 2) + sp.sqrt(3)*sp.I/2
s3 = sp.sqrt(3)
c = 2*s3 - 2
ts = [1, om**2, om]
T = [sp.Integer(0)] + [t*w + 1/(t*w) + c for t in ts]
Z = [4 - 2*s3, -2*s3] + [2 - (t*w + 1/(t*w)) for t in ts]

def is_square(e):
    e = sp.together(sp.expand(e))
    num, den = sp.fraction(e)
    num = sp.Poly(sp.expand(num), z, extension=[sp.I, s3])
    den = sp.Poly(sp.expand(den), z, extension=[sp.I, s3])
    if num.is_zero: return False, 'zero'
    ok = True
    for p in (num, den):
        lc, fac = p.factor_list()
        if any(m % 2 for _, m in fac): ok = False
    return ok, sp.factor(e, extension=[sp.I, s3])

allok = True
for i, Zi in enumerate(Z):
    for j, Tj in enumerate(T):
        ok, f = is_square(Zi + Tj)
        allok &= ok
        print(i, j, ok, f)
print('rows distinct:', len(set(sp.simplify(x) for x in Z)) == 5, ' columns distinct:', len(set(sp.simplify(x) for x in T)) == 4)
print('T3/T2 nonconstant:', sp.simplify(sp.diff(sp.simplify(T[2]/T[1]), z)) != 0)
print('ALL SQUARES:', allok)
