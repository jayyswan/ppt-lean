# shear91.py: are shears (hence all P-linear maps) reachable from scale_x, scale_y with P factors and
# rotation by 45 degrees (an integer number of degrees)?  S(a) := R45 diag(a, 1/a) R45^{-1}
# = (1/2)[[a + 1/a, a - 1/a], [a - 1/a, a + 1/a]], entries in P for a in P.
# Solve D(x1, x2) S(a) D(y1, y2) S(b) = [[1, t], [0, 1]]: three equations, t read off.
import sympy as sp
a, b, x1, x2, y1, y2 = sp.symbols('a b x1 x2 y1 y2', nonzero=True)
S = lambda c: sp.Matrix([[c + 1/c, c - 1/c], [c - 1/c, c + 1/c]]) / 2
M = sp.diag(x1, x2) * S(a) * sp.diag(y1, y2) * S(b)
for unknowns in ([x1, x2, y1], [x1, x2, y2], [x1, y1, y2], [x2, y1, y2]):
    sol = sp.solve([M[0, 0] - 1, M[1, 0], M[1, 1] - 1], unknowns, dict=True)
    if sol:
        print('solved for', unknowns, ':', len(sol), 'branch(es)')
        for s in sol:
            s = {k: sp.factor(v) for k, v in s.items()}
            print('  ', s)
            tt = sp.factor(M[0, 1].subs(s))
            print('   shear t =', tt)
        break

# explicit check: target shear t = -1/2 with b = 2: solve 4A^2 + (15t - 17)A + 4 = 0, a = sqrt(A)
tval = sp.Rational(-1, 2); bb = 2
A = sp.symbols('A')
roots = [r for r in sp.solve(4*A**2 + (15*tval - 17)*A + 4, A) if r.is_positive]
aa = sp.sqrt(roots[0]); y2v = 1
s = {x1: -bb*(aa-1)*(aa+1)/(aa*y2v*(bb-1)*(bb+1)), x2: aa*(bb**2+1)/(bb*y2v*(aa**2+1)),
     y1: -y2v*(aa**2+1)*(bb-1)*(bb+1)/((aa-1)*(aa+1)*(bb**2+1)), y2: y2v}
Mn = sp.simplify((sp.diag(s[x1], s[x2]) * S(aa) * sp.diag(s[y1], s[y2]) * S(sp.Integer(bb))))
print('a =', aa, '; word gives', Mn)
