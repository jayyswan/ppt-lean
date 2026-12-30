#!/usr/bin/env python3
"""Session 77: conics through a point x of the (2,3) Fano 3-fold T_Q of lines in
Y = {p1 = Q4 = 0} through a point Q (split model F_p^9); exact count by Singular.

Lines Q + k v in Y (Q4 = 6 p4 - p2^2), gauge Tr(Q v) = 0:
  linear  Tr(Q^3 v) = 0
  quadric 18 Tr(Q^2 v^2) - P2 Tr(v^2) = 0
  cubic   Tr(Q v^3) = 0
  quartic Q4(v) = 6 Tr v^4 - (Tr v^2)^2 = 0
T_Q = {quadric, cubic} in P^5 = P{v : Tr v = Tr Qv = Tr Q^3 v = 0}.
Mode 'TQ': conics in T_Q through an F_p-point x of T_Q (x found on a random plane).
Mode 'gen': the same for a random (2,3) complete intersection in P^5 (control).
Prints vdim before and after saturating by the 3x3 minors of [x,u,w] (degenerate conics).
Usage: python3 conic77.py <TQ|gen> <seed> [p]
"""
import sys, random, subprocess
import sympy
mode = sys.argv[1]; seed = int(sys.argv[2]); p = int(sys.argv[3]) if len(sys.argv) > 3 else 32003
rng = random.Random(seed)
n = 9
Y = sympy.symbols('y1:7')

def kernel(rows, m):
    A = [r[:] for r in rows]; piv = []; r = 0
    for c in range(m):
        k = next((i for i in range(r, len(A)) if A[i][c] % p), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]; inv = pow(A[r][c], p - 2, p)
        A[r] = [a * inv % p for a in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] % p:
                f = A[i][c]; A[i] = [(a - f * b) % p for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
    free = [c for c in range(m) if c not in piv]; basis = []
    for f in free:
        v = [0] * m; v[f] = 1
        for i, c in enumerate(piv): v[c] = (-A[i][f]) % p
        basis.append(v)
    return basis

def roots_mod_p(poly, var):
    P = sympy.Poly(poly, var, modulus=p)
    if P.is_zero: return None
    return [int(-f.all_coeffs()[1]) % p for f, e in P.factor_list()[1] if f.degree() == 1]

def find_Q():
    t = sympy.symbols('t')
    while True:
        q = [rng.randrange(p) for _ in range(n - 2)]
        S = sum(q) % p
        z = [sympy.Integer(a) for a in q] + [t, -S - t]
        expr = sympy.expand(6 * sum(a**4 for a in z) - sum(a**2 for a in z)**2)
        rts = roots_mod_p(expr, t)
        if rts:
            Q = q + [rts[0], (-S - rts[0]) % p]
            p2 = sum(a * a for a in Q) % p; p4 = sum(a**4 for a in Q) % p
            assert sum(Q) % p == 0 and (6 * p4 - p2 * p2) % p == 0
            return Q

def forms():
    if mode == 'TQ':
        Q = find_Q(); P2 = sum(a * a for a in Q) % p
        B = kernel([[1] * n, Q[:], [pow(a, 3, p) for a in Q]], n); assert len(B) == 6
        v = [sum(B[i][j] * Y[i] for i in range(6)) for j in range(n)]
        F2 = sympy.expand(sum(18 * Q[j]**2 * v[j]**2 for j in range(n)) - P2 * sum(a**2 for a in v))
        F3 = sympy.expand(sum(Q[j] * v[j]**3 for j in range(n)))
        F4 = sympy.expand(6 * sum(a**4 for a in v) - sum(a**2 for a in v)**2)
        info = {'Q': Q}
    else:
        r2 = random.Random(seed + 99)
        F2 = sum(r2.randrange(p) * Y[i] * Y[j] for i in range(6) for j in range(i, 6))
        F3 = sum(r2.randrange(p) * Y[i] * Y[j] * Y[k] for i in range(6) for j in range(i, 6) for k in range(j, 6))
        F4 = None; info = {}
    return [sympy.Poly(F, *Y, modulus=p) for F in (F2, F3)] + ([sympy.Poly(F4, *Y, modulus=p)] if F4 is not None else []), info

def find_x(F2, F3):
    a, b = sympy.symbols('a b')
    for _ in range(200):
        P0, P1, P2_ = [[rng.randrange(p) for _ in range(6)] for _ in range(3)]
        pt = [P0[i] + a * P1[i] + b * P2_[i] for i in range(6)]
        f2 = sympy.expand(F2.as_expr().subs(dict(zip(Y, pt)), simultaneous=True))
        f3 = sympy.expand(F3.as_expr().subs(dict(zip(Y, pt)), simultaneous=True))
        R = sympy.resultant(f2, f3, b)
        for ra in roots_mod_p(R, a) or []:
            g = sympy.gcd(sympy.Poly(f2.subs(a, ra), b, modulus=p), sympy.Poly(f3.subs(a, ra), b, modulus=p))
            for rb in roots_mod_p(g.as_expr(), b) or []:
                x = [(P0[i] + ra * P1[i] + rb * P2_[i]) % p for i in range(6)]
                if F2.eval(dict(zip(Y, x))) % p == 0 and F3.eval(dict(zip(Y, x))) % p == 0:
                    return x
    raise RuntimeError('no point')

def sing_poly(P):
    return '+'.join('%d*%s' % (int(c) % p, '*'.join('y(%d)^%d' % (i + 1, e) for i, e in enumerate(m) if e) or '1')
                    for m, c in P.terms())

def main():
    Fs, info = forms()
    F2, F3 = Fs[0], Fs[1]
    x = find_x(F2, F3)
    i0 = next(i for i in range(6) if x[i])
    lu = [rng.randrange(p) for _ in range(6)]
    lines = ['LIB "elim.lib";', 'ring R0 = %d, (y(1..6)), dp;' % p,
             'poly F2 = %s;' % sing_poly(F2), 'poly F3 = %s;' % sing_poly(F3)]
    if len(Fs) > 2: lines.append('poly F4 = %s;' % sing_poly(Fs[2]))
    lines += ['ring R = %d, (u(1..6), w(1..6), t), dp;' % p,
              'map phi = R0, ' + ', '.join('%d + t*u(%d) + t^2*w(%d)' % (x[i], i + 1, i + 1) for i in range(6)) + ';',
              'poly G2 = phi(F2); poly G3 = phi(F3);',
              'matrix C2 = coeffs(G2, t); matrix C3 = coeffs(G3, t);',
              'ideal I = u(%d), %s - 1;' % (i0 + 1, '+'.join('%d*u(%d)' % (lu[i], i + 1) for i in range(6))),
              'int k; for (k = 2; k <= nrows(C2); k++) { I = I, C2[k,1]; }',
              'for (k = 2; k <= nrows(C3); k++) { I = I, C3[k,1]; }',
              'I = I, t;',
              'ideal J = std(I); print("dim, vdim before saturation:"); dim(J); vdim(J);',
              'matrix M[3][6] = ' + ', '.join(str(a) for a in x) + ', ' + ', '.join('u(%d)' % (i + 1) for i in range(6)) + ', ' +
              ', '.join('w(%d)' % (i + 1) for i in range(6)) + ';',
              'ideal mi = minor(M, 3);',
              'def Sx = sat(J, mi); ideal Js; if (typeof(Sx) == "list") { Js = Sx[1]; } else { Js = Sx; } Js = std(Js); print("dim, vdim after saturation:"); dim(Js); vdim(Js);']
    lines += [
              'ideal L = finduni(Js);',
              'poly e = L[12]; print("eliminant degree (w(6)):"); deg(e);',
              'list fa = factorize(e); int kk; intvec dg; for (kk = 2; kk <= size(fa[1]); kk++) { dg[kk-1] = deg(fa[1][kk]); }',
              'print("factor degrees:"); dg; print("multiplicities:"); fa[2];',
              ]
    if len(Fs) > 2:
        lines += ['poly G4 = phi(F4); matrix C4 = coeffs(G4, t);',
                  'print("degree of Q4 along a conic:"); nrows(C4) - 1;']
    lines.append('quit;')
    fn = '/tmp/conic77_%s_%d.sing' % (mode, seed)
    open(fn, 'w').write('\n'.join(lines) + '\n')
    print(info, 'x =', x)
    out = subprocess.run(['Singular', '-q', fn], capture_output=True, text=True, timeout=3000).stdout
    print(out)

main()
