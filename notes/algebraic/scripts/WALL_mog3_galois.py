"""(M2) Galois-orbit test for Wall-MOG3-Search.md.

Cyclic G = Z/m acting by t -> zeta t.  Forms T_j in k(t^m) and one slot y_1 in k(t) give the m slots y_1(zeta^i t).
Need y_1..y_4 in k(t), pairwise not +-equal, with y_j^2 - y_1^2 in k(t^m).
Ansatz: Laurent polynomials y = sum_{e=lo}^{hi} c_e t^e.  For a random y_1 (integer coefficients), solve
   coeff_{t^e}(y^2) = coeff_{t^e}(y_1^2)   for all e with e != 0 mod m
over Qbar (Groebner basis, SymPy), count solutions up to sign, and test each for nonconstant forms
(T_j = y_j^2 - y_1^2 has a nonconstant term) and non-Mobius-constant forms (T_j/T_1 nonconstant for some j).
The number of classes of a random y_1 is the generic fibre size of y -> (non-invariant part of y^2).
Usage: python3 WALL_mog3_galois.py
"""
import random, itertools, time
import sympy as sp

t = sp.symbols('t')
random.seed(7)


def fibre(m, lo, hi, trials=2):
    n = hi - lo + 1
    cs = sp.symbols(f'c0:{n}')
    y = sum(c * t**(lo + i) for i, c in enumerate(cs))
    out = []
    for _ in range(trials):
        y1v = [random.choice([-3, -2, -1, 1, 2, 3]) for _ in range(n)]
        y1 = sum(c * t**(lo + i) for i, c in enumerate(y1v))
        D = sp.Poly(sp.expand((y**2 - y1**2) * t**(-2 * lo)), t)
        eqs = []
        for (e,), coef in zip(D.monoms(), D.coeffs()):
            if (e + 2 * lo) % m != 0:
                eqs.append(coef)
        G = sp.groebner(eqs, *cs, order='lex')
        if G.exprs == [1]:
            out.append(('empty',)); continue
        # dimension check: zero-dimensional iff each variable has a pure power leading term
        sols = sp.solve_poly_system(list(G.exprs), *cs)
        if sols is None:
            out.append(('positive-dim or unsolved',)); continue
        classes = {}
        for sol in sols:
            key = tuple(sol)
            neg = tuple(-v for v in sol)
            if neg in classes:
                continue
            classes[key] = sol
        good = []
        for sol in classes.values():
            yj = sum(v * t**(lo + i) for i, v in enumerate(sol))
            Tj = sp.expand(yj**2 - y1**2)
            good.append((sol, Tj))
        nonconst = [g for g in good if sp.simplify(g[1]) != 0 and sp.Poly(sp.expand(g[1] * t**(-2 * lo)), t).degree() > 0]
        out.append((len(classes), len(nonconst), [str(sp.factor(g[1])) for g in nonconst][:4]))
    return out


if __name__ == '__main__':
    t0 = time.time()
    for m in (3, 4, 5, 6):
        for (lo, hi) in [(0, 2), (0, 3), (0, 4), (-1, 2), (-1, 3), (-2, 2), (-2, 3)]:
            if 2 * (hi - lo) < m:   # y^2 has no exponent spread >= m: forms constant
                continue
            if hi - lo + 1 > 6:
                continue
            ts = time.time()
            try:
                res = fibre(m, lo, hi)
            except Exception as ex:
                res = [('error', repr(ex)[:80])]
            print(f'm={m} exponents [{lo},{hi}]: (classes up to sign incl. y1, with nonconstant forms, forms) = {res}  '
                  f'[{time.time()-ts:.1f}s]', flush=True)
    print(f'total {time.time()-t0:.0f}s')
