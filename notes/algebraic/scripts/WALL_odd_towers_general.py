#!/usr/bin/env python3
"""Exact checks for notes/algebraic/Wall-Odd-Towers-General.md (SymPy).

1. Norm identity used in Theorem C': prod_j (t + Y_j) = (-1)^n D(-t).
2. Prop. E: (beta + gamma sqrt q)^2 = s^2 + a + b sqrt q  <=>  E_t equations;
   pencil determinant det(l Q1 + m Q2) = l (q l^2 - m^2)(a l + b m);
   smoothness of the projective closure for sample (a,b,q) and singularity when a^2 = q b^2.
3. Lemma F: genus 1 + 2^(m-1)(m-2) from Riemann-Hurwitz equals the adjunction genus of a
   complete intersection of m quadrics in P^(m+1); Gamma_T smooth for sample shifts (m = 2, 3).
"""
import itertools
import sympy as sp


def check_norm_identity():
    t = sp.Symbol('t')
    for n in range(2, 8):
        Ys = sp.symbols(f'Y1:{n+1}')
        X = sp.Symbol('X')
        D = sp.prod([X - y for y in Ys])
        lhs = sp.expand(sp.prod([t + y for y in Ys]))
        rhs = sp.expand((-1) ** n * D.subs(X, -t))
        assert sp.expand(lhs - rhs) == 0
    print("[1] norm identity prod(t+Y_j) = (-1)^n D(-t): ok for n = 2..7")


def projective_smooth(eqs, vars_):
    """Gamma smooth iff eqs + maximal minors of the Jacobian have no projective zero,
    i.e. the ideal contains a power of every variable (checked by Groebner)."""
    J = sp.Matrix([[sp.diff(e, v) for v in vars_] for e in eqs])
    k = len(eqs)
    minors = []
    for cols in itertools.combinations(range(len(vars_)), k):
        minors.append(J[:, list(cols)].det())
    G = sp.groebner(list(eqs) + minors, *vars_, order='grevlex')
    for v in vars_:
        ok = False
        for e in range(1, 12):
            if G.contains(v ** e):
                ok = True
                break
        if not ok:
            return False
    return True


def check_prop_E():
    be, ga, s, z, a, b, q, l, m = sp.symbols('beta gamma s z a b q l m')
    r = sp.Symbol('r')  # r = sqrt(q), reduce with r^2 = q
    lhs = sp.expand((be + ga * r) ** 2 - (s ** 2 + a + b * r)).subs(r ** 2, q)
    c1 = lhs.coeff(r, 0)
    cq = lhs.coeff(r, 1)
    assert sp.expand(c1 - (be ** 2 + q * ga ** 2 - s ** 2 - a)) == 0
    assert sp.expand(cq - (2 * be * ga - b)) == 0
    print("[2a] (beta+gamma sqrt q)^2 = s^2+a+b sqrt q  <=>  E_t: ok")

    Q1 = be ** 2 + q * ga ** 2 - s ** 2 - a * z ** 2
    Q2 = 2 * be * ga - b * z ** 2
    vs = [be, ga, s, z]
    H = sp.hessian(l * Q1 + m * Q2, vs) / 2
    det = sp.factor(H.det())
    target = l * (q * l ** 2 - m ** 2) * (a * l + b * m)
    assert sp.expand(det - target) == 0
    print("[2b] det(l Q1 + m Q2) =", det)

    for (A, B, Qv) in [(5, 1, 2), (7, 2, 3), (11, 3, 5), (3, 1, 5)]:
        eqs = [Q1.subs({a: A, b: B, q: Qv}), Q2.subs({a: A, b: B, q: Qv})]
        assert projective_smooth(eqs, vs), (A, B, Qv)
    # degenerate: a^2 = q b^2 needs sqrt q rational -> use q = 4 formally (a=2,b=1): singular
    eqs = [Q1.subs({a: 2, b: 1, q: 4}), Q2.subs({a: 2, b: 1, q: 4})]
    assert not projective_smooth(eqs, vs)
    # b = 0: singular
    eqs = [Q1.subs({a: 3, b: 0, q: 2}), Q2.subs({a: 3, b: 0, q: 2})]
    assert not projective_smooth(eqs, vs)
    # rational points at infinity
    for pt in [(1, 0, 1, 0), (1, 0, -1, 0)]:
        sub = dict(zip(vs, pt))
        assert Q1.subs(sub) == 0 and Q2.subs(sub) == 0
    print("[2c] E_t smooth for (a,b,q) in {(5,1,2),(7,2,3),(11,3,5),(3,1,5)}; "
          "singular when b=0 or a^2=qb^2; points (1:0:+-1:0): ok")


def check_lemma_F():
    for mm in range(1, 9):
        g_rh = sp.Rational(-2 ** (mm + 1) + 2 * mm * 2 ** (mm - 1) + 2, 2)
        # adjunction: K = O(sum deg - (N+1)) = O(2m - (m+2)), deg K = 2^m (m-2)
        g_adj = sp.Rational(2 ** mm * (mm - 2) + 2, 2)
        g_formula = 1 + sp.Rational(2) ** (mm - 1) * (mm - 2)
        assert g_rh == g_adj == g_formula
    print("[3a] genus 1+2^(m-1)(m-2) (R-H = adjunction) for m=1..8:",
          [1 + 2 ** (k - 1) * (k - 2) if k > 1 else 0 for k in range(1, 9)])
    s, z = sp.symbols('s z')
    for shifts in [(1, 2), (1, 2, 3), (2, 3, 7)]:
        ws = sp.symbols(f'w1:{len(shifts)+1}')
        eqs = [s ** 2 + tj * z ** 2 - wj ** 2 for tj, wj in zip(shifts, ws)]
        assert projective_smooth(eqs, [s, z, *ws]), shifts
    print("[3b] Gamma_T smooth for T = {1,2}, {1,2,3}, {2,3,7}: ok")


if __name__ == '__main__':
    check_norm_identity()
    check_prop_E()
    check_lemma_F()
    print("All checks passed.")
