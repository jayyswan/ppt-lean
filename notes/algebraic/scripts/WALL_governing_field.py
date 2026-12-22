"""Exact checks for Wall-Governing-Field.md (SymPy, a few seconds).

Lemma 1 there says: for the Elliptic Shifts helper family (6) at a FIXED
generator Y, the honest test d = t^p (Y+t), the projective test and the
two-orbit comparison all fail at the generic point of the u-line, over
the algebraic closure. Its proof is a divisor computation on
C_D: v^2 = Z^p D(Z). It needs only:
  (H1) deg E = k-1, i.e. a = 2(hv - R_*) has a simple zero at infinity_+;
  (H2) for p = 0 also: E squarefree and coprime to R_*, so a has k-1
       further simple zeros at finite non-Weierstrass points.
This script checks (H1), (H2) on explicit generators Y = s^2 (s a root of a
totally real irreducible polynomial), so the open conditions of Lemma 1 are
nonempty in both parities.

It also gives ARITHMETIC failure certificates at sample rational u (a
degree-one prime of F = KJ with quadratic symbol -1). These illustrate
Theorem GF's dichotomy at fixed Y; they are not needed by any proof.
"""
from sympy import Poly, QQ, Rational, symbols, resultant, legendre_symbol, isprime, factorint
from sympy import discriminant as disc
from WALL_elliptic_shifts import family, helper, _cycle_type, _reduce, pz

X, Z = symbols("X Z")


def square_charpoly(g):
    """D with D(Z) = Norm(Z - s^2) for s a root of g (monic in X)."""
    n = Poly(g, X).degree()
    D = Poly(resultant(Poly(g, X).as_expr(), Z - X**2, X), Z, domain=QQ)
    return D.monic() if D.LC() != 1 else D


def hypotheses(D, k):
    p = D.degree() % 2
    h, H, R0, E = family(D, k)
    assert E.degree() == k - 1, "H1 fails"
    if p == 0:
        assert E.sqf_part().degree() == E.degree(), "H2: E not squarefree"
        assert E.gcd(R0).degree() == 0, "H2: E and R_* share a root"
    return h, H, R0, E


def roots_mod(P, q):
    """Roots in F_q of a Poly with rational coefficients, q not dividing denominators."""
    Pm = _reduce(P, q)
    return [x for x in range(q) if int(Pm.eval(x)) % q == 0]


def certificates(D, k, u, max_q=4000):
    """Find good primes q with roots y, y' of D and tau of G(-T) mod q such that
    (tau^p (y+tau) / q) = -1      (honest test fails), and
    ((y+tau)(y'+tau) / q) = -1     (projective test fails).
    Good: q odd, q does not divide the denominators of D, G, the leading
    coefficient of G, disc(D) or disc(G), and all values are units."""
    p = D.degree() % 2
    R, G = helper(D, k, u)
    Gm = Poly(G.as_expr().subs(Z, -Z), Z, domain=QQ)  # roots are t
    dD = disc(D).as_numer_denom()
    dG = disc(Gm).as_numer_denom()
    bad = 2
    for P in (D, Gm):
        for c in P.all_coeffs():
            bad *= Rational(c).q
    bad *= abs(Rational(Gm.LC()).p) * abs(dD[0]) * dD[1] * abs(dG[0]) * dG[1]
    honest = projective = None
    q = 3
    while q < max_q and (honest is None or projective is None):
        if isprime(q) and bad % q:
            ys = roots_mod(D, q)
            ts = roots_mod(Gm, q)
            for tau in ts:
                if tau == 0:
                    continue
                vals = [(y + tau) % q for y in ys if (y + tau) % q]
                for y in ys:
                    if (y + tau) % q == 0:
                        continue
                    if honest is None and legendre_symbol((pow(tau, p, q) * (y + tau)) % q, q) == -1:
                        honest = (q, y, tau)
                for i in range(len(vals)):
                    for j in range(i + 1, len(vals)):
                        if projective is None and legendre_symbol(vals[i] * vals[j] % q, q) == -1:
                            projective = (q, tau)
        q += 2
    assert honest and projective
    return honest, projective


CASES = [
    # (g, k): g totally real irreducible of degree n; Y = s^2 for a root s of g.
    ((X+7)*(X+5)*(X+3)*(X+1)*(X-2)*(X-4)*(X-6)*(X-8)*(X-11) + 1, 5),          # n = 9, p = 1
    ((X+9)*(X+7)*(X+5)*(X+3)*(X+1)*(X-2)*(X-4)*(X-6)*(X-8)*(X-11) + 1, 5),   # n = 10, p = 0
    ((X+9)*(X+7)*(X+5)*(X+3)*(X+1)*(X-2)*(X-4)*(X-6)*(X-8)*(X-11) + 1, 7),
]


def main():
    # Control: (H1) is a genuine open condition. This structured input fails it.
    Dbad = square_charpoly(X**9 - 15*X**7 + 70*X**5 - 105*X**3 + 30*X + 1)
    assert family(Dbad, 5)[3].degree() < 4
    print("Control: (H1) fails for the structured nonic at k=5, as expected.")
    for g, k in CASES:
        gp = Poly(g, X, domain=QQ)
        n = gp.degree()
        assert gp.is_irreducible and gp.count_roots() == n, "need totally real irreducible"
        D = square_charpoly(g)
        assert D.degree() == n and D.is_irreducible  # s^2 generates K
        assert D.count_roots(0, None) == n  # all conjugates of Y positive (Y = s^2, s != 0)
        hypotheses(D, k)
        shapes = set()
        for q in (101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157):
            try:
                shapes.add(_cycle_type(_reduce(gp, q), q))
            except Exception:
                pass
        for u in (Rational(1, 3), Rational(2, 5), Rational(7, 2)):
            hon, proj = certificates(D, k, u)
            print(f"n={n} k={k} u={u}: honest fails at q={hon[0]}, projective fails at q={proj[0]}")
        print(f"n={n} k={k}: (H1){' and (H2)' if n % 2 == 0 else ''} hold; cycle types of g seen: {sorted(shapes)}")
    print("All Lemma 1 hypothesis checks and failure certificates passed.")


if __name__ == "__main__":
    main()
