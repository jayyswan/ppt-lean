"""
Exact check of the signature bookkeeping in notes/beyond-octics/D9-D10-quintic-graphs.md (Lemmas 3 and 4).

K_R = R^r x C^s (n = r + 2s), T = trace, T3(x) = T(x^3).
For u in K_R with all coordinates nonzero and exactly k positive real coordinates, the form
Q_u(v) = T(u v^2) has signature (k + s, r - k + s).  On S = {T(v) = 0, T(u^2 v) = 0} (codim <= 2)
both indices drop by at most 2, so the Witt index of Q_u on S/<u> is >= 2 as soon as
     k + s >= 4   and   r - k + s >= 4.                                      (*)

Part 1 lists, for n = 9, 10 and every signature with r >= 1, the k allowed by (*).
Part 2 gives, for every such signature, one explicit point s0 of the real cubic
     C = {T(x) = 0, T(x^3) = 0}
with all coordinates nonzero, an allowed number k of positive real coordinates, and s0^2 not a
scalar (= smooth point of C, Lemma 3), and verifies it exactly in SymPy.
"""
import sympy as sp
from itertools import product

I = sp.I


def check_point(r, s, reals, cplx):
    """reals: r real coordinates; cplx: s complex coordinates (one per conjugate pair)."""
    assert len(reals) == r and len(cplx) == s
    T1 = sum(reals) + sum(2 * sp.re(z) for z in cplx)
    T3 = sum(x**3 for x in reals) + sum(2 * sp.re(sp.expand(z**3)) for z in cplx)
    T1, T3 = sp.nsimplify(sp.simplify(T1)), sp.nsimplify(sp.simplify(T3))
    nonzero = all(sp.simplify(x) != 0 for x in reals) and all(sp.simplify(z) != 0 for z in cplx)
    squares = [sp.simplify(x**2) for x in reals] + [sp.simplify(sp.expand(z**2)) for z in cplx]
    nonscalar = len(set(squares)) > 1
    k = sum(1 for x in reals if sp.simplify(x) > 0)
    return T1, T3, nonzero, nonscalar, k


def allowed(r, s):
    return [k for k in range(r + 1) if k + s >= 4 and r - k + s >= 4]


def real_block(k, m):
    """Positive a (k entries), negative -b (m entries), sum a = sum b, sum a^3 = sum b^3,
    |entries| not all equal.  Requires (k, m) = (1, 1) or k, m >= 2."""
    if (k, m) == (1, 1):
        return [sp.Integer(1), sp.Integer(-1)]
    # a = (x, y, 1, ..., 1), b = small rationals; x + y = sig, x y = pi from the two equations
    for bs in product([sp.Rational(c, 2) for c in range(1, 9)], repeat=m):
        if list(bs) != sorted(bs):
            continue
        sig = sum(bs) - (k - 2)
        tau = sum(b**3 for b in bs) - (k - 2)
        if sig <= 0:
            continue
        pi = (sig**3 - tau) / (3 * sig)
        D = sig**2 - 4 * pi
        if pi > 0 and D > 0:
            x = (sig + sp.sqrt(D)) / 2
            y = (sig - sp.sqrt(D)) / 2
            return [x, y] + [sp.Integer(1)] * (k - 2) + [-b for b in bs]
    raise ValueError((k, m))


SPECIAL = {
    # (r, s): (k, reals, cplx) -- the two signatures where the real block alone cannot work
    (3, 3): (1, [sp.Rational(3, 2), -1, -1], [sp.Rational(1, 4) + I * sp.sqrt(15) / 4, I, I]),
    (1, 4): (1, [sp.Integer(1)], [-1 + I * sp.sqrt(10) / 4, sp.Rational(1, 2) + I, I, I]),
}

if __name__ == "__main__":
    print("Part 1: allowed k (number of positive real coordinates of u) from (*)")
    for n in (9, 10):
        for s in range(0, n // 2 + 1):
            r = n - 2 * s
            if r < 1:
                continue
            ks = allowed(r, s)
            print(f"  n={n:2d} (r,s)=({r},{s}): allowed k = {ks}   "
                  f"[needs r+2s>=8 and r+s>=4: {'ok' if ks else 'FAIL'}]")
    print()
    print("Part 2: explicit smooth real points of C with an allowed sign pattern (exact)")
    allok = True
    for n in (9, 10):
        for s in range(0, n // 2 + 1):
            r = n - 2 * s
            if r < 1:
                continue
            if (r, s) in SPECIAL:
                k, reals, cplx = SPECIAL[(r, s)]
            else:
                ks = allowed(r, s)
                k = next(kk for kk in ks if (kk, r - kk) == (1, 1) or (kk >= 2 and r - kk >= 2))
                reals = real_block(k, r - k)
                cplx = [I] * s
            T1, T3, nz, ns, kk = check_point(r, s, reals, cplx)
            ok = (T1 == 0 and T3 == 0 and nz and ns and kk == k and k in allowed(r, s))
            allok &= ok
            print(f"  n={n:2d} (r,s)=({r},{s}) k={k}: reals={[sp.nsimplify(x) for x in reals]}, "
                  f"cplx={cplx}")
            print(f"        T={T1}, T3={T3}, all nonzero={nz}, square non-scalar={ns}, "
                  f"#positive real={kk} -> {'OK' if ok else 'FAIL'}")
    print()
    print("ALL OK" if allok else "SOME CASE FAILED")
