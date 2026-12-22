#!/usr/bin/env python3
"""Exact checks for notes/algebraic/Wall-Helper-Gonality.md (Theorem A).

1. Integer thresholds.  Offset Gonality Theorem 1 with form degree b:
       m = floor(n/(2b)) - 2,   B(m) = m(m+1) + 2.
   Theorem A excludes a family when m >= 1 and B(m) > gamma * k
   (gamma = gonality of the base curve: 1 rational, 2 genus one;
    k = helper degree).  We print, for b = 2..8 and gamma = 1, 2, the least n0 with
   exclusion for EVERY n in [n0, N_MAX], for k = n-5 (the open step) and for
   k = n-2 (a safe bound for every version), and the largest excluded b per n.
2. Simple-root lemma (Theorem A, step 2): for coprime A, B of degree a,
       disc_X(A + T B) = const * Res_X(W, A + T B),   W = A'B - AB',
   a polynomial of degree <= 2a-2 in T (less when some critical value is
   infinite) whose roots are minus the critical values
   of A/B.  So if t has degree k > 2a-2 over the base, A + tB has simple roots.
   Checked with SymPy on random integer examples (exact arithmetic).
Requires: sympy.
"""
import random
import sympy as sp

N_MAX = 400


def Bm(m):
    return m * (m + 1) + 2


def excluded(n, b, k, gamma):
    m = n // (2 * b) - 2
    return m >= 1 and Bm(m) > gamma * k


def n0(b, gamma, kfun):
    last_fail = 8
    for n in range(9, N_MAX + 1):
        if not excluded(n, b, kfun(n), gamma):
            last_fail = n
    return last_fail + 1


def thresholds():
    print(f"== Theorem A thresholds (exact integers), n <= {N_MAX}")
    print(" b gamma | n0(k=n-5) n0(k=n-2)")
    for b in range(2, 9):
        for gamma in (1, 2):
            f = lambda v: f"{v:5d}" if v <= N_MAX else f"  >{N_MAX}"
            print(f" {b}   {gamma}   |  {f(n0(b, gamma, lambda n: n - 5))}    "
                  f"{f(n0(b, gamma, lambda n: n - 2))}")
    print("largest excluded b at k = n-2:  n : gamma=1, gamma=2")
    for n in (28, 50, 100, 200, 400, 1000, 10000):
        res = []
        for gamma in (1, 2):
            best = 0
            for b in range(1, n):
                if excluded(n, b, n - 2, gamma):
                    best = b
            res.append(best)
        print(f"  n={n}: {res}")


def simple_root_lemma(trials=15, seed=11):
    print("== simple-root lemma: disc_X(A + T B) ~ Res_X(A'B - AB', A + T B), deg_T <= 2a-2 (drop = critical values at infinity)")
    rng = random.Random(seed)
    X, T = sp.symbols('X T')
    ok = True
    done = 0
    while done < trials:
        a = rng.randint(2, 5)
        A = sp.Poly([rng.randint(1, 6)] + [rng.randint(-6, 6) for _ in range(a)], X)
        Bp = sp.Poly([rng.randint(-6, 6) for _ in range(a)], X)  # degree < a
        if Bp.is_zero or sp.gcd(A, Bp).degree() != 0:
            continue
        P = sp.Poly(A.as_expr() + T * Bp.as_expr(), X)
        D = sp.Poly(sp.discriminant(P.as_expr(), X), T)
        W = sp.diff(A.as_expr(), X) * Bp.as_expr() - A.as_expr() * sp.diff(Bp.as_expr(), X)
        Rz = sp.Poly(sp.resultant(W, P.as_expr(), X), T)
        prop = sp.expand(D.as_expr() * Rz.LC() - Rz.as_expr() * D.LC()) == 0
        good = prop and D.degree() <= 2 * a - 2
        ok &= good
        done += 1
        print(f"  a={a}: deg_T disc = {D.degree()} (<= 2a-2 = {2*a-2}), proportional to Res: {prop}")
    print("  all passed:", ok)
    return ok


if __name__ == "__main__":
    thresholds()
    print("ALL CHECKS:", simple_root_lemma())
