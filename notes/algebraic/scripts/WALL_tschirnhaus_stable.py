#!/usr/bin/env python3
"""
WALL_tschirnhaus_stable.py -- checks for notes/algebraic/Wall-Tschirnhaus-Stable.md

V_{D-m-1} = {e_1 = ... = e_{D-m-1} = 0} in P^{D-1}: ordered roots of X^D + (degree <= m).

Part 1 [exact, integer arithmetic]: the canonical degree c_m = k(k+1)/2 - D (k = D-m-1),
        the BDELU covering-gonality bound c_m + 2, and the first D with c_m + 2 >= D.
        Also the smooth-A_D-divisor bound c_3 + (D-3) + 2 for m = 3.
Part 2 [exact, Groebner over Q, small cases only]: the projective singular locus of
        V_{D-m-1} is empty, i.e. the ideal (p_1..p_k, all k x k minors of the Jacobian)
        contains a power of every coordinate. Independent check of the paper proof
        (gcd(F,F') divides G = D q - X q') on the cases that sympy handles quickly.
Part 3 [exact]: Hurwitz/Castelnuovo-Severi degree bound n >= 1 + sqrt(D!/168) >= D, D >= 7.

Run: python3 WALL_tschirnhaus_stable.py   (Part 2 time-boxed per case)
"""
import itertools, math, sys, time, signal

def part1():
    print("Part 1: c_m = k(k+1)/2 - D, k = D-m-1; BDELU: cov.gon(V) >= c_m + 2")
    print(" m | first D with c_m+2 >= D | c_m+2 at that D | sample (D, c_m+2)")
    for m in range(1, 9):
        first = None
        for D in range(m + 2, 200):
            k = D - m - 1
            c = k * (k + 1) // 2 - D
            if c + 2 >= D and first is None:
                first = (D, c + 2)
        samples = []
        for D in (8, 9, 10, 12, 15, 20):
            if D > m + 1:
                k = D - m - 1
                samples.append((D, k * (k + 1) // 2 - D + 2))
        print(f" {m} | {first[0]:>3} | {first[1]:>4} | {samples}")
    # monotonicity after the threshold (so 'for all D >= first' is justified)
    for m in range(1, 9):
        D0 = None
        for D in range(m + 2, 400):
            k = D - m - 1
            ok = k * (k + 1) // 2 - D + 2 >= D
            if ok and D0 is None:
                D0 = D
            if D0 is not None:
                assert ok, (m, D)
    print(" checked: once c_m+2 >= D holds it holds for all larger D < 400 (quadratic in D).")
    print("m = 3, smooth A_D-stable surfaces S in |O(e)|, e >= D-3: cov.gon >= c_3 + e + 2")
    for D in range(7, 13):
        k = D - 4
        c = k * (k + 1) // 2 - D
        print(f"  D={D}: c_3={c}, c_3+2={c+2}, c_3+(D-3)+2={c+D-1}")

class Timeout(Exception):
    pass

def _alarm(*_):
    raise Timeout()

def part2(cases, tbox=120):
    import sympy as sp
    print("Part 2: projective singular locus of V_{D-m-1} empty (Groebner over QQ)")
    for (D, m) in cases:
        k = D - m - 1
        xs = sp.symbols(f"x0:{D}")
        ps = [sum(x**j for x in xs) for j in range(1, k + 1)]
        J = sp.Matrix([[sp.diff(p, x) for x in xs] for p in ps])
        minors = []
        for cols in itertools.combinations(range(D), k):
            minors.append(sp.expand(J[:, list(cols)].det()))
        gens = ps + minors
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(tbox)
        t0 = time.time()
        try:
            G = sp.groebner(gens, *xs, order="grevlex")
            ok = True
            for x in xs:
                # find N with x^N in the ideal
                found = False
                for N in range(1, 4 * D * D):
                    if G.contains(x**N):
                        found = True
                        break
                ok = ok and found
            signal.alarm(0)
            print(f"  D={D}, m={m}, k={k}: radical contains all x_i: {ok}  ({time.time()-t0:.1f}s)")
            assert ok
        except Timeout:
            print(f"  D={D}, m={m}: time box {tbox}s exceeded, not checked")

def part3():
    print("Part 3: n >= 1 + sqrt(D!/168) (Hurwitz g(Y) >= 1 + |A_D|/84, C-S g <= (n-1)^2)")
    for D in range(6, 13):
        b = 1 + math.isqrt(math.factorial(D) // 168)
        # exact: smallest integer n with (n-1)^2 >= D!/168
        n = 1
        while (n - 1) ** 2 * 168 < math.factorial(D):
            n += 1
        print(f"  D={D}: n >= {n}  (>= D: {n >= D})")
        if D >= 7:
            assert n >= D

if __name__ == "__main__":
    part1()
    part3()
    cases = [(5, 2), (6, 2), (6, 3), (7, 3), (7, 2)]
    part2(cases)
