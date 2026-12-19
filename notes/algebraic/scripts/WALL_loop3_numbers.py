"""WALL_loop3_numbers.py  (Wall-Loop3.md, Thm N / Cor. B1_S)  [exact, Fractions + integer sqrt]
For D >= 6: the free primitive pencil t*: Y -> P^1 of Wall-Loop2 Cor. E2(d) has degree n >= 1 + sqrt(g(Y)),
where Y is a faithful A_D-quotient of X_D of degree d <= floor(42 chi_D) (Cor. E2(a)), so
g(Y) >= 1 + (g(X_D)-1)/d_max.  Check for which D this forces n >= D, so that S_n, A_n (which contain A_D)
are excluded by the section condition (class S_D of Wall-Loop3 §2).  The script asserts n >= D for 7 <= D <= 40.
"""
from fractions import Fraction as Fr
from math import factorial, isqrt

def chi(D):
    sig = (D, D, (D - 1) // 2) if D % 2 else (D - 1, D - 1, D // 2)
    c = sum(1 - Fr(1, e) for e in sig) - 2
    assert c == 1 - Fr(2, D) - Fr(2, D - 1)
    return sig, c

def nmin(gY):
    n = 1
    while (n - 1) ** 2 < gY:
        n += 1
    return n

print(f"{'D':>3} {'d_max':>5} {'g(X_D)':>22} {'g(Y)>=':>20} {'n>=':>11} {'n>=D?':>6}")
for D in range(6, 41):
    sig, c = chi(D)
    A = factorial(D) // 2
    g = 1 + c * A / 2
    assert g.denominator == 1
    g = int(g)
    dmax = int(42 * c)
    gY = 1 + Fr(g - 1, dmax)
    gYc = -(-gY.numerator // gY.denominator)
    n = 1 + isqrt(gYc - 1) + (0 if (isqrt(gYc - 1)) ** 2 == gYc - 1 else 1) if gYc > 1 else 1
    if D <= 12:
        assert n == nmin(gYc)
    assert (n - 1) ** 2 >= gYc and (n - 2) ** 2 < gYc
    ok = n >= D
    if D >= 7:
        assert ok, D
    if D <= 14 or D % 5 == 0:
        print(f"{D:>3} {dmax:>5} {g:>22} {gYc:>20} {n:>11} {str(ok):>6}")
print("asserted: n >= D for all 7 <= D <= 40 (and n=4 < 6 at D=6)")

# --- Table 2 (Wall-Loop3 §6): Tschirnhaus varieties of the engines x^D = (degree-m polynomial).
# V = {p_1 = ... = p_k = 0} in P^{D-1}, k = D-m-1, dim V = m.  Adjunction for a complete intersection of
# degrees 1..k:  K_V = O(c), c = k(k+1)/2 - D  (smoothness NOT checked; the sign of c is what is used).
# Expected dimension of the Fano scheme of lines: 2(D-2) - sum_{j=1..k}(j+1).
print()
print(f"{'D':>3} | " + " | ".join(f"m={m}: dimV, c(K), lines_exp" for m in (1, 2, 3)))
for D in range(5, 13):
    row = []
    for m in (1, 2, 3):
        k = D - m - 1
        c = k * (k + 1) // 2 - D
        lines = 2 * (D - 2) - sum(j + 1 for j in range(1, k + 1))
        row.append(f"{m:>6} {c:>8} {lines:>10}")
    print(f"{D:>3} | " + " | ".join(row))
# assert: the 3-fold engine (m=3) is Fano (c<0) exactly for D<=7 and has c>0 for D>=8
for D in range(5, 60):
    c = (D - 4) * (D - 3) // 2 - D
    assert (c < 0) == (D <= 7) and (c > 0) == (D >= 8)
print("asserted: m=3 Tschirnhaus 3-fold has K = O(c) with c<0 iff D<=7, c>0 iff D>=8 (5<=D<60)")
