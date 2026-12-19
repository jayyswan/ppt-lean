"""WALL_loop2_numbers.py  (Wall-Loop2.md, Cor. E2 and §5)  [exact, Fractions]
For the A_D-curve X_D (Galois closure of the trinomial cover, D>=6):
  chi_X := (2g(X_D)-2)/|A_D| = 1 - 2/D - 2/(D-1)   (A_D-signature (D,D,(D-1)/2) or (D-1,D-1,D/2))
  stable segment degree d <= floor(42*chi_X)        (Hurwitz: chi_Y >= 1/42 for a faithful A_D-curve Y)
  g(Y) >= 1 + (g(X_D)-1)/d_max for the stable quotient Y
  a free primitive pencil on Y has degree n >= 1 + sqrt(g(Y))   (Y embeds birationally in P^1 x P^1, bidegree (n,n))
"""
from fractions import Fraction as Fr
from math import factorial

def chi_signature(D):
    if D % 2:
        sig = (D, D, (D - 1) // 2)
    else:
        sig = (D - 1, D - 1, D // 2)
    return sig, sum(1 - Fr(1, e) for e in sig) - 2

print(f"{'D':>3} {'signature':>14} {'chi_X':>8} {'42chi':>7} {'d_max':>5} {'g(X_D)':>12} {'g(Y)>=':>12} {'n>=':>6}")
for D in range(6, 13):
    sig, chi = chi_signature(D)
    assert chi == 1 - Fr(2, D) - Fr(2, D - 1)
    A = factorial(D) // 2
    g = 1 + chi * A / 2
    assert g.denominator == 1
    g = int(g)
    # cross-check with Wall-Loop formula g = 1 + D!/2 (1/2 - 1/D - 1/(D-1))
    assert g == 1 + Fr(factorial(D), 2) * (Fr(1, 2) - Fr(1, D) - Fr(1, D - 1))
    dmax = int(42 * chi)
    gY = 1 + Fr(g - 1, dmax)
    gYc = -(-gY.numerator // gY.denominator)
    n = 1
    while (n - 1) ** 2 < gYc:
        n += 1
    print(f"{D:>3} {str(sig):>14} {str(chi):>8} {float(42*chi):>7.2f} {dmax:>5} {g:>12} {gYc:>12} {n:>6}")
