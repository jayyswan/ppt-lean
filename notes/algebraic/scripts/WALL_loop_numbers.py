#!/usr/bin/env python3
"""Exact numbers for the W3 loop (Wall-Loop.md, R5 session 1). Pure integer/rational arithmetic.

Silent turn: the trinomial Tschirnhaus curve of a degree-D field,
  T_D = {p_1 = ... = p_{D-2} = 0} in P^{D-1}  (over Qbar: X_D, the Galois closure of the
  3-point trinomial cover of degree D, monodromy S_D, branch cycles D-cycle, (D-1)-cycle, transposition).
  - degree (D-2)!; genus from adjunction for the complete intersection of degrees 2..D-2 in P^{D-2};
  - genus from Riemann-Hurwitz for X_D -> P^1 (must agree);
  - Lazarsfeld gonality lower bound (d_1-1) d_2 ... d_{k} with d = (2,3,...,D-2): (D-2)!/2;
  - Hurwitz lower bound for the genus of any curve with a faithful A_D action: 1 + (D!/2)/84.
Decisive turn (target degree d, cheapest shape n = 2d, q = d blocks of size r = 2):
  - unlabelled curve Y = X_n/(S_2 wr S_d): degree n!/(2^d d!) over the t-line;
  - labelled curve C_K (geometrically X_n/(S_2)^d): degree n!/2^d, genus from digest 07 cycle counts;
  - gonality bounds (2.4) of digest 07: unlabelled ceil((n-2)!/(2 (2!)^d d!)), labelled ceil((n-2)!/(2 (2!)^d)).
"""
from fractions import Fraction as Fr
from math import factorial as f, ceil


def tschirnhaus(D):
    deg = f(D - 2)
    two_g_minus_2_ci = deg * ((D - 2) * (D - 1) // 2 - D)       # K = O(sum d_i - (D-1) - 1) on CI in P^{D-2}
    g_ci = Fr(two_g_minus_2_ci, 2) + 1
    N = f(D)
    g_rh = 1 + Fr(N, 2) * (Fr(1, 2) - Fr(1, D) - Fr(1, D - 1))  # X_D -> P^1, Galois, orbits N/D, N/(D-1), N/2
    gon = f(D - 2) // 2 if D >= 4 else 1
    hurwitz = 1 + Fr(f(D) // 2, 84)
    return deg, g_ci, g_rh, gon, hurwitz


def decisive(d):
    n, q, r = 2 * d, d, 2
    D_lab = f(n) // 2 ** d
    D_unl = D_lab // f(d)
    gon_unl = ceil(Fr(f(n - 2), 2 * 2 ** d * f(d)))
    gon_lab = ceil(Fr(f(n - 2), 2 * 2 ** d))
    # labelled genus, digest 07 section 2.1: cycle counts (D+m!)/(2m), D/(2m-1), (D + D/(2m-1))/2
    m = d
    c = Fr(D_lab + f(m), 2 * m) + Fr(D_lab, 2 * m - 1) + Fr(D_lab + Fr(D_lab, 2 * m - 1), 2)
    g_lab = 1 + Fr(D_lab - c, 2)
    return n, D_unl, D_lab, g_lab, gon_unl, gon_lab


if __name__ == "__main__":
    print("Silent turn: Tschirnhaus curve T_D (= X_D over Qbar)")
    print(" D | degree (D-2)! | genus (CI) | genus (RH) | gonality >= (D-2)!/2 | gon > D ? | faithful A_D genus >=")
    for D in range(5, 13):
        deg, gci, grh, gon, hw = tschirnhaus(D)
        assert gci == grh, (D, gci, grh)
        print(f"{D:2d} | {deg:13d} | {gci} | {grh} | {gon} | {gon > D} | {hw} (~{float(hw):.1f})")
    print()
    print("Decisive turn, cheapest shape (n, q, r) = (2d, d, 2)")
    print(" d | n | unlabelled degree | labelled degree | labelled genus | gon(unl) >= | gon(lab) >=")
    for d in (5, 6, 7, 9):
        n, du, dl, gl, gu, glab = decisive(d)
        print(f"{d:2d} | {n} | {du} | {dl} | {gl} | {gu} | {glab}")
