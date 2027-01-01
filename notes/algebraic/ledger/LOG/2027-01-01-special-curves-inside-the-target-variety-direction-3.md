# 2027-01-01 · Claude Code (Opus 5.5) · Front 4 · special curves inside the target variety (direction 3), at Arya's request

- Mechanism: a single non-diagonal curve of class D (dense P-points, e.g. gonality <= 10) inside W_K = (R_{K/F_0}H_m)/iota for every K would feed Infinite Bases I.1 + Nearby Poles. Pre-registered kill for the directions note's rational-curve exclusion: an explicit non-diagonal rational curve.
- Kill hit [exact]: for g = C_m, z -> (lambda z + 1/(lambda z))_{lambda in mu_2m} is a rational curve on H_m^{2m}/iota (common class z^m+z^-m; Moebius stabilizer of Z is only +-x, 50 digits). The Pakovich step fails (Chebyshev exception). These curves lie in no W_K [proof-review].
- Theorem E [proof-review]: if (m-6)d+4 > 4*genus, the odd branch points of c generate the Galois closure N of K. So fixed curves over Q (test (b)) are excluded and uniform special curves must be branched at the input roots (shape c'y^2 = F(x)).
- Theorem Q [proof-review]: curves of W_K are x-determined or have gonality >= 1+sqrt(2^{n-3}-2) (>=17 at n=11).
- Theorem G [proof-review]: any curve with faithful A_n-action (n>=6) has gonality >= 1+sqrt(1+n!/168), via a pencil-generation lemma from Castelnuovo–Severi; twists of S_n-curves are never of gonality <= 10 for n >= 8, and their points restate the original problem.
- Pair surface (HxH)/iota has c1^2 < c2 for every genus [exact], so Bogomolov is unavailable; covering gonality 2.
- Break point (SC-A): x-determined curves of gonality <= 10 whose branch set carries the input. Engine-dominated curves untreated. Wall unchanged; nothing for M, M_8; no Lean.
- Note notes/algebraic/Wall-Special-Curves.md; script notes/algebraic/scripts/WALL_special_curves_checks.py (+ .out).

<!-- migrated from LOG/2027-01.md line 16 -->
