# 2026-12-19 · Claude Code (Opus 5.5) · Front 4, general square certificate (PLAN-wall §0.3)

- Housekeeping: reran the three Wall-Dependent-Crossings §9 checks after the interrupted patch. All pass, and the witness primes match the table.
- New note notes/algebraic/Wall-Offset-Certificate.md [proof-review]. Single positive definite forms are parametrised by the surface $S_f$ (complete intersection of $D-3$ quadrics, $K=\mathcal O(D-6)$).
- Theorem P: over $P$, $\deg_P(s)-2$ points of $S_f$ suffice. Over $\tilde E$, one totally real form with $\ge D-2$ conjugates suffices.
- Lines lemma. Sign-free/sign-stable dichotomy over $A_D$-generic fields.
- Plücker bound $\gamma\ge1+e(D-8)/8$, hence G0 (no genus $\le1$ curves, $D\ge9$) and L (no degree $<D$ curves, $D\ge11$). L's window is [exact] in scripts/WALL_certificate_window.py, with a hand proof for $D\ge21$.
- BDELU (Thm 1.10, read in the paper): covering gonality $\ge D-4$.
- Curve induction would prove the wall. It breaks at (CI$^\flat$).
- No target closed. No Lean. Updated CLAIMS, front 4, INDEX, IDEAS and PLAN-wall.

<!-- migrated from LOG/2026-12.md line 562 -->
