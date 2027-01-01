# 2026-12-22 · Claude Code · Front 4, governing field for the Elliptic Shifts character (PLAN-wall §4)

- Mechanism tested (Ampleness Ladder §4): a fixed field $G_K$ whose Frobenius data on attached primes decides $d\in F^{\times2}$. Pre-registered failure: no field governs it.
- [proof-review] notes/algebraic/Wall-Governing-Field.md §2, Lemma 1: at a fixed generator the honest, projective and two-orbit tests all fail at the generic point of the $u$-line over $\bar{\mathbb Q}$ (divisors on $C_D$; cyclic Kummer cover $u^{2k}=a$ with unique quadratic subfield).
- [proof-review] §3, Theorem GF: on any irreducible parameter family $Z$, either the test holds generically on $Z$ or its successes are thin ($O(B^{m+1/2}\log B)$ for rational $Z$). Corollary GF2: no governing field / Chebotarev / positive-density rule, and none at all at a fixed generator. Pre-registered failure confirmed. GF3 (Mordell–Weil coset rules) rests on a CDJLZ citation to check.
- [proof-review] §4: surviving families have moving-generator dimension $\le4+\log_2k$ (Joint Witness Thm 1). Prop. F: over a function field the obstruction is a class in ${\rm Pic}^0(\Gamma')[2]$ of the helper curve. Lemma R (local constancy), Lemma Col (collisions). Break point §4.4: can that class vanish for a genus-$\le1$ base? Not computed.
- [exact] notes/algebraic/scripts/WALL_governing_field.py (SymPy 1.12, about 1 s): (H1)/(H2) on $S_9$, $S_{10}$ inputs with $Y=s^2$ at $(n,k)=(9,5),(10,5),(10,7)$; a control input where (H1) fails; degree-one-prime failure certificates for (T1), (T2) at sample $u$. All passed.
- Housekeeping item in PLAN-wall §0.3 (Dependent Crossings reruns) was already done 2026-12-19 (front 4, CLAIMS); marked done in PLAN.
- Outcome: governing-field and density route on (CV) closed except through §4.4. Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall. Pushed directly to main at Jason's request.

<!-- migrated from LOG/2026-12.md line 759 -->
