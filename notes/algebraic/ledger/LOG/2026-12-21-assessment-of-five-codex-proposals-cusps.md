# 2026-12-21 · Claude Code (Opus) · Front 4, assessment of five Codex proposals (cusps, transcendental bases, four quadrics, multiplicative dependence, auxiliary covers)

- Mechanism tested: does a derivative/cusp readout, or a different slope-parametrised base curve, weaken the simultaneous-square requirement of Nearby Poles in all degrees? Does the $P_k$ ladder climb by octic fibrations?
- [proof-review] notes/algebraic/Wall-Cusp-Engines.md §1, Theorem C. Every sign change of $\sum\lambda_j((t-p_j)^2+q_j^2)^{-3/2}$ is in $P$ (`box_ymax` on the Reciprocal Sections arc, then the circle readout). Bases exp, sine, power and parabola also work.
- [proof-review] §2, Theorem T (power-class transfer). Any engine equation polynomial in real radicals of $P(t)$-rational functions splits by Kummer class at the output. The radicals contribute only power-class coincidences of the values $Q_j(t_*)$. Cusp, exp and sine add **no** arithmetic relaxation. Codex's stopping rule triggers.
- [proof-review] §3. Bézier × power curve: one $\gamma$ with $\gamma^m,\gamma^n\in P^\times\langle1,t,t^2,t^3\rangle$; 8 dials, W1 scope, (B-ar) in another chart. Valuations over $P$ are divisible.
- [proof-review] §4. Lemmas Q4 and K: $P_4$ over $P$ holds when the web has a $(2,2)$ rank-4 member over $P$, in particular in the common-kernel case (quintic). Bottom rung only. Lazarsfeld gonality $\ge2^{k-1}$ blocks single octic fibrations for $k\ge5$, under any presentation or cover. §5: idea (5) must be a tower (R5 loop).
- [exact]/[numerical] notes/algebraic/scripts/WALL_cusp_engines.py (SymPy, NumPy): derivative identities, slope parametrisations, square-class control, common-kernel quintic, $(2,2)$ member and length-8 ruling fibre. All checks passed.
- Wall status unchanged. No root acquired. Updated front 4, CLAIMS, IDEAS, PLAN-wall.
- Correction (same session): Theorem T restated over the step's data field $F$. Stated over $P$ it is vacuous, because outputs already lie in $P$. Withdrew the §3 claim that valuations are useless: they apply over the data field, but only per $(m,n)$. Replacement ideas recorded in IDEAS.md (engine classification; base-choice lemma; elliptic division, which needs Jason's ruling).
- Follow-up ideas withdrawn after Jason's review: already covered by W3 §2 (Ritt/Lattès classification, elliptic division), H4, Z4, G2, Reciprocal Extensions Prop. I, Wall-BaseChange, Row D_K. Theorem T marked as a generalisation of the existing radical-flipping argument.

<!-- migrated from LOG/2026-12.md line 710 -->
