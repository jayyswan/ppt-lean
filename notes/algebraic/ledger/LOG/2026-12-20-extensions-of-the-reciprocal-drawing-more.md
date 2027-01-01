# 2026-12-20 · Claude Code · Front 4, extensions of the reciprocal drawing (more polynomials, iteration, descent)

- Asked by Jason: improve Wall-Reciprocal-Sections, adapt it to more polynomials, or iterate it. Mechanisms tested: design-first families for the full Ampleness Lemma 1 class; recognition chains; field-theoretic reach of iterated towers; descent to conjugate slots on $S_f$.
- [proof-review] notes/algebraic/Wall-Reciprocal-Extensions.md §2, Theorem G. Norms of $c+as^2+bs^3+\sum d_jY_j$ with general positive definite forms: every real root in $P$, witnesses from weight derivatives, geometric group $S_N$, $N=(k+3)2^k$, coefficient image of dimension $3k+2$ (pure family $3k$ against $2k$ for RS (4) in the same degree). Thin.
- [exact] notes/algebraic/scripts/WALL_reciprocal_towers.py. Degrees 20, 48, 24; $S_N$ Frobenius certificates; witness identities mod $G$; Jacobian ranks $3k+3$, $3k+1$, $2k+1$ mod $1000003$ for $k=2,3,4$.
- [proof-review] §3. Corollary R (RS Theorem 4 with any certified mechanism for $B$; level-2 nonemptiness open). Prop. I: towers of generic steps reach a totally real $S_d$ field only if $d$ is a step degree, and then only a step field up to multiquadratic twist, so iteration needs special members (B-ar). Prop. Q: reciprocal varieties of dimension $\ge2$ dominate no curve of positive genus.
- [proof-review] §4. Theorem D: for totally real $f$, $P$-rationality of the real points of the conjugate-slot curve $\Gamma_{f,c}\subset S_f$ over $P$-lines is equivalent to all roots of $f$ in $P$. The PLAN/IDEAS descent step is the wall target, not a smaller one. Prop. K: the conjugate reciprocal sum lies in no iterated quadratic extension of $P(t)$, so towers cannot draw it as a function.
- [proof-review] §5. New open node (RD$_f$): curves on $S_f$ over constants retaining $A_D$ dominated by split reciprocal curves; they would escape the Offset Gonality no-go with $m\gtrsim\log_2D$ slots. Not attempted.
- No new root acquired; the wall is unchanged. No Lean or frozen-source edits. Updated PLAN-wall, INDEX, front 4, CLAIMS and IDEAS.

<!-- migrated from LOG/2026-12.md line 636 -->
