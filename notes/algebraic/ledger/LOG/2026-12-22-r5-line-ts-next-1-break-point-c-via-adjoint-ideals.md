# 2026-12-22 · Claude Code · R5 line, TS Next 1: break point (c$'$) via adjoint ideals

- Relevance gate: uniform statement = TS Theorem C's exception (c$'$) (non-canonical $A_D$-stable surfaces in $V_{D-4}$ covered by curves of gonality $<D$, all $D\ge10$). Pre-registered failure: the degree of available elements of adj$(S^*)$ for unknown singularities.
- First mechanism (tangent fields of $V$ + Jac ⊆ adj) FAILED as pre-registered: invariant fields start at degree $(D-3)(D-4)-1>c_3$ ([exact] $D=8,9,10$); the χ lower bound for all fields becomes positive only above $c_3$ ($8\le D\le100$; heuristic).
- [proof-review] notes/algebraic/Wall-Tschirnhaus-Adjoint.md §2 Lemma A: Jacobian ideal ⊆ adjoint ideal (valuative proof). §1 classification: $A_D$-stable surfaces are $S_D$-stable or chiral (image totally tangent to Disc).
- [proof-review] §3 Theorem D: quotient coordinates $e_{D-3..D}$ have derivatives of negative weight; $G_j=\pi^*\partial_j\bar\Phi\in$ adj off the diagonal (étale). Under the diagonal condition $(\star)$, cov.gon $\ge c_3+D-1$ whatever the singularities off the diagonal. Prop. T: $(\star)$ holds at rational and transversal-product points.
- [proof-review] §4 Cor. D1: (c$'$) shrinks to (c$''$) = chiral surfaces, or $S_D$-stable surfaces with non-simple discriminant contact / multi-coincidence bad points.
- [exact] notes/algebraic/scripts/WALL_tschirnhaus_adjoint.py (+ _out.txt, run with --big): $c_3+4D-6=D(D-1)/2$; invariant tangent-field weights; blow-up chart lifts; χ lower bound table.
- Outcome: strictly smaller break point (c$''$); decided Lemma A, Theorem D. Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall.

<!-- migrated from LOG/2026-12.md line 817 -->
