# 2026-12-22 · Claude Code · R5 line: the Chebyshev moment surface (TS machinery on the goal-equivalent engine)

- Relevance gate: uniform statement = the TS one-step question for the Chebyshev engine, whose $P$-points on $M_{n,K}$ are equivalent to the goal (S43.1′), all $n\ge9$, any signature. Secondary: the S94.4 canonical-class gap (S118.4). Pre-registered failure: a singular locus that is not over isolated parameter points.
- [proof-review] notes/algebraic/Wall-Chebyshev-Moment.md Remark R (Rolle): $X^D-q$ with $\deg q\le m$ has $\le m+2$ distinct real roots, so every TS/Adjoint exclusion is automatic for totally real targets. Until now, no R5 one-step exclusion constrained a Wall-Sym target.
- [proof-review] Lemma Q: $\gcd(T_n+ax+c,T_n'+a)$ divides $n^2(1-(ax+c)^2)-a^2(1-x^2)$, so the deficiency is $\le2$ off $(0,\pm1)$. Prop S: $\bar M_n$ is normal and irreducible, with singularities exactly the cones over Humbert curves above $(0,\pm1)$ (discrepancy $3-r$, explains S118.4).
- [proof-review] Theorem K: $\operatorname{cov.gon}(\bar M_n)\ge\gamma_n\sim n^2/4$, $>n$ for $n\ge9$ (adjoint section $a^k$). This repairs the $M_{n,K}$ row of S94.4.
- [proof-review] Lemma 4′ (TS amendment): the genus-0 alternative needs pencil degree $\ge1+\sqrt{D!/168}$. So TS Thm Q(b) is a full exclusion and Thm C has no (GP$_0''$) clause.
- [proof-review] Theorem Ch: for $n\ge9$, outside finitely many targets per curve degree, no curve on $\bar M_{n,f}$ over an $\mathfrak S_n$-field carries an $\mathfrak S_n$-pencil of degree $<\gamma_n$. Holds for totally real targets.
- [proof-review] Prop N: the Engine S $(p,1)$ z-model is singular along a divisor ($p-1$ roots at $z=0$, $(p-2)!$ branches), so it is non-normal for $p\ge4$. The transfer stops at break point (ES-c), the conductor of that germ.
- [exact] notes/algebraic/scripts/WALL_chebyshev_moment.py (+ _out.txt): identity for $n\le30$; Gröbner singular locus $=\{(0,\pm1)\}$ for $5\le n\le12$; discriminant tangent cones $=\prod(\xi_ia+c')$ for $7\le n\le12$; $\gamma_n$ table; TS amendment inequalities; Sturm counts. Part 6 [numerical]: Engine S Jacobian ranks for $p=4..7$.
- Outcome: decided Lemma Q, Prop S, Thm K, Lemma 4′, Thm Ch, Prop N. New local break point (ES-c). Wall status unchanged; no root acquired. Updated front 4, CLAIMS, INDEX, IDEAS, PLAN-wall.

<!-- migrated from LOG/2026-12.md line 827 -->
