# 2026-12-22 · Claude Code · R5 line, Loop3 Next (2): non-stable curves on the Tschirnhaus surface and 3-fold

- Relevance gate: uniform statement = Loop3 §6 break (c) (curves on $V_f$ over $\mathfrak S_D$-fields carrying low-degree pencils, all $D$ past a threshold, engines $x^D=$ quadratic/cubic). Pre-registered failure: non-stable curves, where Fact 0 was thought not to apply. It did not fail: Fact 0 acts on the Hilbert point.
- [proof-review] notes/algebraic/Wall-Tschirnhaus-Stable.md §2 Lemma 1: $V_{D-m-1}$ smooth complete intersection for all $m<D$ (Loop3 had smoothness unchecked); Cor. 1.1 $K=\mathcal O(c_m)$, Pic $=\mathbb Z$ ($m\ge3$), cov.gon $\ge c_m+2$ (BDELU Thm 1.10, statement read from arXiv:1511.01359). Lemma 2: $A_D$-stable surfaces in $V_{D-4}$ have degree $\ge D-3$.
- [proof-review] §3 Theorem SR (stable reduction) and Remark SR.1 (rigid non-stable curves serve finitely many targets); §4 Lemmas 3–4 (stable low-gonality curves are finitely many; Loop machinery on them, Hurwitz bound $n\ge1+\sqrt{D!/168}\ge D$).
- [proof-review] §5 Theorem Q ($m=2$, $D\ge8$): pencils of degree $<D$ excluded outside finitely many targets per degree bound; degree $\le c_2+1$ reduces to (GP$_0''$). Theorem C ($m=3$, $D\ge10$): same except through non-canonical $A_D$-stable surfaces, new break point (c$'$).
- [exact] notes/algebraic/scripts/WALL_tschirnhaus_stable.py (+ _out.txt; SymPy Gröbner): singular locus empty for $(D,m)=(5,2),(6,2),(6,3),(7,3)$; $(7,2)$ exceeded its 120 s time box (not checked, proof covers it); thresholds $c_m+2\ge D$ for $m\le8$; Hurwitz degree bound for $D\le12$.
- Outcome: break point (c) strictly reduced to (c$'$); decided Lemma 1, Theorem SR, Theorems Q/C. Wall status unchanged; no root acquired. Updated front 4 (Loop section), CLAIMS, INDEX, IDEAS, PLAN-wall.

<!-- migrated from LOG/2026-12.md line 808 -->
