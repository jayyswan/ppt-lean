# 2026-12-22 · Claude Code · beyond-octics session 2 (D9 over $P$): Bézier × Bézier in node form

- Track `notes/beyond-octics/` (not wall work). Note: `notes/beyond-octics/D9-session-2.md`. Script: `notes/beyond-octics/scripts/d9_zk_node.py` (output `d9_zk_node.out`).
- Mechanism: Bézier × Bézier ($Z_K$, codimension 1 in $\mathbb P^7$) as the decisive engine instead of D_K. Tests that could fail: (i) does it reach $r=9$ (ledger had "$r\le7$?"); (ii) is $Z_K$ cut out by low-degree Tschirnhaus conditions.
- (i) passes: 209 of 200 000 random Bézier pairs give 9 separated real crossings; every $r$ occurs `[numerical]`. Engines front Fact 5 updated.
- Node form `[exact]`: with $N:(W^2,W^3-W)$, the family is $g=s^4T(s)+L_q(T)(s)$, a polynomial image of $\mathbb A^6$ ($q$ = node of the second Bézier); checked by rebuilding both Béziers through the 9 points. Conditions on $W$: quadric $3p_2-p_1^2=18$; octic $N(W-1)=N(W+1)$ (group law of $N$; free over $P$ via a real 9th root); node condition, involving $e_6,e_7,e_9$.
- (ii) fails: $Z_K$ ties the bottom coefficients, so its equations reach degree 9 in $W$. It is not a better target than (T-D_K). Session 1's "D_K best by codimension" corrected to "best by degree".
- Relaxation `[proof-review]`: without the node condition (a smooth Weierstrass partner), a $P$-line in the quadric plus the octic step closes D9. Real-feasible in every signature (295–399 of 400 lines) `[numerical]`. This locates the smooth-partner obstruction (`nonic-levels.md` §5, Lead C) as one explicit equation. Break point: a $P$-point on the node-condition hypersurface inside the $P$-dense 7-fold {quadric, octic}.
- Updated: beyond-octics README, CLAIMS (1 row), engines front (Fact 5), INDEX (separate-tracks line). No root acquired; D9 still open for $A_9$ $r=5$, $S_9$ $r=7$, $r=9$.

<!-- migrated from LOG/2026-12.md line 911 -->
