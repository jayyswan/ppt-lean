# 2026-12-26 · Claude Code (Opus 5.5) · Beyond octics, level-13 landing

- Question: can a level-13 generator reach $X^{14}=$ sextic ($e_1..e_7=0$) by a Tschirnhaus change? Mechanism: Atkin-type free vanishing, then fixed-weight changes. Failure tests written first in [Level 13 landing §0](../../../beyond-octics/Level13-landing.md).
- §2 [proof-review]. Valence criterion for free vanishing; $e_k$ is never forced when $12\mid kw$, so $e_6$ never, at any prime level. The free route ends at $\ell=11$. Control reproduces Atkin's $\{1,2,3,4,5,7\}$ [exact].
- §2 [exact]. Level-13 table for $w\le72$: at most $\{1,2,3,5\}$. Exact charpolys over $\mathbb Q(j)$ in 112 cases: the criterion never fails; two extra vanishings ($t/S$: $e_1,e_3,e_5$; $t^2/(BS)$: $e_1,e_2,e_3,e_5$). [level13_free.gp](../../../beyond-octics/scripts/level13_free.gp), [j-map](../../../beyond-octics/scripts/level13_jmap.gp).
- §3 [exact]. No nonzero form in $M_4$ or $M_6(\Gamma_0(13))$ over $\mathbb C$ lands: Macaulay rank mod $10^6+3$ full at degree 8 and 9 ([equations](../../../beyond-octics/scripts/level13_uniform.gp), [ranks](../../../beyond-octics/scripts/level13_macaulay.py), python-flint). Weight 8 undecided (deficiency 1288 at degree 8; memory limit).
- §4. Per curve the problem is D14 in signature (2, 6): three traces beyond the known four. Break point recorded. 13-division, (T)$_{13}$, G1 and the wall unchanged.
- Corrected my earlier (T)$_{11}$ scope wording ("at best $T^{14}=$ octic" presumed a weight-2 form at 13; there is none). Updated CLAIMS, IDEAS, Front 4 G1 line and the beyond-octics README. No Lean edits.

<!-- migrated from LOG/2026-12.md line 1082 -->
