# 2026-12-22 · Claude Code · beyond-octics session 1 (D9 over $P$)

- Track `notes/beyond-octics/` (not wall work). Note: `notes/beyond-octics/D9-session-1.md`. Scripts: `notes/beyond-octics/scripts/d9_basics.py`, `d9_h4_lines.py`, `d9_h4_cone.py` (outputs `*.out`).
- Case list over $P$: open cases are $A_9$ $r=5$, $S_9$ $r=7$, $r=9$ for $\mathrm{PSL}(2,8)$, $\mathrm{P\Gamma L}(2,8)$, $A_9$, $S_9$ `[exact]` (involution table). Solvable nonics over $P$ (any $r$, complex radicals via atan2/cos/sin) and imprimitive ones done `[proof-review]`.
- S48 ($r\le3$) checked step by step: holds over $P$ (Euclidean + degree $\le8$ + T1) `[proof-review]`. Found: T1 is `[Lean]` only at exponent 8 (`Pptc/Octic/Engine.lean`); exponent 9 is the same proof, now tagged `[proof-review]` (CLAIMS §1 correction, engines front row T1).
- Decisive-step lemma (signature form) `[proof-review]`: the step splitting $f$ has degree $\ge9$; at degree 9 it yields a real root of $f$ and has the same $r$; transcendental steps never split $f$. So degree-9 decisive engines act only through Tschirnhaus points.
- Mechanism: D_K (cubic Bézier × $y=x^3$) as the single decisive engine; target (T-D_K) = a $P$-line on $H_4=\{p_1=0,6p_4=p_2^2\}$, then a quintic step. D_K normal form $Q_4,Q_5$ `[exact]`; totally real points of $X_K$ `[numerical]`.
- Test that could fail: real lines on $H_4$ off the diagonals, per signature. Outcome: they exist for all $r\in\{1,3,5,7,9\}$ (109–120 of 120 starts) `[numerical]`, so no S45.1-type real obstruction; the open question is $P$-rationality only.
- Attempt: lines through $Q$ via the plane rulings of the split Klein quadric $D_2$; break point = $P$-point on the Fano curve $\Gamma_Q$ of lines on $V_{2,3}(Q)$, maps of degree ≈189 `[heuristic]`. Cone variant (expected dim $-1$): 30 starts, only degenerate solutions `[numerical]`; closed up to search size.
- Updated: beyond-octics README, CLAIMS (4 rows + T1 correction), engines front (T1 tag), INDEX (separate-tracks line).

<!-- migrated from LOG/2026-12.md line 901 -->
