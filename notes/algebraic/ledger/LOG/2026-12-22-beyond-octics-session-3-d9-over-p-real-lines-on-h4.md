# 2026-12-22 · Claude Code · beyond-octics session 3 (D9 over $P$): real lines on $H_4$ at $r=9,7$

- Track `notes/beyond-octics/` (not wall work). Note: `notes/beyond-octics/D9-session-3.md`. Scripts: `notes/beyond-octics/scripts/d9_h4_r9_rigidity.py`, `d9_h4_line_dims.py`, `d9_h4_real_dims.py`, `d9_h4_r7_singular.py` (outputs `*.out`).
- Mechanism under test: (T-D_K), a $P$-line on $H_4=\{p_1=0,6p_4=p_2^2\}$. Test that could fail: is the real locus of $F(H_4)$ Zariski dense (session 1 only checked existence)?
- Audit: sessions 1–2 missed S122.3 (archive Q₄-line lemma): (T-D_K) was already false at $r=9$. It transfers to the new $P$ `[proof-review]`; its mean identity re-checked `[exact]`; rigidity seen on 56 lines `[numerical]`. Also missed: S122.4 (lines on $Q_5$), S123.
- Real local dimension of the real line family: 2 ($r=9$), 4 ($r=7$), 7 ($r=5$); Jacobian rank 6, 6, 7 `[numerical]`. So the test fails at $r=9$ and $r=7$: real lines are not Zariski dense.
- New: at $r=7$ all 30 real lines pass through a singular point of $H_4$ (values $3|3|3$); Jacobian null vector = evaluation there (28/30) `[numerical]`. Conjecture (C7).
- Σ-avoidance lemma `[proof-review]`: for $A_9,S_9,\mathrm{PSL}(2,8),\mathrm{P\Gamma L}(2,8)$, no rational line in $\mathbb P(K_0)$ meets a point with $\le3$ conjugate values (pair-counting: ≤4 such points per line vs. Galois orbit ≥9). Hence (C7) ⇒ no $P$-line on $H_4$ at $r=7$.
- Break point for (C7): the $r=9$ certificate is linear (θ-mean); at $r=7$ the null vector moves with the line, so a nonlinear real certificate is needed.
- Updated: beyond-octics README, CLAIMS (3 rows), INDEX (separate-tracks line). No root acquired; (T-D_K) open only at $r=5$; D9 still open for $A_9$ $r=5$, $S_9$ $r=7$, $r=9$.

<!-- migrated from LOG/2026-12.md line 929 -->
