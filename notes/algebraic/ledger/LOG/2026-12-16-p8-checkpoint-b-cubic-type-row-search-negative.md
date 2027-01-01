# 2026-12-16 - Claude Code (Opus 5.5) - P8 checkpoint (b): cubic-type row search, negative

- **Front:** `FRONTS/totally-real-nonics.md` (P8 session-124 checkpoint, option (b); `S123.2`)
- **Outcome `[proof]`:** Lemma T. In a crossing read out by the parameter of a polynomial cubic,
  against any translation-closed cubic partner, translation moves $f$ by degree exactly 6. So the
  centred $a_3$ varies on every orbit, and no such row is of cubic type. This covers D_K, fact 5, and
  Bézier × each power cubic.
- **Outcome `[exact mod p]`:** `scripts/CT_row_census.py`.
  - Coverage: 373 degree-9 rows on 51 readout curves. The readouts are power curves $(t^a,t^b)$,
    $|b|\le9$, in charts $t$ and $1/t$, plus Bézier and quartic graph in chart $s$. Partners: line,
    conic, Bézier, rotated quartic or $T_6$ graph, egg, piriform, and 12 power curves, each with
    orientation variants.
  - No row is flagged. Rows with $\dim R\ge6$ have no weight-3 generator. Rows with weight-3
    generators have codimension 4 ($V_4$, odd engine, $x^3y=1$ × $T_6$).
  - Controls: D_K gives $\{4,5\}$ and T1 gives $\{1,2,3,4\}$.
- **Nearest miss `[proof][numerical]`:** $y^2=x^5$ × $y=-A_4(x)/B_2(x)$, chart $1/t$, is exactly
  $\{p_1=p_3=0\}$.
  - One real cubic root then gives every nonic over $P$.
  - Checked at 60 digits on a totally real nonic: 9 real crossings $=1/w_i$
    (`scripts/CT_nearest_miss.py`).
  - Blocked only by the Dec 10 ruling against rational graphs above 1/1.
- **State:** of P8's options, (b) is closed. (a) $F(Q_5{}_K)$ is general type if $Q_5$ is smooth
  (`[recalled]` formula, $K_F=\mathcal O(7)$; singularities not checked). (c) re-target remains.
- **Artifacts:** `notes/algebraic/Cubic-type-rows.md`; `scripts/CT_row_census.py` (+ `_out.txt`),
  `scripts/CT_nearest_miss.py`.

<!-- migrated from LOG/2026-12.md line 214 -->
