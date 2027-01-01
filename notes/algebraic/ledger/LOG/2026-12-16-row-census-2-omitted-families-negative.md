# 2026-12-16 - Claude Code (Opus 5.5) - Row census 2: omitted families, negative

- **Front:** `FRONTS/totally-real-nonics.md` (P8 checkpoint; `Cubic-type-rows.md` §5 reopening test)
- **Decision (Jason):** extend the cubic-type census to the families it left out. Chosen over the
  `real-points` audit, P8 (a) and Lead E.
- **Outcome `[proof]`:** Lemma T′, the gap lemma for any polynomial readout of degree $m$: translation fixes the centred
  $a_1..a_{m-1}$ and moves $a_m$. So a weight-3 generator needs $m\ge4$, impossible for $mn=9$ except
  line × degree-9 curve. Dimension bound $\dim R\le r+p-6$, with a table of family dimensions.
- **Outcome `[exact mod p]`:** `scripts/CT_row_census2.py`.
  - **Coverage:** 101,204 pairs; 1,092 new degree-9 rows. Partners: PH-cubic and parabola offsets
    (implicit quintic and sextic), generic $\mathbb Q$-quintic and $\mathbb Q$-sextic graphs, and 81 power curves.
    Readouts: the offsets, the $\mathbb Q$-graphs, the circle, plus all the old ones. A "thru" variant gives
    marked-point nonic rows.
  - **Result:** no new row with $\dim R\ge6$ except quartic graph × $y^2=x^9$, which has no generator
    of weight $\le10$. Every offset, $\mathbb Q$-graph and circle row has $\dim\le5$.
  - **Bézier offset:** line × the offset of a general Bézier, through a marked $P$-point, has $\dim 6$
    and no generator of weight $\le9$ (`scripts/CT_bezoffset_line.py`).
  - **Ellipse offsets:** ruled out by counting. A circle meets the two-sided ellipse offset in 12 points.
- **State:** the $P$-linear-space mechanism is closed for every one-readout crossing in the toolkit.
  Reopening it needs a new constructor with $p\ge6$ and degree $\le4$. P8 options left: (a), (c).
- **Artifacts:** `notes/algebraic/Row-census-2.md`; `scripts/CT_row_census2.py` (+ `_pow_out.txt`,
  `_rest_out.txt`), `CT_census2_parse.py`, `CT_bezoffset_line.py`.

<!-- migrated from LOG/2026-12.md line 239 -->
