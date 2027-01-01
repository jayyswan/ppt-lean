# 2026-12-22 · Claude Code (Opus 5.5) · F5 end to end: P-coefficient sextic from screen-locked Graph drags

- At 100 % scaling, a fixed-layout Graph matches its slide picture within 1 px; activation moves the view vertically only, so targeting uses horizontal bars at the right screen edge `[measured]`.
- End-to-end run (`probe_f5_endtoend.py`): seven targets (√2, √3, ∛2, π expressions) stored as 2.71…5.49, each within +0.003 to +0.018 (Graph's 2-decimal rounding plus about 1 px). The trendline equals the stored values' interpolant to 1e-7; the baked curve's crossing with y = 4 is 3.538, against the exact 3.5452 `[measured]`. The snap step was simulated by script placement.
- Under Jason's Q7 rulings (pixels and stored precision idealized) this realizes P-coefficient sextic graphs. A `poly_graph` generalization in `Defs.lean` remains Jason's decision.

<!-- migrated from LOG/2026-12.md line 976 -->
