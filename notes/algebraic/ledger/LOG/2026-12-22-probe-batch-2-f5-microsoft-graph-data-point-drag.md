# 2026-12-22 · Claude Code (Opus 5.5) · Probe batch 2, F5: Microsoft Graph data-point drag works in 365

- Jason ruled (IDEAS §3 Q7): older versions count enough to test; drag values may be idealized to any P-number even under 3-decimal storage; trendline float fit and polyline render idealized as exact.
- No VM or Office 2003 here, but 365 ships the 2003-era Graph engine (`MSGraph.Chart.8`). In place, click a 2-D column twice (series, point), click its top edge, drag the top handle: data sheet 3 → 3.437 `[measured]`. Batch 1's XY/line negative was most likely a selection failure.
- Check 3: order-6 trendline label matches the exact Lagrange coefficients to relative 3e-9 … 1.3e-7 `[measured]`. Check 4: EMF bake is a 147-vertex GDI polyline, perpendicular error ≤ 0.15 pt (rms 0.06 pt) `[measured]`. Check 2 (stored resolution) not measured (run stopped; it took the mouse while the user was working).
- Consequence `[proof-review sketch, screenlock plan §4]`: P-coefficient degree-≤6 graphs drawable, hence (D9) for nonics over P with r ≤ 7. `Defs.lean` not edited; primitive is Jason's call. Results: `notes/ppt-curves/PROBE-RESULTS-batch2.md` (F5); scripts `notes/warp/probes/probe_f5_*.py`.

<!-- migrated from LOG/2026-12.md line 965 -->
