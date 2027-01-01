# 2026-12-22 · Claude Code (Opus 5.5) · F5 follow-ups: Graph curve extraction and screen-lock

- Extraction (`probe_f5_extract.py`): Paste Special EMF + Ungroup turns a Graph column chart with an order-6 trendline into ordinary shapes; the trendline is one 168-node freeform within 0.47 pt (rms 0.20) of the exact interpolant; its crossings with a level line match the exact roots to polyline resolution `[measured]`.
- Screen-lock (`probe_f5_screenlock_a.py`), Graph in its own window pushed partly below the screen: four column drags clamped at the bottom edge all stored exactly 3.6, with no auto-scroll `[measured]`. The in-place view is unusable (DPI-unaware OLE server: drawn 1.28× the slide view; repositioned when the frame moves). Caveat: an automatic axis rescales when the data maximum changes.
- Strictly, the clamp copies one pixel-row level reproducibly; P-valued targets rest on Jason's idealization ruling (IDEAS §3 Q7). Results: `notes/ppt-curves/PROBE-RESULTS-batch2.md` (F5 follow-ups).

<!-- migrated from LOG/2026-12.md line 971 -->
