# 2026-12-22 · Claude Code (Opus 5.5) · Probe batch 2 run (local PowerPoint 365): F1–F4, F6 negative

- Results: `notes/ppt-curves/PROBE-RESULTS-batch2.md`; scripts `notes/warp/probes/probe_f*.py`, JSON `f*.json`. Also committed the untracked helpers `emfparse.py`, `probe_svgfill.py`, `probe_svgfill_matrix.py`.
- F1 (fill follows warp): negative `[measured]`. Already settled by `notes/warp/SVGFILL.md` (probes 41/44); gap run under Triangle, Arch: Warped and Curve Up. The fill is clipped by the warped glyph, never bent.
- F2 (snap to nearest point): negative `[measured]`. Snap to grid off and snap to objects on (from viewProps). Line ends, Edit Points nodes, connector ends and circle centres released 1.2–3.6 pt off an ellipse or Bézier outline never land on it (closest 0.44 pt). Only bounding-box and fixed-coordinate snaps.
- F3 (chart 3-D): negative `[measured]`. Every 3-D chart type is a bitmap in EMF and SVG, with or without perspective; the 2-D control is vector. No vector perspective map.
- F4 (animation end state): negative `[measured]`. Duplicate/Morph keeps the start state; slide show Ctrl+C copies nothing; the end ghost is part of the motion path (drawn unrotated) and copies nothing.
- F6 (log axis on a drawn curve, catenary route): negative `[measured]`. A freeform inside the chart keeps bit-identical EMF control points when the X axis goes log; only data points move. The smoothed series is a Catmull-Rom spline recomputed through the logged nodes; error bars stay straight. The combined script crashed PowerPoint in chart.dll twice (the user allowed crashes); no single step crashes alone.
- F5 not run (ruling, IDEAS §3 Q7).
- Claim (C) unchanged; CLAIMS unchanged.

<!-- migrated from LOG/2026-12.md line 955 -->
