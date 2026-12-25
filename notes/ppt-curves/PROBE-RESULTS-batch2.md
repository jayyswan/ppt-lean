# Results: PLAN-probes-batch2 (run 2026-12-22 local time, Microsoft 365 16.0.20625)

Claude Code (Opus 5.5), local session on the user's PC. Scripts and raw JSON are in `notes/warp/probes/`
(`probe_f*.py`, `f*.json`). EMFs, PNGs and screenshots went to `%TEMP%\svgfill` (`f3_*`, `f3b_*`, `f4b_*`,
`mx_*`) and are not committed. COM was used for setup and read-back; real mouse and keyboard where stated.
`emfparse.py`, `probe_svgfill.py` and `probe_svgfill_matrix.py` were present locally but untracked. They are
committed with this run (plan lesson 4). There is no `fg.py`; nothing imports it.

**Status: F1–F4 and F6 run, all negative. F5: positive in the current 365 Graph engine. A data-point drag edits the data sheet (2-D column), and checks 3–4 pass with idealization. The user ruled the dragged value idealizable to any P-number, even under 3-decimal quantization (IDEAS §3 Q7).**

| Probe | Result |
|---|---|
| **F1** fill follows warp | **Negative** (*measured*). Mostly settled before this plan by `notes/warp/SVGFILL.md` (probes 41, 41b and 44: Inflate, Wave, Arch, Circle; every renderer and export; SVG, PNG, tiled, pattern and gradient fills). The plan missed that note. Gap run here (`probe_f1_fill_warp.py`, `f1_fill_warp.json`): Full Block `█` with a grid fill under Triangle, Inflate, Arch: Warped (`textArchUpPour`) and Curve Up. SVG grid fill: the EMF holds one `DrawImagePoints` of a nested metafile under an affine transform, clipped by the warped glyph path. Tiled: a texture brush holding a bitmap. Gradient: a linear-gradient brush. The screen grab (Triangle) and the Export PNG (Arch: Warped) show straight grid lines cut off by the warped outline. The fill is clipped by the warp, never bent. |
| **F2** snap to nearest point | **Negative** (*measured*; `probe_f2_snap.py`). Snap to grid **off**, snap to objects **on**, both read back from the saved `viewProps.xml` (`snapToGrid="0" snapToObjects="1"`). Smart Guides at the application default. 1.209 px/pt. Targets: an ellipse with 260×170 pt semi-axes, and a cubic Bézier freeform. Real drags of 60–80 steps, released 4 px (about 3.3 pt) or 2 px (about 1.6 pt) off the outline, away from connection sites and extremes. *Line end* (`f2_snap.json`, `f2_snap_2px_line.json`; 12 drags): the end lands within 0.1–0.9 pt of the pointer, and 0.44–3.7 pt from the outline (pointer 1.2–3.6 pt off). It never jumps onto the curve. *Edit Points node of an open freeform* (`f2_snap_4px_node.json`; 6 drags; the node rows in `f2_snap.json` are void, see note 1): 1.8–6.6 pt from the outline. *Straight connector end* (3): not attached (`EndConnected` false), 1.6–5.3 pt off. *Small circle moved bodily* (3): centre 1.3–9.1 pt off; one snapped its top edge to the ellipse's bounding-box top (y = 100). The only snaps seen were to bounding-box edges and to one fixed coordinate (x = 240.000, for a node and a connector at the same target; not identified). None was to the outline, and none to a perpendicular foot. |
| **F3** chart 3-D | **Negative: raster** (*measured*; `probe_f3_chart3d.py`, `probe_f3b_chart3d_svg.py`, `f3_chart3d_p60.json`, `f3b_chart3d_svg.json`). 3-D Line, Area, Column and Pie, plus Surface. Rotation 35, elevation 25, perspective 60 with Right angle axes off; also Right angle axes on (no perspective). Wall/floor grid picture fill on and off. Paste Special EMF: 14–33 MB, the whole plot area one `DrawImagePoints` bitmap. The only vector paths are 4–10-point axis-aligned pieces (legend keys, frames). `Shape.Export` SVG: one `<image>`, 0–2 small `<path>`s. Control: a 2-D column chart exports as pure vector (`FillPath`/`DrawPath`, no image). So chart 3-D is raster even without perspective, and the projectivity question does not arise. |
| **F4** baked animation end state | **Negative** (*measured*; `probe_f4_anim_bake.py`, `probe_f4b_path_select.py`, `f4_anim_bake.json`, `f4b_path_select.json`). Right triangle, custom Bézier motion path (`M 0 0 C 0.15 -0.25 0.35 0.25 0.45 0.05`) plus Spin 360° With Previous. (1) Duplicate slide with Morph: the copy keeps the *start* state (80, 220, rotation 0) and both effects. Morph has no option to apply animations. (2) Slide show, after the animation: Ctrl+C leaves the clipboard empty, and COM reads the static (start) geometry. The show's right-click menu is Next / Previous / … / Pointer Options / End Show, with no copy or select. (3) With the Animations tab active, a click on the end ghost selects the *motion path*: the ghost is part of the path, not an object. COM reports `Selection.Type = 0`; the screenshot (`f4b_*.png`) shows the path selected. The ghost is drawn **unrotated**, so even the preview ignores the Spin. (4) With the path selected, Ctrl+C leaves the clipboard empty and Ctrl+V pastes nothing. The path's right-click menu is Edit Points, Close Path, Reverse Path Direction. The Animation Painter and Lock/Unlock were not opened: they edit animations and make no shapes. (5) Video/GIF export: not run, raster by format. |
| **F5** data-point drag (Microsoft Graph) | **Positive in current 365** (*measured*; no older version needed). User ruling first: older versions count enough to test, and Graph is the 2003-era engine (`MSGraph.Chart.8`, `GRAPH.EXE`) shipped in 365. There is no VM software or Office 2003 media on this PC (Windows 11 Home), so everything ran in 365's own Graph. **Check 1 (drag edits data): passes for a 2-D column** (`probe_f5_graph_coldrag.py`, `f5_graph_coldrag.json`, screenshots `f5_coldrag_edit_*.png`). Graph activated in place (verb Edit); click the column (selects the series), click again (selects the point), click its top edge (handles show along the top), then drag the top-middle handle up. The data sheet cell went **3 → 3.437**. Batch 1's negative (`P5-graph-object.md`: XY and line) was most likely a selection failure: the press took the plot area. XY scatter and line were not re-tested with the 3-click selection; neither was the Open (own-window) verb. **Check 2 (stored value): not measured.** The quantization run (`probe_f5_graph_quant.py`: several drag lengths and axis spans) was stopped by the user because it took the mouse; it saved nothing. The one reading, 3.437, suggests rounding to 3 decimals or to the pixel. **User ruling: idealize the dragged value to any P-number even if it is stored to 3 decimals.** This is stronger than screenlocking, which idealizes pixel quantization but, per the plan's ground rules, not design lattices. **Check 3 (order-6 trendline = interpolant): passes up to floating point** (`probe_f5_graph_trend.py`, `f5_graph_trend.json`). For y = (2,5,3,3,5,2,1) at x = 1..7, the equation label (16 digits) matches the exact Lagrange coefficients 7/240, −49/80, 77/16, −833/48, 3319/120, −203/15, 1 to relative errors 3·10⁻⁹ … 1.3·10⁻⁷ (a floating-point least-squares solve). Idealized as exact, as the user ruled. **Check 4 (bake): passes under the trendline precedent.** Paste Special EMF of the Graph object holds the trendline as a classic GDI `MOVETOEX`/`LINETO` polyline: 147 vertices on integer device coordinates (1 unit = 0.120 pt), 2–3 units apart, over x ∈ [1.002, 6.996]. Mapping data to device coordinates with the 7 marker polygons (residual 0.43 units), the perpendicular distance to the exact interpolant is at most 1.25 units (0.15 pt), rms 0.49 units (0.06 pt). That is category (a) of `P3.md`, the precedent already behind `poly_graph`. **Check 5 (transfer):** moot. The route runs in the current version. **Consequence (for the user, not acted on):** with checks 1–4 and the ruling, every degree-≤6 polynomial graph with P coefficients is drawable (Lagrange at x = 1..7 is invertible; a column chart takes a polynomial trendline over categories 1..n). That is the `poly_graph` generalization of `PLAN-probes-screenlock.md` §4, and by its `[proof-review]` sketch it gives (D9) for nonics over P with a nonreal root (r ≤ 7). `Pptc/Defs.lean` is not edited; a new primitive is the user's decision. |
| **F6** log map on a drawn curve | **Negative** (*measured*; re-run after the user said crashes are acceptable; `probe_f6_logmap.py`, `probe_f6_bisect.py`, `f6_logmap.json`, `f6_inner_freeform.json`, `f6_errorbars.json`). XY scatter, X axis switched to log (`ScaleType` read back −4133). *Route 1, a curve inside the chart:* a freeform Bézier added through `Chart.Shapes` (the COM twin of selecting the chart and using Insert ▸ Shapes) keeps its COM geometry, and its EMF control points are bit-identical before and after the switch (max difference 0), while the series moves to log positions (renders `f6_inner_*.png`). An inner ellipse likewise keeps its geometry. Inner shapes live in chart-area coordinates. *Route 2, series:* straight-line series nodes sit at log positions to 4·10⁻⁸ of the span, with straight segments between them (the control). The smoothed series is rebuilt in screen space as a Catmull-Rom spline through the *logged* nodes (first control point = node₀ + (node₁ − node₀)/3; then node₁ + (node₂ − node₀)/6): a new spline through the data points, not a log image of a curve. *Route 3:* X and Y error bars on the log axis are straight segments (8-point `MLMLMLML` paths). *Route 4:* no other chart element in a scatter chart is a curve besides trendlines (known) and smoothed lines (route 2). **Crashes:** the combined script crashed PowerPoint in `chart.dll` twice (18:40:19, and again on the `--inner` re-run). Each step run alone (`probe_f6_bisect.py`: inner ellipse, inner freeform, PNG/EMF export, error bars, log axis) did not crash. The trigger is probably the data-sheet edit (`ChartData` workbook, `SetSourceData`) combined with inner shapes; not pinned down. |
| §3 cleanups (SmartArt drag; ink outlines) | **Not run** (time and the crash). |

**Notes.**
1. *Edit Points nodes.* Dragging the end node of a straight freeform segment turns the segment into a cubic
   (2 → 4 nodes). An index taken before the drag then names a control point. `f2_snap.json` (written by an
   accidental re-run) has that error in its node rows; `f2_snap_4px_node.json` reads the last node and supersedes
   them. The line, connector and circle rows of `f2_snap.json` are valid.
2. *Pointer offsets in F2.* Connector, circle and later node drags end 1.5–9 pt from the pointer, more than the
   0.1–0.9 pt of the line-end drags. The probe did not separate drag lag from snapping to object edges; the claim
   rests on the distance to the outline, which never fell below 0.44 pt.
3. *COM and motion paths.* A selected motion path reads as `Selection.Type = 0` (nothing selected). Use
   screenshots to confirm a path selection.

**Net for claim (C):** no hit. A warp still acts only on text-engine geometry; fills are clipped (F1). The
chart engine's 3-D is raster (F3), so neither shape 3-D (batch 1) nor chart 3-D gives a vector perspective map.
**No new read-out:** nothing snaps onto an outline (F2), and no animation end state can be captured (F4). The
catenary route is closed too: a log axis moves only data points, so it cannot act on a drawn curve (F6). **The one positive is F5:** the data-point drag works in current 365's Graph, so P-coefficient sextic graphs become drawable under the user's ruling. That serves the beyond-octics track, not the wall.

## F5 follow-up: extracting the curve and numbers (no mouse; `probe_f5_extract.py`, `f5_extract.json`)

The data-sheet values were set by COM to (2, 5, 3.437, 4, 5, 2, 1), standing in for screen-locked drags. Graph 2-D column chart, order-6 polynomial trendline.

| Step | Result |
|---|---|
| Bake: Paste Special EMF, then Ungroup repeatedly (UI: Ctrl+Shift+G) | 56 ordinary PowerPoint shapes: the trendline is **one freeform polyline with 168 nodes**; the 7 columns are filled rectangles; gridlines, ticks and labels are separate shapes. |
| Data → slide map | From the column rectangles: x = 51.913·k + 75.43 pt, y = −42.586·v + 322.57 pt; column residuals 0.045 pt (x), 0.046 pt (y). |
| Curve fidelity | Baked freeform vs the exact interpolant (coefficients 1511/144000, −111/640, 112817/144000, 14099/16000, −264671/18000, 135629/4000, −3741/200): perpendicular distance **max 0.47 pt, rms 0.20 pt**, over x ∈ [1.0006, 7.0011]. Coarser than the raw EMF (0.15 pt), because the bake lands on a grid of about ⅛ pt. Idealized as exact (user ruling). |
| Number read-out | The freeform crosses the level y = 3 at x = **1.127 and 5.781** (node list); the exact roots of p(x) = 3 in [1, 7] are 1.118 and 5.783. Merge Shapes ▸ Fragment of the freeform with a 0.01 pt bar at that level runs without error (fragment vertices not decoded). The baked column heights also read the stored values directly (column 3: 3.434 vs 3.437). |

So, given the drags, the route yields a P-coefficient sextic as an ordinary PowerPoint curve, and toolkit operations act on it.

## F5 follow-up: screen-locking the drag (`probe_f5_screenlock_a.py`, `f5_screenlock_a.json`, screenshots `f5_lockA_*.png`)

The user's technique (Google Slides deck, "Arbitrary rotation via Screen-snap" and "Stars … via Screen-snap"): move the window so the screen edge cuts the canvas. A drag pushed into the edge stops exactly there, because the cursor cannot leave the screen. Snapping geometry to that point lets the clamped drag land on a constructed coordinate. The deck notes that its examples do not work in PowerPoint.

| Item | Result |
|---|---|
| In-place Graph | **Unusable for screen-snap.** At 125 % display scaling the in-place view is drawn about 1.28× the slide view: Graph is a DPI-unaware OLE server (114 vs 89 px per data unit at native size and 100 % zoom), so PowerPoint geometry snapped to the screen edge does not mark the same level as Graph's view. After the PowerPoint frame is moved, PowerPoint also repositions the in-place window. (`probe_f5_screenlock.py`: first attempt; it was stopped by the user because PowerPoint was not focused. Every click and drag is now guarded: foreground and point-ownership checks, or no click.) |
| **Graph in its own window (verb Open): clamp works** | Data (5, 5, 3, 5, 5, 2, 1), 87.75 px per unit. The Graph window was moved 585 px down, partly below the 1920×1080 screen, so the bottom edge (row 1079) cut the columns at about level 3.6. Columns 1, 2, 4 and 5 were each selected as a point and their top handle dragged past the screen. The cursor stopped at y = 1079 every time, and **all four stored exactly 3.6**. No auto-scroll, and the window did not move. Prediction from physical pixels: 3.58–3.60; Graph runs DPI-virtualized, so its internal pixel grid is about 1.25× coarser and not known exactly. Control: an unclamped drag stored 3.278 (3 decimals, like the earlier 3.437). |
| Caveat: automatic axis | Graph rescales an automatic axis when the data maximum changes: it went from 0–6 to 0–4 once the last value-5 column was dragged down. Clamped drags share one level only while the axis is fixed, so a construction must keep it fixed (a column held at the maximum, or a fixed scale). |
| What the clamp gives, strictly | A reproducible value: the level of the screen-edge row, copied exactly into any number of cells. Window positions and Graph's layout are whole pixels, so without idealization the edge can mark only pixel-lattice levels (rationals). P-valued targets come from the user's ruling (IDEAS §3 Q7: idealize the drag value, even under 3-decimal storage), not from the clamp by itself. Tying the edge to a constructed level would need reference geometry inside Graph (gridlines, other columns); not tested. |
| Slide picture vs in-place view at 100 % display scaling (`probe_f5_dpi_match.py`, `f5_dpi_match.json`; no clicks) | A red PowerPoint marker measures the view move on activation: **(−66, 0) px**. Graph's menu bar and toolbars are shorter than the ribbon, so the slide area moves up and does not move sideways. *Default layout:* after that move, the in-place columns still differ from the slide picture by about 1.6 % in scale (49.75 vs 50.55 px per unit): axis-label fonts measure differently on screen and in the picture, which changes the plot area. **Fixed layout** (no tick labels, plot area set to 20/20/360/240 chart pt, axis 0–6): after the move, every column edge agrees **within 1 px** (left edges 0/−1 px, tops and bottoms −66/−67 px against a −66 px move; 37.45 vs 37.30 px per unit). |
| Consequence for targeting | At 100 % scaling with a fixed layout, a level built on the slide is the same level in the in-place view, up to the view move. The move is vertical only, so target along x: a **bar chart** (horizontal bars) clamped at the left or right screen edge is unaffected by the move. Not yet run with the mouse. |

## F5 end to end: a sextic with P coefficients from screen-locked drags (`probe_f5_endtoend.py`, `f5_endtoend.json`, screenshots `f5_e2e_*.png`)

Run 2026-12-22 at 100 % display scaling, under the Q7 rulings (drag value and pixels idealized). Targets: v = (2+√2/2, π, 2+√3, 4+∛2/4, 3√3, 4+√2, √30) at x = 1…7; their interpolant is a sextic with P coefficients.

| Step | Result |
|---|---|
| Edge | A PowerPoint rectangle's right handle was dragged past the screen. The cursor stopped at x = 1919, and the rectangle's right side landed at 768.0 pt, which converts to 1919 px. |
| Calibration | A fixed-layout Graph bar chart, baked (EMF + Ungroup): bar ends fit offset(v) = 11.50 + 62.68·v pt from the chart's left edge, residual 0.16 pt. (Graph kept the object 390 pt wide although 900 was requested, so 83.6 px per unit.) |
| Seven drags | For each k the chart was moved by script so that level v_k sat on the rectangle's side (standing in for the snap), Graph was activated in place, and bar k was dragged past the edge. The cursor stopped at 1919 each time; the view moved (0, −137) px on activation (vertical only, as predicted). **Stored: 2.71, 3.16, 3.74, 4.33, 5.20, 5.43, 5.49.** Error vs target +0.003 to +0.018 (mean +0.011): Graph rounded these drags to 2 decimals here, on top of about a 1 px bias (1 px = 0.012 units). |
| Trendline | Order 6 on the stored values. The equation's 15-digit coefficients match the exact interpolant of the stored values to relative error 4.6e-8 to 1.7e-7. Against the targets' interpolant the monomial coefficients differ by up to 7 % (9.27 vs 8.64 constant term): monomial coefficients amplify the 0.01 value errors badly, which is not an error in the fit. |
| Read-off | Baked trendline: one 168-node freeform. Its crossing with y = 4 is at **x = 3.538**; the targets' exact sextic crosses at 3.5452 and the stored values' interpolant at 3.5222 (numpy roots, double precision). |
| Verdict | **Every step of the pipeline works mechanically in PowerPoint 365 + Graph**: edge, calibration bake, snapped target, clamped drag, trendline, bake, read-off. The numbers agree to about 1 px plus Graph's 2-decimal rounding of drags. With pixels and stored precision idealized (Q7), each step is exact, and the result is the graph of the sextic with P coefficients. Only the snap itself was simulated: the script placed the chart at the computed offset instead of snapping it to a constructed rectangle. |

## F5: making screen-locked drags easier and more consistent (`probe_f5_methods.py`, `probe_f5_edgerect.py`; `f5_methods*.json`, `f5_edgerect.json`)

Same rig as the end-to-end run; target π; bar 4 dragged. Helpers in `_f5_lock.py`.

| Question | Result |
|---|---|
| Repeatability | Five configurations dragged twice each: **every pair stored identical values.** |
| Axis zoom (value-axis window of typed rational width 6, 1, 0.3, 0.1, 0.03 around the target) | The error in px stays constant, so the error in units shrinks with the window, and **Graph's rounding of drag values gets finer with the scale** (2 decimals at width 6, 5 decimals at 0.03). Edge drawn first: π stored as 3.16, 3.146, 3.1426, 3.142, **3.14166** (error 0.8–1.7 px every time; 6.7e-5 at width 0.03). |
| One calibration | With tick labels off and a fixed plot area, level → slide x follows from the axis bounds alone: a bake at window 3.0–3.3 matched the prediction from the 0–6 bake within 0.32 pt. One bake serves every window. |
| Press offset in Graph | A press 3 px inside the bar end added exactly 3 px to the result: Graph's drag is relative (the bar end keeps its offset from the cursor). Press on the end itself. |
| Edge rectangle | PowerPoint's resize is absolute: the side lands at the cursor (768.0 pt = pixel 1919) whatever the press offset or speed (9 of 10 trials). The exception: with other shapes on the slide, a **smart guide** snapped it to 764.25 pt (5 px short), which caused a constant 6 px error in the first methods run. Smart guides have no command id; drawing the edge rectangle **before any other shape** avoids them. The edge can also be drawn as a new rectangle with its corner dragged into the edge (same 768.0 pt). |
| Recipe | (1) Draw the edge rectangle first. (2) Fixed-layout chart (no tick labels, fixed plot area), one calibration bake. (3) For each target: a narrow rational axis window around it, chart placed so the target level sits on the edge, press on the bar end, clamp. (4) Restore a common axis before the trendline. Remaining error about 1 px of the zoomed scale. |

## F5: annotated video of the recipe (`probe_f5_video.py`, `_f5_video.py`, `f5_video.json`; video `f5-screen-snap-demo.mp4`)

Recorded 2026-12-22: the consistency recipe end to end with real mouse actions, with captions for each step, the cursor drawn in, and a 4× magnifier at the screen edge. Axis windows of width 0.3. Stored values 2.7082, 3.1426, 3.733, 4.3158, 5.1974, 5.4154, 5.4786 (errors 0.8–1.4e-3, about 1 px of each zoomed axis). The baked trendline meets y = 4 at **x = 3.5457**; the exact sextic through the targets crosses at 3.5452. The account avatar in PowerPoint's title bar is painted over in every frame (checked by a colour scan of all 1999 frames). The snap step is still script placement.

## F5 without typing or aim: Graph's frame clamp (`probe_f5_nt_explore.py`, `probe_f5_nt_clamp.py`, `probe_f5_nt_snap.py`, `_f5_nt.py`; `f5_nt_*.json`)

Rulings (IDEAS Q7, 2026-12-22): no typed values; aiming a press is not exact; menu picks, spinner arrows, Graph's
sample data and automatic axis are allowed; snapping is exact. Display at 100 %, PowerPoint 365 16.0.20625.

| Finding | Detail |
|---|---|
| Frame resize in PowerPoint only zooms | Resizing the OLE frame (COM or mouse) leaves Graph's chart area unchanged (530 pt); the in-place view is drawn zoomed to the frame. The clamp below works in Graph's own coordinates, so the zoom does not move it. |
| In-place resize is absolute | Dragging the right handle of Graph's in-place hatched border puts the border's outer edge at the cursor (inner window edge 5 px inside); it changes Graph's chart area. Pushed past the screen edge it stops 5 px inside the last column (1914 of 1919), every time. (When this row was written, the claim that this holds for any press on the handle had no data behind it. It is now checked: see the press audit at the end of this file.) |
| Graph clamps a dragged bar at its frame | A bar dragged beyond Graph's window stores the value at a fixed position near the chart area's right edge: releases at 1400, 1600, 1800, 2300 px all stored 117.1 (`f5_nt_linear.json`). Values past the axis maximum are allowed up to that point; inside the window the value is linear in the release. |
| The clamp ignores the press | Presses at the bar end −3, −2, −1, 0, +2 px all stored 117.1 (0.1 = 0.44 px at that scale), `f5_nt_clamp_offset.json`. So the press needs no aim: select the bar, press anywhere on its end handle, drag past the frame. |
| Exact layout without legend and tick labels | Menu picks: Bar, no legend, no tick labels, value axis Auto unticked (frozen at the automatic 0–100). Then plot inside width = chart-area width − 15 pt exactly (7 widths, residual 0), inside left 8 pt, and the clamp sits 7.5 pt right of the plot's inside right edge: stored value V = 100·(1 + 7.5 / (CA − 15)) within Graph's rounding (`f5_nt_clamp.json`). With the legend on, fonts autoscale and the layout is not affine (residuals ±4 pt, `f5_nt_legend.json`). |
| One value, legal end to end | Edge rectangle first (side on the last column); helper rectangle at the constructed left position L; chart dragged by mouse, aimed 2–3 px off, snaps onto the helper (4 of 5; one snapped to another target); in place, right border pushed past the screen edge (lands at 1914); bar dragged past the frame. Stored 101.1, 101.5, 100.9, 101.3, 102.0 vs the formula 101.106, 101.506, 100.904, 101.276, 101.984 (`f5_nt_snap.json`). Chain: L (snapped, P) → frame width = edge − 5 px − L → CA → V, a Möbius function of L with rational constants. |
| 7 points without typing | In Graph's datasheet, select East 1st–3rd Qtr (mouse), Copy and Paste (toolbar) into column E: East becomes a 7-point series of sample values. |

Caveats and open points:
- Graph quantizes the chart-area width to whole points and stores V rounded to about one pixel; both are
  pixel-level idealizations of the kind already ruled.
- The achievable V lie in (100, 100 + 750/IW): the clamp is only 7.5 pt (10 px) past the plot, so with ~1 px storage
  only about ten distinguishable levels per chart width range. Legal under the idealization; poor for a numeric demo.
  Targets are mapped affinely into that interval and the final curve mapped back with rational scale/translate.
- Each of the 7 bars needs its own chart width: shrink, snap, edge-resize, clamp, per bar. Not yet run for all 7
  with the trendline (stopped at 5 % battery).
- Unticking Auto was done by COM (equivalent to the checkbox); the helper rectangle at L was placed by COM as the
  stand-in for its P-construction.

### Self-calibrated full run (`probe_f5_nt_full.py`, `f5_nt_full.json`; `f5_nt_zoomres.json`, `f5_nt_fixedplot.json`)

Layout constants are not assumed: with V/hi = 1 + m/(D − c) (D = edge side − helper side, constructed), c and m are
measured from three calibration clamps whose values are read only as ratios of baked lengths, using an untouched
sample bar as reference (V/hi_c = (len_b/ref_b)·(ref_c/IW_c)). East extended to 7 points by datasheet copy/paste with
the mouse.

- Mechanics: all 10 clamps (3 calibration, 7 targets) ran by mouse: every chart move snapped onto its helper (1–4 tries,
  checked), every in-place border stopped at 1914, every stored value matched V = hi·(1 + 7.5/IW) within Graph's 0.1
  (e.g. IW 414 → 122.17, stored 122.2; IW 305 → 122.95, stored 122.9).
- Calibration failed numerically: baked lengths are quantized to one pixel (0.75 pt) and the clamp sits only ~10 px past
  the plot, so r = V/hi − 1 ≈ 0.003–0.016 came out with errors of the same size (0.0031 for a true 0.010); the fit gave
  c = 262, m = 1.77 (true ≈ 26, 7.5), so the targets were missed (stored t 4.17…5.19 for 2.71…5.48). Graph's stored
  values have the same ~1 px resolution. Exact under the pixel idealization; a numeric demo needs a larger margin.
- Zoom 200/300 does not help directly: the chart (7 categories) then does not fit on screen.
- Next idea, not working yet: a hand-shrunk (fixed) plot area would make the clamp margin hundreds of px, with c, m
  still measured by the calibration. The first attempt did not select the plot area (no change).

### Legend layout: the full self-calibrated sextic works (`probe_f5_nt_full.py`, `f5_nt_full.json`, `f5_nt_readoff.py`, `f5_nt_readoff.json`; `probe_f5_nt_fixedplot.py`)

- A hand-sized (fixed) plot area does not stay fixed: Graph keeps it at the same fraction of the chart (~0.32), so the
  clamp gap still scales with the chart (`f5_nt_fixedplot_200.json`). No gain.
- Legend on with font autoscale off (a checkbox): for chart-area widths >= 345 pt the legend is a fixed 92 pt, the plot
  inside width is CA − 110.5 pt (whole-point rounding), and the clamp sits ~102.8 pt past the plot (at the chart
  area's edge), steady to ±0.2 pt (`f5_nt_fixedplot_legend.json`). Gap 14× the no-legend 7.5 pt.
- Full run (calibration D = 650, 500, 380; legend layout; ALPHA = 1/14, BETA = 1/160):
  - calibration read from baked lengths only (bar length / gridline span; EMF bars are not clipped): r = 0.19364,
    0.27168, 0.39595 vs stored 0.194, 0.271, 0.396; fit c = 121.21, m = 102.59 (residuals ≤ 0.32 pt).
  - 7 targets: stored value/hi − 1 vs designed u: 0.2000/0.1996, 0.2305/0.2306, 0.2730/0.2728, 0.3140/0.3145,
    0.3775/0.3774, 0.3925/0.3930, 0.3970/0.3975; as sextic values p(k): errors +0.0054, −0.0021, +0.0024,
    −0.0065, +0.0013, −0.0067, −0.0067. Two runs gave identical stored values.
  - Trendline (order 6) baked; read as ratios against the East bars (frozen-axis lengths vs final heights). With
    three series the trendline runs through the category centres (the West columns), not the East columns.
    Curve at k = 1..7 within 0.03 of the stored values; crosses y = 4 at 3.5433 (exact sextic 3.5452, stored
    interpolant 3.5521).
- All 10 clamps by mouse: snaps 1–2 tries, every in-place border at 1914. No typed values, no aimed press.
- **What this run does not show.** It tests the step "constructed distance D on the slide → stored value"
  only. The distances themselves were not constructed: Python read the calibration bakes (lengths in pt),
  fitted c and m numerically, computed each D = c + m/u from floating-point targets, and placed the helper
  rectangle at R − D by COM. A person working in the UI has no such step; for an end-to-end demonstration,
  every D must be built from the input lengths by shape operations (snapped sums and differences, and a
  product/quotient construction still to be found and tested), and so must the calibration. Menu picks and
  checkboxes (chart type, legend, font autoscale, axis Auto) were also set by COM; those are allowed UI
  actions and are only stand-ins for clicking them.
- Fast mode (`--fast`: polling waits, 15-step drags, a 0.5 s dwell before releasing a snap; narrow edge
  rectangle): 194 s after setup against ~15 min, `f5_nt_full_fast.json`. Same mechanics (stored − designed u
  within 0.0011); its own bakes gave a slightly different fit (c = 122.08), so the stored values differ from
  the slow run by up to 0.3.

### Coefficient squares in, sextic out; calibration built by mouse (`probe_f5_nt_full.py --fast --squares`, `f5_nt_full_squares_fast.json`)

Ground rule (owner, 2026-12-23): a person may make any shape whose size is a constructible combination of
lengths already on the slide (a·b, a/b, ... of existing segments); everything that carries such a shape into
Graph's data is done in the UI, and nothing is read off.

- Input: slide 2 holds a unit square and seven squares (blue +, red −) for b_0..b_6 =
  √2/2, −π/3, √3/2, ∛2, −e/2, −(1+√5)/4, (ln 5)/2, the coefficients of P(s) in s = (x − 4)/3.
- Resize snapping (`probe_f5_nt_resizesnap.py`, `f5_nt_resizesnap.json`): dragging a rectangle's side handle
  snaps exactly (to float rounding) onto another shape's side, a line, a baked gridline, a baked bar end and
  the baked axis. Not while the live chart lies under the bake (`f5_nt_resizesnap2.json`); hiding the chart
  (Selection Pane) restores it.
- (Superseded 2026-12-24: the edge rectangle R and segment C below are replaced by a reference line drawn at the
  left. See "Reference line on the left" at the end of this file. The rest of this section still describes the run
  it names.)
- Calibration (one clamp at D_cal = 7 unit squares, then a bake; the bake is at slide scale): M = [last
  gridline, clamped bar end] gives m; G = [axis, last gridline] moved until its right side snaps onto R, then
  C = [calibration helper's left side, G's left side] gives c = D_cal − IW. All seven snaps landed:
  m = 102.75, c = 121.5; m/(D_cal − c) = 0.26863 vs the stored 0.269.
- Each target: helper of width c + m/u_k (shortcut: from |C|, |M| and the squares) created anywhere, snapped
  onto R by mouse; chart snapped onto the helper; edge-stopped resize; bar drag. Built widths equal the
  intended ones to one EMU.
- Stored P((k−4)/3) vs the squares' sextic: errors −0.0004, −0.0001, +0.0016, +0.0024, +0.0013, −0.0006,
  +0.0021 (the earlier numeric 3-clamp calibration gave up to 0.008). Baked trendline vs P(s) over [1, 7]:
  max 0.015, rms 0.0065 on a range of 1.19. 222 s after setup.
- Gotchas found on the way: a 14 pt tall rectangle's side handle is missed and the drag moves the shape
  (use ≥ 24 pt); Graph's bars and axis line sit a fraction of a pixel apart, so a side may snap onto either,
  or onto an equal-size match with the plot rectangle (all accepted: same line with pixels idealized); the
  legend box's right edge is 2 px inside the clamped bar's end (aim from outside); a bar beyond a frozen axis
  is clipped and cannot be dragged again (re-freeze the axis after calibration); hidden shapes still attract
  snaps (delete finished segments); moving shapes far off the slide scrolls the view.

### Taking the trendline out as the graph of P, by mouse (`_f5_extract.py`, run by `probe_f5_nt_full.py --squares`; `dev_f5_extract.py`)

The trendline is V(s) = hi(1 + β + αP(s)) over s ∈ [−1, 1]. The last step undoes the stretch and shift in the UI.
Every placement is a snap, and every new length is a rational multiple of the unit (a shortcut shape).

1. Bake the final chart, with value-axis labels on. Keep the trendline and the two gridlines that bracket it,
   v1 = 150 and v2 = 250. Hide the live chart, and move the three pieces up as one block so that no target
   lands near the hidden chart's edges.
2. Group the three pieces. Snap V's top (V is (v2 − v1)/(α·hi) = 88/21 units tall) onto the group's top. Drag
   the group's bottom handle until it snaps onto V's bottom. Ungroup.
3. Snap S's left side (S is 2 units wide) onto the trendline's left end. Drag the trendline's right handle onto
   S's right side.
4. Snap A1 and A2 side by side onto the lower gridline, starting at the trendline's left end. Each is 1 unit
   wide and (hi(1 + β) − v1)/(α·hi) = 110/127 units tall. Their top edge is P = 0, and the side between them
   is s = 0.
5. Copy square b0 from slide 2 and snap it onto the axis at s = 0.

Result of the recorded run (`f5_nt_full_squares_fast_video.json`, `extract`):
- All snaps landed on the first try.
- The extracted curve runs from s = −1.0000 to 1.0000, and A2's right side meets the curve's right end exactly.
- In unit squares, against P(s): max 0.018, rms 0.0069, over P's range of 1.19. This is the same as the
  Python read-off of the bake (0.015 / 0.0065).
- At s = 0 the curve is at 0.7019. Square b0 is 0.7071.

Gotchas:
- A group whose top and bottom are lines has its handles drawn about 8 px outside them. A press on the line
  itself moves the group.
- The hidden live chart's edges still attract snaps.
- Moving a square onto two sides at once often snaps only one axis, with a competing guide pulling the other
  under 1 pt off. Re-drag along the axis that is still off.

### Press audit: which screen-edge stops depend on where the mouse is pressed (2026-12-24; `probe_f5_nt_full.py --jitter SEED [--audit]`)

Question (owner): could any edge stop come out differently depending on where on its handle the mouse is pressed?
Earlier screen-lock routes failed on exactly that.

The two earlier squares runs are no evidence on this. They are identical press for press: the random misses are
seeded, and the edge stops always use the computed handle centre. Two new options:
- `--jitter SEED` presses every non-snap action at a random point: the edge rectangle (±4 px), the border handle
  (anywhere on its 5×5 px square) and the bar end (−3…+2, ±2 px, with the select clicks at 20–80 % of the bar).
- `--audit` repeats the calibration clamp's push and drag from spread presses, in the real chart state. The value
  is reset by COM between drags; that is test harness only.

All at 100 % display scaling (at 125 % the automation's coordinates do not apply).

| Step | Result |
|---|---|
| Graph's in-place border pushed past the screen edge | Press-independent. Pressed at the 4 corners, 4 side midpoints and centre of the 5×5 handle: all 9 stopped at px 1914, chart area 494, plot inside width 383. A press 6 px off centre misses the handle and moves the chart instead: a different, visible action. |
| Bar dragged off the chart (legend layout) | Press-independent. 8 drags with press −3…+2 px across and −2…+2 px down, select clicks at 20–80 % along the bar, releases at 1940/2220/3120 px: all stored 126.8 (and 167.4 at another width, earlier the same day). |
| Snaps (helper, chart, G, C, M, extraction) | Exact onto the intended edge in every run; no near-coincident alternative and no equal-size match was used. The extraction's A1 check accepted anything within 0.75 pt; it is now exact. |
| Edge rectangle pushed past the screen edge → R | **Press-dependent.** Its side stopped at px 1913, 1915, 1916, 1918 or 1919 depending on the press. In a probe at 125 % scaling it also depended on drag speed. |

Seed 1 with the audit (R at 1918, every non-snap press jittered) ran end to end:
- The calibration c came out 120.75 instead of 121.5: R moved by −0.75 pt and c moved with it, as the
  cancellation says.
- The seven stored values were identical to the baseline (209.2, 202.3, 196.8, 187.6, 182.2, 181.7, 180.8), and so
  were the stored-value errors, the read-off and the extraction.

Why R cancels: c = D_cal − IW_cal = R − E + k, where E is Graph's stop and k a layout constant. Each target then has
inside width IW_k = E − (R − D_k) − k = m/u_k. So R can be any fixed line, provided the view does not scroll
horizontally between clamps. The probe now checks that at every clamp. Opening the chart in place scrolls the view
vertically, which is harmless for horizontal lengths.

Flaw found (seed 2, R at 1915): R landed within 1 pt of other snap targets near the screen edge. These were the
bake's outer edges (880.625, 879.125) and the hidden chart's right side (879.0). Sliding G onto R then snapped onto
those every time, even with an exact aim. A person cannot pick between snap targets about 1 px apart without an
aimed press, so the recipe as written is not safe for every press on the edge rectangle. Since R need not be at the
screen edge, the fix is to take the reference line from a shape placed well clear of the chart's edges instead of
pushing it against the screen edge.

### Reference line on the left: nothing pushed against the screen edge in PowerPoint (2026-12-24; `probe_f5_nt_full.py --fast --squares [--jitter SEED] [--audit]`)

The recipe now takes the reference line from a rectangle drawn anywhere at the left of the slide, clear of all
other shapes. Its right side is RP.
- Each helper of width D is snapped with its left side onto RP, and the chart's left side onto the helper's right
  side, so L = RP + D.
- The chart's right side is still fixed by Graph's in-place border pushed past the screen edge, which is
  press-independent (table above). Its plot then has inside width IW = E − L − k.
- Calibration: one clamp with a helper of D_cal = 5 unit squares, then a bake. Two rectangles are snapped onto the
  bake, G = [axis, last gridline] (|G| = IW_cal) and M = [last gridline, bar end] (|M| = m).
- Since IW_cal = E − (RP + D_cal) − k, the chart has IW = m/u exactly when D = D_cal + |G| − |M|/u. Each helper is
  that shortcut combination of D_cal, G, M and the squares.
- RP, E and k all cancel. Gone are rectangle C, the slide of G onto R, and the edge rectangle.

Runs (all at 100 % scaling):

| Run | RP (pt) | Presses | m, \|G\| | Stored (k = 1..7) | Stored − target | Extracted curve vs P |
|---|---|---|---|---|---|---|
| plain | 50.0 | handle centres | 102.75, 351.0 | 209.2 202.3 196.7 187.5 182.2 181.7 180.7 | ≤ 0.003 | max 0.017, rms 0.006 |
| seed 1 + audit | 73.9 | every non-snap press at a random point | 102.75, 327.0 | identical to plain | identical | identical |
| seed 2 | 65.6 | another random set | 102.625, 335.25 | 209.2 202.3 196.8 187.6 182.2 181.7 180.8 | ≤ 0.002 | max 0.018, rms 0.007 |

- Every snap landed exactly on its intended edge.
- Seed-1 audit at the calibration clamp, now with the chart at a fractional-pixel position:
  - Pushing Graph's border from the handle's 4 corners, 4 side midpoints and centre stopped at px 1914 every time
    (chart area 437, inside width 327).
  - All 8 bar drags stored 131.4.
- The 0.1 differences in seed 2 are pixel rounding, not press dependence: seed 1, with entirely different presses,
  reproduced the plain run exactly.
  - Graph rounds the frame's left side to a whole pixel when it resizes in place. The frame moved 0.05–0.41 pt from
    the snapped L; the same shift came out for all 9 audit presses.
  - Graph's plot width is a whole number of pixels.
  - So a different sub-pixel RP can move a stored value by one 0.1 step. Idealized pixels (owner ruling) make the
    model exact.

Automation bug found on the way, now fixed (`_f5_extract.py`): for a group of lines, the side handles are drawn
8 px outside the frame. The script had added that offset to the release as well as the press, putting the cursor
6–10 px past the target. A sweep of releases (`f5_extract_grp_release_sweep.json`, both slides) shows how the
resize actually behaves:
- the group's side follows the cursor;
- a release within 6 px of V's bottom snaps exactly onto it (17 releases, every one that snapped landed at
  0.000);
- a release further away does not snap at all, which is visibly a miss.

The earlier extraction succeeded only because its seeded miss happened to fall inside that radius.

## Can Graph's trendline go above order 6? No path found (2026-12-24; `probe_graph_order7_engine.py`, `probe_graph_order7_dialog.py`; `graph_order7_engine.json`, `graph_order7_dialog.json`)

Why it was worth a look: a polynomial trendline of unbounded degree with P coefficients would make P_Alg real
closed outright (cut the graph at y = 0), and degree 9 alone would settle nonics over P. The lead: in the old
binary chart record the polynomial order and the moving-average period share one byte, and the period can exceed 6.

Data: XY scatter, x = 1..10, so a degree-9 fit would be determined and visible in the equation label.

Engine, by COM (observation only):
- `Trendlines.Add(xlPolynomial, 7)` and `Add(..., 9)`: rejected ("Unable to get the Add property").
- Setting `Order = 7` or `9` on an order-6 trendline: rejected ("Unable to set the Order property"); it stays 6.
- Moving average with Period 9, then Type := polynomial: Order and Period both reset to 2 (label is a quadratic).
  Polynomial 6 -> moving average -> Period 9 -> polynomial: the same reset. In memory, order and period are
  separate values, and a type change resets them.

Dialog, by mouse on the dialog's own spinner arrows and radio buttons (Format Trendline, Type tab; values read by
UIA):
- Order up arrow, 5 clicks from 6: stays 6. Down arrow: 5, 4, 3, 2, then stays 2. No wrap-around.
- Moving Average, Period up arrow to 9, then Polynomial: Order shows 2 (its own spinner), Period still shows 9.
  Order up arrow: 3, 4, 5. OK: COM reads Type polynomial, Order 5, Period 2; label degree 5.

Verdict [numerical/observed, PowerPoint 365 16.0.20625, Graph 8]: Graph validates the order at every entry point
tested (object model, dialog spinner) and does not carry the period into the order. Not tested and outside the
rules anyway: a saved file with the order byte edited to 7+ (it would only show whether the renderer can draw it).
Untested UI corners: undo/redo across a type change, changing the chart type with a trendline in place. Given that
the engine's own setter rejects 7, these are unlikely to differ.

Follow-up the same day (`probe_order7_modern.py`, `probe_graph_order7_corners.py`; `order7_modern.json`,
`graph_order7_corners.json`):
- PowerPoint's modern (Excel-engine) chart, by COM: `Order = 7, 8, 9` all rejected ("Parameter not valid"), even
  though Excel's documentation only says "greater than 1". Both chart engines cap the order internally.
- Graph dialog: holding the Order up arrow for 3 s (autorepeat) stays at 6; six mouse-wheel notches over the
  spinner stay at 6.
- Moving average, period 9, OK: reopening shows Order 2 (Graph reset it), Period 9. Ctrl+Z, Ctrl+Y, Ctrl+Z in
  Graph changed nothing visible in the dialog. Picking Polynomial from there and OK gives order 2 by COM.

Every route that copies a trendline (copy/paste, chart type change, custom chart types) can only carry a value that
already passed this check, so those were not run.
