# Results: PLAN-probes-screenlock (run 2026-12-22, current Microsoft 365 16.0.20625)

Scripts and raw JSON in `notes/warp/probes/`. COM observes and sets up; mouse/UI actions named where used.
User rulings this session: sliders outside the canvas sidelined (unsure they can be screenlocked), so S0/S1 and
the §3.2 slider catalogue stay *unverified*; screenlocking exactness check dropped; snap-to-grid state not
controlled (it was **on** throughout, so drag lattices below include grid effects).

| Item | Result |
|---|---|
| S3 discovery (shapes/text) | Partial, `S3-discovery.md`. New vs §3.2: Shadow Angle, 3-D Format and 3-D Rotation spinners. Picture/chart/SmartArt panes not covered. |
| **P1** stroke order, warped text | **Negative.** Outline band stays 6.0 pt (median 6.00-6.02, 5th-95th pct 5.85-6.04) under plain, textTriangle, textTriangleInverted, textInflate, textDeflateInflate. One 7.0 pt reading is a thin spot at a junction. Warp then fixed-pen stroke. Raster method (4 px/pt, distance transform). `probe_p1_stroke_warp.py`, `p1_stroke_warp.json`. |
| **P2** stroke leftovers | **Negative for the cases run.** On a 4-point Bézier at 24 pt, compound types (double, thick-thin, thin-thick, triple), round-dot, dash and long-dash all export as **one EMF+ DrawPath on the unchanged 4-point centreline**; compound fractions and dash arrays live in the pen (e.g. double = [0, 1/3, 2/3, 1]). No new geometry. **Not run:** Sketched styles, Brush/Pencil/Galaxy/Rainbow ink pens (freehand input needed). `probe_p2_strokes.py`, `p2_strokes.json`. |
| **P3** vector from 3-D | **Negative.** Orthographic oval/rectangle with extrusion only, bevel with flat camera, bevel with rotation: Shape.Export EMF = one DrawImagePoints bitmap (about 8 MB), WMF likewise, Shape.Export format 6 gives an SVG that is one embedded PNG (no `<path>`), PDF has image XObjects and no shadings. Slide.Export "SVG" and SaveCopyAs SVG are unavailable. Copy-as-picture and Convert-to-shape not tried. `probe_p3_3d_export.py`, `p3_3d_export.json`. |
| **P4a/b** SmartArt placement | **Negative.** Basic Cycle nodes lie on a circle (a = b to 4 digits) at equal angle (72 deg N=5, 45 deg N=8) in 400x400, 600x300 and 700x250; radius follows the shorter side. Basic Radial, Radial Cycle, Continuous Cycle, Block/Text/Nondirectional/Multidirectional Cycle, Radial Venn: circle, same. Basic Venn: fixed 1.30 aspect ellipse-like arrangement that scales with the frame. Gear and Cycle Matrix: not on an ellipse (fit residual 0.7-0.85), fixed shapes scaled. Nothing arc-length or transcendental. **Not run:** drag a node then relayout. Basic Target and Diverging Radial: add-node error, layout not found. `probe_p4_cycle.py`, `probe_p4b_layouts.py`, `p4_cycle.json`, `p4b_layouts.json`. |
| **P5** data-point drag | **Fails in current version** (`P5-graph-object.md`). Graph object (`MSGraph.Chart.8`) embeds, supports XY scatter, an order-6 polynomial trendline (COM) and a data sheet; marker drag does not edit data (XY and line). Older-version test needs Jason's ruling (§4 Q1). |
| **S2** drag targets (subset) | Snap on. Round-rect adjust handle: read value within 0.011 of the pixel-predicted value (three drags). Edit Points node drag (via right-click > Edit Points): node moves landed on a 0.6 pt lattice (pixel = 0.5 pt), errors up to 0.7 pt from the pointer. Rotation, crop, SmartArt offsets, connector handles not tested. `probe_s2_drags.py`, `s2_drags.json`. |

**Net for claim (C):** no hit. No two-curve vector operation, no non-disk pen, no varying stroke width found in
P1, P2 (as far as run), P3. Elliptic track: no arc-length placement in SmartArt (P4). Beyond-octics lead:
marker drag is gone in 365, so §4 (P-sextic graphs) is not available there.

## Addendum (same day, after "keep going until done")

| Item | Result |
|---|---|
| **P3b** Paste Special of the bevelled 3-D oval | Data types 0-19 tried. Type 0 and 11 give the same oval with native 3-D (13 nodes, raster when exported to SVG); 2, 4, 5, 6 give Pictures; 12 gives a `Graphic` (msoGraphic, SVG) whose content is still one embedded PNG (no `<path>`). No vector route. `probe_p3b_paste.py`, `p3b_paste.json`. |
| **S2b** rotation handle | Real drag, snap on, no 15-degree snapping (values non-integer): read rotation 19.76, 47.30, 111.33, 325.13 for pointer angles 20, 47, 113, -35. Within 1.7 degrees; the residual is my estimate of the handle/pointer geometry, so it is consistent with atan2 of the pointer but not a precision test. `probe_s2b_rot_smartart.py`. |
| **S2b** SmartArt node drag, then relayout | Dragging node 1 by (60, 40) px left all node centres unchanged (nodes are not free-draggable in Basic Cycle). Adding a node relaid the six nodes on a circle again (a = b). |
| Not run | Crop and connector-handle drags; Rainbow and other Add-menu pens (Sketched styles are in `Y1c.md`, seeded random); P5 in an older PowerPoint (needs ruling); sliders (sidelined). |

## Addendum 2: ink pens (P2 remainder), `probe_p2_ink.py`, `p2_ink.json`

Method: arm each Draw-tab pen by UI, draw a ring (R = 140 px, 140 mouse samples), Esc, export the ink shape (Type 23)
as EMF and render the slide at 6 px/pt; radial extent of the ink every 10 degrees (1 px = 0.17 pt).

| Pen | EMF content | Radial extent, min / max / mean (pt) | Reading |
|---|---|---|---|
| Pen: Red 0.35 mm | one vector `FillPath` | 0.50 / 0.83 / 0.67 | isotropic within a pixel |
| Fountain Pen 0.5 mm | one vector `FillPath` | 0.25 / 0.58 / 0.45 | isotropic within a pixel (as `Y1c.md`) |
| Brush Pen 1 mm | one vector `FillPath` | 0.83 / 1.17 / 0.99 | isotropic within a pixel; no calligraphic nib |
| Highlighter 6 mm | one vector `FillPath` | 4.25 / 9.08 / 6.53 | anisotropic: rectangular tip, 1:2 (as `Y1c.md`) |
| Pencil 0.5 mm | `DrawImagePoints` bitmap | n/a | raster, not usable |
| Galaxy 0.5 mm | EMF export returned no EMF+ records | 0.83 / 1.17 / 0.98 | textured/raster-like; geometry not recoverable |
| Pen: White 3.5 mm | vector `FillPath` | invisible on white (measured 0) | not measured |

Reading: no curved non-disk pen. The only non-disk pen is the highlighter's rectangle, already known (polygon summand,
`Y1c.md` section 3). Limits: thickness resolution is one pixel (0.17 pt), so a nib anisotropy below about 20 percent in the
thin pens would not show; the vector outlines' point lists were not decoded (the path object did not parse with
`emfparse`), so fine pen shape is unmeasured. Rainbow and other pens from the Add menu were not drawn.

## Review (2026-12-23, Claude Code, the session that wrote the plan)

**Sound and decisive for claim (C):**
- **P1.** A non-affine warp of an offset band would vary its width by tens of percent under Triangle or
  Inflate. The 2 % spread rules that out.
- **P3/P3b.** Every export and paste route of a 3-D shape is raster.
- **P4a.** Cycle layouts use a circle even in very non-square frames, so they place nothing on an ellipse.

**Sound, with a stated limit:**
- **P2.** The EMF records show that compound and dash styles are pen attributes. The widened outline that
  ungrouping produces was not measured for these styles. `Y1c.md` measured it for plain strokes (round pen),
  and compound lines are offsets at fixed fractions, so a non-disk pen there is very unlikely.
- **Ink.** Ink pens are resolved only to one pixel (0.17 pt), and their outlines were not decoded.
- **P5.** The drag test in 365 is negative, and the user found the same by hand. The older-version route
  stays open, pending the ruling in IDEAS §3 Q7.

**Not informative as run, so do not cite:**
- **S2 and S2b.** Snap-to-grid was on and screenlocking was not used. The 0.6 pt node lattice and the 1.7°
  rotation residual describe grid-snapped mouse drags, not screenlocked ones. These rows of plan §3.1 remain
  *unverified*.
- **The SmartArt node drag (S2b) conflicts with the user's deck.** The Compendium's angle n-section moves
  circles inside a Basic Cycle, and adding circles rescales the moved angle in proportion. The probe pressed
  at a node's text centre with the SmartArt frame selected. That press most likely selected the frame or the
  text rather than the shape. Read the result as "drag not achieved", not "nodes not draggable". This does not
  affect (C) or P: the n-section adds no numbers to P.

**Gaps, as recorded:** S0 and S1 (sliders, set aside by the user); S3 for the picture, chart and SmartArt
panes and the on-canvas handles; crop and connector drags; the Rainbow and other Add-menu pens.

**Net:** claim (C) survives every probe aimed at it: warp∘stroke, compound and dash pens, 3-D exports, ink.
That is strong survey evidence, but it is not a proof that no such operation exists. No route to a wall
breakthrough was found in current PowerPoint. The one live lead from the plan is §4 (P-coefficient sextic
graphs through an older PowerPoint), which serves the beyond-octics track, not the wall.

