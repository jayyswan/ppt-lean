# Results: PLAN-probes-batch2 (run 2026-12-22 local time, Microsoft 365 16.0.20625)

Claude Code (Opus 5.5), local session on the user's PC. Scripts and raw JSON are in `notes/warp/probes/`
(`probe_f*.py`, `f*.json`). EMFs, PNGs and screenshots went to `%TEMP%\svgfill` (`f3_*`, `f3b_*`, `f4b_*`,
`mx_*`) and are not committed. COM was used for setup and read-back; real mouse and keyboard where stated.
`emfparse.py`, `probe_svgfill.py` and `probe_svgfill_matrix.py` were present locally but untracked. They are
committed with this run (plan lesson 4). There is no `fg.py`; nothing imports it.

**Status: F1–F4 run, all negative. F5 not run (needs the ruling). F6 not run: its first attempt crashed
PowerPoint (see F6).**

| Probe | Result |
|---|---|
| **F1** fill follows warp | **Negative** (*measured*). Mostly settled before this plan by `notes/warp/SVGFILL.md` (probes 41, 41b and 44: Inflate, Wave, Arch, Circle; every renderer and export; SVG, PNG, tiled, pattern and gradient fills). The plan missed that note. Gap run here (`probe_f1_fill_warp.py`, `f1_fill_warp.json`): Full Block `█` with a grid fill under Triangle, Inflate, Arch: Warped (`textArchUpPour`) and Curve Up. SVG grid fill: the EMF holds one `DrawImagePoints` of a nested metafile under an affine transform, clipped by the warped glyph path. Tiled: a texture brush holding a bitmap. Gradient: a linear-gradient brush. The screen grab (Triangle) and the Export PNG (Arch: Warped) show straight grid lines cut off by the warped outline. The fill is clipped by the warp, never bent. |
| **F2** snap to nearest point | **Negative** (*measured*; `probe_f2_snap.py`). Snap to grid **off**, snap to objects **on**, both read back from the saved `viewProps.xml` (`snapToGrid="0" snapToObjects="1"`). Smart Guides at the application default. 1.209 px/pt. Targets: an ellipse with 260×170 pt semi-axes, and a cubic Bézier freeform. Real drags of 60–80 steps, released 4 px (about 3.3 pt) or 2 px (about 1.6 pt) off the outline, away from connection sites and extremes. *Line end* (`f2_snap.json`, `f2_snap_2px_line.json`; 12 drags): the end lands within 0.1–0.9 pt of the pointer, and 0.44–3.7 pt from the outline (pointer 1.2–3.6 pt off). It never jumps onto the curve. *Edit Points node of an open freeform* (`f2_snap_4px_node.json`; 6 drags; the node rows in `f2_snap.json` are void, see note 1): 1.8–6.6 pt from the outline. *Straight connector end* (3): not attached (`EndConnected` false), 1.6–5.3 pt off. *Small circle moved bodily* (3): centre 1.3–9.1 pt off; one snapped its top edge to the ellipse's bounding-box top (y = 100). The only snaps seen were to bounding-box edges and to one fixed coordinate (x = 240.000, for a node and a connector at the same target; not identified). None was to the outline, and none to a perpendicular foot. |
| **F3** chart 3-D | **Negative: raster** (*measured*; `probe_f3_chart3d.py`, `probe_f3b_chart3d_svg.py`, `f3_chart3d_p60.json`, `f3b_chart3d_svg.json`). 3-D Line, Area, Column and Pie, plus Surface. Rotation 35, elevation 25, perspective 60 with Right angle axes off; also Right angle axes on (no perspective). Wall/floor grid picture fill on and off. Paste Special EMF: 14–33 MB, the whole plot area one `DrawImagePoints` bitmap. The only vector paths are 4–10-point axis-aligned pieces (legend keys, frames). `Shape.Export` SVG: one `<image>`, 0–2 small `<path>`s. Control: a 2-D column chart exports as pure vector (`FillPath`/`DrawPath`, no image). So chart 3-D is raster even without perspective, and the projectivity question does not arise. |
| **F4** baked animation end state | **Negative** (*measured*; `probe_f4_anim_bake.py`, `probe_f4b_path_select.py`, `f4_anim_bake.json`, `f4b_path_select.json`). Right triangle, custom Bézier motion path (`M 0 0 C 0.15 -0.25 0.35 0.25 0.45 0.05`) plus Spin 360° With Previous. (1) Duplicate slide with Morph: the copy keeps the *start* state (80, 220, rotation 0) and both effects. Morph has no option to apply animations. (2) Slide show, after the animation: Ctrl+C leaves the clipboard empty, and COM reads the static (start) geometry. The show's right-click menu is Next / Previous / … / Pointer Options / End Show, with no copy or select. (3) With the Animations tab active, a click on the end ghost selects the *motion path*: the ghost is part of the path, not an object. COM reports `Selection.Type = 0`; the screenshot (`f4b_*.png`) shows the path selected. The ghost is drawn **unrotated**, so even the preview ignores the Spin. (4) With the path selected, Ctrl+C leaves the clipboard empty and Ctrl+V pastes nothing. The path's right-click menu is Edit Points, Close Path, Reverse Path Direction. The Animation Painter and Lock/Unlock were not opened: they edit animations and make no shapes. (5) Video/GIF export: not run, raster by format. |
| **F5** older PowerPoint | **Not run**: needs the user's ruling (IDEAS §3 Q7) and an Office 2003 VM. |
| **F6** log map on a drawn curve | **Not run: PowerPoint crashed** (`probe_f6_logmap.py`). The first attempt crashed PowerPoint in `chart.dll` (Application log, event 1000, 18:40:19; restarted at 18:40:28). The script had just made an XY scatter chart, edited its data sheet, and added a freeform and an ellipse through `Chart.Shapes`, error bars, and a log X axis. The crashing call was not identified. The crash also took down the PowerPoint instance that was open before the session; three AutoRecovered decks came back, at least one probably the user's. Probing stopped so as not to risk them. The script now skips the chart-internal shapes unless run with `--inner`. Re-run once no unsaved decks are open: first without `--inner` (routes 2–3: straight and smoothed series, error bars), then route 1 (`--inner`, or by hand: select the chart, Insert ▸ Shapes, then switch the X axis to log). |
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
catenary route (F6) and the older-version route (F5) are still open.
