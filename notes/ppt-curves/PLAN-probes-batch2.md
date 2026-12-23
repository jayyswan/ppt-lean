# PLAN-probes-batch2: second batch of PowerPoint probes (long shots for claim C, new read-outs, separate tracks)

Written 2026-12-23 (Claude Code) for a local session on the user's PC, with PowerPoint automation (VBA/COM,
UI Automation). Desk plan: nothing here has been run. Statements about what PowerPoint does are expectations,
marked *expected*; only a probe can confirm them.

**Read first:** `PLAN-probes-screenlock.md` §0–§1 (ground rules, claim (C), why it matters) and
`PROBE-RESULTS-screenlock.md`, including the review at its end (what batch 1 established and which results
are not usable). This plan does not repeat batch 1.

## 0. Ground rules and lessons from batch 1

**The rules:**
- Constructions are UI-only: clicks, menus, drags, the fill handle. No typed numbers. Everything stays
  inside PowerPoint.
- COM, VBA, UI Automation and saved XML are for **setup and observation only**. A step that can only be done
  through COM is "not UI-reachable": record it anyway.
- **Screenlocking** (the user's technique) makes any free drag land exactly on a `PConstructible`
  coordinate. Storage quantization (EMU and the like) is idealized away.

**Lessons from batch 1, which apply to every probe here:**
1. **Turn snap-to-grid off** (View ▸ Grid Settings) before any drag test, and record its state in the output.
   Batch 1's drag results (S2) were unusable because snapping was on.
2. **Do not use `SetForegroundWindow`** with an Alt-key tap: it disconnected the COM proxies. The working
   pattern is in `notes/warp/probes/warplab.py` (`Lab`, `win.Activate()`, pywinauto `set_focus()`).
3. **Press on the object itself, not its text or frame.** Batch 1's SmartArt drag most likely selected the
   frame or the text, and recorded "not draggable" in error.
4. **Before calling something raster, decode it.** A vector EMF holds `FillPath`/`DrawPath` records with
   point lists; raster shows up as `DrawImagePoints`, or as an SVG holding only an embedded PNG. Batch 1's
   probes import `emfparse` (`from emfparse import dissect`), but `emfparse.py` was **never committed**. Look for
   it in the local probes folder on the PC, or rewrite it; the method is in `notes/algebraic/Y1c.md`. Commit it
   to `notes/warp/probes/` this time, along with any other helper the scripts import (e.g. `fg.py`).
5. **Save scripts and raw JSON** in `notes/warp/probes/`. Write results to `notes/ppt-curves/PROBE-RESULTS-batch2.md`,
   using the same table format as batch 1. Give every row *measured*, *negative*, *not run* (with the reason)
   or *inconclusive* (with the reason).

**Time box:** about one hour per probe. Stop at the first decisive negative.

## 1. What each probe bears on

| Probe | Uniform statement it tests | Outcome that changes something |
|---|---|---|
| F1 fill follows warp | Claim (C): no vector operation that combines two curves | A fill that bends with the warp and comes out as vector: warps become an operator on arbitrary curves |
| F2 snap to nearest point | Toolkit read-outs (crossing, arc length, bounding box) are complete | Snapping to the foot of a perpendicular: a new read-out (critical points of distance) |
| F3 chart 3-D | No vector projective (perspective) map exists | Vector perspective output: tangent-from-a-point read-outs; the tan(ψ/2) link for the elliptic programme |
| F4 baked animation end state | Animations have no read-out channel | A baked end state of a combined motion path and spin: a new curve family (rotation tied to arc length) |
| F5 older PowerPoint | Separate track `notes/beyond-octics/`: P-coefficient sextic graphs | All five checks pass: nonics over P with r ≤ 7 close on paper (`PLAN-probes-screenlock.md` §4) |
| F6 log map on a drawn curve | No hyperbolic read-out (`S43.1′`, CLAIMS) | A log axis applied to a non-trendline curve gives the catenary, which lifts the [−1, 1] restriction |

Claim (C) is the only statement here whose failure would bear directly on the wall. F2, F3 and F6 would add
read-outs or engines with a bounded number of parameters: useful, but they do not move the wall by themselves.
F5 serves the beyond-octics track.

## 2. The probes

### F1. Does a fill bend with the text warp? (run first)

**Why.** Text warps (`Pptc/Warp/`, the `text` constructor) act only on glyph outlines. If a picture fill
inside the text were warped with it, any curve could be put through a warp: as an EMF picture used as the
fill, or as the fill's own outline. That would make warps an operator on arbitrary curves, which is
curve-into-curve composition.

**Setup:**
1. Make a test picture: a square grid of lines, and a single cubic Bézier. Draw them as shapes, then Copy ▸
   Paste Special ▸ Picture (Enhanced Metafile), so the picture is vector.
2. Make a WordArt text box with one wide glyph (`█` U+2588 in Consolas, or `●`). Use Text Fill ▸ Picture,
   and choose the grid picture. Also try Texture fill, and a gradient fill as a control.
3. Apply Transform ▸ Triangle, Inflate and Arch Up in turn. Try both "Tile picture as texture" on and off.

**Read-outs:**
- Render the slide at 6 px/pt. Do the grid lines bend? Compare them with the warp model
  `notes/warp/TEXT-WARP-THEORY.md` applied to the grid.
- If they bend, take the text out as vector by three routes, and decode each:
  (a) copy, Paste Special as EMF, ungroup twice; (b) Merge Shapes ▸ Fragment with a dummy shape;
  (c) Save as SVG or PDF.

| Outcome | Meaning |
|---|---|
| Fill stretched per glyph box, not bent (*expected*) | Negative. Record it. |
| Fill bends, but every export is raster | The geometry exists but cannot be read. Note it. |
| Fill bends and comes out as vector paths | **Hit against (C).** Fit the map against the warp model. Test whether it repeats: put the warped result back in as a fill and warp again. |

### F2. Does any drag snap to the nearest point of a curve?

**Why.** The current read-outs are a coordinate of a unique crossing, an arc length, and a bounding-box edge.
A bounding-box edge is where the curve is extreme in one direction. A snap to the nearest point on a curve
would find where the distance to a given point is smallest: a new read-out.

**Setup** (snap-to-grid **off**, View ▸ "Snap objects to other objects" **on**): a large ellipse and a large
freeform Bézier as targets. Drag each of the following slowly toward the outline, away from vertices and
connection sites. Use real mouse drags, about 60 steps.
- an Edit Points node of another freeform;
- the end of a straight line;
- a connector end (straight and elbow);
- a small circle's centre (Smart Guides).

**Read-outs:** for each drag, read the final coordinates by COM. Check (i) whether the point lies on the
outline (distance below 0.05 pt) and (ii) if so, whether it is the foot of the perpendicular from the pointer
position. Release at 3 different pointer positions.

| Outcome | Meaning |
|---|---|
| Snaps only to vertices, connection sites, edges of the bounding box or grid (*expected*) | Negative. |
| Snaps onto the outline at the perpendicular foot | **New read-out.** Record precision and which objects snap. |
| Snaps onto the outline by some other rule | Fit the rule (horizontal or vertical projection, nearest flattened vertex, …). |

### F3. Chart 3-D: is it vector, and is it projective?

**Why.** Shape 3-D renders as raster in every export (batch 1, P3/P3b). The chart engine draws its own
3-D (Format Chart Area ▸ 3-D Rotation: X, Y, Perspective, "Right angle axes" off). If its output is vector,
PowerPoint has an exact perspective map on vector geometry. That would turn bounding-box read-outs into
"tangent line from a point" read-outs and add 2 parameters per curve. For the elliptic programme it is the
missing tan(ψ/2) link (`notes/warp/FIRST-KIND-IDEAS.md` §4, §6 item 2).

**Setup:**
1. 3-D Line, 3-D Area, 3-D Column and 3-D Pie charts. Data comes from the fill handle only.
2. Set rotation and Perspective with the spinners, and switch off "Right angle axes".
3. Also give the back wall and the floor a picture fill, using the vector grid from F1.

**Read-outs:**
- Copy the chart, Paste Special as EMF, ungroup twice. Decode whether the series, walls and picture fill
  are vector.
- If they are vector, test projectivity. Take 6 or more corresponding points: wall-grid corners, or column
  corners with known data coordinates. Fit a homography (8 parameters) and, separately, an affine map
  (6 parameters). Compare the residuals; record EMU-level agreement or failure.
- Also check whether a straight line on a wall stays straight (projective maps keep lines straight).

| Outcome | Meaning |
|---|---|
| Raster | Negative. Record the route. |
| Vector, affine fit as good as projective | Chart 3-D is affine only. Negative for this purpose. |
| Vector, projective fit at EMU level, affine clearly worse | **Exact perspective map found.** Then test which inputs it carries: chart series only (data-limited), or also picture fills, which would carry any curve as an EMF picture. |

### F4. Can an animation's end state be baked into a shape?

**Why.** An object with a motion path plus Spin ends at a rotation tied to how far it travelled along the
path. A baked end state would be a new kind of construction step. Batch 1 and `notes/ppt-curves/P4.md`/`P5.md`
found no read-out from animations, but nobody looked for a way to bake the end state.

**Setup:** an asymmetric shape (e.g. a right triangle) with a curved motion path (a Bézier drawn as a
custom path), plus Spin of 360° playing "With previous".

**Routes to try, recording what each produces:**
1. Morph: duplicate the slide, and check whether any option snaps the duplicate to the animated end state.
2. In slide show, at the end of the animation, copy or select the object (Ctrl+C, or the pen tools), and look
   for any way to get its current geometry.
3. The motion path's end "ghost" in the editor: can it be selected, copied or converted?
4. The Animation Pane, the Animation Painter, and "Reverse path direction" combined with "Lock/Unlock".
5. Export ▸ Create a Video or Animated GIF (raster, *expected*). Record it only to close the route.

| Outcome | Meaning |
|---|---|
| No route bakes the end state (*expected*) | Negative. Record each route tried. |
| A route produces a vector shape at the animated end state | **New step.** Measure its exactness, and whether position along the path is by arc length or by the Bézier parameter. |

### F5. Older PowerPoint and Microsoft Graph's data-point drag

**Do not start until the user has ruled** on whether constructions in older versions count (IDEAS §3 Q7) and
has a licensed copy of Office 2003, run in a virtual machine. The user confirmed by hand that in current
Microsoft 365 the Graph object's marker drag does not edit data.

The five checks are in `PLAN-probes-screenlock.md`, probe P5:
1. the drag edits the data sheet;
2. the stored value is exact under screenlocking;
3. an order-6 polynomial trendline through 7 points is the exact interpolant;
4. Paste Special as EMF, then ungroup, gives a vector curve on the polynomial;
5. the baked curve survives opening the file in current PowerPoint.

Also: list any chart, drawing or text feature in 2003 that later versions removed, and test each against
claim (C) only if it touches curves.

### F6. A log map on a curve that is not a trendline

**Why.** Let X = e^x. Then 2·cosh x = X + 1/X. The curve Y = X + 1/X is a shear of y = 1/x: map (u, v) on
uv = 1 to (u, u + v). Since y = 1/x is `power_law(−1)`, this curve is drawable. So a log-x map applied to it
gives the catenary y = 2cosh x. The catenary gives a hyperbolic read-out, which removes the [−1, 1] restriction
on Chebyshev and Engine S read-outs (CLAIMS `S43.1′`; `FRONTS/engines-and-ppt-primitives.md` §2, catenary row).
Chart log axes act only on trendlines (`notes/log-axes/SURVEY.md`), and no trendline family contains X + 1/X.
The question is whether any drawn, non-trendline curve can be put under a log axis.

**Routes to try:**
1. A shape or picture inserted *inside* a chart (select the chart, then Insert ▸ Shapes). Does it rescale
   when an axis is switched to log scale, or stay in chart-area coordinates (*expected*)?
2. Scatter series drawn as straight lines between many fill-handle points: record whether the plotted
   polyline is logged point by point. This is exact at the data points only, so it is not a curve map. Record
   it as a control.
3. Error bars, high-low lines, drop lines, up/down bars on log axes: these are straight segments. Check
   whether any of them is curved on a log axis.
4. Any other chart element that is a curve, other than a trendline or a smoothed series. List it, put it on a
   log axis, and check whether it stays a curve.

| Outcome | Meaning |
|---|---|
| Only trendlines and data points follow the log scale (*expected*) | Negative. |
| A drawn curve follows the log scale exactly | **Catenary reachable.** Check exactness against y = log-x image of the curve, then report for a ruling (log axes are not in `Defs`; that is the user's decision). |

## 3. Optional cleanups from batch 1 (only if time remains)

- **SmartArt node drag, done properly** (lesson 3): click the circle's edge to select the circle shape,
  then drag. Check that the Compendium's n-section reproduces: add circles and confirm the moved angle is
  rescaled in proportion. This has no wall value; it corrects batch 1's record.
- **Ink pens:** decode the vector outlines of the Brush and Fountain pens (batch 1 could not parse the path
  object). This gives the nib shape below the one-pixel resolution.

## 4. Reporting

- Results go in `notes/ppt-curves/PROBE-RESULTS-batch2.md`, with one table row per probe and route.
- Add 5–15 lines to `notes/algebraic/ledger/LOG/2026-12.md` (or the current month): date, agent/model, probe,
  outcome with tag, file paths.
- Update the lead in `notes/algebraic/ledger/IDEAS.md` (the "Toolkit probes and screenlocking" entry) and
  `FRONTS/engines-and-ppt-primitives.md` §5. Change CLAIMS only if a new primitive is confirmed.
- **Do not edit `Pptc/Defs.lean`.** A new primitive is the user's decision.
- Commit and push to `main` (the user's standing preference), after checking that the git author is not a
  personal email address (AGENTS.md §4).
