# Warping a curve through a text picture fill (probe 41)

Route under test: draw a curve → SVG → Text Fill ▸ Picture (the SVG) → Text Effects ▸ Transform →
Copy, Paste Special ▸ Picture (Enhanced Metafile) → recover the curve (Ungroup, or parse the EMF+).
PowerPoint 16.0 build 20527. Scripts in `probes/`: `probe_svgfill.py` (COM pipeline, per-stage
record), `probe_svgfill_matrix.py` (settings matrix with a grid fill, screen + Export + EMF),
`probe_svgfill_ui.py` (same route through the real ribbon/dialogs by UI Automation),
`emfparse.py` (EMF/EMF+ record dissector). Media land in `%TEMP%\svgfill`.

## Findings

1. **The picture fill is never warped. [Measured]** With a straight-line grid as the fill, every
   render (live screen, `Shape.Export`, EMF) shows straight lines. The warp moves only the glyph
   outline, which then *clips* the fill. Checked on Inflate, Wave: Down, Arch, Circle; single block
   and three blocks; fill set by COM and by the UI (Text Fill ▸ Picture... ▸ From a File).
2. **How the EMF holds it.** The warped glyph is an EMF+ `SetClipPath` (a 13-point path for one
   Inflate block). The SVG fill is a *nested EMF* (the SVG converted to vector, the curve kept as
   its own 7-point path) drawn with one `DrawImagePoints` under a diagonal world transform: an
   axis-aligned scale and translate that stretch the picture over the text's (warped) frame. Follow
   Path presets (Arch, Circle) repeat the same `DrawImagePoints` once per glyph with the same
   transform (one global fill, clipped glyph by glyph; not rotated with the glyph, although the UI
   writes `rotWithShape="1"`).
3. **What Ungroup gives back.** The original curve as a freeform with the same node count
   (7 nodes), *not* clipped and not warped, only scaled by the fill's stretch. So the route
   "recovers" an axis-aligned rescaling of the curve, by the fill stretch factors, and nothing more.
4. **Why it seems finicky. [Measured]**
   - *Clipboard race:* Paste Special straight after Copy fails with "Clipboard is empty or contains
     data which may not be pasted here" about half the time under COM; a retry after 0.4–1 s
     always worked (`copy_paste` in `probe_svgfill.py`).
   - *Raster fallbacks:* the EMF is vector only for an SVG fill with no effects. A PNG fill,
     fill transparency, shadow, glow, soft edges, reflection, bevel or a 3-D camera each make the
     fill (or the whole text) an EMF+ bitmap; then Ungroup has no curve to return.
   - *Tile picture as texture* changes the EMF to a texture brush holding a bitmap (raster).
   - UI Ctrl+Shift+G on the EMF picture returns a group; ungroup again to reach the freeform.
5. Screen-only oddity: the live screen render of Wave: Down with three blocks showed the grid
   shifted vertically at a glyph boundary; the EMF of the same state has one untouched transform.
   Not pursued.

The picture-fill route was a hypothesis, never observed working; it is closed by 1–3.

# Round 2: what else can carry a curve through the warp (probes 42, 43)

The warp acts only on geometry the text engine lays out. Each candidate carrier was put in
warped text and checked by render and by Merge-Shapes bake (`probe_warp_carriers.py`, `curve_routes`).

| Carrier | Warped? | Arbitrary curve? |
|---|---|---|
| Text picture fill (any mode, effects, SVG/PNG; out via EMF, SVG, PDF, PNG) | no, clipped only | – |
| Underline (single, wavy, wavy heavy) and strikethrough | **yes**, vector, in the bake | no: fixed band / zigzag. Underline under no-break spaces gives a bare warped band |
| Picture bullet | becomes a solid warped rectangle (picture lost) | no |
| Character bullet, equation (OMML) | yes, as glyphs | no (font glyphs only) |
| Word text box with inline picture | COM refuses any Transform on Word text boxes ("out of range"); untested by UI | ? |
| **Custom font glyph** (`curvefont.py`) | **yes, exactly as any glyph** | **yes** |
| **Dot sampling** (one dot glyph per paragraph) | yes | approximately |

## Route A: the curve as a glyph (exact carrier)

`curvefont.py` builds a one-glyph CFF font (cubic, so a Bézier curve is stored exactly) whose
glyph is the region between the curve and a straight floor; the curve is literally a stretch of
the glyph boundary. Loaded for the session only (`AddFontResourceW`, removed afterwards).
PowerPoint warps it like any glyph; the bake returns the warped curve as cubic pieces.
Error on the curve part vs the ruled-map model (`arclen` mode), curve split into 16 pieces:
Arch: Warped 0.21 pt max / 0.09 rms, Inflate 0.22 / 0.09, Wave: Down 0.60 / 0.29 (Wave's model
is weaker everywhere). Unsplit: 0.46–0.89 pt max, so **subdivide the curve** before building the
glyph: PowerPoint maps nodes almost exactly and approximates each warped piece coarsely.
The large errors (2–12 pt) are all on the glyph's straight floor and sides, not the curve.

UI status: making the font is outside PowerPoint. Windows' built-in Private Character Editor
(`eudcedit.exe`, present) is the only stock UI that draws glyphs, but it is a 64×64 pixel grid
(lattice polygons only) and needs EUDC linking; not tried (it writes `HKCU\EUDC`).

## Route B: dot sampling (inside PowerPoint, approximate)

One `●` (Segoe UI Symbol 8 pt) per sample point, one paragraph each: x by Left Indent, the y
step by Line Spacing Exactly (both plain UI fields), samples sorted by y. The warp sends each dot
to the right place: centroid vs model image of the flat centroid, 25 dots on the S curve,
Inflate 0.08 pt rms / 0.15 max, Arch: Warped 0.32 / 0.54, Wave 0.63 / 0.98. Error is the dot
size plus model error; it gives points of the warped curve, not the curve.

## Verdict under the project's rules (inside PowerPoint, exact)

Routes A (font made outside PowerPoint) and B (sampling) are both ruled out. Inside PowerPoint
the warp only ever receives geometry the text engine lays out from a fixed source: glyph
outlines of installed/cloud fonts, underline/strikethrough shapes, and equation (OMML)
structure. None of these accepts user geometry, so **no exact route applies the warp to an
arbitrary existing curve**. What can be warped exactly is that catalogue, under the pre-warp
controls the text engine offers (size, baseline offset, spacing, Equalize Character Height's
vertical stretch, box size), which is what `GLYPH-CATALOGUE.md` already works with.

## Round 3: every renderer and fill kind (probe 44, `probe_fill_renderers.py`; `t_misc`)

Grid-filled Inflate text through: normal view, Slide Show, Shape.Export, print to XPS, Microsoft
Print to PDF, and real text 3-D (depth 30, bevel, X/Y rotation; `sp3d`/`scene3d` confirmed in
`bodyPr`). Fills: SVG, PNG, tiled, pattern, linear gradient, path ("from shape") gradient.
**No renderer bends any fill.** 3-D projects the clipped flat grid in perspective (lines stay
straight); the path gradient follows the text's bounding rectangle, not the warped outline; XPS
holds the fill as ImageBrush PNGs, the printed PDF as images.

Other text-engine features: highlight is warped (a fixed rectangle band, like underline);
rotated (90°/270°) and stacked text are warped, so glyphs can be rotated by 90° before the warp.
Both are new fixed carriers, not user geometry.

Built-up equations (Alt+= and typed linear format; OMML `rad`, `f`, `groupChr`, `m` confirmed in
the XML) are warped, rules included: radical vinculum, fraction bar and stretched overbrace come
out bent along the Arch: Warped guides, and they bake to vector. The warp lays the equation out
on one line (fraction numerator and denominator end up on the two guides; a 2×2 matrix keeps only
its diagonal visible). Rule lengths vary continuously with the content, but the shapes are still
fixed (straight rules, font glyph pieces); no user geometry.

## Not tried

- eudcedit glyphs (above); embedding the custom font in the deck (File ▸ Options ▸ Save).
- Word through its UI (COM blocks the Transform).
- The screen-only per-glyph fill shift seen with Wave: Down (EMF of the same state is clean).
