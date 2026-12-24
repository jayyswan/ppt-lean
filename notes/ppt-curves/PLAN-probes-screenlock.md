# PLAN-probes-screenlock: UI probes for curve-combining operations, and where exact drags help

**Status 2026-12-23: run on PowerPoint 365. Results in `PROBE-RESULTS-screenlock.md` (with a review at its end). P1–P5 were negative; S0/S1 were set aside; S2 is not informative (snap on, no screenlocking).**

Written 2026-12-22 (Claude Code), at the user's request. Desk research only: no PowerPoint was run in
this session. Everything marked *to verify* is recalled from the ECMA-376 schema or from general knowledge of
Office and must be checked in the UI before anyone relies on it. The probes are meant for a local session on the
user's PC, where PowerPoint automation (VBA/COM) is available.

Sources read: `Pptc/Defs.lean`; `notes/algebraic/Z4.md`, `Y1c.md`, `Z1.md`; `notes/3d/M1–M4.md`, `R1.md`;
`notes/ppt-curves/SUMMARY.md`; `notes/warp/FIRST-KIND-IDEAS.md`; `notes/log-axes/SURVEY.md`;
`notes/beyond-octics/README.md`; two decks the user supplied (the "PowerPoint Construction Compendium" and
its addendum: arc division, parallel curves, `a^b` from charts, slope at a point, SmartArt n-section).

## 0. Ground rules

- **Constructions are UI-only.** Clicks, menus, galleries, spinners, drags and the fill handle count. Typing
  numbers does not. Everything stays inside PowerPoint.
- **VBA/COM and saved XML are for observation only:** reading positions, node lists and stored values. A
  capability that needs COM to *set* something is "not UI-reachable". Record it anyway, marked as such.
- **Screenlocking** (the user's technique; a write-up is in progress). Moving and cropping the window lets a
  free drag land exactly on any `PConstructible` coordinate. Here it is treated as: *any continuous drag can
  take any P value*. Storage quantization (EMU, 1/60000°, 1/1000 %) is idealized away, as for shape positions.
  **Design lattices are not idealized away.** These are controls that store integers by design: whole
  percent, whole degrees, 0.5 pt spinner steps. Whether a given slider is a lattice is measured in probe S0
  below.
- **Relevance gate (AGENTS.md §5).** Every probe is a counterexample search for one uniform claim, stated
  in §1. Probes 4 and 6 serve the separate tracks (elliptic functions, `notes/beyond-octics/`). They are
  labelled as such.

## 1. The uniform claim, and why a hit would matter

**Claim (C).** PowerPoint has no UI operation with vector output that combines two curves into a new curve.
That means no pointwise sum, no Minkowski sum with a curved pen other than a disk (or ellipse), and no
stroke of varying width. The repo's diagnosis rests on (C): `Z4.md` (Lemma S: every curve constructor is
unary), `Y1c.md` (only round pens and polygonal summands), and the parameter bound of front 5 §4 (G2/Q3).

**Why a hit would matter (sketch, `[proof-review]`, unaudited).** An offset is the Minkowski sum with a disk.
On the disk, the point with tangent slope m is (−m, 1)/√(1+m²), so each offset brings in a new square root
and the degree doubles. Take instead a pen whose point-of-slope-m is polynomial in m. On the power curve
y = c·x^(1+1/j), which is drawable (`power_law` plus scaling), the point of slope m has
x = (m / (c(1+1/j)))^j.

- A Minkowski sum adds points of equal slope. So a sum of such arcs for j = 1..n gives a curve
  (A(m), B(m)) with A(m) = Σ a_j m^j. Here a_j = (c_j(1+1/j))^(−j) is any positive P-number, and
  B′(m) = m·A′(m).
- Concave summands supply negative a_j, but only locally, where the sum's boundary is a fold.
- Crossing with x = x₀ (`restrict` isolates one crossing) reads y = B(m). Then gcd(A − x₀, B − y) over P
  recovers m.
- So real roots of arbitrary polynomials over P would follow, with degree and parameter count growing
  together. Offset towers give about 3·log₂(degree) parameters (front 5 §4).
- A pointwise sum of two graphs works the same way, by summing the monomial graphs c·x^n.

So a single positive answer against (C) would very likely settle the wall. This is why (C) is worth probing,
even though the odds are low.

## 2. Probes for claim (C)

Time box: about one hour each. Readouts: freeform nodes via
`For i = 1 To s.Nodes.Count: p = s.Nodes(i).Points: Debug.Print p(1,1), p(1,2): Next`, saved-copy XML, and
EMF records parsed as in `notes/algebraic/Y1c.md`.

### P1. Stroke order on warped text (cheapest)

Setup:
1. A glyph with curved contours (e.g. `●`, `O`), Text Outline 6 pt, Transform warp Triangle or Inflate.
2. Fragment the text with a dummy shape. Separately, paste as EMF and ungroup twice.
3. For about 50 points on the inner and outer outline, compute the distance to the warped centre outline.
   The warp model is in `notes/warp/TEXT-WARP-THEORY.md`.

| Outcome | Meaning |
|---|---|
| Band width constant (= 3 pt) | PowerPoint warps the glyph, then strokes it. Nothing new. |
| Band width varies | PowerPoint warps the offset band. That gives warp∘offset, a non-affine map applied to offset curves, which is a new curve family. Check whether the band is exactly the bilinear image of the offset. It does **not** break (C) or the parameter bound by itself. |

### P2. Leftovers in the stroke-to-EMF pipeline

`Y1c.md` covered caps, joins, compound basics, arrowheads and the highlighter. Remaining:
- compound types (double, thick-thin, thin-thick, triple) on a strongly curved Bézier, at large widths;
- round-dot and long-dash patterns with round caps;
- the Sketched line styles (2021+; probably pseudo-random, so they would fail exactness);
- the remaining ink pens: Brush, Pencil, Galaxy, Rainbow. The centreline is freehand, but the pen shape
  is what is tested.

Test: every outline vertex lies at a constant distance from the centreline (disk pen), or else fit a
support function h(n).

| Outcome | Meaning |
|---|---|
| All disks or polygons | (C) unchanged. |
| A curved pen that is not a disk | Hit. Measure the pen's support function. If its point-of-slope-m is rational in m, §1 applies. |

### P3. Any vector route out of 3-D (long shot, high payoff)

**Observation** (new in this note; follows from the model in `notes/3d/M3.md` §1, `[proof-review]`). Under an
orthographic camera, a bevelled shape's silhouette is the union over z of layers eroded by s(z) and shifted
by z·v. For convex parts its support function is h_A(n) + s\*(⟨v,n⟩), where s\* is the Legendre transform of
the bevel profile. So the silhouette is a Minkowski sum with a curved pen that is not a disk.

Two things block it:
1. Every export tried so far was raster (`notes/3d/R1.md`, `3d-rotation-C-baking.md`).
2. The profiles are not specified exactly. "circle" fits a quarter-ellipse (back to a square root); the
   others have no closed form (`M3.md` §2.3).

Probe: try every remaining export route on an orthographic-camera bevelled shape: Save as SVG, Export as PDF,
Copy as picture (SVG), and Convert-to-shape on an SVG made from it. Record which, if any, is vector.

| Outcome | Meaning |
|---|---|
| All raster | (C) unchanged; record the routes tried. |
| Vector | Measure the profiles exactly. This would be the first curved non-disk pen. |

### P4. SmartArt layouts as engines (separate value: elliptic functions, not the wall)

The deck's angle n-section shows that Basic Cycle rescales a dragged node's angle in proportion when circles
are added. With screenlocking, nodes can be placed at P-positions.

- (a) Stretch a Basic Cycle into a non-square frame. Are nodes at equal **parametric** angle on the ellipse,
  or at equal **arc length**? Equal arc length would be elliptic n-division, the missing `jacobiAm`-type
  operation (`Pptc/Jacobi.lean`, `notes/warp/FIRST-KIND-IDEAS.md`).
- (b) For radial, gear, Venn, continuous-cycle and segmented-cycle layouts: drag a node to a P-position,
  trigger a relayout (add or delete a node, resize the frame), and fit the rule PowerPoint applies.

| Outcome | Meaning |
|---|---|
| Rational or affine rescaling only | Nothing new for P (P is closed under trig and its inverses). |
| Any arc-length or other transcendental placement | Report to the elliptic programme. |

### P5. The data-point drag (for the beyond-octics track; see §4)

Every statement here is *to verify*; none has been checked. Recalled: in Excel ≤ 2003 and in Microsoft Graph
(the chart engine of PowerPoint ≤ 2003), a chart data marker could be dragged to change its value, for 2-D line,
column and XY charts; this was removed in Office 2007.

In each available PowerPoint version (current Microsoft 365 first, to confirm the removal; then 2003 in a
virtual machine, if Jason rules older versions legal, IDEAS §3 Q7), check:
1. **Drag.** Can a data marker be dragged, and does the data sheet value change? Read the value with COM
   (`Chart.SeriesCollection(1).Values`).
2. **Exactness.** With screenlocking, drag a value to a known closed-form target (e.g. √2). Does the stored
   double match to floating-point precision? Is the drag quantized by the axis or by pixels?
3. **Trendline.** Is an order-6 polynomial trendline available? With 7 points, is its fitted curve the exact
   interpolant? Compare the trendline equation label at full precision with Lagrange interpolation.
4. **Bake.** Does Paste Special as EMF followed by ungrouping turn the trendline into a vector drawing object?
   Do its nodes lie on the polynomial to within quantization?
5. **Transfer.** Open the saved file in current PowerPoint. Does the baked curve survive unchanged?

All five must pass for the §4 route.

## 3. Screenlocking: where an exact drag could matter

An exact drag supplies a P-number as an *input*. P-numbers already enter every constructor (scaling,
translation, the offset distance), and the parameter bound counts parameters, not how they are entered. So
screenlocking matters only where PowerPoint *computes* something from the dragged value: a new curve family,
or a value written into data that a downstream algorithm uses.

### 3.1 Drag targets (from existing repo surveys where cited; otherwise recalled, *to verify*)

| Target | What PowerPoint does with it | Verdict |
|---|---|---|
| Preset adjust handles (186 presets) | Guides use `*/ +- at2 cat2 sat2 sin cos tan sqrt mod pin`; output is lines, `arcTo` arcs and cubic Béziers (`P4.md`) | P-data arcs and Béziers: nothing new. Useful as shortcuts. |
| Edit Points control handles | Sets Bézier control points | Any Bézier with P control points directly, without the smooth-point averaging trick of the deck. |
| Curved-connector handles | Fixed Bézier chain | Nothing new. |
| Rotation handle | Angle = atan2 of the drag point | Angle with P tangent, already in GL₂(P). |
| Crop handles (pictures, EMF) | Clip | Same as `restrict`. |
| Text box size; text-warp handles | Warps, Follow Path shrink-to-path | Already in `Defs` (`text`, `Defs.lean:464`). Screenlocking is its justification: worth citing there once the write-up exists. |
| SmartArt node positions | Layout re-arithmetic on relayout | **Probe P4.** |
| Chart plot area and legend drags | Affine change of the plotted curves | Nothing new. |
| Chart data markers (only in versions ≤ 2003, *to verify*) | Writes the value into the data sheet | **The one strong lead.** See §4 and probe P5. |
| Motion-path endpoints | Animation only | No read-out channel (`P4/P5.md`). |
| 3-D model free rotation (glTF) | Raster render | Nothing (raster). |
| Table column and row borders | Cell geometry | Rectangles. |

### 3.2 Sliders in the Format panes (unverified catalogue)

Everything in this table is recalled, not measured, and is *to verify*. The stored resolution after a slider drag is measured in
probe S0.

| Pane | Slider | Stored as | Effect on geometry | Verdict |
|---|---|---|---|---|
| Shadow | Size, Distance, Angle, Blur, Transparency | `sx/sy` 1/1000 %, `dist` EMU, `dir` 1/60000°, `blurRad` EMU | Affine copy (vector when blur = 0, opaque) | Fine resolution, so idealizable to P. But affine: nothing new. |
| Reflection | Transparency, Size, Distance, Blur | `endPos` 1/1000 %, `dist` EMU | Mirrored, faded copy (raster alpha) | Extent read-out only (`R1.md` item 5). Nothing new. |
| Glow; Soft edges | Size | `rad` EMU | Blurred dilation (raster) | Frame extent = 2r (`R1.md`). Nothing new. |
| Fill, line and text transparency | Transparency | 1/1000 % alpha | Colour only | Nothing. |
| Gradient | Stop positions (drag), Brightness, Transparency | `pos` 1/1000 % | Raster fill | Nothing. |
| Picture corrections and colour | Sharpness, Brightness, Contrast, Saturation, Temperature | Raster effects | Nothing. |
| Chart: bar and column | Gap Width, Series Overlap | `gapWidth` integer 0–500 %, `overlap` integer −100..100 | Rectangle widths | **Design lattice:** integers only. Nothing. |
| Chart: pie and doughnut | Angle of first slice, Explosion, Hole size | integer degrees, integer %, integer % | Rotated sectors | Lattice. Nothing (P closed under trig anyway). |
| Chart: bar of pie | Second plot size, Gap | integer % | Rectangles and sectors | Lattice. |
| Status-bar zoom | View zoom | View only | Part of the screenlocking mechanics, not geometry. |

**Status: hypotheses, not findings.** This table was written from memory of the ECMA-376 schema and of Office
behaviour. No slider was dragged and nothing was measured. If the recalled storage types and effects are right,
none of these sliders feeds a new curve operation: the fine-resolution ones drive affine copies or raster effects,
and the chart ones store integers. Every row needs checking in PowerPoint (probe S0, plus a look at the output geometry).

### 3.3 Probes S0–S3: verify §3.1 and §3.2 in PowerPoint

§3.1 and §3.2 are hypotheses. These four probes replace them with measurements. Every row of both tables
must end up marked *measured* (with the probe and the file), *corrected*, or *not reachable from the UI*.
A row may not keep its recalled verdict.

**S3. Discovery sweep (run first).** The catalogue came from memory, so it may miss controls.
- Walk the UI with UI Automation (e.g. `pywinauto` or `uiautomation`), and list every `Slider`, `Spinner` and
  draggable control. Cover every Format pane (Shape, Picture, Text, Chart elements: series, axis, plot area,
  trendline, data labels), the SmartArt and Chart Design tabs, Animations, Transitions, the Draw tab (ruler,
  pens) and the 3-D Model tab.
- Also list the on-canvas handles of each object type: preset adjust handles, connector handles, chart
  elements, SmartArt nodes, motion paths, crop handles.
- Output: a CSV of control, pane, kind and the stored attribute it writes. Add every control not in §3.1/§3.2
  to the tables, then put it through S0–S2.

**S0. Stored resolution.** For each slider or spinner from S3:
- drag it to about 10 positions, save a copy, and read the stored attribute from the XML, or the COM property:
  `Shadow.Size`, `Shadow.OffsetX`, `Reflection.Size`, `Glow.Radius`, `SoftEdge.Radius`,
  `ChartGroups(1).GapWidth`, `.FirstSliceAngle`, `.DoughnutHoleSize`, …;
- also try the control's keyboard arrows and mouse wheel, which may step differently from a drag.

A control whose stored values take only integers in its display unit is a design lattice. One that moves in
EMU or 1/1000 steps is idealizable under screenlocking.

**S1. Effect on geometry.** For each control that S0 finds idealizable, set it to 3 or more values, then
answer three questions:
- (i) **Vector or raster?** Paste the shape as EMF, ungroup twice, and parse the records (`Y1c.md` method).
- (ii) **If vector,** fit the output against the input shape: is it an affine image (6-parameter fit,
  residual at EMU level), an offset, or neither?
- (iii) **If neither,** fit the map, and send it to the probe P-list as a candidate against claim (C).

Expected (§3.2), still to be confirmed: shadow is affine (`ppt-curves/P5.md` found perspective shadows
affine); reflection, glow and soft edges are raster.

**S2. Drag targets (§3.1).**
- For each row, drag with screenlocking to 3 or more P-positions and read back what is stored:
  - adjust values (`Adjustments(i)`);
  - node coordinates;
  - rotation (`Rotation`; check whether it is stored in 1/60000°);
  - crop values;
  - SmartArt node offsets in the saved XML.
- Confirm the "what PowerPoint does with it" column: for example, a rotation drag gives exactly atan2 of the
  drag point, and Edit Points handles land exactly where dragged.
- Note any drag that snaps, rounds coarsely or is clamped: screenlocking cannot fix a design lattice.

**Screenlocking itself.** In every probe that relies on it, check exactness once. Drag to a target whose
value is known in closed form (e.g. √2 from a constructed square) and compare the stored value with it. The
difference should be at storage quantization (EMU) and no more.

## 4. The strong lead: P-coefficient sextic graphs via data-point drags

**Current ruling.** Graphs of polynomials of degree ≥ 5 with P coefficients are not drawable (front 5 §2,
Jason, Nov 19). `poly_graph` allows ℚ coefficients only, because chart data can hold only fill-handle values
(`P3b.md`).

**What a data-point drag would give.**
- Put x = 1..7 by fill handle and drag each of the 7 y-values to a P-number (screenlocking).
- An order-6 polynomial trendline then interpolates exactly: least squares with zero residual.
- Lagrange interpolation at integer nodes is invertible, so **every degree-≤6 graph with P coefficients**
  would become drawable. Bake it with EMF as in the addendum's `a^b` construction.

**Consequence for (D9), the beyond-octics track** (`[proof-review]` sketch). `notes/beyond-octics/README.md`
names "the exact difference between the ℚ case and the P case": the ℚ proof (`Pptc/Nonic/Nonic.lean`) ends
at x⁹ = sextic with ℚ coefficients, which needs a ℚ-point on V₂ = {p₁ = p₂ = 0} (Hasse–Minkowski). Over P
the corresponding step is easier, not harder:

1. On the hyperplane p₁ = 0 (the trace-orthogonal complement of 1), the trace form Tr(y²) of a nonic with
   r real roots and s complex pairs has signature (r + s − 1, s).
2. For r ∈ {1, 3, 5, 7}, s ≥ 1, so the form is indefinite. P is Euclidean (ordered, square roots of
   positives), so an indefinite form over P is isotropic. Hence V₂ has P-points.
3. The cone is P-rational once it has one smooth P-point, so P-points are Zariski dense. Choose one where
   y is primitive (degree 9).
4. Then y⁹ = S(y), with S a sextic over P. Its real roots come from `power_law 9` × (P-sextic graph).
5. Recover α ∈ P(y) by linear algebra.

So, given P-sextic graphs, (D9) would hold for every nonic over P with a nonreal root (r ≤ 7). That closes
the open cases A₉ r = 5 and S₉ r = 7. Only totally real nonics (r = 9, positive-definite trace form) would
remain. It does not help the wall: the dials stay bounded, and totally real nonics are untouched.

> **Correction 2026-12-24 (Claude Code).** "Only totally real nonics would remain" is wrong. It holds for the
> power-curve engine x⁹ = sextic alone (Rolle). Row B5 (cubic Bézier (t², e₇t³ + e₉t) × P-quintic graph) reaches
> every signature. With P-coefficient *quintic* graphs, every nonic and decic over P closes, totally real included
> [proof-review]: `../beyond-octics/D9-D10-quintic-graphs.md` (route due to the user's friend). Still no effect on
> the wall.

**Open questions before relying on this** (for Jason):
1. Does a construction done in an older PowerPoint (e.g. 2003, Microsoft Graph), with the file then opened
   in a current version, count as "inside PowerPoint"?
2. Did Microsoft Graph in PowerPoint ≤ 2003 support (a) dragging data markers, (b) polynomial trendlines of
   order 6, and (c) Paste Special as EMF followed by ungrouping to drawing objects? All three are *to verify*.
3. An alternative that needs no downgrade: building formulas in the chart's data sheet by clicking cells
   (`=` `*` `+` and clicking types no digits). This would reach only closed-form numbers (field operations,
   SQRT, EXP, LN, trig, PI applied to fill-handle values), not arbitrary P-numbers. Over closed-form
   coefficients the Tschirnhaus step needs only square roots, so it would cover nonics with closed-form
   coefficients, not all of (D9). Is formula entry legal? Goal Seek and Solver are approximate and excluded
   in any case.

## 5. What counts as a hit

- Against (C): any vector output of a two-curve operation, a curved pen that is not a disk, or a varying
  stroke width, together with an exact model of it.
- For the separate tracks: SmartArt arc-length placement (elliptic), or a confirmed data-point drag (beyond
  octics, §4).

Suggested order for the local session: S3 → S0 → S1 → S2 (verifies §3), then P1, P5 (current version),
P4, P2, P3; P5 in an older version only after Jason's ruling.

Record each probe's outcome in `notes/algebraic/ledger/LOG/` and in the "Open" list of
`notes/ppt-curves/SUMMARY.md`.
