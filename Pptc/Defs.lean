/- Copyright (c) 2024 Lean Community. All rights reserved.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file is part of the Pptc (PowerPoint Constructibility) project.
-/

-- Targeted imports rather than `import Mathlib`: the latter pulls in all 8317 Mathlib
-- modules and roughly doubles the time to check this file. If a future addition needs a
-- Mathlib result that is not in scope, add the specific module here.
import Pptc.Defs.Curves
import Pptc.Defs.TextBox
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Pptc.Defs

Core definitions for the Pptc (PowerPoint Constructibility) project:
`PConstructible : ℝ → Prop` for real numbers reachable by a finite sequence of
arithmetic operations (`+ - * /`) from `1`, together with intersecting a point out
of two constructible curves or reading off a coordinate extreme of a compact curve,
and `PConstructibleCurve : Set (ℝ × ℝ) → Prop` for
point-sets reachable from a finite sequence of curve constructions (axis-aligned
ellipses, axis-aligned rectangles, degree-≤6 polynomial graphs with P-constructible
coefficients, power laws, the exponential `y = 2 ^ x`, the sine curve `y = sin x`,
cubic Bézier curves with P-constructible control points) and the geometric operations of
translating along either axis, scaling either axis, rotating by whole-degree increments,
cropping to a rectangular window, marking off an arc of prescribed length, and offsetting
a whole curve sideways by a fixed normal distance. The `box_xmax`/`box_ymax` constructors are
the coordinate-extreme step above; only the two maxima are axioms, the minima following
by reflection.

The two are mutually inductive: a `PConstructibleCurve` may need `PConstructible`
parameters (e.g. an ellipse's center and dimensions), and `PConstructible` may need
a `PConstructibleCurve` (reading off the coordinate of a curve-curve intersection
point, or the arc length of a piece of one), so they must be declared together.

Arc length is measured by `arcLengthOf`, which integrates `speed` over a parameter
interval, and it is used in both directions: `PConstructible.arc_length` reads the
length of a given arc off the plane, while `PConstructibleCurve.arc_of_length` lays out
an arc of a given length. Either way the parametrization is supplied at the point of
use rather than being stored in `PConstructibleCurve`; see the comment on
`PConstructible.arc_length`.

`PConstructibleCurve.offset` follows the same convention for the same reason: it takes a
tracing `γ` of a whole constructible curve, open or closed, and pushes every point of it
a fixed signed distance along the
`unitNormal` there, so it too needs a parametrization at the point of use, and it needs
that parametrization to be regular (nonvanishing `speed`) for the normal to exist at all.

In addition, the inductive TextGlyph is a class containing idealizable Unicode characters 
(aka, those that can be significantly geometrically idealized or already are; think 
circles, triangles, and YM3030). This file contains a definition for the Triangle (or 
Pinch, or Star Wars Thing, depends on who you ask) text warp, a mapping from 
TextGlyph -> PConstructibleCurve. It also contains the identity. This is equivalent to 
using PowerPoint "text warps" and then fragment-merging with a shape to get the text 
character as a shape. 
Text enters through the single constructor `PConstructibleCurve.text`, which draws the
outline of a `TextBox` (`Pptc.Defs.TextBox`). A text box stores plain rational data, not a third
mutual inductive; the constructor additionally takes the current handle positions and drawn
box size, which are `PConstructible` reals. Nothing turns a curve back into text.
-/

namespace Pconstructible

-- `speed`, `arcLengthOf` and `bezierParam` live in `Pptc.Defs.Curves`.

/-- The unit normal of a plane curve `γ` at parameter `t`: the velocity vector turned a
quarter turn counterclockwise and rescaled to length one.

As in `speed`, the coordinates are written out rather than routed through Mathlib's norm
on `ℝ × ℝ`, which is the supremum norm and would rescale by the wrong quantity. At a
singular parameter (`speed γ t = 0`) the divisions evaluate to `0`; nothing below relies
on that junk value, as every use carries a regularity hypothesis ruling the case out. -/
noncomputable def unitNormal (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (-deriv (fun s => (γ s).2) t / speed γ t, deriv (fun s => (γ s).1) t / speed γ t)

/-- The curve `γ` displaced by the fixed signed distance `d`: each point is pushed `d`
along the `unitNormal` there, so the new curve runs alongside the old one at constant
clearance `|d|`. Positive `d` moves to the left of the direction of travel, negative `d`
to the right, and `d = 0` reproduces the curve. -/
noncomputable def offsetParam (γ : ℝ → ℝ × ℝ) (d : ℝ) (t : ℝ) : ℝ × ℝ :=
  ((γ t).1 + d * (unitNormal γ t).1, (γ t).2 + d * (unitNormal γ t).2)


/-! ### Text characters and their warps

A text character is not a curve that has been drawn; it is a
glyph: a letter-shape that the drawing program lays out inside a
text box. So glyphs form a type of their own, `TextGlyph`, and
every curve that comes from text enters the construction through
a constructor of the form `TextGlyph → PConstructibleCurve`.

Warps act on the glyph outline in the text box's own frame,
before any resizing or moving, and a warp can only be applied
to a glyph, never to an already finished curve. -/

/-- The text characters on offer. To add a character, add a
constructor here and a line to `TextGlyph.outline`. -/
inductive TextGlyph : Type
  /-- `◠`, U+25E0 UPPER HALF CIRCLE. -/
  | upperHalfCircle

/-- The upper half of the unit circle, `x ^ 2 + y ^ 2 = 1`
with `0 ≤ y`, flat side on `y = 0`. -/
def upperSemicircle : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}

/-- The outline of a text character, in the frame of its own
text box. -/
def TextGlyph.outline : TextGlyph → Set (ℝ × ℝ)
  | .upperHalfCircle => upperSemicircle

/-- The Triangle warp: the bottom edge `y = 0` is pinched to
a point and every other row is scaled in width by its height,
`(x, y) ↦ (x * y, y)`. -/
def triangleWarp (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2, p.2)

/-- Reflection in the `x`-axis, `(x, y) ↦ (x, -y)`. -/
def mirrorY (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, -p.2)

mutual

/-- `PConstructible x` holds if `x` can be reached by a finite sequence of
legal construction steps from the base numbers. -/
inductive PConstructible : ℝ → Prop
  | base_one : PConstructible 1
  -- Additive closure
  | add {x y} (hx : PConstructible x) (hy : PConstructible y) :
       PConstructible (x + y)
  -- Subtractive closure
  | sub {x y} (hx : PConstructible x) (hy : PConstructible y) :
       PConstructible (x - y)
  -- Multiplicative closure
  | mul {x y} (hx : PConstructible x) (hy : PConstructible y) :
       PConstructible (x * y)
  -- Divisive closure
  | div {x y} (hx : PConstructible x) (hy : PConstructible y) :
       PConstructible (x / y)
  -- The x-coordinate of a point where two constructible curves meet in
  -- exactly one point (not a shared segment or multiple points).
  | inter_x {S T : Set (ℝ × ℝ)} (hS : PConstructibleCurve S) (hT : PConstructibleCurve T)
      {x y : ℝ} (h : S ∩ T = {(x, y)}) :
      PConstructible x
  -- The y-coordinate of a point where two constructible curves meet in
  -- exactly one point (not a shared segment or multiple points).
  | inter_y {S T : Set (ℝ × ℝ)} (hS : PConstructibleCurve S) (hT : PConstructibleCurve T)
      {x y : ℝ} (h : S ∩ T = {(x, y)}) :
      PConstructible y
  -- The arc length of a piece of a constructible curve. The parametrization `γ` is
  -- supplied here, at the point of extraction, rather than being stored in
  -- `PConstructibleCurve`: it is a witness that the thing being measured really is an
  -- arc of `S`, and (for a closed curve such as an ellipse, where two points bound two
  -- different arcs) it is also what selects *which* arc is meant.
  --
  -- The endpoints of the arc are required to be `PConstructible` *points of the plane*,
  -- not merely `PConstructible` parameter values. Constraining `a` and `b` would achieve
  -- nothing, since `γ` is arbitrary and can always be reparametrized: taking `a = 0`,
  -- `b = 1` and `γ t = (π * t, (π * t) ^ 2)` traces the parabola `y = x ^ 2` out to
  -- `x = π`, and letting that endpoint vary continuously would make every real number an
  -- arc length, collapsing `PConstructible` to all of `ℝ`. Pinning the endpoints in the
  -- plane instead makes reparametrization harmless, since any two injective tracings of
  -- the same arc give the same integral.
  | arc_length {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      (γ : ℝ → ℝ × ℝ) {a b : ℝ} (hab : a ≤ b)
      -- `γ` traces an arc of `S` ...
      (hsub : γ '' Set.Icc a b ⊆ S)
      -- ... without retracing any part of it, so the integral below is a genuine length ...
      (hinj : Set.InjOn γ (Set.Icc a b))
      -- ... and is smooth enough for that integral to mean anything.
      (hdiff : ∀ t ∈ Set.Icc a b,
        DifferentiableAt ℝ (fun s => (γ s).1) t ∧ DifferentiableAt ℝ (fun s => (γ s).2) t)
      (hint : IntervalIntegrable (speed γ) MeasureTheory.volume a b)
      -- Both endpoints of the arc are P-constructible points of the plane.
      (hx₀ : PConstructible (γ a).1) (hy₀ : PConstructible (γ a).2)
      (hx₁ : PConstructible (γ b).1) (hy₁ : PConstructible (γ b).2) :
      PConstructible (arcLengthOf γ a b)

  -- The right and top edges of the bounding box of a drawn curve. Modelling: selecting a
  -- stroke and reading the size the program reports for it — the one measurement a
  -- drawing program makes without being given a second shape to intersect against.
  --
  -- This is the third way to get a number *out of* a curve, after `inter_x`/`inter_y`
  -- (a coordinate of a unique crossing) and `arc_length` (the length of an arc with known
  -- endpoints). Unlike those two it needs neither a second curve nor prior knowledge of
  -- the point being read, which is what makes it able to name the far end of an
  -- `arc_of_length` stroke: on an arc that is monotone in a coordinate, that endpoint is
  -- the extreme in that coordinate, so the box returns it and `arc_of_length` becomes
  -- invertible. See `Pptc/Hypergeometric/NOTES-defs-arc-endpoint-extraction.md`.
  --
  -- The hypothesis is `PConstructibleCurve A` for the curve *being measured*, not
  -- `γ '' Set.Icc a b ⊆ S` for an arc lying inside some constructible `S`. That
  -- distinction is the whole soundness of the rule and it is not cosmetic. "Is a subset
  -- of a constructible curve" holds of *every* subset of the parabola, so a rule stated
  -- with `⊆` would let `S = {y = x²}`, `γ t = (t, t²)`, `a = 0`, `b = r` return
  -- `sSup = r` for an unconstrained real `r`, collapsing `PConstructible` to all of `ℝ` —
  -- the same collapse the comment on `arc_length` above describes, reached the same way.
  -- `arc_length` blocks it by pinning the arc's plane endpoints and `arc_of_length` by
  -- pinning its start and length; here the arc is pinned by being a member of the class
  -- in its own right. Arcs that are (`arc_of_length` and `offset` produce exactly such
  -- arcs, as does `restrict`) can be boxed; arcs that nobody drew cannot.
  --
  -- `IsCompact` is what makes the supremum a *measurement* rather than a limit: on a
  -- compact set it is attained (`IsCompact.sSup_mem`), so some point of the curve really
  -- sits at the reported edge and the program has something to put a handle on. Both
  -- failure modes are live here. Unboundedness is loud — `poly_graph` is the whole,
  -- endless graph, whose `sSup` is not a real number at all. Non-closedness is quiet and
  -- is the dangerous one: a negative-exponent `power_law` omits `x = 0`, so the restricted
  -- arc `{(x, 1/x) : 0 < x ≤ 1}` has `sInf` of its abscissae equal to `0`, a perfectly good
  -- real that no point of the curve attains. Concluding it were P-constructible would
  -- assert that an infinite limiting process is a finite construction, which is precisely
  -- what this class is built to exclude. Compactness rules out both at once. In practice
  -- it is discharged from a tracing by `IsCompact.image_of_continuousOn` on
  -- `isCompact_Icc`, which the `hdiff` of `arc_of_length` and `offset` already supplies.
  --
  -- Only the two maxima are taken as axioms. The left and bottom edges follow from them
  -- by reflection — `scale_x` and `scale_y` carry no positivity hypothesis, so scaling by
  -- `-1` is legal and turns an infimum into a supremum — and are derived in `Pptc.Geometry.BoundingBox`
  -- rather than assumed here.
  | box_xmax {A : Set (ℝ × ℝ)} (hA : PConstructibleCurve A)
      (hcomp : IsCompact A) (hne : A.Nonempty) :
      PConstructible (sSup (Prod.fst '' A))
  | box_ymax {A : Set (ℝ × ℝ)} (hA : PConstructibleCurve A)
      (hcomp : IsCompact A) (hne : A.Nonempty) :
      PConstructible (sSup (Prod.snd '' A))

/-- `PConstructibleCurve S` holds if the point-set `S ⊆ ℝ × ℝ` can be reached by a
finite sequence of legal curve constructions and geometric operations. -/
inductive PConstructibleCurve : Set (ℝ × ℝ) → Prop
  -- Base curve families
  -- An axis-aligned ellipse, given by center `(cx, cy)` and full bounding-box
  -- `width`/`height` (semi-axes `width / 2`, `height / 2`), all `PConstructible`.
  -- `width` and `height` must be positive: a degenerate ellipse cannot be drawn, and
  -- without this the divisions below would be by zero (which Lean evaluates to `0`,
  -- making the whole locus meaningless rather than merely empty).
  | ellipse (cx cy width height : ℝ)
      (hcx : PConstructible cx) (hcy : PConstructible cy)
      (hw : PConstructible width) (hh : PConstructible height)
      (hw_pos : 0 < width) (hh_pos : 0 < height) :
      PConstructibleCurve
        {p : ℝ × ℝ | ((p.1 - cx) / (width / 2)) ^ 2 + ((p.2 - cy) / (height / 2)) ^ 2 = 1}
  -- An axis-aligned rectangle (its boundary), given by center `(cx, cy)` and full
  -- `width`/`height`, all `PConstructible`.
  -- As for `ellipse`, `width` and `height` must be positive: a rectangle collapsed to a
  -- segment or a point is not a drawable shape. Use `restrict` to cut a genuine
  -- rectangle down to one of its edges instead.
  | rectangle (cx cy width height : ℝ)
      (hcx : PConstructible cx) (hcy : PConstructible cy)
      (hw : PConstructible width) (hh : PConstructible height)
      (hw_pos : 0 < width) (hh_pos : 0 < height) :
      PConstructibleCurve
        {p : ℝ × ℝ |
          (cx - width / 2 ≤ p.1 ∧ p.1 ≤ cx + width / 2 ∧
            (p.2 = cy - height / 2 ∨ p.2 = cy + height / 2)) ∨
          (cy - height / 2 ≤ p.2 ∧ p.2 ≤ cy + height / 2 ∧
            (p.1 = cx - width / 2 ∨ p.1 = cx + width / 2))}
  -- The graph of a polynomial of degree ≤ 6 with `PConstructible` coefficients.
  -- Modelling: an order-6 polynomial trendline through seven points at `x = 1, …, 7` is
  -- the interpolant of the seven values, and in Microsoft Graph each value can be set by
  -- dragging its column to a constructed level. Interpolation at seven fixed nodes is
  -- invertible, so every such coefficient vector is reached; any finite window of the graph
  -- follows by rescaling.
  --
  -- This idealizes the dragged value (and the pixels) as exact, although the program stores
  -- a rounded number. See `notes/ppt-curves/PROBE-RESULTS-batch2.md`, probe F5.
  --
  -- The degree bound is the largest order of trendline the program offers. The rational
  -- coefficient case is `PConstructibleCurve.poly_graph_rat` in `Pptc/Geometry/Rationals.lean`.
  | poly_graph (p : Polynomial ℝ) (hp : ∀ n, PConstructible (p.coeff n))
      (hdeg : p.natDegree ≤ 6) :
      PConstructibleCurve {pt : ℝ × ℝ | pt.2 = p.eval pt.1}
  -- A power-law curve `y = a * x ^ b` for `x > 0`, with rational `a`, `b`. When the
  -- exponent is positive the curve is drawn all the way down to the origin, so the point
  -- `(0, 0)` is included: a positive-exponent power law is continuous at `0` with value
  -- `0`, and the program draws a closed stroke starting there. For `b ≤ 0` the curve stays
  -- open at `x = 0` — a negative exponent is an asymptote that is never reached (Mathlib's
  -- `0 ^ b = 0` would otherwise put a spurious origin on `y = a / x`), and `b = 0` is flat
  -- with a jump at `0`.
  | power_law (a b : ℚ) :
      PConstructibleCurve
        {pt : ℝ × ℝ | (0 < pt.1 ∨ (pt.1 = 0 ∧ 0 < b)) ∧ pt.2 = (a : ℝ) * pt.1 ^ (b : ℝ)}
  -- The exponential curve `y = 2 ^ x`, with `^` real exponentiation. Unlike `power_law`
  -- the variable is in the exponent, so this is genuinely a new family: it is what makes
  -- logarithms reachable, by reading off the other coordinate.
  | exp_two :
      PConstructibleCurve {p : ℝ × ℝ | p.2 = (2 : ℝ) ^ p.1}
  -- The sine curve `y = sin x`. Like `exp_two` this is a single fixed curve rather than a
  -- family: the drawing program offers one wave shape, and everything else about a sinusoid
  -- is reached by moving and resizing it. `scale_y` sets the amplitude, `scale_x` the
  -- frequency, `translate_x` the phase and `translate_y` the vertical offset, so the general
  -- `y = A * sin (ω * x + φ) + c` with `PConstructible` `A, ω, φ, c` follows from this
  -- constructor together with the closure operations below.
  --
  -- Individual values `Real.sin x` are already reachable without this: `sin_Pconstructible`
  -- in `Pptc.Elementary.SineCosine` gets them one at a time off a circular arc. But a point is not a curve,
  -- and only a curve can be crossed by `inter_x` / `inter_y` or measured by `arc_length`.
  -- What this adds is the whole graph at once — the transcendental counterpart of
  -- `poly_graph` — bringing solutions of mixed equations such as `sin x = x / 2` within
  -- reach, once `restrict` has cut the two graphs down to a single crossing.
  | sine :
      PConstructibleCurve {p : ℝ × ℝ | p.2 = Real.sin p.1}
  -- A cubic Bézier curve with `PConstructible` control points `p₁, p₂, p₃, p₄`, drawn
  -- over the parameter interval `[0, 1]`. This is the curve tool of the drawing program:
  -- two endpoints (`p₁`, `p₄`) plus two handles (`p₂`, `p₃`).
  --
  -- Unlike `poly_graph` this is a *parametric* curve: it need not be the graph of a
  -- function of `x` (both coordinates move cubically in `t`, so the curve may double back
  -- over an abscissa, or close up into a loop).
  --
  -- No non-degeneracy hypothesis is imposed. Coincident control points are legal input to
  -- the drawing program and still produce a drawable stroke; with all four equal the image
  -- is a single point, a degenerate but harmless member of the class. Contrast `ellipse`
  -- and `rectangle`, which need positive dimensions because their defining equations would
  -- otherwise divide by zero.
  | cubic_bezier (p₁ p₂ p₃ p₄ : ℝ × ℝ)
      (hx₁ : PConstructible p₁.1) (hy₁ : PConstructible p₁.2)
      (hx₂ : PConstructible p₂.1) (hy₂ : PConstructible p₂.2)
      (hx₃ : PConstructible p₃.1) (hy₃ : PConstructible p₃.2)
      (hx₄ : PConstructible p₄.1) (hy₄ : PConstructible p₄.2) :
      PConstructibleCurve (bezierParam p₁ p₂ p₃ p₄ '' Set.Icc 0 1)
  -- Closure operations (axioms, not derived from `PConstructible` on ℝ)
  -- Translating along the `x` axis by a `PConstructible` distance, and along the `y`
  -- axis by one. These are the plainest operation the drawing program has: picking a
  -- shape up and dropping it somewhere else.
  --
  -- Every other operation here fixes the origin — `scale_x`, `scale_y` and `rotate` all
  -- hold it still — so without these two the only curves that could be placed anywhere
  -- were `ellipse` and `rectangle`, which carry their own centre. Adding them is what
  -- closes the class under *affine* maps of the plane rather than merely linear ones,
  -- and it is what puts a hyperbola anywhere but astride the axes: `power_law` draws
  -- `y = c / x` and nothing else, while `y = c / (x - u) + v` needs a genuine move.
  | translate_x {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      {u : ℝ} (hu : PConstructible u) :
      PConstructibleCurve ((fun p : ℝ × ℝ => (p.1 + u, p.2)) '' S)
  | translate_y {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      {v : ℝ} (hv : PConstructible v) :
      PConstructibleCurve ((fun p : ℝ × ℝ => (p.1, p.2 + v)) '' S)
  -- Scaling the `x` axis by a `PConstructible` factor, and scaling the `y` axis by one.
  -- These are the resize handles of the drawing program: dragging the side handle of a
  -- shape changes its width and leaves its height alone, and vice versa. Uniform scaling
  -- is the composite with a common factor; see `stretch_PConstructibleCurve`.
  --
  -- Having the two axes move independently is strictly stronger than moving them
  -- together, and not by a little. A uniform scale and a rotation are both conformal, so
  -- no composite of those could ever carry a circle to a non-circular ellipse. Splitting
  -- the factors is what makes `linearMap_PConstructibleCurve` possible, and what lets
  -- `rotate_PConstructibleCurve` reach angles that are not whole numbers of degrees.
  | scale_x {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      {s : ℝ} (hs : PConstructible s) :
      PConstructibleCurve ((fun p : ℝ × ℝ => (s * p.1, p.2)) '' S)
  | scale_y {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      {s : ℝ} (hs : PConstructible s) :
      PConstructibleCurve ((fun p : ℝ × ℝ => (p.1, s * p.2)) '' S)
  -- Rotation by any whole number of degrees. Taken as an axiom: unlike `scale_x`, this
  -- does not require `Real.cos`/`Real.sin` of the angle to be `PConstructible`.
  --
  -- The restriction to whole degrees restricts what is *assumed*, not what is reachable:
  -- `rotate_PConstructibleCurve` derives rotation by every `PConstructible` angle from
  -- this constructor together with `scale_x` and `scale_y`.
  | rotate {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S) (n : ℤ) :
      PConstructibleCurve
        ((fun p : ℝ × ℝ =>
            let θ := (n : ℝ) * (Real.pi / 180)
            (p.1 * Real.cos θ - p.2 * Real.sin θ,
             p.1 * Real.sin θ + p.2 * Real.cos θ)) '' S)

  -- TEXT. Each of the next two constructors turns a TEXT GLYPH
  -- (not a curve) into a curve.

  /-- The plain glyph: the identity warp, which leaves the
  character exactly as typed. -/
  | text_plain (g : TextGlyph) :
      PConstructibleCurve g.outline

  /-- The Triangle warp, `(x, y) ↦ (x * y, y)`, applied to a
  text character. The bottom of the text is pinched to zero
  width, as in a triangle. Applied to `◠` this draws one lobe
  of the lemniscate of Gerono. -/
  | text_triangle (g : TextGlyph) :
      PConstructibleCurve (triangleWarp '' g.outline)

  /-- Duplicate a shape, flip the copy vertically so that it
  is the mirror image across the `x`-axis, and keep BOTH. -/
  | mirror_union {S : Set (ℝ × ℝ)}
      (hS : PConstructibleCurve S) :
      PConstructibleCurve (S ∪ mirrorY '' S)

  -- Crop a curve to an axis-aligned window with `PConstructible` bounds, modelling
  -- cropping a shape to a rectangular frame.
  --
  -- This is not needed for arc length: `PConstructible.arc_length` takes `γ '' Icc a b ⊆ S`,
  -- a *subset*, so a piece of a curve can already be measured without cutting the curve
  -- itself. Its purpose is `inter_x` / `inter_y`, which demand that two curves meet in
  -- exactly one point. Most natural intersections are not singletons (a line crosses a
  -- circle twice, a polynomial can meet a line at up to `natDegree` points), so cropping
  -- one curve until only the wanted crossing survives is what makes those constructors
  -- usable.
  | restrict {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      (xmin xmax ymin ymax : ℝ)
      (hxmin : PConstructible xmin) (hxmax : PConstructible xmax)
      (hymin : PConstructible ymin) (hymax : PConstructible ymax) :
      PConstructibleCurve
        (S ∩ {p : ℝ × ℝ | xmin ≤ p.1 ∧ p.1 ≤ xmax ∧ ymin ≤ p.2 ∧ p.2 ≤ ymax})

  -- Mark off an arc of prescribed `PConstructible` length `x` along a constructible
  -- curve, starting from a `PConstructible` point of it. Modelling: pinning a string of
  -- known length to a marked point of a drawn curve and laying it along the curve.
  --
  -- This is the converse of `PConstructible.arc_length`, and the two are deliberately
  -- complementary. There one knows *both* endpoints of an arc and reads off its length;
  -- here one knows *one* endpoint and the length, and gets the arc itself as a curve. So
  -- the far endpoint `γ b` is emphatically not required to be `PConstructible`: that is
  -- the whole point, since intersecting the resulting arc against another curve is what
  -- makes the far endpoint's coordinates reachable in turn (this is how `Real.cos` and
  -- `Real.sin` become P-constructible; see `Pptc.Elementary.SineCosine`).
  --
  -- The side conditions on `γ` are exactly those of `PConstructible.arc_length`, and for
  -- the same reasons: `hsub` and `hinj` make `γ` a genuine non-retracing tracing of a
  -- piece of `S`, `hdiff` and `hint` make its length meaningful. Note `hdiff` also forces
  -- `γ` to be continuous, so the arc produced is connected: a single stroke, not a
  -- scattering of pieces of `S`.
  --
  -- Unlike `PConstructible.arc_length` no constraint on `b` is needed, even though `γ` is
  -- again arbitrary and reparametrizable. Reparametrizing moves `b`, but it moves it in
  -- lockstep with the arc's length, and that length is pinned to the `PConstructible`
  -- number `x`; the traced set is unchanged.
  | arc_of_length {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      (γ : ℝ → ℝ × ℝ) {a b : ℝ} (hab : a ≤ b)
      -- `γ` traces an arc of `S`, without retracing, smoothly enough to have a length ...
      (hsub : γ '' Set.Icc a b ⊆ S)
      (hinj : Set.InjOn γ (Set.Icc a b))
      (hdiff : ∀ t ∈ Set.Icc a b,
        DifferentiableAt ℝ (fun s => (γ s).1) t ∧ DifferentiableAt ℝ (fun s => (γ s).2) t)
      (hint : IntervalIntegrable (speed γ) MeasureTheory.volume a b)
      -- ... starting at a P-constructible point of the plane ...
      (hx₀ : PConstructible (γ a).1) (hy₀ : PConstructible (γ a).2)
      -- ... and running for the P-constructible length `x`.
      {x : ℝ} (hx : PConstructible x) (hlen : arcLengthOf γ a b = x) :
      PConstructibleCurve (γ '' Set.Icc a b)

  -- Offset a whole constructible curve sideways by a fixed `PConstructible` normal
  -- distance `d`: push every point `d` units along its unit normal (`offsetParam`).
  -- Modelling: the parallel-copy operation of the drawing program. In PowerPoint, give the
  -- shape a thick compound line and paste it as EMF; the stroke outline is the parallel
  -- curve on both sides, folds included. That is not a scaled copy: scaling moves points
  -- along rays from a centre, so the clearance it leaves varies from place to place, while
  -- this one is the same everywhere.
  --
  -- `d` is required to be `PConstructible` but not positive. Its sign chooses which side
  -- of the path the copy runs on, and both sides are equally drawable.
  --
  -- The curve is presented by a tracing `γ` of *all* of `S` (`himg`), not of a piece of
  -- it. A stroke belongs to a whole shape, and a piece can only be offset once some other
  -- constructor (`restrict`, `arc_of_length`, ...) has made it a curve in its own right.
  -- Allowing any sub-arc (`⊆ S`) would let the offset of an arc ending at an arbitrary
  -- point be measured by `box_xmax`, which makes every real reachable. `a < b` closes a
  -- second hole: with `a = b` the curve is a single point, its "normal" depends on `γ` off
  -- that point, and the offset could land anywhere on a circle around it. With `a < b`
  -- the derivative at each endpoint is the one-sided derivative from inside `[a, b]`, so
  -- the normal is that of `S` itself.
  --
  -- `hinj` asks for injectivity on `Ico a b` only, so a closed curve traced once may return
  -- to its start, `γ b = γ a`; PowerPoint offsets a closed outline whole. `hseam` asks that
  -- it then close smoothly, with the same normal at both ends, so the offset is the closed
  -- parallel curve that is drawn, not one with a gap where a line join would go. An open
  -- arc injective on all of `Icc a b` meets both conditions trivially (`offset_open`, the
  -- open-arc form of this constructor in `Pptc/Shapes/OffsetCurves.lean`).
  --
  -- Nothing is integrated here, so `hint` is absent. Two hypotheses take its place, both
  -- about the *velocity*, which is what the offset moves with:
  --
  -- * `hreg` says the arc is regular, its speed never vanishing. This is what gives the
  --   arc a tangent direction at every parameter, and so makes `unitNormal` an honest
  --   unit vector rather than the `0` that dividing by `0` would return. A curve may stop
  --   dead in `arc_of_length`, where it merely contributes no length; here stopping dead
  --   would leave the offset direction undefined.
  -- * `hC1` says the two velocity components are continuous, so the normal turns
  --   continuously and the offset is a single connected stroke. For `arc_of_length` that
  --   came for free, `hdiff` alone forcing `γ` continuous; mere differentiability lets
  --   the derivative jump about, which would scatter the offset into pieces.
  --
  -- The result is geometric, depending on the arc only as a subset of the plane: a
  -- reparametrization leaves each point's tangent line alone, hence its unit normal up to
  -- sign, and reversing the direction of travel flips exactly that sign — which changes
  -- nothing about what is reachable, since `-d` is `PConstructible` whenever `d` is.
  --
  -- No injectivity is claimed of the offset itself, and it can genuinely fail: pushed
  -- further than the radius of curvature, a parallel copy folds over and acquires cusps
  -- and self-crossings. That is what the operation draws, so it is not excluded.
  | offset {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
      (γ : ℝ → ℝ × ℝ) {a b : ℝ} (hab : a < b)
      -- `γ` traces the whole of `S`, once round without retracing ...
      (himg : γ '' Set.Icc a b = S)
      (hinj : Set.InjOn γ (Set.Ico a b))
      -- ... closing smoothly if it closes at all ...
      (hseam : γ b = γ a → unitNormal γ b = unitNormal γ a)
      -- ... with a continuous, nowhere-vanishing velocity, so that the curve has a
      -- continuously turning unit normal at every point.
      (hdiff : ∀ t ∈ Set.Icc a b,
        DifferentiableAt ℝ (fun s => (γ s).1) t ∧ DifferentiableAt ℝ (fun s => (γ s).2) t)
      (hreg : ∀ t ∈ Set.Icc a b, speed γ t ≠ 0)
      (hC1 : ContinuousOn (deriv (fun s => (γ s).1)) (Set.Icc a b) ∧
        ContinuousOn (deriv (fun s => (γ s).2)) (Set.Icc a b))
      -- The displacement is a P-constructible signed distance, of either sign.
      {d : ℝ} (hd : PConstructible d) :
      PConstructibleCurve (offsetParam γ d '' Set.Icc a b)

  -- The outline of a text box, as Merge Shapes ▸ Fragment turns it into a freeform. This is
  -- the only way text enters the class, and it goes one way: a `TextBox` (`Pptc.Defs.TextBox`)
  -- is built from rational data alone, so no curve can be turned back into text, and its
  -- single `warp` field means each box is transformed once. Placing the box on the slide is
  -- left to `translate_x` / `translate_y`; the outline sits in the box's own frame.
  --
  -- What this adds is the Transform warps. Unwarped, a catalogued glyph is a circle, a half
  -- disc or a polygon, all drawable already. Warped, its outline goes through a
  -- piecewise-bilinear map that no closure operation here performs: an affine image
  -- of a circle is an ellipse, but the Triangle image of a circle is a quartic egg, and
  -- pinned at its stop the Triangle collapses the flat side of ◗ to a point and draws a
  -- lobe of the lemniscate of Gerono (`notes/warp/TEXT-WARP-THEORY.md`).
  --
  -- The box's stored data is made of UI choices only, never typed values: font sizes and
  -- spinner box sizes as step counts, character spacing in its 0.1 pt steps, and the handle
  -- at its default or dragged past either stop, which stores the `pin` bound exactly. Its
  -- `WellFormed` hypotheses are the ranges of those choices.
  --
  -- The constructor additionally accepts the continuous values a drag can set: the two
  -- fill-handle fractions `a`, `b` and the box size `w`, `h` as drawn. These are idealized to
  -- `PConstructible` reals; the handles must lie in the preset's reachable
  -- ranges, and the box size must be positive. `T.WellFormed` still checks the stored rational
  -- data, including the stop settings that `TextBox.outline` uses as its special case.
  | text (T : TextBox) (a b w h : ℝ)
      (ha : PConstructible a) (hb : PConstructible b)
      (hw : PConstructible w) (hh : PConstructible h)
      (hw_pos : 0 < w) (hh_pos : 0 < h)
      (hrange : T.warp.HandleInRange a b) (hT : T.WellFormed) :
      PConstructibleCurve (T.outlineAt a b w h)
end

end Pconstructible
