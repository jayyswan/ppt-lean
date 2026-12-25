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

import Pptc.Defs
import Pptc.Defs.Curves
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Geometry.Bezier

Segments are drawable as cubic Béziers, and a segment's length is P-constructible.
-/

namespace Pconstructible

/-- The linear parametrization of the segment from `p` to `q`, traced over `[0, 1]`. -/
def segmentParam (p q : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t => (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))

-- Theorem: a segment is traced at constant speed, namely the distance between its
-- endpoints.
theorem speed_segmentParam (p q : ℝ × ℝ) :
    speed (segmentParam p q) = fun _ => Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
  have hd : ∀ (c d : ℝ) (t : ℝ), HasDerivAt (fun s : ℝ => c + s * d) d t := by
    intro c d t
    simpa using ((hasDerivAt_id t).mul_const d).const_add c
  ext t
  change Real.sqrt (deriv (fun s : ℝ => p.1 + s * (q.1 - p.1)) t ^ 2 +
      deriv (fun s : ℝ => p.2 + s * (q.2 - p.2)) t ^ 2) = _
  rw [(hd p.1 (q.1 - p.1) t).deriv, (hd p.2 (q.2 - p.2) t).deriv]

-- Theorem: `arcLengthOf` really does compute length — on a straight segment it returns
-- exactly the distance formula. This is the sanity check that `speed` / `arcLengthOf`
-- were written correctly.
theorem arcLengthOf_segmentParam (p q : ℝ × ℝ) :
    arcLengthOf (segmentParam p q) 0 1 =
      Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
  rw [arcLengthOf, speed_segmentParam]
  simp

-- Theorem: a straight segment lying inside a constructible curve, with `PConstructible`
-- endpoints, has `PConstructible` arc length.
--
-- Note the conclusion is *identical* to that of `dist_Pconstructible` above, which is
-- proved without `PConstructible.arc_length`. That is the intended sanity check on the
-- new constructor: on straight segments it grants no number that was not already
-- constructible. It also exercises every side condition of the constructor, confirming
-- they are dischargeable in practice.
theorem arcLength_segment_Pconstructible {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
    (p q : ℝ × ℝ) (hne : p ≠ q)
    (hsub : segmentParam p q '' Set.Icc 0 1 ⊆ S)
    (hp1 : PConstructible p.1) (hp2 : PConstructible p.2)
    (hq1 : PConstructible q.1) (hq2 : PConstructible q.2) :
    PConstructible (Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)) := by
  rw [← arcLengthOf_segmentParam p q]
  -- `p ≠ q` means the segment is nondegenerate in at least one coordinate, which is what
  -- makes the parametrization injective.
  have hkey : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    simpa [sub_ne_zero, ne_comm, Prod.ext_iff, not_and_or, or_iff_not_imp_left] using hne
  refine PConstructible.arc_length hS _ zero_le_one hsub ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- injective on `[0, 1]`
    intro t₁ _ t₂ _ h
    have h1 : p.1 + t₁ * (q.1 - p.1) = p.1 + t₂ * (q.1 - p.1) := congrArg Prod.fst h
    have h2 : p.2 + t₁ * (q.2 - p.2) = p.2 + t₂ * (q.2 - p.2) := congrArg Prod.snd h
    rcases hkey with hk | hk
    · exact mul_right_cancel₀ hk (by linarith : t₁ * (q.1 - p.1) = t₂ * (q.1 - p.1))
    · exact mul_right_cancel₀ hk (by linarith : t₁ * (q.2 - p.2) = t₂ * (q.2 - p.2))
  · -- differentiable in each coordinate
    intro t _
    exact ⟨by fun_prop, by fun_prop⟩
  · -- the speed is constant, hence integrable
    rw [speed_segmentParam]
    exact intervalIntegrable_const
  · simpa [segmentParam] using hp1
  · simpa [segmentParam] using hp2
  · simpa [segmentParam] using hq1
  · simpa [segmentParam] using hq2

/-! ### Cubic Bézier curves

Sanity checks on the `cubic_bezier` primitive. The drawn arc really does run from the
first control point to the last, and spacing the four control points evenly along a line
collapses the Bernstein cubic to the straight parametrization `segmentParam`.

The latter is what makes the primitive earn its place: it turns every segment between
P-constructible endpoints into a constructible curve. That was not available before —
`poly_graph` is a graph over `x`, so it cannot produce a vertical segment, and its
coefficients are rational rather than merely P-constructible. -/

-- Theorem: a cubic Bézier starts at its first control point.
theorem bezierParam_zero (p₁ p₂ p₃ p₄ : ℝ × ℝ) : bezierParam p₁ p₂ p₃ p₄ 0 = p₁ := by
  simp [bezierParam]

-- Theorem: ... and ends at its last.
theorem bezierParam_one (p₁ p₂ p₃ p₄ : ℝ × ℝ) : bezierParam p₁ p₂ p₃ p₄ 1 = p₄ := by
  simp [bezierParam]

-- Theorem: control points spaced evenly along the segment from `p` to `q` make the
-- Bézier the linear parametrization of that segment (the Bernstein weights reproduce
-- the identity, so the cubic terms cancel exactly).
theorem bezierParam_eq_segmentParam (p q : ℝ × ℝ) :
    bezierParam p (p.1 + (q.1 - p.1) / 3, p.2 + (q.2 - p.2) / 3)
        (p.1 + 2 * (q.1 - p.1) / 3, p.2 + 2 * (q.2 - p.2) / 3) q =
      segmentParam p q := by
  funext t
  simp only [bezierParam, segmentParam, Prod.mk.injEq]
  constructor <;> ring

-- Theorem: the straight segment joining two P-constructible points is a constructible
-- curve.
theorem segment_PConstructibleCurve (p q : ℝ × ℝ)
    (hp1 : PConstructible p.1) (hp2 : PConstructible p.2)
    (hq1 : PConstructible q.1) (hq2 : PConstructible q.2) :
    PConstructibleCurve (segmentParam p q '' Set.Icc 0 1) := by
  rw [← bezierParam_eq_segmentParam]
  -- The interior control points are P-constructible, being built from the endpoints by
  -- `+ - * /` alone.
  have hmid : ∀ c : ℝ, PConstructible c → ∀ a b : ℝ, PConstructible a → PConstructible b →
      PConstructible (a + c * (b - a) / 3) := fun c hc a b ha hb =>
    PConstructible.add ha
      (PConstructible.div (PConstructible.mul hc (PConstructible.sub hb ha))
        three_Pconstructible)
  refine PConstructibleCurve.cubic_bezier _ _ _ _ hp1 hp2 ?_ ?_ ?_ ?_ hq1 hq2
  · simpa using hmid 1 PConstructible.base_one _ _ hp1 hq1
  · simpa using hmid 1 PConstructible.base_one _ _ hp2 hq2
  · exact hmid 2 two_Pconstructible _ _ hp1 hq1
  · exact hmid 2 two_Pconstructible _ _ hp2 hq2

end Pconstructible
