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
import Pptc.Geometry.BoundingBox
import Pptc.Geometry.Coordinates
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Elementary.Pi

`π` is P-constructible, and so is `arccos` on `[-1, 1]`.
-/

namespace Pconstructible

/-! ### π is P-constructible

Measuring half of the unit circle. A *full* circle cannot be used directly: `θ ↦ (cos θ,
sin θ)` on `[0, 2π]` has `γ 0 = γ (2π)`, so it fails the injectivity side condition of
`PConstructible.arc_length`. The upper half circle avoids that, and its two endpoints
`(1, 0)` and `(-1, 0)` are P-constructible points, as required. Its length is `π`. -/

-- Theorem: -1 is P-constructible.
theorem neg_one_Pconstructible : PConstructible (-1 : ℝ) :=
  neg_Pconstructible PConstructible.base_one

/-- The unit circle, obtained from the `ellipse` constructor with centre `(0, 0)` and
bounding box `2 × 2`. -/
theorem unitCircle_PConstructibleCurve :
    PConstructibleCurve
      {p : ℝ × ℝ | ((p.1 - 0) / (2 / 2)) ^ 2 + ((p.2 - 0) / (2 / 2)) ^ 2 = 1} :=
  PConstructibleCurve.ellipse 0 0 2 2 zero_Pconstructible zero_Pconstructible
    two_Pconstructible two_Pconstructible (by norm_num) (by norm_num)

/-- The unit circle parametrized by angle. Restricted to `[0, π]` this traces the upper
half circle injectively. -/
noncomputable def circleParam : ℝ → ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ)

-- Theorem: the circle is traced at unit speed, so arc length agrees with angle.
theorem speed_circleParam (θ : ℝ) : speed circleParam θ = 1 := by
  have hc : HasDerivAt (fun s : ℝ => (circleParam s).1) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hs : HasDerivAt (fun s : ℝ => (circleParam s).2) (Real.cos θ) θ := Real.hasDerivAt_sin θ
  rw [speed, hc.deriv, hs.deriv, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

-- Theorem: `circleParam` traces the circle at unit speed, so the arc swept from angle `0`
-- to angle `L` has length exactly `L`; the upper half circle (`L = π`) is the case used
-- for `pi_Pconstructible`.
theorem arcLengthOf_circleParam (L : ℝ) : arcLengthOf circleParam 0 L = L := by
  rw [arcLengthOf]
  simp [speed_circleParam]

/-! ### The circular arc: `arccos` and `π`

The arc of the unit circle running from `(1, 0)` to `(x, √(1 - x²))` has length exactly
`arccos x`, and both of those endpoints are P-constructible as soon as `x` is — so
`PConstructible.arc_length` can measure it with no auxiliary curve. Taking `x = -1`
sweeps the entire upper half circle and so produces `π`. -/

-- Theorem: `arccos x` is P-constructible for P-constructible `x` in `[-1, 1]`.
--
-- The angle `arccos x` is at most `π`, which is exactly the range on which `cos` is
-- injective, so the arc traced over `[0, arccos x]` never doubles back and its integral
-- is a genuine length.
theorem arccos_Pconstructible_of_mem_Icc {x : ℝ} (hx : PConstructible x)
    (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : PConstructible (Real.arccos x) := by
  rw [← arcLengthOf_circleParam (Real.arccos x)]
  refine PConstructible.arc_length unitCircle_PConstructibleCurve circleParam
    (Real.arccos_nonneg x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the arc lies on the unit circle
    rintro p ⟨θ, _, rfl⟩
    simp only [Set.mem_ofPred_eq, circleParam, sub_zero]
    norm_num
  · -- injective on `[0, arccos x] ⊆ [0, π]`, because `cos` is
    intro t₁ ht₁ t₂ ht₂ h
    exact Real.injOn_cos.mono (Set.Icc_subset_Icc le_rfl (Real.arccos_le_pi x))
      ht₁ ht₂ (congrArg Prod.fst h)
  · -- differentiable in each coordinate
    intro t _
    exact ⟨(Real.hasDerivAt_cos t).differentiableAt, (Real.hasDerivAt_sin t).differentiableAt⟩
  · -- unit speed, hence integrable
    rw [show speed circleParam = fun _ => (1 : ℝ) from funext speed_circleParam]
    exact intervalIntegrable_const
  · simpa [circleParam] using PConstructible.base_one
  · simpa [circleParam] using zero_Pconstructible
  · -- the far endpoint is `(x, √(1 - x²))`
    simpa [circleParam, Real.cos_arccos h₁ h₂] using hx
  · simpa [circleParam, Real.sin_arccos, pow_two] using
      sqrt_Pconstructible (PConstructible.sub PConstructible.base_one (PConstructible.mul hx hx))

-- Theorem: π is P-constructible.
--
-- Note this is a genuinely new number: unlike `arcLength_segment_Pconstructible`, whose
-- conclusion was already reachable via `dist_Pconstructible`, π is transcendental and so
-- is *not* obtainable from the arithmetic closure or from `sqrt_Pconstructible`. It
-- enters only through `PConstructible.arc_length`.
--
-- It is the case `x = -1` of the lemma above: the arc from `(1, 0)` round to `(-1, 0)`
-- is the whole upper half circle, so its length is `arccos (-1) = π`.
@[pconstructible]
theorem pi_Pconstructible : PConstructible Real.pi := by
  rw [← Real.arccos_neg_one]
  exact arccos_Pconstructible_of_mem_Icc neg_one_Pconstructible (by norm_num) (by norm_num)

theorem pi_div_two_Pconstructible : PConstructible (Real.pi / 2) :=
  PConstructible.div pi_Pconstructible two_Pconstructible

end Pconstructible
