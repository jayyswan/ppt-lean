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
import Pptc.Elementary.Pi
import Pptc.Geometry.Coordinates
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Elementary.InverseTrig

Arccosine, arcsine and arctangent of P-constructible numbers are P-constructible.
-/

namespace Pconstructible

section ArcTrig
/-! ### Inverse trigonometric functions

`arccos_Pconstructible_of_mem_Icc`, proved above alongside `π`, already does all of the
geometry; what is left here is bookkeeping. Note how much cheaper these are than `cos`
and `sin`: those needed `arc_of_length` to *lay out* an arc of known length, and then a
second curve to discover where it landed. Here both endpoints are known from the start
and only their separation along the circle is wanted, so `PConstructible.arc_length`
simply reads it off.

All three statements come out unconditional. Mathlib clamps the inverse functions outside
their natural domain — `arccos x` is `π` for `x ≤ -1` and `0` for `x ≥ 1` — and those
values are P-constructible too, so the bound `-1 ≤ x ≤ 1` is needed only by the geometric
core and not by anything built on it. -/

-- Theorem: the arccosine of a P-constructible number is P-constructible. No bound on `x`
-- is needed: outside `[-1, 1]` Mathlib's `arccos` is constantly `π` or `0`.
@[pconstructible]
theorem arccos_Pconstructible {x : ℝ} (hx : PConstructible x) :
    PConstructible (Real.arccos x) := by
  rcases le_total x (-1) with h | h₁
  · rw [Real.arccos_eq_pi.mpr h]
    exact pi_Pconstructible
  rcases le_total x 1 with h₂ | h₂
  · exact arccos_Pconstructible_of_mem_Icc hx h₁ h₂
  · rw [Real.arccos_eq_zero.mpr h₂]
    exact zero_Pconstructible

-- Theorem: the arcsine of a P-constructible number is P-constructible.
--
-- `arccos` is *defined* in Mathlib as `π / 2 - arcsin`, so this is the previous theorem
-- rearranged; the complementary angle costs only a subtraction and a halving.
@[pconstructible]
theorem arcsin_Pconstructible {x : ℝ} (hx : PConstructible x) :
    PConstructible (Real.arcsin x) := by
  have h := PConstructible.sub (PConstructible.div pi_Pconstructible two_Pconstructible)
    (arccos_Pconstructible hx)
  rwa [Real.arccos_eq_pi_div_two_sub_arcsin, sub_sub_cancel] at h

-- Theorem: the arctangent of a P-constructible number is P-constructible.
--
-- Via `arctan x = arcsin (x / √(1 + x²))`. Unlike `tan_Pconstructible` there are no poles
-- to worry about, and `1 + x²` is positive, so the square root is a genuine one.
@[pconstructible]
theorem arctan_Pconstructible {x : ℝ} (hx : PConstructible x) :
    PConstructible (Real.arctan x) := by
  rw [Real.arctan_eq_arcsin]
  refine arcsin_Pconstructible (PConstructible.div hx (sqrt_Pconstructible ?_))
  simpa [pow_two] using PConstructible.add PConstructible.base_one (PConstructible.mul hx hx)

end ArcTrig

end Pconstructible
