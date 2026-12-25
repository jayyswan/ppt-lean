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
import Pptc.Tactic

/-! # Pptc.Geometry.Translation

A drawable curve can be translated by any P-constructible vector.
-/

namespace Pconstructible

/-! ### Translating a curve

`PConstructibleCurve.translate_x` and `translate_y` slide a curve along one axis; used
together they move it anywhere. They are the only operations here that do not fix the
origin, and what they buy is not new *pictures* — a translated ellipse was always
available, since `ellipse` carries its own centre — but the curves that were pinned to
the axes. `power_law` draws `y = c / x` and nothing else, so until now both branches of
every hyperbola straddled the origin. Together with `linearMap_PConstructibleCurve` below
they also close the class under every *affine* map of the plane, not merely the linear
ones. -/

-- Theorem: a curve may be translated by any P-constructible vector, by translating along
-- each axis in turn.
theorem translate_PConstructibleCurve {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
    {u v : ℝ} (hu : PConstructible u) (hv : PConstructible v) :
    PConstructibleCurve ((fun p : ℝ × ℝ => (p.1 + u, p.2 + v)) '' S) := by
  simpa [Set.image_image] using
    PConstructibleCurve.translate_y (PConstructibleCurve.translate_x hS hu) hv

end Pconstructible
