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

-- Targeted imports rather than `import Mathlib`; see the note in `Pptc.Defs`.
import Pptc.Algebraic.Decic.TschirnhausDatum

/-! # Pptc.Algebraic.Decic.AllDecics

**Every real root of a nonzero polynomial of degree at most 10 with P-constructible
coefficients is P-constructible** (`root_Pconstructible_deg10_coeffs`). In particular all real
roots of nonics and decics over `P` are PowerPoint-constructible.

This is `notes/beyond-octics/D9-D10-quintic-graphs.md`, now unconditional: `poly_graph` accepts
P-constructible coefficients (`Defs.lean`), so the row-B5 quintic graph is drawable
(`QuinticEngine`), and the odd Tschirnhaus datum (`TschirnhausDatum`) feeds the resolvent
(`Resolvent`) through the minimal-polynomial argument of `DegreeAtMost10`.
-/

open Polynomial

namespace Pconstructible

-- Theorem: every real root of a nonzero polynomial of degree at most 10 whose coefficients are
-- P-constructible is P-constructible.
theorem root_Pconstructible_deg10_coeffs {g : ℝ[X]} (hg : g ≠ 0) (h10 : g.natDegree ≤ 10)
    (hcoef : ∀ k, PConstructible (g.coeff k)) {α : ℝ} (hα : g.eval α = 0) :
    PConstructible α :=
  root_Pconstructible_deg10_coeffs_of oddTschirnhaus hg h10 hcoef hα

end Pconstructible
