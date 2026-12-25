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

import Pptc.Gamma.Multiplication3
import Pptc.Gamma.Quarters
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Pptc.Gamma.Twelfths

`Γ` at denominator 12 is P-constructible.
-/

namespace Pconstructible

/-! ### Gauss's triplication, and with it `Γ(1/12)`

Mathlib proves only the `k = 2` case of Gauss's multiplication theorem, so the `k = 3` case
is proved from scratch in `Pptc.Gamma.Multiplication3` — Bohr-Mollerup on `(0, ∞)`, then
descent along the recurrence to the rest of the line — and used here as
`Gamma_mul_Gamma_add_third_mul_Gamma_add_two_thirds`. Unlike the singular value above it
needs no transcendental input at all: it is a functional equation of the same character as
duplication and reflection, and with it denominator `12` follows from the already
unconditional `Γ(1/4)`, `Γ(1/3)` and `Γ(1/6)`. Duplication and reflection alone do not
suffice: they pin down `Γ(1/12) / Γ(5/12)` but never either factor. Triplication at
`s = 1/12` supplies the missing *product* `Γ(1/12) Γ(5/12)`, and product times ratio is a
square. -/

-- Theorem: `Γ(5/6)` is P-constructible, by reflection from `Γ(1/6)`.
@[pconstructible]
theorem Gamma_five_sixths_Pconstructible : PConstructible (Real.Gamma (5 / 6)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (1 / 6) (by norm_num))
    Gamma_one_sixth_Pconstructible
  rwa [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at this

-- Theorem: triplication at `s = 1/12`, where the third factor `Γ(3/4)` and the right-hand
-- side's `Γ(1/4)` are both already unconditional. This is the product that duplication and
-- reflection cannot reach.
theorem Gamma_one_twelfth_mul_five_twelfths :
    Real.Gamma (1 / 12) * Real.Gamma (5 / 12)
      = 2 * Real.pi * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
  have h := Gamma_mul_Gamma_add_third_mul_Gamma_add_two_thirds (1 / 12 : ℝ)
  rw [show (1 : ℝ) / 12 + 1 / 3 = 5 / 12 by norm_num,
    show (1 : ℝ) / 12 + 2 / 3 = 3 / 4 by norm_num,
    show (3 : ℝ) * (1 / 12) = 1 / 4 by norm_num,
    show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at h
  have h34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp
  linear_combination h

-- Theorem: hence that product is P-constructible.
theorem Gamma_one_twelfth_mul_five_twelfths_Pconstructible :
    PConstructible (Real.Gamma (1 / 12) * Real.Gamma (5 / 12)) := by
  rw [Gamma_one_twelfth_mul_five_twelfths]
  pconstructible

-- Theorem: `Γ(1/12)` is P-constructible. `Γ(11/12)` cancels between reflection at `1/12`
-- and duplication at `s = 5/12` (whose `Γ(2s) = Γ(5/6)` is unconditional), leaving
-- `Γ(1/12)²` as the triplication product times an elementary factor.
@[pconstructible]
theorem Gamma_one_twelfth_Pconstructible : PConstructible (Real.Gamma (1 / 12)) := by
  have hpos : 0 < Real.Gamma (1 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have h512 : 0 < Real.Gamma (5 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have h1112 : 0 < Real.Gamma (11 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl : Real.Gamma (1 / 12) * Real.Gamma (11 / 12)
      = Real.pi / Real.sin (Real.pi * (1 / 12)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 12 : ℝ)
    rwa [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num] at h
  have hdup : Real.Gamma (5 / 12) * Real.Gamma (11 / 12)
      = Real.Gamma (5 / 6) * dupFactor (5 / 12) := by
    have h := Gamma_mul_Gamma_add_half' (5 / 12 : ℝ)
    rwa [show (5 : ℝ) / 12 + 1 / 2 = 11 / 12 by norm_num,
      show (2 : ℝ) * (5 / 12) = 5 / 6 by norm_num] at h
  have hsq : PConstructible (Real.Gamma (1 / 12) ^ 2) := by
    have key : Real.Gamma (1 / 12) ^ 2
        = Real.Gamma (1 / 12) * Real.Gamma (5 / 12)
            * (Real.Gamma (1 / 12) * Real.Gamma (11 / 12))
            / (Real.Gamma (5 / 12) * Real.Gamma (11 / 12)) := by
      field_simp
    rw [key, hrefl, hdup]
    exact PConstructible.div
      (PConstructible.mul Gamma_one_twelfth_mul_five_twelfths_Pconstructible
        (PConstructible.div pi_Pconstructible
          (sin_Pconstructible
            (PConstructible.mul pi_Pconstructible
              (ratval_Pconstructible (1 / 12) (by norm_num))))))
      (PConstructible.mul Gamma_five_sixths_Pconstructible
        (dupFactor_Pconstructible (ratval_Pconstructible (5 / 12) (by norm_num))))
  have h := sqrt_Pconstructible hsq
  rwa [Real.sqrt_sq hpos.le] at h

-- Theorem: `Γ(5/12)` follows, dividing the triplication product by `Γ(1/12)`.
@[pconstructible]
theorem Gamma_five_twelfths_Pconstructible : PConstructible (Real.Gamma (5 / 12)) := by
  have hpos : 0 < Real.Gamma (1 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have key : Real.Gamma (5 / 12)
      = Real.Gamma (1 / 12) * Real.Gamma (5 / 12) / Real.Gamma (1 / 12) := by
    field_simp
  rw [key]
  exact PConstructible.div Gamma_one_twelfth_mul_five_twelfths_Pconstructible
    Gamma_one_twelfth_Pconstructible

-- Theorem: `Γ(7/12)`, by reflection from `Γ(5/12)`.
@[pconstructible]
theorem Gamma_seven_twelfths_Pconstructible : PConstructible (Real.Gamma (7 / 12)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (5 / 12) (by norm_num))
    Gamma_five_twelfths_Pconstructible
  rwa [show (1 : ℝ) - 5 / 12 = 7 / 12 by norm_num] at this

-- Theorem: `Γ(11/12)`, by reflection from `Γ(1/12)`.
@[pconstructible]
theorem Gamma_eleven_twelfths_Pconstructible : PConstructible (Real.Gamma (11 / 12)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (1 / 12) (by norm_num))
    Gamma_one_twelfth_Pconstructible
  rwa [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num] at this

-- Theorem: `Γ(n/12)` is P-constructible for every integer `n`. Denominator `12` is now an
-- unconditional family, and with it every denominator dividing `12`.
@[pconstructible]
theorem Gamma_intCast_div_twelve_Pconstructible
    (n : ℤ) : PConstructible (Real.Gamma ((n : ℝ) / 12)) := by
  rw [show ((n : ℝ)) / 12 = (n : ℝ) / ((12 : ℕ) : ℝ) by norm_num]
  refine Gamma_intCast_div_Pconstructible (by norm_num) (fun r hr => ?_) n
  interval_cases r
  · rw [show ((0 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 0 by norm_num, Real.Gamma_zero]
    exact zero_Pconstructible
  · rw [show ((1 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 1 / 12 by norm_num]
    exact Gamma_one_twelfth_Pconstructible
  · rw [show ((2 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 1 / 6 by norm_num]
    exact Gamma_one_sixth_Pconstructible
  · rw [show ((3 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 1 / 4 by norm_num]
    exact Gamma_one_quarter_Pconstructible
  · rw [show ((4 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 1 / 3 by norm_num]
    exact Gamma_one_third_Pconstructible
  · rw [show ((5 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 5 / 12 by norm_num]
    exact Gamma_five_twelfths_Pconstructible
  · rw [show ((6 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 1 / 2 by norm_num]
    exact Gamma_one_half_Pconstructible
  · rw [show ((7 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 7 / 12 by norm_num]
    exact Gamma_seven_twelfths_Pconstructible
  · rw [show ((8 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 2 / 3 by norm_num]
    exact Gamma_two_thirds_Pconstructible
  · rw [show ((9 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 3 / 4 by norm_num]
    exact Gamma_three_quarters_Pconstructible
  · rw [show ((10 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 5 / 6 by norm_num]
    exact Gamma_five_sixths_Pconstructible
  · rw [show ((11 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 11 / 12 by norm_num]
    exact Gamma_eleven_twelfths_Pconstructible

end Pconstructible
