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

import Pptc.Gamma.Level24
import Pptc.Gamma.Twelfths
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Pptc.Gamma.TwentyFourths

`Γ` at denominator 24 is P-constructible.
-/

namespace Pconstructible

/-! ### `Γ(1/24)`, from the level-24 substitution

`Pptc.Gamma.Level24` evaluates the singular value at `N = 3/2` — the modulus at which
`K'/K = √(3/2)` — by an explicit degree-12 algebraic substitution, and reads off

`Γ(1/24)/Γ(13/24) + (√3+√6) Γ(5/24)/Γ(17/24) + (3+√6) Γ(7/24)/Γ(19/24)
    + cot(π/24) Γ(11/24)/Γ(23/24) = 12/(ρ √π) · F(κ, π)`

whose right-hand side is P-constructible.  Duplication turns each `Γ(p)/Γ(p+1/2)` into
`Γ(p)²` over a denominator of level `12`, so the left-hand side is `Γ(1/24)²` times a
P-constructible factor once the three ratios below are in hand.

Why a new input was needed at all, with denominators `8` and `12` already there: consider
the twist `Γ(a/24) ↦ t ^ χ(a) · Γ(a/24)`, where `χ` is the quadratic character of
discriminant `-24` (`+1` on `1, 5, 7, 11` and `-1` on `13, 17, 19, 23`). It fixes `π`,
every algebraic number, and every `Γ(a/n)` with `n ∣ 12` or `n ∣ 8`, and it preserves
reflection and every Gauss multiplication relation at level `24`, since `χ` sums to zero
over each of the relevant residue sets — `{1, 13}` for duplication, `{1, 9, 17}` for
triplication, `{1, 7, 13, 19}` for `k = 4`. No combination of the functional equations can
therefore pin down `Γ(1/24)`: they fix the three ratios below and nothing more. The
substitution supplies exactly the missing `χ`-weighted quantity.

Level `24` is where the method stops. Every character of `(ℤ/24)ˣ` is quadratic — `24` is
the largest modulus for which that is true — so all four odd characters mod `24` belong to
imaginary quadratic fields (`ℚ(i)`, `ℚ(√-2)`, `ℚ(√-3)`, `ℚ(√-6)`), and each has a CM
period. Mod `5` the odd characters have order `4`, no imaginary quadratic field has
conductor `5`, and the method gives nothing. -/

/-! #### The three ratios the functional equations do reach

Each is a quotient of two known products in which the unknown `Γ(13/24)` or `Γ(17/24)`
cancels: duplication supplies the numerator, reflection the denominator. Together they
determine `Γ(5/24)`, `Γ(7/24)` and `Γ(11/24)` from `Γ(1/24)`. -/

-- Theorem: `Γ(1/24) / Γ(11/24)` is P-constructible. Duplication at `s = 1/24` gives
-- `Γ(1/24) Γ(13/24) = Γ(1/12) · dupFactor (1/24)`; reflection at `11/24` gives
-- `Γ(11/24) Γ(13/24)`; the quotient is the ratio.
theorem Gamma_one_div_eleven_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (1 / 24) / Real.Gamma (11 / 24)) := by
  have h11 : (0 : ℝ) < Real.Gamma (11 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h13 : (0 : ℝ) < Real.Gamma (13 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have hdup : Real.Gamma (1 / 24) * Real.Gamma (13 / 24)
      = Real.Gamma (1 / 12) * dupFactor (1 / 24) := by
    have h := Gamma_mul_Gamma_add_half' (1 / 24 : ℝ)
    rwa [show (1 : ℝ) / 24 + 1 / 2 = 13 / 24 by norm_num,
      show (2 : ℝ) * (1 / 24) = 1 / 12 by norm_num] at h
  have hrefl : Real.Gamma (11 / 24) * Real.Gamma (13 / 24)
      = Real.pi / Real.sin (Real.pi * (11 / 24)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (11 / 24 : ℝ)
    rwa [show (1 : ℝ) - 11 / 24 = 13 / 24 by norm_num] at h
  have key : Real.Gamma (1 / 24) / Real.Gamma (11 / 24)
      = Real.Gamma (1 / 24) * Real.Gamma (13 / 24)
          / (Real.Gamma (11 / 24) * Real.Gamma (13 / 24)) := by
    field_simp
  rw [key, hdup, hrefl]
  pconstructible

-- Theorem: `Γ(5/24) / Γ(7/24)` is P-constructible, by the same argument one step over:
-- duplication at `s = 5/24` against reflection at `7/24`, with `Γ(17/24)` cancelling.
theorem Gamma_five_div_seven_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (5 / 24) / Real.Gamma (7 / 24)) := by
  have h7 : (0 : ℝ) < Real.Gamma (7 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h17 : (0 : ℝ) < Real.Gamma (17 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have hdup : Real.Gamma (5 / 24) * Real.Gamma (17 / 24)
      = Real.Gamma (5 / 12) * dupFactor (5 / 24) := by
    have h := Gamma_mul_Gamma_add_half' (5 / 24 : ℝ)
    rwa [show (5 : ℝ) / 24 + 1 / 2 = 17 / 24 by norm_num,
      show (2 : ℝ) * (5 / 24) = 5 / 12 by norm_num] at h
  have hrefl : Real.Gamma (7 / 24) * Real.Gamma (17 / 24)
      = Real.pi / Real.sin (Real.pi * (7 / 24)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (7 / 24 : ℝ)
    rwa [show (1 : ℝ) - 7 / 24 = 17 / 24 by norm_num] at h
  have key : Real.Gamma (5 / 24) / Real.Gamma (7 / 24)
      = Real.Gamma (5 / 24) * Real.Gamma (17 / 24)
          / (Real.Gamma (7 / 24) * Real.Gamma (17 / 24)) := by
    field_simp
  rw [key, hdup, hrefl]
  pconstructible

-- Theorem: `Γ(1/24) / Γ(7/24)` is P-constructible. Here it is triplication at `s = 1/24`
-- that supplies the numerator — `Γ(1/24) Γ(3/8) Γ(17/24) = 2 π 3 ^ (3/8) Γ(1/8)`, whose
-- right-hand side is unconditional — again against reflection at `7/24`.
theorem Gamma_one_div_seven_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (1 / 24) / Real.Gamma (7 / 24)) := by
  have h7 : (0 : ℝ) < Real.Gamma (7 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h17 : (0 : ℝ) < Real.Gamma (17 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h38 : (0 : ℝ) < Real.Gamma (3 / 8) := Real.Gamma_pos_of_pos (by norm_num)
  have htrip : Real.Gamma (1 / 24) * Real.Gamma (3 / 8) * Real.Gamma (17 / 24)
      = 2 * Real.pi * (3 : ℝ) ^ ((3 : ℝ) / 8) * Real.Gamma (1 / 8) := by
    have h := Gamma_mul_Gamma_add_third_mul_Gamma_add_two_thirds (1 / 24 : ℝ)
    rwa [show (1 : ℝ) / 24 + 1 / 3 = 3 / 8 by norm_num,
      show (1 : ℝ) / 24 + 2 / 3 = 17 / 24 by norm_num,
      show (3 : ℝ) * (1 / 24) = 1 / 8 by norm_num,
      show (1 : ℝ) / 2 - 1 / 8 = (3 : ℝ) / 8 by norm_num] at h
  have hrefl : Real.Gamma (7 / 24) * Real.Gamma (17 / 24)
      = Real.pi / Real.sin (Real.pi * (7 / 24)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (7 / 24 : ℝ)
    rwa [show (1 : ℝ) - 7 / 24 = 17 / 24 by norm_num] at h
  have key : Real.Gamma (1 / 24) / Real.Gamma (7 / 24)
      = Real.Gamma (1 / 24) * Real.Gamma (3 / 8) * Real.Gamma (17 / 24)
          / (Real.Gamma (3 / 8) * (Real.Gamma (7 / 24) * Real.Gamma (17 / 24))) := by
    field_simp
  rw [key, htrip, hrefl]
  pconstructible

/-! #### `Γ(1/24)` and the rest of the residues -/

-- Theorem: `Γ(1/24)` is P-constructible. Duplication turns each ratio `Γ(p)/Γ(p + 1/2)`
-- of `Pconstructible.lvGamma_key` into `Γ(p) ^ 2` over a level-`12` denominator; the three
-- ratios above convert `Γ(5/24), Γ(7/24), Γ(11/24)` into `Γ(1/24)`, so the whole left-hand
-- side is `Γ(1/24) ^ 2` times a P-constructible positive factor.
@[pconstructible]
theorem Gamma_one_twentyfourth_Pconstructible : PConstructible (Real.Gamma (1 / 24)) := by
  have h1 : (0 : ℝ) < Real.Gamma (1 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h5 : (0 : ℝ) < Real.Gamma (5 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h7 : (0 : ℝ) < Real.Gamma (7 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h11 : (0 : ℝ) < Real.Gamma (11 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have g12 : (0 : ℝ) < Real.Gamma (1 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have g512 : (0 : ℝ) < Real.Gamma (5 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have g712 : (0 : ℝ) < Real.Gamma (7 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have g1112 : (0 : ℝ) < Real.Gamma (11 / 12) := Real.Gamma_pos_of_pos (by norm_num)
  have hd : ∀ s : ℝ, 0 < dupFactor s := fun s => by
    simp only [dupFactor]
    positivity
  have d1 : Real.Gamma (1 / 24) * Real.Gamma (13 / 24)
      = Real.Gamma (1 / 12) * dupFactor (1 / 24) := by
    have h := Gamma_mul_Gamma_add_half' (1 / 24 : ℝ)
    rwa [show (1 : ℝ) / 24 + 1 / 2 = 13 / 24 by norm_num,
      show (2 : ℝ) * (1 / 24) = 1 / 12 by norm_num] at h
  have d5 : Real.Gamma (5 / 24) * Real.Gamma (17 / 24)
      = Real.Gamma (5 / 12) * dupFactor (5 / 24) := by
    have h := Gamma_mul_Gamma_add_half' (5 / 24 : ℝ)
    rwa [show (5 : ℝ) / 24 + 1 / 2 = 17 / 24 by norm_num,
      show (2 : ℝ) * (5 / 24) = 5 / 12 by norm_num] at h
  have d7 : Real.Gamma (7 / 24) * Real.Gamma (19 / 24)
      = Real.Gamma (7 / 12) * dupFactor (7 / 24) := by
    have h := Gamma_mul_Gamma_add_half' (7 / 24 : ℝ)
    rwa [show (7 : ℝ) / 24 + 1 / 2 = 19 / 24 by norm_num,
      show (2 : ℝ) * (7 / 24) = 7 / 12 by norm_num] at h
  have d11 : Real.Gamma (11 / 24) * Real.Gamma (23 / 24)
      = Real.Gamma (11 / 12) * dupFactor (11 / 24) := by
    have h := Gamma_mul_Gamma_add_half' (11 / 24 : ℝ)
    rwa [show (11 : ℝ) / 24 + 1 / 2 = 23 / 24 by norm_num,
      show (2 : ℝ) * (11 / 24) = 11 / 12 by norm_num] at h
  have q5 : PConstructible (Real.Gamma (5 / 24) / Real.Gamma (1 / 24)) := by
    have e : Real.Gamma (5 / 24) / Real.Gamma (1 / 24)
        = Real.Gamma (5 / 24) / Real.Gamma (7 / 24)
            / (Real.Gamma (1 / 24) / Real.Gamma (7 / 24)) := by
      field_simp
    rw [e]
    exact PConstructible.div Gamma_five_div_seven_twentyfourths_Pconstructible
      Gamma_one_div_seven_twentyfourths_Pconstructible
  have q7 : PConstructible (Real.Gamma (7 / 24) / Real.Gamma (1 / 24)) := by
    have e : Real.Gamma (7 / 24) / Real.Gamma (1 / 24)
        = 1 / (Real.Gamma (1 / 24) / Real.Gamma (7 / 24)) := by field_simp
    rw [e]
    exact PConstructible.div PConstructible.base_one
      Gamma_one_div_seven_twentyfourths_Pconstructible
  have q11 : PConstructible (Real.Gamma (11 / 24) / Real.Gamma (1 / 24)) := by
    have e : Real.Gamma (11 / 24) / Real.Gamma (1 / 24)
        = 1 / (Real.Gamma (1 / 24) / Real.Gamma (11 / 24)) := by field_simp
    rw [e]
    exact PConstructible.div PConstructible.base_one
      Gamma_one_div_eleven_twentyfourths_Pconstructible
  have hr2 : PConstructible (Real.sqrt 2) := by pconstructible
  have hr3 : PConstructible (Real.sqrt 3) := by pconstructible
  have hAP : PConstructible (Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3) := by pconstructible
  have hBP : PConstructible (3 + Real.sqrt 2 * Real.sqrt 3) := by pconstructible
  have hCP : PConstructible Pconstructible.lvCot := by
    rw [Pconstructible.lvCot]; pconstructible
  have hApos : (0 : ℝ) < Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3 := Pconstructible.lv_a_pos
  have hBpos : (0 : ℝ) < 3 + Real.sqrt 2 * Real.sqrt 3 := Pconstructible.lv_b_pos
  have hCpos : (0 : ℝ) < Pconstructible.lvCot := Pconstructible.lvCot_pos
  have hbeta : PConstructible (1 / (Real.Gamma (1 / 12) * dupFactor (1 / 24))
      + (Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3)
          * (Real.Gamma (5 / 24) / Real.Gamma (1 / 24)) ^ 2
          / (Real.Gamma (5 / 12) * dupFactor (5 / 24))
      + (3 + Real.sqrt 2 * Real.sqrt 3) * (Real.Gamma (7 / 24) / Real.Gamma (1 / 24)) ^ 2
          / (Real.Gamma (7 / 12) * dupFactor (7 / 24))
      + Pconstructible.lvCot * (Real.Gamma (11 / 24) / Real.Gamma (1 / 24)) ^ 2
          / (Real.Gamma (11 / 12) * dupFactor (11 / 24))) := by pconstructible
  have hbpos : (0 : ℝ) < 1 / (Real.Gamma (1 / 12) * dupFactor (1 / 24))
      + (Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3)
          * (Real.Gamma (5 / 24) / Real.Gamma (1 / 24)) ^ 2
          / (Real.Gamma (5 / 12) * dupFactor (5 / 24))
      + (3 + Real.sqrt 2 * Real.sqrt 3) * (Real.Gamma (7 / 24) / Real.Gamma (1 / 24)) ^ 2
          / (Real.Gamma (7 / 12) * dupFactor (7 / 24))
      + Pconstructible.lvCot * (Real.Gamma (11 / 24) / Real.Gamma (1 / 24)) ^ 2
          / (Real.Gamma (11 / 12) * dupFactor (11 / 24)) := by
    have e1 := hd (1 / 24)
    have e5 := hd (5 / 24)
    have e7 := hd (7 / 24)
    have e11 := hd (11 / 24)
    positivity
  have hkey := Pconstructible.lvGamma_key
  have g13 : (0 : ℝ) < Real.Gamma (13 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have g17 : (0 : ℝ) < Real.Gamma (17 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have g19 : (0 : ℝ) < Real.Gamma (19 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have g23 : (0 : ℝ) < Real.Gamma (23 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have hsum : Real.Gamma (1 / 24) / Real.Gamma (13 / 24)
      + (Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3) * (Real.Gamma (5 / 24) / Real.Gamma (17 / 24))
      + (3 + Real.sqrt 2 * Real.sqrt 3) * (Real.Gamma (7 / 24) / Real.Gamma (19 / 24))
      + Pconstructible.lvCot * (Real.Gamma (11 / 24) / Real.Gamma (23 / 24))
      = Real.Gamma (1 / 24) ^ 2 * (1 / (Real.Gamma (1 / 12) * dupFactor (1 / 24))
        + (Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3)
            * (Real.Gamma (5 / 24) / Real.Gamma (1 / 24)) ^ 2
            / (Real.Gamma (5 / 12) * dupFactor (5 / 24))
        + (3 + Real.sqrt 2 * Real.sqrt 3) * (Real.Gamma (7 / 24) / Real.Gamma (1 / 24)) ^ 2
            / (Real.Gamma (7 / 12) * dupFactor (7 / 24))
        + Pconstructible.lvCot * (Real.Gamma (11 / 24) / Real.Gamma (1 / 24)) ^ 2
            / (Real.Gamma (11 / 12) * dupFactor (11 / 24))) := by
    rw [← d1, ← d5, ← d7, ← d11]
    field_simp
    try ring
  rw [hsum] at hkey
  have hR : PConstructible (12 / (Pconstructible.lvRho * Real.sqrt Real.pi)
      * ellipticF Pconstructible.lvPar Real.pi) := by
    have hnegA : PConstructible (-Pconstructible.lvA) := by
      rw [Pconstructible.lvA, neg_neg]; pconstructible
    have hrho : PConstructible Pconstructible.lvRho := by
      rw [Pconstructible.lvRho]; pconstructible
    have hpar : PConstructible Pconstructible.lvPar := by
      rw [Pconstructible.lvPar]; pconstructible
    have hF := ellipticF_Pconstructible hpar pi_Pconstructible Pconstructible.lvPar_lt_one
    pconstructible
  have hsq : PConstructible (Real.Gamma (1 / 24) ^ 2) := by
    have e : Real.Gamma (1 / 24) ^ 2
        = 12 / (Pconstructible.lvRho * Real.sqrt Real.pi)
            * ellipticF Pconstructible.lvPar Real.pi
          / (1 / (Real.Gamma (1 / 12) * dupFactor (1 / 24))
            + (Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 3)
                * (Real.Gamma (5 / 24) / Real.Gamma (1 / 24)) ^ 2
                / (Real.Gamma (5 / 12) * dupFactor (5 / 24))
            + (3 + Real.sqrt 2 * Real.sqrt 3) * (Real.Gamma (7 / 24) / Real.Gamma (1 / 24)) ^ 2
                / (Real.Gamma (7 / 12) * dupFactor (7 / 24))
            + Pconstructible.lvCot * (Real.Gamma (11 / 24) / Real.Gamma (1 / 24)) ^ 2
                / (Real.Gamma (11 / 12) * dupFactor (11 / 24))) := by
      rw [eq_div_iff hbpos.ne']
      exact hkey
    rw [e]
    exact PConstructible.div hR hbeta
  have h := sqrt_Pconstructible hsq
  rwa [Real.sqrt_sq h1.le] at h

-- Theorem: `Γ(7/24)`, by dividing `Γ(1/24)` by the ratio `Γ(1/24) / Γ(7/24)`.
@[pconstructible]
theorem Gamma_seven_twentyfourths_Pconstructible : PConstructible (Real.Gamma (7 / 24)) := by
  have h1 : (0 : ℝ) < Real.Gamma (1 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h7 : (0 : ℝ) < Real.Gamma (7 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have key : Real.Gamma (7 / 24)
      = Real.Gamma (1 / 24) / (Real.Gamma (1 / 24) / Real.Gamma (7 / 24)) := by
    field_simp
  rw [key]
  exact PConstructible.div Gamma_one_twentyfourth_Pconstructible
    Gamma_one_div_seven_twentyfourths_Pconstructible

-- Theorem: `Γ(5/24)`, by multiplying `Γ(7/24)` by the ratio `Γ(5/24) / Γ(7/24)`.
@[pconstructible]
theorem Gamma_five_twentyfourths_Pconstructible : PConstructible (Real.Gamma (5 / 24)) := by
  have h7 : (0 : ℝ) < Real.Gamma (7 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have key : Real.Gamma (5 / 24)
      = Real.Gamma (7 / 24) * (Real.Gamma (5 / 24) / Real.Gamma (7 / 24)) := by
    field_simp
  rw [key]
  exact PConstructible.mul Gamma_seven_twentyfourths_Pconstructible
    Gamma_five_div_seven_twentyfourths_Pconstructible

-- Theorem: `Γ(11/24)`, by dividing `Γ(1/24)` by the ratio `Γ(1/24) / Γ(11/24)`.
@[pconstructible]
theorem Gamma_eleven_twentyfourths_Pconstructible : PConstructible (Real.Gamma (11 / 24)) := by
  have h1 : (0 : ℝ) < Real.Gamma (1 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have h11 : (0 : ℝ) < Real.Gamma (11 / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have key : Real.Gamma (11 / 24)
      = Real.Gamma (1 / 24) / (Real.Gamma (1 / 24) / Real.Gamma (11 / 24)) := by
    field_simp
  rw [key]
  exact PConstructible.div Gamma_one_twentyfourth_Pconstructible
    Gamma_one_div_eleven_twentyfourths_Pconstructible

-- Theorem: `Γ(13/24)`, by reflection from `Γ(11/24)`.
@[pconstructible]
theorem Gamma_thirteen_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (13 / 24)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (11 / 24) (by norm_num))
    Gamma_eleven_twentyfourths_Pconstructible
  rwa [show (1 : ℝ) - 11 / 24 = 13 / 24 by norm_num] at this

-- Theorem: `Γ(17/24)`, by reflection from `Γ(7/24)`.
@[pconstructible]
theorem Gamma_seventeen_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (17 / 24)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (7 / 24) (by norm_num))
    Gamma_seven_twentyfourths_Pconstructible
  rwa [show (1 : ℝ) - 7 / 24 = 17 / 24 by norm_num] at this

-- Theorem: `Γ(19/24)`, by reflection from `Γ(5/24)`.
@[pconstructible]
theorem Gamma_nineteen_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (19 / 24)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (5 / 24) (by norm_num))
    Gamma_five_twentyfourths_Pconstructible
  rwa [show (1 : ℝ) - 5 / 24 = 19 / 24 by norm_num] at this

-- Theorem: `Γ(23/24)`, by reflection from `Γ(1/24)`.
@[pconstructible]
theorem Gamma_twentythree_twentyfourths_Pconstructible :
    PConstructible (Real.Gamma (23 / 24)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (1 / 24) (by norm_num))
    Gamma_one_twentyfourth_Pconstructible
  rwa [show (1 : ℝ) - 1 / 24 = 23 / 24 by norm_num] at this

-- Theorem: `Γ(n/24)` is P-constructible for every integer `n`. The eight residues coprime
-- to `24` are the new work above; the sixteen others reduce to denominator `12` (the even
-- ones) or denominator `8` (the odd multiples of `3`), both already unconditional.
@[pconstructible]
theorem Gamma_intCast_div_twentyfour_Pconstructible
    (n : ℤ) : PConstructible (Real.Gamma ((n : ℝ) / 24)) := by
  rw [show ((n : ℝ)) / 24 = (n : ℝ) / ((24 : ℕ) : ℝ) by norm_num]
  refine Gamma_intCast_div_Pconstructible (by norm_num) (fun r hr => ?_) n
  interval_cases r
  · rw [show ((0 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((0 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 0
  · rw [show ((1 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 1 / 24 by norm_num]
    exact Gamma_one_twentyfourth_Pconstructible
  · rw [show ((2 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((1 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 1
  · rw [show ((3 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((1 : ℤ) : ℝ) / 8 by norm_num]
    exact Gamma_intCast_div_eight_Pconstructible 1
  · rw [show ((4 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((2 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 2
  · rw [show ((5 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 5 / 24 by norm_num]
    exact Gamma_five_twentyfourths_Pconstructible
  · rw [show ((6 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((3 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 3
  · rw [show ((7 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 7 / 24 by norm_num]
    exact Gamma_seven_twentyfourths_Pconstructible
  · rw [show ((8 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((4 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 4
  · rw [show ((9 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((3 : ℤ) : ℝ) / 8 by norm_num]
    exact Gamma_intCast_div_eight_Pconstructible 3
  · rw [show ((10 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((5 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 5
  · rw [show ((11 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 11 / 24 by norm_num]
    exact Gamma_eleven_twentyfourths_Pconstructible
  · rw [show ((12 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((6 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 6
  · rw [show ((13 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 13 / 24 by norm_num]
    exact Gamma_thirteen_twentyfourths_Pconstructible
  · rw [show ((14 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((7 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 7
  · rw [show ((15 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((5 : ℤ) : ℝ) / 8 by norm_num]
    exact Gamma_intCast_div_eight_Pconstructible 5
  · rw [show ((16 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((8 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 8
  · rw [show ((17 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 17 / 24 by norm_num]
    exact Gamma_seventeen_twentyfourths_Pconstructible
  · rw [show ((18 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((9 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 9
  · rw [show ((19 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 19 / 24 by norm_num]
    exact Gamma_nineteen_twentyfourths_Pconstructible
  · rw [show ((20 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((10 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 10
  · rw [show ((21 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((7 : ℤ) : ℝ) / 8 by norm_num]
    exact Gamma_intCast_div_eight_Pconstructible 7
  · rw [show ((22 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = ((11 : ℤ) : ℝ) / 12 by norm_num]
    exact Gamma_intCast_div_twelve_Pconstructible 11
  · rw [show ((23 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) = 23 / 24 by norm_num]
    exact Gamma_twentythree_twentyfourths_Pconstructible

end Pconstructible
