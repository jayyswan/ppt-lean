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

import Pptc.Algebraic.DegreeSeven.NonrealRoot
import Pptc.Algebraic.TotallyReal.Recovery

/-! # Pptc.Algebraic.AllSeptics

Every real root of a polynomial of degree at most 7 with P-constructible coefficients is
P-constructible (`root_Pconstructible_deg7_coeffs`).
-/

namespace Pconstructible

open Polynomial

noncomputable section

/-! ### Theorem 7: the totally real septic case -/

/-- **Theorem 7 (totally real case).** Every real root of a monic totally real separable
septic with P-constructible coefficients is P-constructible. -/
theorem root_Pconstructible_totallyReal_seven {q : ℝ[X]} (hmon : q.Monic) (h7 : q.natDegree = 7)
    (hsplit : q.Splits)
    (hcoef : ∀ k, PConstructible (q.coeff k)) {α : ℝ} (hα : q.eval α = 0) :
    PConstructible α := by
  by_cases hsep : q.Separable
  · have hq0 : q ≠ 0 := by rintro rfl; simp at h7
    obtain ⟨αs, hαs, hndαs, hcover⟩ := exists_αs_of_splits hq0 hsep h7 hsplit
    have hengine : ∀ (y : Fin 7 → ℝ), (∀ k, PConstructible ((prodSubY y).coeff k)) →
        psumY y 1 = 0 → psumY y 3 = 0 → psumY y 5 = 0 →
        {β : ℝ} → (prodSubY y).eval β = 0 → PConstructible β := by
      intro y hcoeff h1' h3' h5' β hβ
      exact prodSubY_root_Pconstructible_seven hcoeff h1' h3' h5' hβ
    have hrec : ∀ (p : ℝ[X]), p ≠ 0 → p.natDegree < 7 →
        (∀ k, PConstructible (p.coeff k)) →
        {β : ℝ} → p.eval β = 0 → PConstructible β := by
      intro p hp hd hc β hroot
      exact root_Pconstructible_le_six_coeffs hp (by omega) hc hroot
    exact root_Pconstructible_of_odd_shaped (Or.inl rfl) hmon hsep h7 hcoef hαs hndαs
      hcover hengine hrec hα
  · exact root_Pconstructible_of_nonSeparable hmon hcoef (by omega) hsep hα

/-- **Theorem 7.** Every real root of a septic with P-constructible coefficients is
P-constructible. The three cases are: degree `≤ 6` (`root_Pconstructible_le_six_coeffs`),
non-separable (`root_Pconstructible_of_nonSeparable`), a nonreal root
(`root_Pconstructible_of_nonreal_root`), and the totally real case above. -/
theorem root_Pconstructible_deg7_coeffs {q : ℝ[X]} (hq : q ≠ 0) (h7 : q.natDegree ≤ 7)
    (hcoef : ∀ k, PConstructible (q.coeff k)) {α : ℝ} (hα : q.eval α = 0) :
    PConstructible α := by
  by_cases hdeg6 : q.natDegree ≤ 6
  · exact root_Pconstructible_le_six_coeffs hq hdeg6 hcoef hα
  · have hnat : q.natDegree = 7 := by omega
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    set q₀ : ℝ[X] := Polynomial.C q.leadingCoeff⁻¹ * q with hq₀
    have hq₀ne : q₀ ≠ 0 := by
      rw [hq₀]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hlc)) hq
    have hmon : q₀.Monic :=
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
    have hnat₀ : q₀.natDegree = 7 := by
      rw [hq₀, Polynomial.natDegree_C_mul (inv_ne_zero hlc), hnat]
    have hcoef₀ : ∀ k, PConstructible (q₀.coeff k) :=
      C_mul_coeff_Pconstructible (inv_Pconstructible (hcoef q.natDegree)) hcoef
    have hα₀ : q₀.eval α = 0 := by simp [hq₀, hα]
    by_cases hsep : q₀.Separable
    · by_cases hsp : q₀.Splits
      · exact root_Pconstructible_totallyReal_seven hmon hnat₀ hsp hcoef₀ hα₀
      · obtain ⟨z, hz, hzim⟩ := exists_nonreal_root_of_not_splits hq₀ne hsep hsp
        exact root_Pconstructible_of_nonreal_root hnat₀ hcoef₀ hz hzim hα₀
    · exact root_Pconstructible_of_nonSeparable hmon hcoef₀ (by omega) hsep hα₀

end

end Pconstructible
