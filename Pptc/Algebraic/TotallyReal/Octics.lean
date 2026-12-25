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

import Pptc.Algebraic.AllSeptics

/-! # Pptc.Algebraic.TotallyReal.Octics

Every real root of a totally real or non-separable octic with P-constructible coefficients
is P-constructible.
-/

namespace Pconstructible

open Polynomial

noncomputable section

/-! ### Theorem 8: the totally real octic case -/

/-- **The degree-`8` analogue of `root_Pconstructible_of_nonSeparable`.**
The argument there is degree-agnostic apart from its engine: `d = gcd q q'` is nonconstant,
`d ∣ q'`, and every real root of `q` is a root of either `d` or of the quotient `q / d`.
All that changes from `≤ 7` to `≤ 8` is the budget — `q'.natDegree ≤ 7` gives
`d.natDegree ≤ 7`, and `q / d` has degree `≤ 8 − 1 = 7` because `d` is nonconstant. Both
polynomials are therefore within `root_Pconstructible_deg7_coeffs`, i.e. Theorem 7 above,
which replaces `root_Pconstructible_le_six_coeffs` as the engine. -/
theorem root_Pconstructible_of_nonSeparable_eight {q : ℝ[X]} (hmon : q.Monic)
    (hcoeff : ∀ k, PConstructible (q.coeff k)) (hdeg : q.natDegree ≤ 8)
    (hns : ¬ q.Separable) {β : ℝ} (hβ : q.eval β = 0) : PConstructible β := by
  have hq0 : q ≠ 0 := hmon.ne_zero
  have hnat_ne : q.natDegree ≠ 0 := by
    intro h0
    exact hns (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon h0]
      exact Polynomial.separable_one)
  have hderiv_ne : q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hnat_ne
  have hdcoeff : ∀ i, PConstructible (q.derivative.coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    exact PConstructible.mul (hcoeff (i + 1))
      (PConstructible.add (nat_Pconstructible i) PConstructible.base_one)
  set d : Polynomial ℝ := EuclideanDomain.gcd q q.derivative with hddef
  have hdcoeffd : ∀ i, PConstructible (d.coeff i) := by
    rw [hddef]
    exact gcd_coeff_Pconstructible q q.derivative hcoeff hdcoeff
  have hdvd_q : d ∣ q := by
    rw [hddef]; exact EuclideanDomain.gcd_dvd_left q q.derivative
  have hdne : d ≠ 0 := by
    rw [hddef]
    intro hzero
    exact hq0 ((EuclideanDomain.gcd_eq_zero_iff).mp hzero).1
  have hddeg : d.natDegree ≤ 7 := by
    have hderiv_deg : q.derivative.natDegree ≤ 7 := by
      have h := Polynomial.natDegree_derivative_le q
      omega
    rw [hddef]
    exact le_trans
      (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right q q.derivative)
        hderiv_ne) hderiv_deg
  have hdpos : 0 < d.natDegree := by
    have hnotunit : ¬ IsUnit d := by
      intro hu
      rw [hddef] at hu
      exact hns ((Polynomial.separable_def q).mpr (EuclideanDomain.gcd_isUnit_iff.mp hu))
    rw [Polynomial.isUnit_iff_degree_eq_zero] at hnotunit
    apply Nat.pos_of_ne_zero
    intro h0
    exact hnotunit (by simp [Polynomial.degree_eq_natDegree hdne, h0])
  have hlc_ne : d.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdne
  have hlc_inv_ne : d.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc_ne
  set d0 : Polynomial ℝ := d * Polynomial.C d.leadingCoeff⁻¹ with hd0def
  have hd0monic : d0.Monic := by
    rw [hd0def]; exact Polynomial.monic_mul_leadingCoeff_inv hdne
  have hd0coeff : ∀ i, PConstructible (d0.coeff i) := by
    intro i
    rw [hd0def]
    exact coeff_mul_Pconstructible hdcoeffd
      (fun j => coeff_C_Pconstructible (inv_Pconstructible (hdcoeffd d.natDegree)) j) i
  have hd0ne : d0 ≠ 0 := by
    rw [hd0def]
    exact mul_ne_zero hdne (Polynomial.C_ne_zero.mpr hlc_inv_ne)
  have hd0nat : d0.natDegree = d.natDegree := by
    rw [hd0def]
    exact Polynomial.natDegree_mul_C hlc_inv_ne
  have hd0deg : d0.natDegree ≤ 7 := by rw [hd0nat]; exact hddeg
  have hd0pos : 1 ≤ d0.natDegree := by rw [hd0nat]; omega
  by_cases hd0β : d0.eval β = 0
  · exact root_Pconstructible_deg7_coeffs hd0ne hd0deg hd0coeff hd0β
  · have h0dvd_d : d0 ∣ d := ⟨Polynomial.C d.leadingCoeff, by
        rw [hd0def, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc_ne,
          Polynomial.C_1, mul_one]⟩
    have h0dvd_q : d0 ∣ q := dvd_trans h0dvd_d hdvd_q
    have hq_eq : d0 * (q /ₘ d0) = q := by
      have hmod0 : q %ₘ d0 = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hd0monic).mpr h0dvd_q
      have h := Polynomial.modByMonic_add_div q d0
      rw [hmod0, zero_add] at h
      exact h
    have hrcoeff : ∀ i, PConstructible ((q /ₘ d0).coeff i) :=
      fun i => (divModByMonic_coeff_Pconstructible hd0monic hd0coeff q hcoeff).1 i
    have hrdeg : (q /ₘ d0).natDegree ≤ 7 := by
      rw [Polynomial.natDegree_divByMonic q hd0monic]
      omega
    have hrne : q /ₘ d0 ≠ 0 := by
      intro h0
      have hq0' : q = 0 := by rw [← hq_eq, h0, mul_zero]
      exact hq0 hq0'
    have hrβ : (q /ₘ d0).eval β = 0 := by
      have h := congrArg (fun p : Polynomial ℝ => p.eval β) hq_eq
      rw [Polynomial.eval_mul, hβ] at h
      exact (mul_eq_zero.mp h).resolve_left hd0β
    exact root_Pconstructible_deg7_coeffs hrne hrdeg hrcoeff hrβ

/-- **Theorem 8 (totally real case).** Every real root of a monic totally real separable
octic with P-constructible coefficients is P-constructible.

Two things differ from Theorem 7. The recovery step uses `root_Pconstructible_deg7_coeffs`,
since the recovery polynomial has degree `≤ 7` rather than `≤ 6`; and the non-separable
branch uses `root_Pconstructible_of_nonSeparable_eight`, since the septic
`root_Pconstructible_of_nonSeparable` is hard-wired to `natDegree ≤ 7`. -/
theorem root_Pconstructible_totallyReal_eight {q : ℝ[X]} (hmon : q.Monic)
    (h8 : q.natDegree = 8) (hsplit : q.Splits)
    (hcoef : ∀ k, PConstructible (q.coeff k)) {α : ℝ} (hα : q.eval α = 0) :
    PConstructible α := by
  by_cases hsep : q.Separable
  · have hq0 : q ≠ 0 := by rintro rfl; simp at h8
    obtain ⟨αs, hαs, hndαs, hcover⟩ := exists_αs_of_splits hq0 hsep h8 hsplit
    have hengine : ∀ (y : Fin 8 → ℝ), (∀ k, PConstructible ((prodSubY y).coeff k)) →
        psumY y 1 = 0 → psumY y 3 = 0 → psumY y 5 = 0 →
        {β : ℝ} → (prodSubY y).eval β = 0 → PConstructible β := by
      intro y hcoeff h1' h3' h5' β hβ
      exact prodSubY_root_Pconstructible_eight hcoeff h1' h3' h5' hβ
    have hrec : ∀ (p : ℝ[X]), p ≠ 0 → p.natDegree < 8 →
        (∀ k, PConstructible (p.coeff k)) →
        {β : ℝ} → p.eval β = 0 → PConstructible β := by
      intro p hp hd hc β hroot
      exact root_Pconstructible_deg7_coeffs hp (by omega) hc hroot
    exact root_Pconstructible_of_odd_shaped (Or.inr rfl) hmon hsep h8 hcoef hαs hndαs
      hcover hengine hrec hα
  · exact root_Pconstructible_of_nonSeparable_eight hmon hcoef (by omega) hsep hα

end
end Pconstructible
