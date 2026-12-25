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
import Pptc.Algebraic.DegreeSeven.HermiteForm
import Pptc.Algebraic.DegreeAtMost5

/-! # Pptc.Algebraic.Decic.BinaryQuintic

A binary quintic with P-constructible coefficients has a nontrivial P-constructible zero
(Step 4 of `notes/beyond-octics/D9-D10-quintic-graphs.md`): a real polynomial of odd degree has a
real root, and a real root of a P-quintic is P-constructible.
-/

open Polynomial Filter Topology

namespace Pconstructible

noncomputable section

-- Theorem: a real quintic with positive leading coefficient has a real root.
theorem quintic_exists_root_of_pos {a b c d e f : ℝ} (hf : 0 < f) :
    ∃ x : ℝ, a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5 = 0 := by
  set p : Polynomial ℝ :=
    C a + C b * X + C c * X ^ 2 + C d * X ^ 3 + C e * X ^ 4 + C f * X ^ 5 with hp
  have heval : ∀ x, p.eval x = a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5 := by
    intro x; simp [hp]
  have hdeg5 : p.degree = 5 := by
    rw [hp]; compute_degree!; exact hf.ne'
  have hnat : p.natDegree = 5 := Polynomial.natDegree_eq_of_degree_eq_some hdeg5
  have hdeg : 0 < p.degree := by rw [hdeg5]; norm_num
  have hlc : p.leadingCoeff = f := by
    change p.coeff p.natDegree = f
    rw [hnat, hp]; simp
  have hcont : Continuous (fun x : ℝ => p.eval x) := Polynomial.continuous p
  have htop : Tendsto (fun x : ℝ => p.eval x) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [hlc]; exact hf.le)
  have hcomp_deg : 0 < (p.comp (-X)).degree := by
    rw [Polynomial.degree_comp_neg_X, hdeg5]; norm_num
  have hcomp_lc : (p.comp (-X)).leadingCoeff ≤ 0 := by
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, hnat, hlc]
    norm_num; exact hf.le
  have hcomp_tend : Tendsto (fun x : ℝ => (p.comp (-X)).eval x) atTop atBot :=
    (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hcomp_deg hcomp_lc
  have hbot : Tendsto (fun x : ℝ => p.eval x) atBot atBot := by
    convert hcomp_tend.comp tendsto_neg_atBot_atTop using 1
    funext x
    simp [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  obtain ⟨x, hx⟩ :=
    intermediate_value_univ₂_eventually₂ (f := fun x : ℝ => p.eval x)
      (g := fun _ => (0 : ℝ)) (l₁ := atBot) (l₂ := atTop) hcont continuous_const
      (hbot.eventually_le_atBot 0) (htop.eventually_ge_atTop 0)
  exact ⟨x, by simpa [heval] using hx⟩

-- Theorem: a real quintic with nonzero leading coefficient has a real root.
theorem quintic_exists_root {a b c d e f : ℝ} (hf : f ≠ 0) :
    ∃ x : ℝ, a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5 = 0 := by
  rcases lt_or_gt_of_ne hf with hlt | hgt
  · obtain ⟨x, hx⟩ := quintic_exists_root_of_pos (a := -a) (b := -b) (c := -c) (d := -d)
      (e := -e) (f := -f) (by linarith)
    exact ⟨x, by linarith⟩
  · exact quintic_exists_root_of_pos hgt

-- Theorem: the binary quintic `Σ cᵢ sⁱ t^(5-i)` with P-constructible coefficients has a
-- nontrivial P-constructible zero.
theorem binary_quintic_zero {a b c d e f : ℝ} (ha : PConstructible a) (hb : PConstructible b)
    (hc : PConstructible c) (hd : PConstructible d) (he : PConstructible e)
    (hf : PConstructible f) :
    ∃ s t : ℝ, PConstructible s ∧ PConstructible t ∧ (s ≠ 0 ∨ t ≠ 0) ∧
      a * s ^ 5 + b * s ^ 4 * t + c * s ^ 3 * t ^ 2 + d * s ^ 2 * t ^ 3 + e * s * t ^ 4 +
        f * t ^ 5 = 0 := by
  by_cases hf0 : f = 0
  · refine ⟨0, 1, zero_Pconstructible, PConstructible.base_one, Or.inr one_ne_zero, ?_⟩
    rw [hf0]; ring
  · obtain ⟨x, hx⟩ := quintic_exists_root (a := a) (b := b) (c := c) (d := d) (e := e) hf0
    -- the polynomial in `t` obtained by setting `s = 1`
    set p : Polynomial ℝ :=
      C a + C b * X + C c * X ^ 2 + C d * X ^ 3 + C e * X ^ 4 + C f * X ^ 5 with hp
    have hroot : p.eval x = 0 := by simp only [hp]; simpa using hx
    have hne : p ≠ 0 := fun h => by
      have := congrArg (fun r => r.coeff 5) h
      simp [hp] at this
      exact hf0 this
    have hdeg : p.natDegree ≤ 5 := by rw [hp]; compute_degree
    have hco : ∀ i, PConstructible (p.coeff i) := by
      intro i
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, Polynomial.coeff_X]
      have hz := zero_Pconstructible
      have h1 := PConstructible.base_one
      split_ifs <;> simp_all
    have hx' := root_Pconstructible_le_five_coeffs hne hdeg hco hroot
    refine ⟨1, x, PConstructible.base_one, hx', Or.inl one_ne_zero, ?_⟩
    linarith [hx]

end

end Pconstructible
