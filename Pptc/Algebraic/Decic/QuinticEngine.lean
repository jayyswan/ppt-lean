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
import Pptc.Algebraic.DegreeAtMost6
import Pptc.Algebraic.TotallyReal.RootExtraction

/-! # Pptc.Algebraic.Decic.QuinticEngine

A real `t` with `E(t²) = a t³ + b t`, where `E` is a monic quintic and `a`, `b` and the
coefficients of `E` are P-constructible, is P-constructible (row B5 of
`notes/beyond-octics/D9-D10-quintic-graphs.md`, `quintic_cubic_root_Pconstructible`).

## Why it works

The graph `y = E(x)` is drawn by `poly_graph` (P-constructible coefficients, degree `≤ 6`,
so a quintic is in range). The cubic Bézier `Γ(s) = (s², a s³ + b s)` crosses it exactly where
`a s³ + b s = E(s²)`, i.e. at the roots of a monic degree-10 polynomial in `s`, so finitely
many. `crossing_Pconstructible` isolates the crossing at `s = t` with a rational box and reads
off `t²`; then `t = ±√(t²)`.
-/

namespace Pconstructible

open Polynomial

/-- The monic quintic `x⁵ + c₄x⁴ + c₃x³ + c₂x² + c₁x + c₀`. -/
def quinticVal (c₀ c₁ c₂ c₃ c₄ x : ℝ) : ℝ :=
  x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀

/-- The monic quintic as a polynomial. -/
noncomputable def quinticPoly (c₀ c₁ c₂ c₃ c₄ : ℝ) : ℝ[X] :=
  X ^ 5 + C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀

theorem quinticPoly_eval (c₀ c₁ c₂ c₃ c₄ x : ℝ) :
    (quinticPoly c₀ c₁ c₂ c₃ c₄).eval x = quinticVal c₀ c₁ c₂ c₃ c₄ x := by
  simp [quinticPoly, quinticVal]

theorem quinticPoly_natDegree_le (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (quinticPoly c₀ c₁ c₂ c₃ c₄).natDegree ≤ 6 := by
  unfold quinticPoly
  compute_degree!

theorem quinticPoly_coeff_Pconstructible {c₀ c₁ c₂ c₃ c₄ : ℝ} (h₀ : PConstructible c₀)
    (h₁ : PConstructible c₁) (h₂ : PConstructible c₂) (h₃ : PConstructible c₃)
    (h₄ : PConstructible c₄) (n : ℕ) :
    PConstructible ((quinticPoly c₀ c₁ c₂ c₃ c₄).coeff n) := by
  simp only [quinticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> simp_all [zero_Pconstructible, PConstructible.base_one]

/-- The graph `y = E(x)` of a monic quintic with P-constructible coefficients is drawable.
This is `poly_graph`, since the constructor takes P-constructible coefficients up to degree 6. -/
theorem quinticGraph_PConstructibleCurve {c₀ c₁ c₂ c₃ c₄ : ℝ} (h₀ : PConstructible c₀)
    (h₁ : PConstructible c₁) (h₂ : PConstructible c₂) (h₃ : PConstructible c₃)
    (h₄ : PConstructible c₄) :
    PConstructibleCurve {pt : ℝ × ℝ | pt.2 = quinticVal c₀ c₁ c₂ c₃ c₄ pt.1} := by
  have h := PConstructibleCurve.poly_graph (quinticPoly c₀ c₁ c₂ c₃ c₄)
    (quinticPoly_coeff_Pconstructible h₀ h₁ h₂ h₃ h₄) (quinticPoly_natDegree_le _ _ _ _ _)
  simpa only [quinticPoly_eval] using h

/-- A real number whose square is P-constructible is P-constructible. -/
theorem Pconstructible_of_sq {t : ℝ} (h : PConstructible (t ^ 2)) : PConstructible t := by
  have hs := sqrt_Pconstructible h
  rcases le_total 0 t with ht | ht
  · rwa [Real.sqrt_sq ht] at hs
  · rw [Real.sqrt_sq_eq_abs, abs_of_nonpos ht] at hs
    simpa using neg_Pconstructible hs

/-- **Row B5 engine.** If `E(t²) = a t³ + b t` for a monic quintic `E` and P-constructible
`a`, `b` and coefficients of `E`, then `t` is P-constructible. -/
theorem quintic_cubic_root_Pconstructible {c₀ c₁ c₂ c₃ c₄ a b t : ℝ} (h₀ : PConstructible c₀)
    (h₁ : PConstructible c₁) (h₂ : PConstructible c₂) (h₃ : PConstructible c₃)
    (h₄ : PConstructible c₄) (ha : PConstructible a) (hb : PConstructible b)
    (heq : quinticVal c₀ c₁ c₂ c₃ c₄ (t ^ 2) = a * t ^ 3 + b * t) : PConstructible t := by
  have hone : PConstructible (1 : ℝ) := PConstructible.base_one
  have hzero : PConstructible (0 : ℝ) := zero_Pconstructible
  set Γ : ℝ → ℝ × ℝ := cubicPairParam 0 0 1 0 0 b 0 a with hΓdef
  have hΓ : ∀ s : ℝ, Γ s = (s ^ 2, a * s ^ 3 + b * s) := by
    intro s
    simp only [hΓdef, cubicPairParam, cubicVal, Prod.mk.injEq]
    constructor <;> ring
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show t - 1 < t by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show t < t + 1 by linarith)
  have hS := cubicPairArc_PConstructibleCurve hzero hzero hone hzero hzero hb hzero ha
    (rat_Pconstructible u) (rat_Pconstructible v) (by linarith : ((u : ℝ)) < (v : ℝ))
  rw [← hΓdef] at hS
  have hT := quinticGraph_PConstructibleCurve h₀ h₁ h₂ h₃ h₄
  -- the degree-10 polynomial whose roots are the crossing parameters
  set Pp : ℝ[X] := C a * X ^ 3 + C b * X
    - (X ^ 10 + C c₄ * X ^ 8 + C c₃ * X ^ 6 + C c₂ * X ^ 4 + C c₁ * X ^ 2 + C c₀) with hPp
  have hPpeval : ∀ s : ℝ, Pp.eval s = a * s ^ 3 + b * s - quinticVal c₀ c₁ c₂ c₃ c₄ (s ^ 2) := by
    intro s
    simp only [hPp, quinticVal, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hPne : Pp ≠ 0 := by
    intro hc
    have h10 : Pp.coeff 10 = -1 := by
      simp [hPp, coeff_X_pow]
    rw [hc] at h10
    simp at h10
  have hfin : {s : ℝ | a * s ^ 3 + b * s - quinticVal c₀ c₁ c₂ c₃ c₄ (s ^ 2) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hPne).subset
      (fun s hs => by change Pp.eval s = 0; rw [hPpeval]; exact hs)
  have hcross := crossing_Pconstructible hS hT (Γ := Γ)
    (F := fun X Y => Y - quinticVal c₀ c₁ c₂ c₃ c₄ X)
    (p := fun s => a * s ^ 3 + b * s - quinticVal c₀ c₁ c₂ c₃ c₄ (s ^ 2)) (β := t)
    (Set.image_subset_range Γ _)
    (fun q hq => sub_eq_zero.mpr hq)
    (fun s => by rw [hΓ s])
    hfin ⟨t, ⟨hu2.le, hv1.le⟩, rfl⟩
    (by rw [hΓ t]; exact heq.symm)
  rw [hΓ t] at hcross
  exact Pconstructible_of_sq hcross.1

end Pconstructible
