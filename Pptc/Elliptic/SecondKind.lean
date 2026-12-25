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
import Pptc.Elementary.Pi
import Pptc.Elementary.SineCosine
import Pptc.Geometry.Coordinates
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Elliptic.SecondKind

The incomplete elliptic integral of the second kind `E(φ, c)`, `c < 1`, is P-constructible.
-/

namespace Pconstructible

section IncompleteSecondKind
/-! ### The incomplete elliptic integral of the second kind

`E(φ) = ∫₀^φ √(1 - c sin²θ) dθ` *is* an arc length of an ellipse, and at the right size
it is one on the nose. Trace the ellipse with semi-axes `1` and `b = √(1 - c)` by

  `γ θ = (sin θ, b cos θ)`,

so `θ = 0` is the top of the ellipse and `θ` increases towards the right. Its speed is

  `√(cos²θ + b² sin²θ) = √(cos²θ + (1 - c) sin²θ) = √(1 - c sin²θ)`,

which is the integrand, so the arc swept over `[0, φ]` has length exactly `E(φ)`.

Both endpoints of that arc are P-constructible points of the plane: the near one is
`(0, b)` and the far one is `(sin φ, b cos φ)`. That is where `sin_Pconstructible` and
`cos_Pconstructible` are spent, and it is all `PConstructible.arc_length` asks for — so
the integral is read straight off the plane, with no auxiliary curve.

A drawing program cannot name the parameter `φ`, and would instead cut the arc out with a
wedge at the centre of the ellipse of angle `arctan (tan φ / b)`, the polar angle at which
the parameter `φ` sits, after stretching the ellipse by `1 / b` to put a `1` on the other
semi-axis and dividing the measured length by that same factor afterwards. Both steps are
ways of *locating* the far endpoint; `arc_length` only requires that endpoint to be
P-constructible, which the sine and cosine theorems already supply. So the ellipse is used
here at exactly the size at which its arc length is `E(φ)`, and nothing is rescaled.

Mathlib does not define the elliptic integrals, so they are spelled out here.

Throughout, the elliptic integrals are indexed by the **parameter** `c`, the square of the
more familiar modulus `k`; `c < 1` is the standing hypothesis. Legendre's `E(φ, k)` is the
case `c = k²`, recorded as `ellipticE_sq_Pconstructible` at the end of the next section.
Allowing negative `c` is not idle generality: the reflection that carries the first-kind
integral past `φ = π/2` lands on the complementary parameter `-c / (1 - c)`, which is
negative whenever `c` is positive. -/

/-- The integrand of the elliptic integral of the second kind, `√(1 - c sin²θ)`. It is
also the reciprocal of the first-kind integrand, so the two share this definition. -/
noncomputable def ellipticEIntegrand (c θ : ℝ) : ℝ :=
  Real.sqrt (1 - c * Real.sin θ ^ 2)

/-- The incomplete elliptic integral of the second kind,
`E(φ) = ∫₀^φ √(1 - c sin²θ) dθ`, in terms of the parameter `c = k²`. -/
noncomputable def ellipticE (c φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, ellipticEIntegrand c θ

-- Theorem: at `c = 0` the ellipse is the unit circle and `E(φ) = φ`, the arc length of
-- the circle being its angle. A check that the definition is the right one.
theorem ellipticE_zero (φ : ℝ) : ellipticE 0 φ = φ := by
  simp [ellipticE, ellipticEIntegrand]

-- Theorem: for `c < 1` the integrand is strictly positive, so it is safe to invert.
-- Both signs of `c` need saying: `c sin²θ` is at most `c` when `c ≥ 0` and at most `0`
-- when `c ≤ 0`.
theorem one_sub_mul_sin_sq_pos {c : ℝ} (hc : c < 1) (θ : ℝ) : 0 < 1 - c * Real.sin θ ^ 2 := by
  rcases le_total c 0 with h | h
  · nlinarith [sq_nonneg (Real.sin θ)]
  · nlinarith [Real.sin_sq_le_one θ]

theorem ellipticEIntegrand_pos {c : ℝ} (hc : c < 1) (θ : ℝ) : 0 < ellipticEIntegrand c θ :=
  Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hc θ)

theorem ellipticEIntegrand_sq {c : ℝ} (hc : c < 1) (θ : ℝ) :
    ellipticEIntegrand c θ ^ 2 = 1 - c * Real.sin θ ^ 2 :=
  Real.sq_sqrt (one_sub_mul_sin_sq_pos hc θ).le

theorem continuous_ellipticEIntegrand (c : ℝ) : Continuous (ellipticEIntegrand c) := by
  unfold ellipticEIntegrand
  fun_prop

theorem intervalIntegrable_ellipticEIntegrand (c a b : ℝ) :
    IntervalIntegrable (ellipticEIntegrand c) MeasureTheory.volume a b :=
  (continuous_ellipticEIntegrand c).intervalIntegrable a b

/-- The ellipse centred at the origin with horizontal semi-axis `1` and vertical
semi-axis `b`, from the `ellipse` constructor with bounding box `2 × 2b`. -/
theorem ellipse_PConstructibleCurve {b : ℝ} (hb : PConstructible b) (hbpos : 0 < b) :
    PConstructibleCurve
      {p : ℝ × ℝ | ((p.1 - 0) / (2 / 2)) ^ 2 + ((p.2 - 0) / (2 * b / 2)) ^ 2 = 1} :=
  PConstructibleCurve.ellipse 0 0 2 (2 * b) zero_Pconstructible zero_Pconstructible
    two_Pconstructible (PConstructible.mul two_Pconstructible hb) (by norm_num) (by positivity)

/-- The ellipse with semi-axes `1` and `b`, parametrized from the top. On `[0, π]` this
traces the right half of it injectively, since `cos` is injective there. -/
noncomputable def ellipseParam (b : ℝ) : ℝ → ℝ × ℝ := fun θ => (Real.sin θ, b * Real.cos θ)

-- Theorem: the ellipse is traced at speed `√(cos²θ + b² sin²θ)`.
theorem speed_ellipseParam (b θ : ℝ) :
    speed (ellipseParam b) θ = Real.sqrt (Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
  have hc : HasDerivAt (fun s : ℝ => (ellipseParam b s).1) (Real.cos θ) θ :=
    Real.hasDerivAt_sin θ
  have hs : HasDerivAt (fun s : ℝ => (ellipseParam b s).2) (b * -Real.sin θ) θ :=
    (Real.hasDerivAt_cos θ).const_mul b
  rw [speed, hc.deriv, hs.deriv]
  congr 1
  ring

-- Theorem: with `b² = 1 - c` that speed is exactly the elliptic integrand.
theorem speed_ellipseParam_eq {c b : ℝ} (hb : b ^ 2 = 1 - c) (θ : ℝ) :
    speed (ellipseParam b) θ = ellipticEIntegrand c θ := by
  rw [speed_ellipseParam, hb, ellipticEIntegrand]
  congr 1
  linear_combination Real.sin_sq_add_cos_sq θ

-- Theorem: so the arc swept over `[0, φ]` has length `E(φ)`.
theorem arcLengthOf_ellipseParam {c b : ℝ} (hb : b ^ 2 = 1 - c) (φ : ℝ) :
    arcLengthOf (ellipseParam b) 0 φ = ellipticE c φ := by
  rw [arcLengthOf, ellipticE]
  simp only [speed_ellipseParam_eq hb]

-- Theorem: `E(φ)` is P-constructible for `0 ≤ φ ≤ π`.
--
-- The bound `φ ≤ π` is exactly what the injectivity side condition of
-- `PConstructible.arc_length` needs: past a half turn the parametrization comes back over
-- ellipse it has already covered, and the integral would stop being a length.
theorem ellipticE_Pconstructible_of_mem_Icc {c b φ : ℝ} (hb : b ^ 2 = 1 - c)
    (hbpos : 0 < b) (hbP : PConstructible b) (hφ : PConstructible φ)
    (h0 : 0 ≤ φ) (hpi : φ ≤ Real.pi) : PConstructible (ellipticE c φ) := by
  rw [← arcLengthOf_ellipseParam hb φ]
  refine PConstructible.arc_length (ellipse_PConstructibleCurve hbP hbpos) (ellipseParam b)
    h0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the arc lies on the ellipse
    rintro p ⟨θ, _, rfl⟩
    simp only [Set.mem_ofPred_eq, ellipseParam, sub_zero]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq θ
  · -- injective on `[0, φ] ⊆ [0, π]`, because `cos` is
    intro t₁ ht₁ t₂ ht₂ h
    have hcos : Real.cos t₁ = Real.cos t₂ :=
      mul_left_cancel₀ hbpos.ne' (congrArg Prod.snd h)
    exact Real.injOn_cos (Set.Icc_subset_Icc le_rfl hpi ht₁)
      (Set.Icc_subset_Icc le_rfl hpi ht₂) hcos
  · -- differentiable in each coordinate
    intro t _
    exact ⟨(Real.hasDerivAt_sin t).differentiableAt,
      ((Real.hasDerivAt_cos t).const_mul b).differentiableAt⟩
  · -- the speed is continuous, hence integrable
    rw [show speed (ellipseParam b) = ellipticEIntegrand c from
      funext (speed_ellipseParam_eq hb)]
    exact intervalIntegrable_ellipticEIntegrand c 0 φ
  · simpa [ellipseParam] using zero_Pconstructible
  · simpa [ellipseParam] using hbP
  · simpa [ellipseParam] using sin_Pconstructible hφ
  · simpa [ellipseParam] using PConstructible.mul hbP (cos_Pconstructible hφ)

/-! Beyond a half turn the ellipse repeats, and so does `E`. Only `sin²θ` occurs in the
integrand, so it has period `π`, and `E(φ + nπ) = E(φ) + n · E(π)`: reducing `φ` modulo
`π` removes the restriction `0 ≤ φ ≤ π` above, exactly as reduction modulo `2π` did for
`cos` and `sin`. The same two facts serve the first-kind integral in the next section,
whose integrand is the reciprocal of this one and so has the same period. -/

-- Theorem: the second-kind integrand has period `π`, since `sin (θ + π) = -sin θ` is
-- squared.
theorem periodic_ellipticEIntegrand (c : ℝ) :
    Function.Periodic (ellipticEIntegrand c) Real.pi := fun θ => by
  simp [ellipticEIntegrand, Real.sin_add_pi]

-- Theorem: `E(φ + nπ) = E(φ) + n · E(π)`.
theorem ellipticE_add_int_mul_pi (c φ : ℝ) (n : ℤ) :
    ellipticE c (φ + n * Real.pi) = ellipticE c φ + n * ellipticE c Real.pi := by
  have hper := periodic_ellipticEIntegrand c
  have hint : ∀ t₁ t₂ : ℝ,
      IntervalIntegrable (ellipticEIntegrand c) MeasureTheory.volume t₁ t₂ :=
    fun t₁ t₂ => intervalIntegrable_ellipticEIntegrand c t₁ t₂
  -- the whole turns: `n` copies of one period, each of length `E(π)`
  have hA : (∫ θ in (0 : ℝ)..(n : ℝ) * Real.pi, ellipticEIntegrand c θ)
      = n * ellipticE c Real.pi := by
    have h := hper.intervalIntegral_add_zsmul_eq n 0 hint
    simpa [ellipticE, zsmul_eq_mul] using h
  -- the remainder: a translate of `[0, φ]` by a whole number of periods
  have hB : (∫ θ in ((n : ℝ) * Real.pi)..(φ + (n : ℝ) * Real.pi), ellipticEIntegrand c θ)
      = ellipticE c φ := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := φ)
      (ellipticEIntegrand c) ((n : ℝ) * Real.pi)
    have hshift : ∀ x : ℝ,
        ellipticEIntegrand c (x + (n : ℝ) * Real.pi) = ellipticEIntegrand c x :=
      fun x => hper.int_mul n x
    simp only [hshift, zero_add] at h
    rw [ellipticE, h]
  rw [ellipticE, ← intervalIntegral.integral_add_adjacent_intervals
    (b := (n : ℝ) * Real.pi) (hint 0 _) (hint _ _), hA, hB]
  ring

-- Theorem: every real number sits a whole number of half-turns away from one in `[0, π)`.
theorem exists_int_half_turns (x : ℝ) :
    ∃ n : ℤ, 0 ≤ x - n * Real.pi ∧ x - n * Real.pi ≤ Real.pi := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨⌊x / Real.pi⌋, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le (x / Real.pi)) hpi.le
    rw [div_mul_cancel₀ _ hpi.ne'] at h
    linarith
  · have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / Real.pi)) hpi
    rw [div_mul_cancel₀ _ hpi.ne'] at h
    linarith

-- Theorem: `E(φ)` is P-constructible for every P-constructible `φ` and every
-- P-constructible parameter `c < 1`.
--
-- `c < 1` is what makes the ellipse drawable: `b = √(1 - c)` has to be a positive length.
-- It is also exactly the range in which the integrand is real for every `θ`.
@[pconstructible_cond]
theorem ellipticE_Pconstructible {c φ : ℝ} (hc : PConstructible c) (hφ : PConstructible φ)
    (hc1 : c < 1) : PConstructible (ellipticE c φ) := by
  have hb : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  have hbpos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr (by linarith)
  have hbP : PConstructible (Real.sqrt (1 - c)) :=
    sqrt_Pconstructible (PConstructible.sub PConstructible.base_one hc)
  obtain ⟨n, h0, hpi⟩ := exists_int_half_turns φ
  have hrP : PConstructible (φ - n * Real.pi) :=
    PConstructible.sub hφ (PConstructible.mul (int_Pconstructible n) pi_Pconstructible)
  have hr := ellipticE_Pconstructible_of_mem_Icc hb hbpos hbP hrP h0 hpi
  have hEpi := ellipticE_Pconstructible_of_mem_Icc hb hbpos hbP pi_Pconstructible
    Real.pi_pos.le le_rfl
  have hkey : ellipticE c φ
      = ellipticE c (φ - n * Real.pi) + n * ellipticE c Real.pi := by
    have h := ellipticE_add_int_mul_pi c (φ - n * Real.pi) n
    rwa [sub_add_cancel] at h
  rw [hkey]
  exact PConstructible.add hr (PConstructible.mul (int_Pconstructible n) hEpi)

/-! #### Derivatives, and constructibility of the integrand

The Legendre integrals differentiate in their upper limit, their integrands being
continuous. The third-kind formulas check their antiderivatives this way. -/

theorem hasDerivAt_ellipticEIntegrand (c θ : ℝ) (h : 1 - c * Real.sin θ ^ 2 ≠ 0) :
    HasDerivAt (ellipticEIntegrand c)
      (-(2 * c * Real.sin θ * Real.cos θ) / (2 * ellipticEIntegrand c θ)) θ :=
  (((((Real.hasDerivAt_sin θ).pow 2).const_mul c).const_sub 1).congr_deriv
    (by push_cast; ring)).sqrt h

theorem hasDerivAt_ellipticE (c φ : ℝ) :
    HasDerivAt (ellipticE c) (ellipticEIntegrand c φ) φ := by
  refine (intervalIntegral.integral_hasStrictDerivAt_right
    (intervalIntegrable_ellipticEIntegrand c 0 φ) ?_
    (continuous_ellipticEIntegrand c).continuousAt).hasDerivAt
  exact (continuous_ellipticEIntegrand c).stronglyMeasurableAtFilter _ _

@[pconstructible]
theorem ellipticEIntegrand_Pconstructible {c θ : ℝ} (hc : PConstructible c)
    (hθ : PConstructible θ) : PConstructible (ellipticEIntegrand c θ) :=
  sqrt_Pconstructible (PConstructible.sub PConstructible.base_one
    (PConstructible.mul hc (sq_Pconstructible (sin_Pconstructible hθ))))

end IncompleteSecondKind

end Pconstructible
