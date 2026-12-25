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

import Pptc.Elliptic.SecondSingularValue
import Pptc.Gamma.Thirds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Pptc.Gamma.Quarters

`Γ` at denominators 4 and 8 is P-constructible.
-/

namespace Pconstructible

/-! ### The lemniscatic value `Γ(1/4)`

The second transcendental input, and the easier of the two: unlike the equianharmonic case
above, and unlike the one still needed for denominator `8`, a single elementary
substitution supplies it.

The classical statement is `Γ(1/4)² = 4 √π · K(1/√2)`, with `K` the complete elliptic
integral of the first kind. `Pptc.Elliptic.FirstKind` already reaches `K` at every P-constructible
modulus (`ellipticF_Pconstructible`, via the arc length of an ellipse), so the identity
exhibits `Γ(1/4)` as the square root of a P-constructible number.

The route is Mathlib's Beta integral. `Γ(1/4) Γ(1/2) = Γ(3/4) Β(1/4, 1/2)` together with
reflection reduces everything to

    Β(1/4, 1/2) = ∫₀¹ x ^ (-3/4) (1 - x) ^ (-1/2) dx = 2 √2 · K(1/√2),

and that is a single substitution `x = cos⁴ t`. The textbook route takes two steps,
`x = s⁴` and then `s = cos t`; composing them is what makes the endpoints tractable, since
the resulting `t`-integrand `4 / √(1 + cos² t)` is continuous on all of `ℝ` even though the
`x`-integrand blows up at both ends of `[0, 1]`.

Those singularities are still there in the `x`-integrand, which rules out the interval
change-of-variables lemmas: they want continuity on the *closed* interval. The
measure-theoretic `integral_image_eq_integral_abs_deriv_smul` does not — it asks only for a
derivative and injectivity on a measurable set, here the open `Ioo 0 (π/2)`, and imposes no
integrability hypothesis at all. Hence the detour through set integrals over `Ioo` and
back. -/

section Lemniscatic

open MeasureTheory Set

/-- The substitution carrying `Ioo 0 (π/2)` onto `Ioo 0 1` that turns the Beta integrand
`x ^ (-3/4) (1 - x) ^ (-1/2)` into a constant multiple of the first-kind elliptic
integrand at parameter `1/2`. -/
noncomputable def cosFourth (t : ℝ) : ℝ := Real.cos t ^ 4

-- Theorem: `cos` is positive on the open first quadrant.
theorem cos_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩

-- Theorem: `sin` is positive on the open first quadrant.
theorem sin_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])

-- Theorem: `cos⁴` maps the open first quadrant *onto* `(0, 1)`. The forward inclusion is
-- the bound `0 < cos t < 1`; the reverse is the intermediate value theorem, which is what
-- makes this an equality of sets and hence usable as a substitution.
theorem cosFourth_image_Ioo : cosFourth '' (Ioo 0 (Real.pi / 2)) = Ioo (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : 0 < Real.cos t := cos_pos_of_mem_Ioo ht
    have h2 : Real.cos t < 1 := by
      have h := Real.strictAntiOn_cos (a := 0) (b := t)
      simpa using h ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ ht.1
    refine ⟨pow_pos h1 4, ?_⟩
    change Real.cos t ^ 4 < 1
    calc Real.cos t ^ 4 < 1 ^ 4 := by gcongr
      _ = 1 := one_pow 4
  · have hcont : ContinuousOn cosFourth (Icc 0 (Real.pi / 2)) :=
      (Real.continuous_cos.pow 4).continuousOn
    have := intermediate_value_Ioo' (a := 0) (b := Real.pi / 2)
      (le_of_lt (by positivity)) hcont
    simpa [cosFourth, Real.cos_pi_div_two, Real.cos_zero] using this

-- Theorem: the derivative of the substitution.
theorem hasDerivAt_cosFourth (t : ℝ) :
    HasDerivAt cosFourth ((4 : ℕ) * Real.cos t ^ 3 * (-Real.sin t)) t :=
  (Real.hasDerivAt_cos t).pow 4

-- Theorem: the substitution is injective there, because `cos` is strictly decreasing and
-- positive on the first quadrant.
theorem cosFourth_injOn : InjOn cosFourth (Ioo 0 (Real.pi / 2)) := by
  have hanti : StrictAntiOn cosFourth (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have hcy : 0 < Real.cos y := cos_pos_of_mem_Ioo hy
    have hlt : Real.cos y < Real.cos x :=
      Real.strictAntiOn_cos ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
        ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩ hxy
    exact pow_lt_pow_left₀ hlt hcy.le (by norm_num)
  exact hanti.injOn

-- Theorem: the heart of the substitution. Under `x = cos⁴ t` the Beta integrand times the
-- Jacobian collapses completely: the factors `cos ^ (-3)` and `sin ^ (-1)` coming from
-- `x ^ (-3/4)` and from `1 - cos⁴ t = sin² t (2 - sin² t)` cancel against the Jacobian
-- `4 cos³ t sin t`, leaving `4 / √(2 - sin² t) = 2 √2 / √(1 - sin² t / 2)`.
theorem cosFourth_integrand_eq {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    |((4 : ℕ) : ℝ) * Real.cos t ^ 3 * (-Real.sin t)| •
        ((Real.cos t ^ 4) ^ (-(3 : ℝ) / 4) * (1 - Real.cos t ^ 4) ^ (-(1 : ℝ) / 2))
      = 2 * Real.sqrt 2 * ellipticFIntegrand (1 / 2) t := by
  have hc : 0 < Real.cos t := cos_pos_of_mem_Ioo ht
  have hs : 0 < Real.sin t := sin_pos_of_mem_Ioo ht
  have hpy := Real.sin_sq_add_cos_sq t
  have h2s : 0 < 2 - Real.sin t ^ 2 := by nlinarith
  have hfac : 1 - Real.cos t ^ 4 = Real.sin t ^ 2 * (2 - Real.sin t ^ 2) := by nlinarith
  have hA : (Real.cos t ^ 4 : ℝ) ^ (-(3 : ℝ) / 4) = (Real.cos t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast (Real.cos t) 4, ← Real.rpow_mul hc.le,
      show ((4 : ℕ) : ℝ) * (-(3 : ℝ) / 4) = -(3 : ℝ) by norm_num, Real.rpow_neg hc.le]
    norm_num
  have hB : ((1 : ℝ) - Real.cos t ^ 4) ^ (-(1 : ℝ) / 2)
      = (Real.sin t)⁻¹ * (Real.sqrt (2 - Real.sin t ^ 2))⁻¹ := by
    rw [hfac, Real.mul_rpow (by positivity) h2s.le]
    congr 1
    · rw [← Real.rpow_natCast (Real.sin t) 2, ← Real.rpow_mul hs.le,
        show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(1 : ℝ) by norm_num, Real.rpow_neg hs.le]
      norm_num
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2s.le]
      norm_num
  have hsplit : Real.sqrt (2 - Real.sin t ^ 2)
      = Real.sqrt 2 * Real.sqrt (1 - 1 / 2 * Real.sin t ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  have hc3 : 0 < Real.cos t ^ 3 := pow_pos hc 3
  have habs : |((4 : ℕ) : ℝ) * Real.cos t ^ 3 * (-Real.sin t)|
      = 4 * Real.cos t ^ 3 * Real.sin t := by
    rw [abs_of_nonpos (by push_cast; nlinarith)]
    push_cast; ring
  have hQ : 0 < Real.sqrt (1 - 1 / 2 * Real.sin t ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [ellipticFIntegrand, ellipticEIntegrand, smul_eq_mul]
  rw [hA, hB, hsplit, habs]
  field_simp
  nlinarith [h22, hQ, h2pos]

-- Theorem: the substitution itself. `Β(1/4, 1/2) = 2 √2 · K(1/√2)`, with the Beta side
-- written as a set integral over the open interval so that no integrability hypothesis is
-- needed anywhere.
theorem beta_one_quarter_one_half_integral :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (-(3 : ℝ) / 4) * (1 - x) ^ (-(1 : ℝ) / 2))
      = 2 * Real.sqrt 2 * ellipticF (1 / 2) (Real.pi / 2) := by
  rw [← cosFourth_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x _ => (hasDerivAt_cosFourth x).hasDerivWithinAt) cosFourth_injOn]
  simp only [cosFourth]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => cosFourth_integrand_eq ht),
    integral_const_mul, ellipticF,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    integral_Ioc_eq_integral_Ioo]

-- Theorem: Mathlib's Beta integral is complex-valued and uses `cpow`; on `[0, 1]` both
-- bases are nonnegative, so it is the cast of the real integral above.
theorem betaIntegral_one_quarter_one_half :
    Complex.betaIntegral (1 / 4) (1 / 2)
      = ((∫ x in Ioo (0 : ℝ) 1, x ^ (-(3 : ℝ) / 4) * (1 - x) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hx0 : (0 : ℝ) ≤ x := hx.1
  have hx1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
  push_cast
  rw [Complex.ofReal_cpow hx0, Complex.ofReal_cpow hx1]
  push_cast
  norm_num

-- Theorem: the lemniscatic identity `Γ(1/4)² = 4 √π · K(1/√2)`. Multiplying the Beta
-- relation `Γ(1/4) √π = Γ(3/4) · 2 √2 K` by `Γ(1/4)` and feeding in reflection
-- `Γ(1/4) Γ(3/4) = π √2` turns the left side into `Γ(1/4)² √π` and the right into `4 π K`.
theorem Gamma_one_quarter_sq :
    Real.Gamma (1 / 4) ^ 2 = 4 * Real.sqrt Real.pi * ellipticF (1 / 2) (Real.pi / 2) := by
  have hbeta : Real.Gamma (1 / 4) * Real.Gamma (1 / 2)
      = Real.Gamma (3 / 4) * (2 * Real.sqrt 2 * ellipticF (1 / 2) (Real.pi / 2)) := by
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := (1 / 4 : ℂ)) (t := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
    rw [betaIntegral_one_quarter_one_half, beta_one_quarter_one_half_integral,
      show ((1 : ℂ) / 4 + 1 / 2) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
    exact_mod_cast h
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hrefl
  rw [Real.Gamma_one_half_eq] at hbeta
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hppos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrefl2 : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    rw [hrefl]
    field_simp
    exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  refine mul_right_cancel₀ hppos.ne' ?_
  linear_combination Real.Gamma (1 / 4) * hbeta
    + 2 * Real.sqrt 2 * ellipticF (1 / 2) (Real.pi / 2) * hrefl2
    - 4 * ellipticF (1 / 2) (Real.pi / 2) * hsq
    + 2 * Real.pi * ellipticF (1 / 2) (Real.pi / 2) * h22

-- Theorem: `Γ(1/4)` is P-constructible, unconditionally. `K(1/√2)` is `ellipticF` at
-- parameter `c = k² = 1/2`, which is P-constructible by `ellipticF_Pconstructible`; the
-- identity above then makes `Γ(1/4)²` P-constructible, and `Γ(1/4) > 0` lets `√` recover it.
@[pconstructible]
theorem Gamma_one_quarter_Pconstructible : PConstructible (Real.Gamma (1 / 4)) := by
  have hpos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hK : PConstructible (ellipticF (1 / 2) (Real.pi / 2)) :=
    ellipticF_Pconstructible half_Pconstructible
      (PConstructible.div pi_Pconstructible two_Pconstructible) (by norm_num)
  have hsq : PConstructible (Real.Gamma (1 / 4) ^ 2) := by
    rw [Gamma_one_quarter_sq]; pconstructible
  have h := sqrt_Pconstructible hsq
  rwa [Real.sqrt_sq hpos.le] at h

end Lemniscatic

/-! ### Denominator `4`, and with it denominator `8`

With `Γ(1/4)` in hand unconditionally, denominator `4` is an unconditional family:
reflection supplies `Γ(3/4)`, and `Γ(0)`, `Γ(1/2)` are already known.

Denominator `8` still needs one new input, `Γ(1/8)`. What it does *not* need is `Γ(3/8)`:
reflection turns `Γ(1/8)` into `Γ(7/8)`, and duplication at `s = 3/8` — where
`Γ(s + 1/2) = Γ(7/8)` and `Γ(2s) = Γ(3/4)` — then produces `Γ(3/8)`. Read in the other
direction the same two identities recover `Γ(1/4)` from `Γ(1/8)` and `Γ(3/8)`, so before
`Gamma_one_quarter_Pconstructible` the pairs `{Γ(1/4), Γ(1/8)}` and `{Γ(1/8), Γ(3/8)}` were
interchangeable inputs; now either one of them alone suffices. -/

-- Theorem: `Γ(3/4)` is P-constructible, by reflection from `Γ(1/4)`.
@[pconstructible]
theorem Gamma_three_quarters_Pconstructible : PConstructible (Real.Gamma (3 / 4)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (1 / 4) (by norm_num))
    Gamma_one_quarter_Pconstructible
  rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at this

-- Theorem: `Γ(n/4)` is P-constructible for every integer `n`.
@[pconstructible]
theorem Gamma_intCast_div_four_Pconstructible
    (n : ℤ) : PConstructible (Real.Gamma ((n : ℝ) / 4)) := by
  rw [show ((n : ℝ)) / 4 = (n : ℝ) / ((4 : ℕ) : ℝ) by norm_num]
  refine Gamma_intCast_div_Pconstructible (by norm_num) (fun r hr => ?_) n
  interval_cases r
  · rw [show ((0 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 0 by norm_num, Real.Gamma_zero]
    exact zero_Pconstructible
  · rw [show ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 by norm_num]
    exact Gamma_one_quarter_Pconstructible
  · rw [show ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num]
    exact Gamma_one_half_Pconstructible
  · rw [show ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 3 / 4 by norm_num]
    exact Gamma_three_quarters_Pconstructible

/-! ### The second singular value, and with it `Γ(1/8)`

`k₂ = √2 - 1` is the modulus at which `K'/K = √2`. Evaluating `K` there is Chowla-Selberg
at discriminant `-8`; it is a genuine theorem (Whittaker-Watson; Borwein-Borwein, *Pi and
the AGM*), but its proof needs complex multiplication and the Kronecker limit formula,
neither of which Mathlib has. It is proved in `Pptc.Elliptic.SecondSingularValue`, by a
degree-2 algebraic substitution, and everything derived from it is elementary. -/

-- Theorem: the parameter `c = k₂² = (√2 - 1)²` lies below `1`, so `K` there is covered by
-- `ellipticF_Pconstructible`.
theorem secondSingularPar_lt_one : (Real.sqrt 2 - 1) ^ 2 < 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

-- Theorem: that parameter is P-constructible.
theorem secondSingularPar_Pconstructible : PConstructible ((Real.sqrt 2 - 1) ^ 2) :=
  sq_Pconstructible
    (PConstructible.sub (sqrt_Pconstructible two_Pconstructible) PConstructible.base_one)

-- Theorem: hence the product `Γ(1/8) Γ(3/8)` is P-constructible — the singular value
-- identity read as a statement about `Γ`.
theorem Gamma_one_eighth_mul_three_eighths_Pconstructible :
    PConstructible (Real.Gamma (1 / 8) * Real.Gamma (3 / 8)) := by
  have hK : PConstructible (ellipticF ((Real.sqrt 2 - 1) ^ 2) (Real.pi / 2)) :=
    ellipticF_Pconstructible secondSingularPar_Pconstructible
      (PConstructible.div pi_Pconstructible two_Pconstructible) secondSingularPar_lt_one
  have hroot : (0 : ℝ) < Real.sqrt (Real.sqrt 2 + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  have hpi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((13 : ℝ) / 4) := Real.rpow_pos_of_pos two_pos _
  have hsolve : Real.Gamma (1 / 8) * Real.Gamma (3 / 8)
      = ellipticF ((Real.sqrt 2 - 1) ^ 2) (Real.pi / 2)
          * ((2 : ℝ) ^ ((13 : ℝ) / 4) * Real.sqrt Real.pi)
          / Real.sqrt (Real.sqrt 2 + 1) := by
    rw [ellipticF_secondSingular]
    field_simp
  rw [hsolve]
  pconstructible

-- Theorem: `Γ(1/8)` is P-constructible. `Γ(7/8)` cancels between reflection at `1/8` and
-- duplication at `s = 3/8` (whose `Γ(2s) = Γ(3/4)` is unconditional), leaving `Γ(1/8)²` as
-- the assumed product times an elementary factor; `Γ(1/8) > 0` then recovers the value.
@[pconstructible]
theorem Gamma_one_eighth_Pconstructible : PConstructible (Real.Gamma (1 / 8)) := by
  have hpos : 0 < Real.Gamma (1 / 8) := Real.Gamma_pos_of_pos (by norm_num)
  have h38 : 0 < Real.Gamma (3 / 8) := Real.Gamma_pos_of_pos (by norm_num)
  have h78 : 0 < Real.Gamma (7 / 8) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl : Real.Gamma (1 / 8) * Real.Gamma (7 / 8)
      = Real.pi / Real.sin (Real.pi * (1 / 8)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 8 : ℝ)
    rwa [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at h
  have hdup : Real.Gamma (3 / 8) * Real.Gamma (7 / 8) = Real.Gamma (3 / 4) * dupFactor (3 / 8) := by
    have h := Gamma_mul_Gamma_add_half' (3 / 8 : ℝ)
    rwa [show (3 : ℝ) / 8 + 1 / 2 = 7 / 8 by norm_num,
      show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num] at h
  have hsq : PConstructible (Real.Gamma (1 / 8) ^ 2) := by
    have key : Real.Gamma (1 / 8) ^ 2
        = Real.Gamma (1 / 8) * Real.Gamma (3 / 8) * (Real.Gamma (1 / 8) * Real.Gamma (7 / 8))
            / (Real.Gamma (3 / 8) * Real.Gamma (7 / 8)) := by
      field_simp
    rw [key, hrefl, hdup]
    have h18 := Gamma_one_eighth_mul_three_eighths_Pconstructible
    pconstructible
  have h := sqrt_Pconstructible hsq
  rwa [Real.sqrt_sq hpos.le] at h

-- Theorem: `Γ(7/8)` is P-constructible, by reflection from `Γ(1/8)`.
@[pconstructible]
theorem Gamma_seven_eighths_Pconstructible :
    PConstructible (Real.Gamma (7 / 8)) := by
  have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (1 / 8) (by norm_num))
    Gamma_one_eighth_Pconstructible
  rwa [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at this

-- Theorem: `Γ(3/8)` is P-constructible, by duplication at `s = 3/8`. It is a consequence of
-- `Γ(1/8)`, not a further assumption.
@[pconstructible]
theorem Gamma_three_eighths_Pconstructible :
    PConstructible (Real.Gamma (3 / 8)) := by
  refine Gamma_of_add_half_Pconstructible (ratval_Pconstructible (3 / 8) (by norm_num)) ?_ ?_
  · rw [show (3 : ℝ) / 8 + 1 / 2 = 7 / 8 by norm_num]
    exact Gamma_seven_eighths_Pconstructible
  · rw [show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num]
    exact Gamma_three_quarters_Pconstructible

-- Theorem: `Γ(n/8)` is P-constructible for every integer `n`, unconditionally.
@[pconstructible]
theorem Gamma_intCast_div_eight_Pconstructible
    (n : ℤ) :
    PConstructible (Real.Gamma ((n : ℝ) / 8)) := by
  have h38 : PConstructible (Real.Gamma (3 / 8)) := Gamma_three_eighths_Pconstructible
  have h58 : PConstructible (Real.Gamma (5 / 8)) := by
    have := Gamma_one_sub_Pconstructible (ratval_Pconstructible (3 / 8) (by norm_num)) h38
    rwa [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num] at this
  rw [show ((n : ℝ)) / 8 = (n : ℝ) / ((8 : ℕ) : ℝ) by norm_num]
  refine Gamma_intCast_div_Pconstructible (by norm_num) (fun r hr => ?_) n
  interval_cases r
  · rw [show ((0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 0 by norm_num, Real.Gamma_zero]
    exact zero_Pconstructible
  · rw [show ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 8 by norm_num]
    exact Gamma_one_eighth_Pconstructible
  · rw [show ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 4 by norm_num]
    exact Gamma_one_quarter_Pconstructible
  · rw [show ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 3 / 8 by norm_num]
    exact h38
  · rw [show ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 2 by norm_num]
    exact Gamma_one_half_Pconstructible
  · rw [show ((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 5 / 8 by norm_num]
    exact h58
  · rw [show ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 3 / 4 by norm_num]
    exact Gamma_three_quarters_Pconstructible
  · rw [show ((7 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 7 / 8 by norm_num]
    exact Gamma_seven_eighths_Pconstructible

end Pconstructible
