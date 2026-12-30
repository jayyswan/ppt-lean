import Pptc.Elliptic.ThirdKind.Incomplete
import Pptc.Elliptic.ThirdKind.AboveOne

/-! # Pptc.ThirdKindCirc

The incomplete elliptic integral of the third kind for a **circular** characteristic
`n < 0`, i.e. the remaining range that the Bézier argument of `Pptc.ThirdKind` could not
reach.

The construction is the one sketched in `TODO-third-kind-all-n.md` §2: the sheared sine
curve `γ(t) = (-b t + sin t, a t)` with

  `D = c - n`,  `p = √(1 - n)`,  `q = √(-n)`,  `b = p q / D`,  `a = √(c (1 - c)) / D`,

reparametrised by `tan (T/2) = (p - q) tan (θ/2)`. Its speed becomes

  `speed γ (T θ) · T'(θ) = Δ(θ) (p - q cos θ)² / (√D (1 - n sin²θ)²)`,

so its arc length is an antiderivative of a third-kind differential and `Π` is isolated
from it. Since `γ` is a linear image of the sine graph, `PConstructible.arc_length`
applies.
-/

namespace Pconstructible

set_option maxRecDepth 10000

open Real

/-! ### The change of variable

`tan (T/2) = (p - q) tan (θ/2)` is the substitution that turns the sheared sine curve's
speed into a third-kind differential. Everything below is written for abstract `p, q, n, c`
satisfying `p² = 1 - n`, `q² = -n` and with `D = c - n`, so that the algebra never has to
see a square root. -/

/-- `p = √(1 - n)`. -/
noncomputable def circP (n : ℝ) : ℝ := Real.sqrt (1 - n)

/-- `q = √(-n)`. -/
noncomputable def circQ (n : ℝ) : ℝ := Real.sqrt (-n)

/-- `D = c - n`. -/
noncomputable def circD (c n : ℝ) : ℝ := c - n

/-- `b = p q / D`. -/
noncomputable def circB (c n : ℝ) : ℝ := circP n * circQ n / circD c n

/-- `a = √(c (1 - c)) / D`. -/
noncomputable def circA (c n : ℝ) : ℝ := Real.sqrt (c * (1 - c)) / circD c n

/-- The reparametrisation `T`, given by `tan (T/2) = (p - q) tan (θ/2)`. -/
noncomputable def circTan (p q : ℝ) (θ : ℝ) : ℝ :=
  2 * Real.arctan ((p - q) * Real.tan (θ / 2))

/-- The sheared sine graph, reparametrised by `θ`: `(-b T + sin T, a T)`. -/
noncomputable def circCurve (p q b a : ℝ) : ℝ → ℝ × ℝ := fun θ =>
  (-b * circTan p q θ + Real.sin (circTan p q θ), a * circTan p q θ)

/-! #### Elementary trigonometric facts about the double angle -/

-- Theorem: `cos (2 arctan s) = (1 - s²) / (1 + s²)`, the double-angle form that turns
-- `tan (T/2) = s` into `cos T`.
theorem cos_two_arctan (s : ℝ) :
    Real.cos (2 * Real.arctan s) = (1 - s ^ 2) / (1 + s ^ 2) := by
  have h : (0 : ℝ) < 1 + s ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan]
  rw [div_pow, one_pow, Real.sq_sqrt h.le]
  field_simp
  ring

-- Theorem: `sin (2 arctan s) = 2 s / (1 + s²)`.
theorem sin_two_arctan (s : ℝ) :
    Real.sin (2 * Real.arctan s) = 2 * s / (1 + s ^ 2) := by
  have h := Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (2 * Real.arctan s)
  rw [show 2 * Real.arctan s / 2 = Real.arctan s by ring, Real.tan_arctan] at h
  simpa using h

-- Theorem: the reparametrisation fixes `0`.
theorem circTan_zero (p q : ℝ) : circTan p q 0 = 0 := by
  simp [circTan]

-- Theorem: the reparametrisation acts as `θ ↦ arctan`-shear; its derivative is the clean
-- rational function `(p - q cos θ) / (1 - n sin²θ)`. This is the identity that makes the
-- arc-length differential a third-kind one.
theorem circ_deriv_aux {p q n θ : ℝ} (hp : p ^ 2 = 1 - n) (hq : q ^ 2 = -n)
    (hp0 : 0 < p) (hq0 : 0 < q) :
    (p - q) / (Real.cos (θ / 2) ^ 2 + (p - q) ^ 2 * Real.sin (θ / 2) ^ 2)
      = (p - q * Real.cos θ) / (1 - n * Real.sin θ ^ 2) := by
  set C := Real.cos θ with hC
  set S := Real.sin θ with hS
  have hn : n = -(q ^ 2) := by linarith
  have hpq : (p - q) * (p + q) = 1 := by nlinarith [hp, hq]
  have hpqpos : 0 < p - q := by
    have hs : 0 < p + q := by linarith
    have h : p - q = 1 / (p + q) := by
      rw [eq_div_iff hs.ne']
      linarith
    rw [h]; positivity
  have hcrit : 2 * (p - q) * (1 - n * S ^ 2)
      = (p - q * C) * ((1 + C) + (p - q) ^ 2 * (1 - C)) := by
    subst hn
    have hp' : p ^ 2 = 1 + q ^ 2 := by simpa using hp
    have hs' : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq θ
    linear_combination (2 * q ^ 2 * (p - q)) * hs'
      + ((C - 1) * (p - C * q - 2 * q)) * hp'
  have hcos2 : Real.cos (θ / 2) ^ 2 = (1 + C) / 2 := by
    rw [hC, Real.cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]; ring
  have hsin2 : Real.sin (θ / 2) ^ 2 = (1 - C) / 2 := by
    rw [Real.sin_sq (θ / 2), hcos2]; ring
  have h1 : Real.cos (θ / 2) ^ 2 + (p - q) ^ 2 * Real.sin (θ / 2) ^ 2 ≠ 0 := by
    intro h0
    have hb : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
    have ha : 0 ≤ Real.cos (θ / 2) ^ 2 := sq_nonneg _
    have hd : 0 < (p - q) ^ 2 := sq_pos_of_pos hpqpos
    have hsum := Real.sin_sq_add_cos_sq (θ / 2)
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · nlinarith
    · nlinarith
  have h2 : 1 - n * S ^ 2 ≠ 0 := by
    have : 0 ≤ S ^ 2 := sq_nonneg S
    nlinarith
  rw [div_eq_div_iff h1 h2]
  rw [hcos2, hsin2]
  linear_combination (1 / 2) * hcrit

-- Theorem: the derivative of the reparametrisation, in the form the arc-length computation
-- needs.
theorem hasDerivAt_circTan {p q n θ : ℝ} (hp : p ^ 2 = 1 - n) (hq : q ^ 2 = -n)
    (hp0 : 0 < p) (hq0 : 0 < q) (hcos : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (circTan p q) ((p - q * Real.cos θ) / (1 - n * Real.sin θ ^ 2)) θ := by
  have h1 : HasDerivAt (fun τ : ℝ => Real.tan (τ / 2))
      (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ :=
    HasDerivAt.comp θ (Real.hasDerivAt_tan hcos) ((hasDerivAt_id θ).div_const 2)
  have h2 : HasDerivAt (fun τ : ℝ => (p - q) * Real.tan (τ / 2))
      ((p - q) * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))) θ := h1.const_mul (p - q)
  have h3 : HasDerivAt (fun τ : ℝ => Real.arctan ((p - q) * Real.tan (τ / 2)))
      (1 / (1 + ((p - q) * Real.tan (θ / 2)) ^ 2)
        * ((p - q) * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)))) θ :=
    (Real.hasDerivAt_arctan _).comp θ h2
  refine (h3.const_mul 2).congr_deriv ?_
  have hsimp : 2 * (1 / (1 + ((p - q) * Real.tan (θ / 2)) ^ 2)
      * ((p - q) * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))
      = (p - q) / (Real.cos (θ / 2) ^ 2 + (p - q) ^ 2 * Real.sin (θ / 2) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [hsimp, circ_deriv_aux hp hq hp0 hq0]

/-! #### The speed of the sheared sine curve

For `n < 0`, the shear `b = p q / D` and the height `a = √(c (1 - c)) / D` are exactly what
turns `(cos T - b)² + a²` into a third-kind differential. -/

-- Theorem: the squared speed numerator. This is the algebraic heart of the construction:
-- after `tan (T/2) = (p - q) tan (θ/2)` the quantity `(cos T - b)² + a²` collapses onto
-- `Δ² (p - q cos θ)² / (D w²)`.
theorem circ_speed_sq {c n p q b a θ : ℝ} (hp : p ^ 2 = 1 - n) (hq : q ^ 2 = -n)
    (hb : b * (c - n) = p * q) (ha2 : a ^ 2 = c * (1 - c) / (c - n) ^ 2)
    (hc0 : 0 < c) (hc1 : c < 1) (hcos : Real.cos (θ / 2) ≠ 0) :
    (Real.cos (circTan p q θ) - b) ^ 2 + a ^ 2
      = (1 - c * Real.sin θ ^ 2) * (p - q * Real.cos θ) ^ 2
        / ((c - n) * (1 - n * Real.sin θ ^ 2) ^ 2) := by
  have hD : c - n ≠ 0 := by nlinarith
  have hCne : Real.cos θ ≠ -1 := by
    intro h
    have hsq := Real.cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, h] at hsq
    exact hcos (sq_eq_zero_iff.mp (by linarith))
  have hb' : b = p * q / (c - n) := by
    rw [eq_div_iff hD]
    linarith
  have hT : Real.cos (circTan p q θ)
      = (1 - ((p - q) * Real.tan (θ / 2)) ^ 2) / (1 + ((p - q) * Real.tan (θ / 2)) ^ 2) :=
    cos_two_arctan _
  have hCf : Real.cos θ
      = (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) :=
    Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq θ hCne
  have hSf : Real.sin θ = 2 * Real.tan (θ / 2) / (1 + Real.tan (θ / 2) ^ 2) :=
    Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq θ
  rw [hT, hb', ha2, hCf, hSf]
  field_simp
  ring

end Pconstructible
