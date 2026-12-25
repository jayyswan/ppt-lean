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

import Pptc.Algebraic.TotallyReal.Chain.Steps
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.TotallyReal.Chain.SignChanges

Rational certificates: the sign changes at the centres for degrees 7 and 8.
-/

namespace Pconstructible

open Polynomial

noncomputable section

variable {n : ℕ}

/-! ### The rational certificates (PLAN §2.4)



The centre data below are *y*-vectors, not `b`-vectors. That is the point: the chain

algebra and the openness argument are properties of y-space alone, independent of `q`, so

one rational configuration suffices to open up an open set that `YSpace`'s density

argument can then reach with a P-constructible `b`. -/



/-- The `n = 7` centre: `β* = (1, −1, 2, −2, 3, −3, 0)`,

`v* = (−6, −5, 3, 2, 3, −4, 7)`, `P = β* + v* = (−5, −6, 5, 0, 6, −7, 7)`. -/
def centre7a : Fin 7 → ℝ := ![(-5 : ℝ), -6, 5, 0, 6, -7, 7]

def centre7b : Fin 7 → ℝ := ![6, -1, 1, 0, 3, 0, -9]

def centre7g : Fin 7 → ℝ := ![2, 1, -1, -6, 1, -2 / 3, 11 / 3]

def centre7w1 : Fin 7 → ℝ :=
  ![(-495 : ℝ) / 74, -379 / 74, 1489 / 444, 293 / 148, 565 / 148, -397 / 148, 593 / 111]

def centre7w2 : Fin 7 → ℝ :=
  ![51 / 37, 9 / 37, -157 / 222, 3 / 74, -121 / 74, -195 / 74, 368 / 111]

def centre7w3 : Fin 7 → ℝ :=
  ![239 / 148, -535 / 74, 425 / 148, 463 / 148, -1901 / 148, -8071 / 444, 13603 / 444]



def centre7 : ChainYInputs 7 :=
  (centre7a, centre7b, centre7g, centre7w1, centre7w2, centre7w3)


/-- The certified roots for `n = 7`: `λ₀ = 0`, `x₂ = 1/2`, `μ₀ = 8064/617`,

`κ₀ = −9136536/1150016105`. -/
def centre7roots : ℝ × ℝ × ℝ × ℝ :=
  (0, 1 / 2, 8064 / 617, -1)



/-- All four step equations vanish at the certified roots for `n = 7`, so the chain

really does reach a good output. Closed by one `norm_num` per clause.



**Why the plan's `κ₀` had to be corrected.** PLAN §2.4 lists `κ₀ = -9136536/1150016105`, but

that is the root of the step-4 polynomial evaluated with the **denominator-cleared** conic

point

`v_clear = ⟨P, d, d⟩·v = q₀·⟨P, d, d⟩ - 2·⟨P, q₀, d⟩·d` — the vector appearing inside

`chainStep3Cleared` — rather than with `chainConicPt` itself; the plan's own listed step-4

derivative `-5750080525/761378` is exactly `d/dκ Σᵢ (Pᵢ + κ v_clear i)⁵` at that `κ`, which

pins the mix-up. At the plan's value step 4 does *not* vanish:

```
chainStep4' centre7 0 1/2 (8064/617) (-9136536/1150016105)
  = -1703784516280773884693283100658894194915262592
    /16091984241384364559468418508534986804502525
```

The root of step 4 against `chainV` is `κ₀ = -1`, and there

`chainY centre7 0 1/2 (8064/617) (-1) = ![(1 : ℝ), -1, 2, -2, 3, -3, 0] = β*`, exactly as

the `centre7` docstring says. `centre7roots` uses `-1`; with it all four clauses are exact

rational identities. -/
theorem centre7_solves :
    chainStep1' centre7 (centre7roots.1) = 0 ∧
      chainStep2' centre7 centre7roots.1 centre7roots.2.1 = 0 ∧
      chainStep3' centre7 centre7roots.1 centre7roots.2.1 centre7roots.2.2.1 = 0 ∧
      chainStep4' centre7 centre7roots.1 centre7roots.2.1 centre7roots.2.2.1
        centre7roots.2.2.2 = 0 := by
  -- unfold the vector operations first, so each scalar pairing is evaluated once
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [chainStep1', chainStep1, chainStep2', chainStep2, chainStep3', chainStep3,
      chainStep4', chainStep4, chainV, chainConicPt, chainD, chainQ0, chainW1, chainW2,
      chainW3, chainWt, chainProjN] <;>
    norm_num [psumY, psumFinY, yConicY, yNBY, yBdotY, ymoment2Y, ymoment3Y, chainP,
      ChainYInputs.a, ChainYInputs.b, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2,
      ChainYInputs.w3, centre7, centre7roots, centre7a, centre7b, centre7g,
      centre7w1, centre7w2, centre7w3, Fin.sum_univ_succ]



/-- `⟨P², g⟩ = 244 ≠ 0` at the `n = 7` centre, so the projection is defined. -/
theorem centre7_denom1 : yNBY (chainP centre7 centre7roots.1) centre7g ≠ 0 := by
  norm_num [yNBY, ymoment2Y, psumY, psumFinY, chainP, ChainYInputs.a, ChainYInputs.b,
    centre7, centre7roots, centre7a, centre7b, centre7g, Fin.sum_univ_succ]



theorem centre7_denom2 :
    yBdotY (chainP centre7 centre7roots.1) (chainD centre7 centre7roots.1 centre7roots.2.2.1)
      (chainD centre7 centre7roots.1 centre7roots.2.2.1) ≠ 0 := by
  norm_num [yBdotY, ymoment3Y, yNBY, ymoment2Y, psumY, psumFinY, chainProjN, chainD, chainW1,
    chainW3, chainWt, chainP, ChainYInputs.a, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w3,
    centre7, centre7roots, centre7a, centre7b, centre7g, centre7w1, centre7w3,
    Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]



/-- The `n = 7` output at the certified roots is exactly

`![(1 : ℝ), -1, 2, -2, 3, -3, 0] = β*`, whose seven entries are pairwise distinct, so the

lemma is true. (PLAN §2.4 lists the output for the *plan's* `κ₀`; at the corrected `κ₀ = −1` it

is `β*`, as the `centre7` docstring says.)

The proof has two halves. `key` evaluates the chain output coordinatewise: seven `fin_cases`

plus `norm_num`, because a `![...]` literal is only something `norm_num` can evaluate at a

*concrete* `Fin` index, and each value is reached by unfolding the whole chain. Injectivity of

a concrete `Fin 7 → ℝ` list is then just pairwise distinctness of its entries — `fin_cases` on

the two witnesses and `norm_num` on the resulting equality of two distinct integers. -/
theorem centre7_inj : Function.Injective (chainY centre7 centre7roots.1 centre7roots.2.1
    centre7roots.2.2.1 centre7roots.2.2.2) := by
  have key : chainY centre7 centre7roots.1 centre7roots.2.1 centre7roots.2.2.1
      centre7roots.2.2.2 = (![(1 : ℝ), -1, 2, -2, 3, -3, 0] : Fin 7 → ℝ) := by
    -- unfold the vector operations first, so each scalar pairing is evaluated once
    simp only [chainY, chainV, chainConicPt, chainD, chainQ0, chainW1, chainW2, chainW3,
      chainWt, chainProjN]
    norm_num [chainP, yBdotY, ymoment3Y, yNBY, ymoment2Y,
      ChainYInputs.a, ChainYInputs.b, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2,
      ChainYInputs.w3, centre7, centre7a, centre7b, centre7g, centre7w1, centre7w2,
      centre7w3, centre7roots, Fin.sum_univ_succ]
  rw [key]
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first | rfl | (norm_num at hxy)






/-- The `n = 8` centre: `β* = (1, 2, 3, 4, −1, −2, −3, −4)`,

`v* = (−5, −4, −1, −5, 2, 6, 4, 3)`, `P = (−4, −2, 2, −1, 1, 4, 1, −1)`. -/
def centre8a : Fin 8 → ℝ := ![(-4 : ℝ), -2, 2, -1, 1, 4, 1, -1]

def centre8b : Fin 8 → ℝ := ![0, 3, 0, 2, 1, -1, -6, 1]

def centre8g : Fin 8 → ℝ := ![1, -2 / 3, 0, -1, 1, 3 / 2, 2 / 3, -5 / 2]

def centre8w1 : Fin 8 → ℝ :=
  ![(-143 : ℝ) / 21, -113 / 21, -22 / 21, -452 / 63, -18 / 7, 170 / 21, -24 / 7, 1154 / 63]

def centre8w2 : Fin 8 → ℝ :=
  ![38 / 35, 29 / 35, 1 / 35, 137 / 105, 96 / 35, -44 / 35, 156 / 35, -193 / 21]

def centre8w3 : Fin 8 → ℝ :=
  ![167 / 35, -89 / 35, 184 / 35, -272 / 105, -501 / 35, -186 / 35, -101 / 35, 370 / 21]



def centre8 : ChainYInputs 8 :=
  (centre8a, centre8b, centre8g, centre8w1, centre8w2, centre8w3)


/-- The certified roots for `n = 8`: `λ₀ = 0`, `x₂ = 5/3`, `μ₀ = −5322/2915`,
`κ₀ = −1`.

**CORRECTION TO PLAN §2.4**, exactly as for `centre7roots`: the plan's
`κ₀ = −160325/27427952` is the root against the denominator-cleared conic point, not
against `chainV`. Against `chainV` the root is `κ₀ = −1`, and there
`chainY = β* = (1, 2, 3, 4, −1, −2, −3, −4)` exactly. -/
def centre8roots : ℝ × ℝ × ℝ × ℝ :=
  (0, 5 / 3, -5322 / 2915, -1)



/-- All four step equations vanish at the certified roots for `n = 8`. Closed by one

`norm_num` per clause, exactly as for `n = 7`; and the same `κ₀` correction applies: the

plan's `-160325/27427952` is the root against the denominator-cleared conic point, not

against `chainV`.

```
chainStep4' centre8 0 5/3 (-5322/2915) (-160325/27427952)
  = -9834308341891810502731781571516538125
    /1940335890025012126126570523329429504
```

Against `chainV` the root is `κ₀ = -1`, where
`chainY centre8 0 5/3 (-5322/2915) (-1) = ![(1 : ℝ), 2, 3, 4, -1, -2, -3, -4] = β*`. -/
theorem centre8_solves :
    chainStep1' centre8 (centre8roots.1) = 0 ∧
      chainStep2' centre8 centre8roots.1 centre8roots.2.1 = 0 ∧
      chainStep3' centre8 centre8roots.1 centre8roots.2.1 centre8roots.2.2.1 = 0 ∧
      chainStep4' centre8 centre8roots.1 centre8roots.2.1 centre8roots.2.2.1
        centre8roots.2.2.2 = 0 := by
  -- unfold the vector operations first, so each scalar pairing is evaluated once
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [chainStep1', chainStep1, chainStep2', chainStep2, chainStep3', chainStep3,
      chainStep4', chainStep4, chainV, chainConicPt, chainD, chainQ0, chainW1, chainW2,
      chainW3, chainWt, chainProjN] <;>
    norm_num [psumY, psumFinY, yConicY, yNBY, yBdotY, ymoment2Y, ymoment3Y, chainP,
      ChainYInputs.a, ChainYInputs.b, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2,
      ChainYInputs.w3, centre8, centre8roots, centre8a, centre8b, centre8g,
      centre8w1, centre8w2, centre8w3, Fin.sum_univ_succ]



theorem centre8_denom1 : yNBY (chainP centre8 centre8roots.1) centre8g ≠ 0 := by
  norm_num [yNBY, ymoment2Y, psumY, psumFinY, chainP, ChainYInputs.a, ChainYInputs.b,
    centre8, centre8roots, centre8a, centre8b, centre8g, Fin.sum_univ_succ]



theorem centre8_denom2 :
    yBdotY (chainP centre8 centre8roots.1) (chainD centre8 centre8roots.1 centre8roots.2.2.1)
      (chainD centre8 centre8roots.1 centre8roots.2.2.1) ≠ 0 := by
  norm_num [yBdotY, ymoment3Y, yNBY, ymoment2Y, psumY, psumFinY, chainProjN, chainD, chainW1,
    chainW3, chainWt, chainP, ChainYInputs.a, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w3,
    centre8, centre8roots, centre8a, centre8b, centre8g, centre8w1, centre8w3,
    Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]



/-- The `n = 8` output at the certified roots is exactly

`![(1 : ℝ), 2, 3, 4, -1, -2, -3, -4] = β*`, whose eight entries are pairwise distinct. Same

two-step proof as `centre7_inj`: evaluate the chain output at each of the eight `Fin` indices,

then check pairwise distinctness. -/
theorem centre8_inj : Function.Injective (chainY centre8 centre8roots.1 centre8roots.2.1
    centre8roots.2.2.1 centre8roots.2.2.2) := by
  have key : chainY centre8 centre8roots.1 centre8roots.2.1 centre8roots.2.2.1
      centre8roots.2.2.2 = (![(1 : ℝ), 2, 3, 4, -1, -2, -3, -4] : Fin 8 → ℝ) := by
    -- unfold the vector operations first, so each scalar pairing is evaluated once
    simp only [chainY, chainV, chainConicPt, chainD, chainQ0, chainW1, chainW2, chainW3,
      chainWt, chainProjN]
    norm_num [chainP, yBdotY, ymoment3Y, yNBY, ymoment2Y,
      ChainYInputs.a, ChainYInputs.b, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2,
      ChainYInputs.w3, centre8, centre8a, centre8b, centre8g, centre8w1, centre8w2,
      centre8w3, centre8roots, Fin.sum_univ_succ]
  rw [key]
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first | rfl | (norm_num at hxy)




/-! ### Strict sign changes at *every* sufficiently small radius

`signChange_of_factorization_eventually` produces, for each `ε > 0`, *one* radius `δ < ε`
at which the sign change is visible. The hypotheses `hs1`–`hs4` of
`exists_chain_roots_local` need the stronger uniform form: a *single* `ε` below which the
sign change holds at *every* `δ`. The proof is the same continuity-plus-factorization
argument as the existing lemma, read without the intermediate `∃ δ`. -/

private theorem exists_forall_signChange_of_factorization {f G : ℝ → ℝ} {x₀ : ℝ}
    (hG : ContinuousAt G x₀) (hG0 : G x₀ ≠ 0)
    (hfac : ∀ᶠ t in nhds x₀, f t = (t - x₀) * G t) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε → f (x₀ - δ) * f (x₀ + δ) < 0 := by
  -- `G` keeps the sign of `G x₀` on a ball …
  have hpos : ∀ᶠ t in nhds x₀, 0 < G t * G x₀ := by
    have hcont : ContinuousAt (fun t => G t * G x₀) x₀ := hG.mul continuousAt_const
    exact hcont.eventually (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hG0))
  rw [Metric.eventually_nhds_iff] at hpos
  obtain ⟨r₁, hr₁, hball₁⟩ := hpos
  -- … and the factorization holds on a ball.
  rw [Metric.eventually_nhds_iff] at hfac
  obtain ⟨r₂, hr₂, hball₂⟩ := hfac
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun δ hδ hδε => ?_⟩
  have hδr₁ : δ < r₁ := lt_of_lt_of_le hδε (min_le_left _ _)
  have hδr₂ : δ < r₂ := lt_of_lt_of_le hδε (min_le_right _ _)
  have hdisk (t : ℝ) (ht : dist t x₀ < r₂) : f t = (t - x₀) * G t := hball₂ (y := t) ht
  have hdistp : dist (x₀ + δ) x₀ < r₂ := by
    rw [Real.dist_eq]
    have h : x₀ + δ - x₀ = δ := by ring
    rw [h, abs_of_pos hδ]; exact hδr₂
  have hdistm : dist (x₀ - δ) x₀ < r₂ := by
    rw [Real.dist_eq]
    have h : x₀ - δ - x₀ = -δ := by ring
    rw [h, abs_neg, abs_of_pos hδ]; exact hδr₂
  have hsignp : 0 < G (x₀ + δ) * G x₀ := by
    apply hball₁ (y := x₀ + δ)
    rw [Real.dist_eq]
    have h : x₀ + δ - x₀ = δ := by ring
    rw [h, abs_of_pos hδ]; exact hδr₁
  have hsignm : 0 < G (x₀ - δ) * G x₀ := by
    apply hball₁ (y := x₀ - δ)
    rw [Real.dist_eq]
    have h : x₀ - δ - x₀ = -δ := by ring
    rw [h, abs_neg, abs_of_pos hδ]; exact hδr₁
  rw [hdisk (x₀ - δ) hdistm, hdisk (x₀ + δ) hdistp]
  have e1 : x₀ - δ - x₀ = -δ := by ring
  have e2 : x₀ + δ - x₀ = δ := by ring
  rw [e1, e2]
  have hprod : 0 < G (x₀ - δ) * G (x₀ + δ) := by
    have hm : 0 < (G (x₀ - δ) * G x₀) * (G (x₀ + δ) * G x₀) := mul_pos hsignm hsignp
    have e : (G (x₀ - δ) * G x₀) * (G (x₀ + δ) * G x₀)
        = (G (x₀ - δ) * G (x₀ + δ)) * (G x₀) ^ 2 := by ring
    rw [e] at hm
    exact pos_of_mul_pos_left hm (sq_nonneg (G x₀))
  have e3 : (-δ * G (x₀ - δ)) * (δ * G (x₀ + δ))
      = -((δ * δ) * (G (x₀ - δ) * G (x₀ + δ))) := by ring
  rw [e3]
  have hq : 0 < (δ * δ) * (G (x₀ - δ) * G (x₀ + δ)) := mul_pos (mul_pos hδ hδ) hprod
  linarith

/-! ### The quintic power sum along a line

The step-4 function is `κ ↦ psumY (P + κ • v) 5`, a quintic. Expanding the fifth power
binomial-wise gives its coefficients as the mixed moments `ymoment2Y u v (5 − j) j`; this
is the degree-5 analogue of `psumY_cube_eq`. -/

private theorem psumY_add_smul_five (u v : Fin n → ℝ) (s : ℝ) :
    psumY (u + s • v) 5 =
      psumY u 5 + 5 * s * ymoment2Y u v 4 1 + 10 * s ^ 2 * ymoment2Y u v 3 2
        + 10 * s ^ 3 * ymoment2Y u v 2 3 + 5 * s ^ 4 * ymoment2Y u v 1 4
        + s ^ 5 * psumY v 5 := by
  simp only [psumY, psumFinY, ymoment2Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The four centre-`n = 7` sign changes, uniformly in the radius -/

/-- Step 1 at `centre7` is a cubic vanishing at `λ = 0`, with cofactor
`3⟨a², b⟩ + 3λ⟨a, b²⟩ + λ²S₃(b)`; `psumY_cube_eq` writes it in exactly this shape. -/
private theorem centre7_step1_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep1' centre7 (0 - δ) * chainStep1' centre7 (0 + δ) < 0 := by
  have hP3 : psumY centre7a 3 = 0 := by
    norm_num [psumY, psumFinY, centre7a, Fin.sum_univ_succ]
  have hfac : ∀ t : ℝ, chainStep1' centre7 t
      = (t - 0) * (3 * yNBY centre7a centre7b + 3 * t * yConicY centre7a centre7b
          + t ^ 2 * psumY centre7b 3) := by
    intro t
    simp only [chainStep1', chainStep1, centre7, ChainYInputs.a, ChainYInputs.b]
    rw [psumY_cube_eq, hP3]
    ring
  refine exists_forall_signChange_of_factorization (f := chainStep1' centre7)
    (G := fun t => 3 * yNBY centre7a centre7b + 3 * t * yConicY centre7a centre7b
      + t ^ 2 * psumY centre7b 3) ?_ ?_ (Filter.Eventually.of_forall hfac)
  · fun_prop
  · norm_num [yNBY, ymoment2Y, yConicY, psumY, psumFinY, centre7a, centre7b, Fin.sum_univ_succ]

/-- `Q_P(u) = yConicY P u = ∑ᵢ YPᵢ·(Yuᵢ)²` is a **quadratic** form in `u`, *not* a linear
functional: `yConicY P (u + v) ≠ yConicY P u + yConicY P v` in general (the cross term
`2∑ᵢ YPᵢ·Yuᵢ·Yvᵢ` survives). So the right tool is the full expansion along an affine
line, `u + s·w`, whose middle coefficient is the *mixed* pairing `yBdotY P u w`. That is
what makes step 2 a genuine quadratic in `x`, of degree `2`. -/
theorem yConicY_add_smul_right (P u w : Fin n → ℝ) (s : ℝ) :
    yConicY P (u + s • w) = yConicY P u + 2 * s * yBdotY P u w + s ^ 2 * yConicY P w := by
  simp only [yConicY, ymoment2Y, yBdotY, ymoment3Y, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Step 2 at `centre7` is a quadratic vanishing at `x = 1/2`, with linear cofactor
`Q(w̃₂)·x − 2Q(w̃₁)`. The expansion `yConicY_add_smul_right` provides the coefficients. -/
private theorem centre7_step2_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep2' centre7 0 (1 / 2 - δ) * chainStep2' centre7 0 (1 / 2 + δ) < 0 := by
  have hexp : ∀ x : ℝ, chainStep2' centre7 0 x
      = yConicY (chainP centre7 0) (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0))
        + 2 * x * yBdotY (chainP centre7 0)
            (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0))
            (chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0))
        + x ^ 2 * yConicY (chainP centre7 0)
            (chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0)) := by
    intro x
    rw [show chainStep2' centre7 0 x = yConicY (chainP centre7 0)
        (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0)
          + x • chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0)) from rfl,
      yConicY_add_smul_right]
  have hroot : yConicY (chainP centre7 0)
        (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0))
      = -yBdotY (chainP centre7 0)
          (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0))
          (chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0))
        - yConicY (chainP centre7 0)
          (chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0)) / 4 := by
    have h := centre7_solves.2.1
    rw [show centre7roots.1 = (0 : ℝ) from rfl, show centre7roots.2.1 = (1 / 2 : ℝ) from rfl]
      at h
    rw [hexp (1 / 2)] at h
    ring_nf at h ⊢
    linarith [h]
  have hfac : ∀ x : ℝ, chainStep2' centre7 0 x
      = (x - 1 / 2) * (yConicY (chainP centre7 0)
            (chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0)) * x
          - 2 * yConicY (chainP centre7 0)
            (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0))) := by
    intro x
    rw [hexp x, hroot]
    ring
  refine exists_forall_signChange_of_factorization (f := fun x => chainStep2' centre7 0 x)
    (G := fun x => yConicY (chainP centre7 0)
          (chainProjN (chainP centre7 0) centre7.g (chainW2 centre7 0)) * x
        - 2 * yConicY (chainP centre7 0)
          (chainProjN (chainP centre7 0) centre7.g (chainW1 centre7 0)))
    ?_ ?_ (Filter.Eventually.of_forall hfac)
  · fun_prop
  · norm_num [yConicY, ymoment2Y, chainP, chainW1, chainW2, chainWt, chainProjN, yNBY,
      ChainYInputs.a, ChainYInputs.b, ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2,
      centre7, centre7a, centre7b, centre7g, centre7w1, centre7w2, Fin.sum_univ_succ,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]

/-- Step 4 at `centre7` is a quintic vanishing at `κ = −1`. Shifting the line to
`(P − v) + (κ + 1)v` makes the vanishing at `κ = −1` the *constant* coefficient, so the
cofactor is read off directly from `psumY_add_smul_five`. -/
private theorem centre7_step4_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep4' centre7 0 (1 / 2) (8064 / 617) (-1 - δ) *
        chainStep4' centre7 0 (1 / 2) (8064 / 617) (-1 + δ) < 0 := by
  have hshift : ∀ κ : ℝ, chainP centre7 0 + κ • chainV centre7 0 (1 / 2) (8064 / 617)
      = (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
        + (κ + 1) • chainV centre7 0 (1 / 2) (8064 / 617) := by
    intro κ
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h00 : psumY (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617)) 5 = 0 := by
    have h := centre7_solves.2.2.2
    rw [show centre7roots.1 = (0 : ℝ) from rfl, show centre7roots.2.1 = (1 / 2 : ℝ) from rfl,
      show centre7roots.2.2.1 = (8064 / 617 : ℝ) from rfl,
      show centre7roots.2.2.2 = (-1 : ℝ) from rfl] at h
    rw [show chainStep4' centre7 0 (1 / 2) (8064 / 617) (-1)
        = psumY (chainP centre7 0 + (-1 : ℝ) • chainV centre7 0 (1 / 2) (8064 / 617)) 5
        from rfl] at h
    rw [show chainP centre7 0 + (-1 : ℝ) • chainV centre7 0 (1 / 2) (8064 / 617)
        = chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617) from by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring] at h
    exact h
  have hM : ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
      (chainV centre7 0 (1 / 2) (8064 / 617)) 4 1 ≠ 0 := by
    norm_num [ymoment2Y, chainV, chainConicPt, chainQ0, chainD, chainW1, chainW2, chainW3,
      chainWt, chainProjN, yBdotY, ymoment3Y, yNBY, chainP, ChainYInputs.a, ChainYInputs.b,
      ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2, ChainYInputs.w3, centre7, centre7a,
      centre7b, centre7g, centre7w1, centre7w2, centre7w3, Fin.sum_univ_succ, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hfac : ∀ κ : ℝ, chainStep4' centre7 0 (1 / 2) (8064 / 617) κ = (κ - (-1)) *
      (5 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
            (chainV centre7 0 (1 / 2) (8064 / 617)) 4 1
        + (κ + 1) * (10 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 3 2
          + 10 * (κ + 1) * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 2 3
          + 5 * (κ + 1) ^ 2 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 1 4
          + (κ + 1) ^ 3 * psumY (chainV centre7 0 (1 / 2) (8064 / 617)) 5)) := by
    intro κ
    rw [show chainStep4' centre7 0 (1 / 2) (8064 / 617) κ
        = psumY (chainP centre7 0 + κ • chainV centre7 0 (1 / 2) (8064 / 617)) 5
        from rfl, hshift κ, psumY_add_smul_five, h00]
    ring
  have hG0 : (fun κ : ℝ =>
        5 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
            (chainV centre7 0 (1 / 2) (8064 / 617)) 4 1
      + (κ + 1) * (10 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 3 2
          + 10 * (κ + 1) * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 2 3
          + 5 * (κ + 1) ^ 2 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 1 4
          + (κ + 1) ^ 3 * psumY (chainV centre7 0 (1 / 2) (8064 / 617)) 5)) (-1) ≠ 0 := by
    beta_reduce
    rw [show (-1 : ℝ) + 1 = 0 from by norm_num, zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) hM
  refine exists_forall_signChange_of_factorization
    (f := fun κ => chainStep4' centre7 0 (1 / 2) (8064 / 617) κ)
    (G := fun κ =>
        5 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
            (chainV centre7 0 (1 / 2) (8064 / 617)) 4 1
      + (κ + 1) * (10 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 3 2
          + 10 * (κ + 1) * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 2 3
          + 5 * (κ + 1) ^ 2 * ymoment2Y (chainP centre7 0 - chainV centre7 0 (1 / 2) (8064 / 617))
              (chainV centre7 0 (1 / 2) (8064 / 617)) 1 4
          + (κ + 1) ^ 3 * psumY (chainV centre7 0 (1 / 2) (8064 / 617)) 5))
    ?_ hG0 (Filter.Eventually.of_forall hfac)
  · fun_prop

/-! #### Step 3 at `centre7`: the cleared polynomial and its cofactor

`chainStep3'` is rational in `μ`; `chainStep3Cleared_eq'` writes it as
`chainStep3Cleared / ⟨P, d, d⟩³`. The cleared polynomial is an exact multiple of
`(μ − μ₀)`, and the quotient below is nonzero at `μ₀` — its value is the plan's step-3
derivative `−108084339737784597018125/8236327287823872`. So the cofactor
`H μ / ⟨P, d, d⟩³` is continuous and nonzero at `μ₀`, which is what the uniform sign-change
lemma needs for a rational step. -/

private def centre7Step3Den (μ : ℝ) : ℝ :=
  yBdotY (chainP centre7 0) (chainD centre7 0 μ) (chainD centre7 0 μ)

private def centre7Step3H (μ : ℝ) : ℝ :=
  (1217220193091875858183375 / 3940955764224 : ℝ)
    + (-1383385010673855567975625 / 11822867292672 : ℝ) * μ
    + (105143813144908518953875 / 5911433646336 : ℝ) * μ ^ 2
    + (-71214796672523190840125 / 53202902817024 : ℝ) * μ ^ 3
    + (291079728186049761875 / 5911433646336 : ℝ) * μ ^ 4
    + (-9285863001067296875 / 13300725704256 : ℝ) * μ ^ 5

private theorem centre7_step3_den_ne : centre7Step3Den (8064 / 617) ≠ 0 := by
  have h := centre7_denom2
  rw [show centre7roots.1 = (0 : ℝ) from rfl,
    show centre7roots.2.2.1 = (8064 / 617 : ℝ) from rfl] at h
  exact h

private theorem centre7_step3_H_ne : centre7Step3H (8064 / 617) ≠ 0 := by
  norm_num [centre7Step3H]

private theorem centre7_step3_cleared (μ : ℝ) :
    chainStep3Cleared (chainP centre7 0) (chainQ0 centre7 0 (1 / 2))
        (μ • chainW1 centre7 0 + chainW3 centre7 0)
      = (μ - 8064 / 617) * centre7Step3H μ := by
  norm_num [centre7Step3H, chainStep3Cleared, chainP, chainQ0, chainW1, chainW2, chainW3,
    chainWt, chainProjN, yBdotY, ymoment3Y, yNBY, ymoment2Y, ChainYInputs.a, ChainYInputs.b,
    ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2, ChainYInputs.w3, centre7, centre7a,
    centre7b, centre7g, centre7w1, centre7w2, centre7w3, Fin.sum_univ_succ, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem centre7_step3_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep3' centre7 0 (1 / 2) (8064 / 617 - δ) *
        chainStep3' centre7 0 (1 / 2) (8064 / 617 + δ) < 0 := by
  have hdenc : Continuous (fun μ : ℝ => centre7Step3Den μ) := by
    simp only [centre7Step3Den, yBdotY, ymoment3Y, chainD, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    fun_prop
  have hfac : ∀ᶠ μ in nhds (8064 / 617),
      chainStep3' centre7 0 (1 / 2) μ
        = (μ - 8064 / 617) * (centre7Step3H μ / (centre7Step3Den μ) ^ 3) := by
    have hopen : {μ : ℝ | centre7Step3Den μ ≠ 0} ∈ nhds (8064 / 617) :=
      hdenc.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds centre7_step3_den_ne)
    filter_upwards [hopen] with μ hμ
    have hCs : chainStep3 (chainP centre7 0) (chainQ0 centre7 0 (1 / 2)) (chainW1 centre7 0)
          (chainW3 centre7 0) μ
        = chainStep3Cleared (chainP centre7 0) (chainQ0 centre7 0 (1 / 2))
            (μ • chainW1 centre7 0 + chainW3 centre7 0) / (centre7Step3Den μ) ^ 3 := by
      rw [eq_div_iff (pow_ne_zero 3 hμ),
        chainStep3Cleared_eq' (P := chainP centre7 0) (q₀ := chainQ0 centre7 0 (1 / 2))
          (w₁ := chainW1 centre7 0) (w₃ := chainW3 centre7 0) hμ]
      simp only [centre7Step3Den, chainD]
      ring
    rw [show chainStep3' centre7 0 (1 / 2) μ
        = chainStep3 (chainP centre7 0) (chainQ0 centre7 0 (1 / 2)) (chainW1 centre7 0)
            (chainW3 centre7 0) μ from rfl, hCs, centre7_step3_cleared μ]
    ring
  refine exists_forall_signChange_of_factorization
    (f := fun μ => chainStep3' centre7 0 (1 / 2) μ)
    (G := fun μ => centre7Step3H μ / (centre7Step3Den μ) ^ 3) ?_ ?_ hfac
  · have hH : ContinuousAt (fun μ : ℝ => centre7Step3H μ) (8064 / 617) := by
      simp only [centre7Step3H]
      fun_prop
    exact hH.div (hdenc.continuousAt.pow 3) (pow_ne_zero 3 centre7_step3_den_ne)
  · exact div_ne_zero centre7_step3_H_ne (pow_ne_zero 3 centre7_step3_den_ne)

/-! ### Strict sign change at every small radius: the `centre7` certificate -/

/-- **Strict sign change at every sufficiently small radius, at `centre7`.** Each of the
four chain steps, evaluated at the rational centre, is a (rational, for step 3) function of
its step variable with a *simple* zero at the certified root; `∃ ε` below which each product
of the two one-sided values is negative is then the data `exists_chain_roots_local` consumes. -/
theorem centre7_chain_signs :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep1' centre7 (centre7roots.1 - δ) *
          chainStep1' centre7 (centre7roots.1 + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep2' centre7 centre7roots.1 (centre7roots.2.1 - δ) *
          chainStep2' centre7 centre7roots.1 (centre7roots.2.1 + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep3' centre7 centre7roots.1 centre7roots.2.1 (centre7roots.2.2.1 - δ) *
          chainStep3' centre7 centre7roots.1 centre7roots.2.1 (centre7roots.2.2.1 + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep4' centre7 centre7roots.1 centre7roots.2.1 centre7roots.2.2.1
            (centre7roots.2.2.2 - δ) *
          chainStep4' centre7 centre7roots.1 centre7roots.2.1 centre7roots.2.2.1
            (centre7roots.2.2.2 + δ) < 0) := by
  obtain ⟨ε1, hε1, hs1⟩ := centre7_step1_sign
  obtain ⟨ε2, hε2, hs2⟩ := centre7_step2_sign
  obtain ⟨ε3, hε3, hs3⟩ := centre7_step3_sign
  obtain ⟨ε4, hε4, hs4⟩ := centre7_step4_sign
  refine ⟨min (min ε1 ε2) (min ε3 ε4), lt_min (lt_min hε1 hε2) (lt_min hε3 hε4),
    ?_, ?_, ?_, ?_⟩
  · intro δ hδ hδε
    exact hs1 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_left _ _) (min_le_left _ _)))
  · intro δ hδ hδε
    exact hs2 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_left _ _) (min_le_right _ _)))
  · intro δ hδ hδε
    exact hs3 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_right _ _) (min_le_left _ _)))
  · intro δ hδ hδε
    exact hs4 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_right _ _) (min_le_right _ _)))

/-! ### The four centre-`n = 8` sign changes, uniformly in the radius -/

private theorem centre8_step1_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep1' centre8 (0 - δ) * chainStep1' centre8 (0 + δ) < 0 := by
  have hP3 : psumY centre8a 3 = 0 := by
    norm_num [psumY, psumFinY, centre8a, Fin.sum_univ_succ]
  have hfac : ∀ t : ℝ, chainStep1' centre8 t
      = (t - 0) * (3 * yNBY centre8a centre8b + 3 * t * yConicY centre8a centre8b
          + t ^ 2 * psumY centre8b 3) := by
    intro t
    simp only [chainStep1', chainStep1, centre8, ChainYInputs.a, ChainYInputs.b]
    rw [psumY_cube_eq, hP3]
    ring
  refine exists_forall_signChange_of_factorization (f := chainStep1' centre8)
    (G := fun t => 3 * yNBY centre8a centre8b + 3 * t * yConicY centre8a centre8b
      + t ^ 2 * psumY centre8b 3) ?_ ?_ (Filter.Eventually.of_forall hfac)
  · fun_prop
  · norm_num [yNBY, ymoment2Y, yConicY, psumY, psumFinY, centre8a, centre8b, Fin.sum_univ_succ]

private theorem centre8_step2_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep2' centre8 0 (5 / 3 - δ) * chainStep2' centre8 0 (5 / 3 + δ) < 0 := by
  have hexp : ∀ x : ℝ, chainStep2' centre8 0 x
      = yConicY (chainP centre8 0) (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0))
        + 2 * x * yBdotY (chainP centre8 0)
            (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0))
            (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0))
        + x ^ 2 * yConicY (chainP centre8 0)
            (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)) := by
    intro x
    rw [show chainStep2' centre8 0 x = yConicY (chainP centre8 0)
        (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0)
          + x • chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)) from rfl,
      yConicY_add_smul_right]
  have hroot : yConicY (chainP centre8 0)
        (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0))
      = -yBdotY (chainP centre8 0)
          (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0))
          (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)) * (10 / 3)
        - yConicY (chainP centre8 0)
          (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)) * (25 / 9) := by
    have h := centre8_solves.2.1
    rw [show centre8roots.1 = (0 : ℝ) from rfl, show centre8roots.2.1 = (5 / 3 : ℝ) from rfl]
      at h
    rw [hexp (5 / 3)] at h
    ring_nf at h ⊢
    linarith [h]
  have hfac : ∀ x : ℝ, chainStep2' centre8 0 x
      = (x - 5 / 3) * (yConicY (chainP centre8 0)
            (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)) * x
          + 2 * yBdotY (chainP centre8 0)
            (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0))
            (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0))
          + (5 / 3) * yConicY (chainP centre8 0)
            (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0))) := by
    intro x
    rw [hexp x, hroot]
    ring
  refine exists_forall_signChange_of_factorization (f := fun x => chainStep2' centre8 0 x)
    (G := fun x => yConicY (chainP centre8 0)
          (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)) * x
        + 2 * yBdotY (chainP centre8 0)
          (chainProjN (chainP centre8 0) centre8.g (chainW1 centre8 0))
          (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0))
        + (5 / 3) * yConicY (chainP centre8 0)
          (chainProjN (chainP centre8 0) centre8.g (chainW2 centre8 0)))
    ?_ ?_ (Filter.Eventually.of_forall hfac)
  · fun_prop
  · norm_num [yConicY, ymoment2Y, yBdotY, ymoment3Y, chainP, chainW1, chainW2, chainWt,
      chainProjN, yNBY, ChainYInputs.a, ChainYInputs.b, ChainYInputs.g, ChainYInputs.w1,
      ChainYInputs.w2, centre8, centre8a, centre8b, centre8g, centre8w1, centre8w2,
      Fin.sum_univ_succ, Pi.add_apply, Pi.sub_apply, smul_eq_mul]

private theorem centre8_step4_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep4' centre8 0 (5 / 3) (-5322 / 2915) (-1 - δ) *
        chainStep4' centre8 0 (5 / 3) (-5322 / 2915) (-1 + δ) < 0 := by
  have hshift : ∀ κ : ℝ, chainP centre8 0 + κ • chainV centre8 0 (5 / 3) (-5322 / 2915)
      = (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
        + (κ + 1) • chainV centre8 0 (5 / 3) (-5322 / 2915) := by
    intro κ
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h00 : psumY (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915)) 5 = 0 := by
    have h := centre8_solves.2.2.2
    rw [show centre8roots.1 = (0 : ℝ) from rfl, show centre8roots.2.1 = (5 / 3 : ℝ) from rfl,
      show centre8roots.2.2.1 = (-5322 / 2915 : ℝ) from rfl,
      show centre8roots.2.2.2 = (-1 : ℝ) from rfl] at h
    rw [show chainStep4' centre8 0 (5 / 3) (-5322 / 2915) (-1)
        = psumY (chainP centre8 0 + (-1 : ℝ) • chainV centre8 0 (5 / 3) (-5322 / 2915)) 5
        from rfl] at h
    rw [show chainP centre8 0 + (-1 : ℝ) • chainV centre8 0 (5 / 3) (-5322 / 2915)
        = chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915) from by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring] at h
    exact h
  have hM : ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
      (chainV centre8 0 (5 / 3) (-5322 / 2915)) 4 1 ≠ 0 := by
    norm_num [ymoment2Y, chainV, chainConicPt, chainQ0, chainD, chainW1, chainW2, chainW3,
      chainWt, chainProjN, yBdotY, ymoment3Y, yNBY, chainP, ChainYInputs.a, ChainYInputs.b,
      ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2, ChainYInputs.w3, centre8, centre8a,
      centre8b, centre8g, centre8w1, centre8w2, centre8w3, Fin.sum_univ_succ, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hfac : ∀ κ : ℝ, chainStep4' centre8 0 (5 / 3) (-5322 / 2915) κ = (κ - (-1)) *
      (5 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
            (chainV centre8 0 (5 / 3) (-5322 / 2915)) 4 1
        + (κ + 1) * (10 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 3 2
          + 10 * (κ + 1) * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 2 3
          + 5 * (κ + 1) ^ 2 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 1 4
          + (κ + 1) ^ 3 * psumY (chainV centre8 0 (5 / 3) (-5322 / 2915)) 5)) := by
    intro κ
    rw [show chainStep4' centre8 0 (5 / 3) (-5322 / 2915) κ
        = psumY (chainP centre8 0 + κ • chainV centre8 0 (5 / 3) (-5322 / 2915)) 5
        from rfl, hshift κ, psumY_add_smul_five, h00]
    ring
  have hG0 : (fun κ : ℝ =>
        5 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
            (chainV centre8 0 (5 / 3) (-5322 / 2915)) 4 1
      + (κ + 1) * (10 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 3 2
          + 10 * (κ + 1) * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 2 3
          + 5 * (κ + 1) ^ 2 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 1 4
          + (κ + 1) ^ 3 * psumY (chainV centre8 0 (5 / 3) (-5322 / 2915)) 5)) (-1) ≠ 0 := by
    beta_reduce
    rw [show (-1 : ℝ) + 1 = 0 from by norm_num, zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) hM
  refine exists_forall_signChange_of_factorization
    (f := fun κ => chainStep4' centre8 0 (5 / 3) (-5322 / 2915) κ)
    (G := fun κ =>
        5 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
            (chainV centre8 0 (5 / 3) (-5322 / 2915)) 4 1
      + (κ + 1) * (10 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 3 2
          + 10 * (κ + 1) * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 2 3
          + 5 * (κ + 1) ^ 2 * ymoment2Y (chainP centre8 0 - chainV centre8 0 (5 / 3) (-5322 / 2915))
              (chainV centre8 0 (5 / 3) (-5322 / 2915)) 1 4
          + (κ + 1) ^ 3 * psumY (chainV centre8 0 (5 / 3) (-5322 / 2915)) 5))
    ?_ hG0 (Filter.Eventually.of_forall hfac)
  · fun_prop

/-! #### Step 3 at `centre8`: the cleared polynomial and its cofactor -/

private def centre8Step3Den (μ : ℝ) : ℝ :=
  yBdotY (chainP centre8 0) (chainD centre8 0 μ) (chainD centre8 0 μ)

private def centre8Step3H (μ : ℝ) : ℝ :=
  (113527613262185503744 / 2552563125 : ℝ)
    + (52581523130105335168 / 306307575 : ℝ) * μ
    + (43027571376655747904 / 183784545 : ℝ) * μ ^ 2
    + (2160068939562988256 / 15752961 : ℝ) * μ ^ 3
    + (11446541205829994000 / 330812181 : ℝ) * μ ^ 4
    + (3032083343864862320 / 992436543 : ℝ) * μ ^ 5

private theorem centre8_step3_den_ne : centre8Step3Den (-5322 / 2915) ≠ 0 := by
  have h := centre8_denom2
  rw [show centre8roots.1 = (0 : ℝ) from rfl,
    show centre8roots.2.2.1 = (-5322 / 2915 : ℝ) from rfl] at h
  exact h

private theorem centre8_step3_H_ne : centre8Step3H (-5322 / 2915) ≠ 0 := by
  norm_num [centre8Step3H]

private theorem centre8_step3_cleared (μ : ℝ) :
    chainStep3Cleared (chainP centre8 0) (chainQ0 centre8 0 (5 / 3))
        (μ • chainW1 centre8 0 + chainW3 centre8 0)
      = (μ - (-5322 / 2915)) * centre8Step3H μ := by
  norm_num [centre8Step3H, chainStep3Cleared, chainP, chainQ0, chainW1, chainW2, chainW3,
    chainWt, chainProjN, yBdotY, ymoment3Y, yNBY, ymoment2Y, ChainYInputs.a, ChainYInputs.b,
    ChainYInputs.g, ChainYInputs.w1, ChainYInputs.w2, ChainYInputs.w3, centre8, centre8a,
    centre8b, centre8g, centre8w1, centre8w2, centre8w3, Fin.sum_univ_succ, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem centre8_step3_sign :
    ∃ ε > 0, ∀ δ, 0 < δ → δ < ε →
      chainStep3' centre8 0 (5 / 3) (-5322 / 2915 - δ) *
        chainStep3' centre8 0 (5 / 3) (-5322 / 2915 + δ) < 0 := by
  have hdenc : Continuous (fun μ : ℝ => centre8Step3Den μ) := by
    simp only [centre8Step3Den, yBdotY, ymoment3Y, chainD, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    fun_prop
  have hfac : ∀ᶠ μ in nhds (-5322 / 2915),
      chainStep3' centre8 0 (5 / 3) μ
        = (μ - (-5322 / 2915)) * (centre8Step3H μ / (centre8Step3Den μ) ^ 3) := by
    have hopen : {μ : ℝ | centre8Step3Den μ ≠ 0} ∈ nhds (-5322 / 2915) :=
      hdenc.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds centre8_step3_den_ne)
    filter_upwards [hopen] with μ hμ
    have hCs : chainStep3 (chainP centre8 0) (chainQ0 centre8 0 (5 / 3)) (chainW1 centre8 0)
          (chainW3 centre8 0) μ
        = chainStep3Cleared (chainP centre8 0) (chainQ0 centre8 0 (5 / 3))
            (μ • chainW1 centre8 0 + chainW3 centre8 0) / (centre8Step3Den μ) ^ 3 := by
      rw [eq_div_iff (pow_ne_zero 3 hμ),
        chainStep3Cleared_eq' (P := chainP centre8 0) (q₀ := chainQ0 centre8 0 (5 / 3))
          (w₁ := chainW1 centre8 0) (w₃ := chainW3 centre8 0) hμ]
      simp only [centre8Step3Den, chainD]
      ring
    rw [show chainStep3' centre8 0 (5 / 3) μ
        = chainStep3 (chainP centre8 0) (chainQ0 centre8 0 (5 / 3)) (chainW1 centre8 0)
            (chainW3 centre8 0) μ from rfl, hCs, centre8_step3_cleared μ]
    ring
  refine exists_forall_signChange_of_factorization
    (f := fun μ => chainStep3' centre8 0 (5 / 3) μ)
    (G := fun μ => centre8Step3H μ / (centre8Step3Den μ) ^ 3) ?_ ?_ hfac
  · have hH : ContinuousAt (fun μ : ℝ => centre8Step3H μ) (-5322 / 2915) := by
      simp only [centre8Step3H]
      fun_prop
    exact hH.div (hdenc.continuousAt.pow 3) (pow_ne_zero 3 centre8_step3_den_ne)
  · exact div_ne_zero centre8_step3_H_ne (pow_ne_zero 3 centre8_step3_den_ne)

/-! ### Strict sign change at every small radius: the `centre8` certificate -/

/-- **Strict sign change at every sufficiently small radius, at `centre8`.** -/
theorem centre8_chain_signs :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep1' centre8 (centre8roots.1 - δ) *
          chainStep1' centre8 (centre8roots.1 + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep2' centre8 centre8roots.1 (centre8roots.2.1 - δ) *
          chainStep2' centre8 centre8roots.1 (centre8roots.2.1 + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep3' centre8 centre8roots.1 centre8roots.2.1 (centre8roots.2.2.1 - δ) *
          chainStep3' centre8 centre8roots.1 centre8roots.2.1 (centre8roots.2.2.1 + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep4' centre8 centre8roots.1 centre8roots.2.1 centre8roots.2.2.1
            (centre8roots.2.2.2 - δ) *
          chainStep4' centre8 centre8roots.1 centre8roots.2.1 centre8roots.2.2.1
            (centre8roots.2.2.2 + δ) < 0) := by
  obtain ⟨ε1, hε1, hs1⟩ := centre8_step1_sign
  obtain ⟨ε2, hε2, hs2⟩ := centre8_step2_sign
  obtain ⟨ε3, hε3, hs3⟩ := centre8_step3_sign
  obtain ⟨ε4, hε4, hs4⟩ := centre8_step4_sign
  refine ⟨min (min ε1 ε2) (min ε3 ε4), lt_min (lt_min hε1 hε2) (lt_min hε3 hε4),
    ?_, ?_, ?_, ?_⟩
  · intro δ hδ hδε
    exact hs1 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_left _ _) (min_le_left _ _)))
  · intro δ hδ hδε
    exact hs2 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_left _ _) (min_le_right _ _)))
  · intro δ hδ hδε
    exact hs3 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_right _ _) (min_le_left _ _)))
  · intro δ hδ hδε
    exact hs4 δ hδ (lt_of_lt_of_le hδε (le_trans (min_le_right _ _) (min_le_right _ _)))

end

end Pconstructible
