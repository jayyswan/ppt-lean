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

import Pptc.Algebraic.TotallyReal.YSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.TotallyReal.Chain.Steps

The four-step odd Tschirnhaus chain, solved at the certified centres.
-/

namespace Pconstructible

open Polynomial

noncomputable section

variable {n : ℕ}

/-! ### The four step functions, in y-space -/

/-- Step 1: solve `S₃(a + λ b) = 0` in `λ`. The inputs `a`, `b` are y-vectors. -/
def chainStep1 (a b : Fin n → ℝ) (lam : ℝ) : ℝ := psumY (a + lam • b) 3

/-- The projection of `w` into `N_P = {v : Σᵢ (YP i)² Yv i = 0}` along `g`. -/
def chainProjN (P g w : Fin n → ℝ) : Fin n → ℝ :=
  w - (yNBY P w / yNBY P g) • g

/-- Step 2: solve `Q_P(w̃₁ + x w̃₂) = 0` in `x`, with `w̃ⱼ` the `N_P`-projections. -/
def chainStep2 (P g w₁ w₂ : Fin n → ℝ) (x : ℝ) : ℝ :=
  yConicY P (chainProjN P g w₁ + x • chainProjN P g w₂)

/-- The second intersection of the line `Yq₀ + s·Yd` with the conic `Q_P`, given `Yq₀`
on the conic. This is the reflection of `Yq₀` in the direction `Yd`, scaled — the
standard second-intersection formula for a quadratic form. -/
def chainConicPt (P q₀ d : Fin n → ℝ) : Fin n → ℝ :=
  q₀ - (2 * yBdotY P q₀ d / yBdotY P d d) • d

/-- Step 3: solve `S₃(pt(μ)) = 0` in `μ`, along the line of `chainConicPt`'s with
direction `μ · w̃₁ + w̃₃`. This is a *rational* function of `μ`; `chainStep3Cleared` is
the polynomial version, and it is the one the degree bound applies to. -/
def chainStep3 (P q₀ w₁ w₃ : Fin n → ℝ) (mu : ℝ) : ℝ :=
  psumY (chainConicPt P q₀ (mu • w₁ + w₃)) 3

/-- The step-3 equation with the denominator `⟨P, d, d⟩³` cleared.

`chainConicPt P q₀ d` is `q₀ − 2⟨P,q₀,d⟩/⟨P,d,d⟩ · d`, so multiplying by `⟨P,d,d⟩`
gives `⟨P,d,d⟩·q₀ − 2⟨P,q₀,d⟩·d`, and cubing and summing keeps the same degree. With `d`
linear in `μ` this is a polynomial of degree `6` in `μ` — the largest degree the chain
ever reaches, and the reason `root_Pconstructible_le_six_coeffs` is the engine. -/
def chainStep3Cleared (P q₀ d : Fin n → ℝ) : ℝ :=
  ∑ i, (q₀ i * (yBdotY P d d) - 2 * yBdotY P q₀ d * d i) ^ 3

/-- Clearing the denominator is harmless away from the conic's isotropic directions. -/
theorem chainStep3Cleared_eq {P q₀ d : Fin n → ℝ} (hden : yBdotY P d d ≠ 0) :
    chainStep3Cleared P q₀ d = (yBdotY P d d) ^ 3 * psumY (chainConicPt P q₀ d) 3 := by
  -- pointwise: `B * (q0 - (2C/B) * d) = B * q0 - 2C * d`, with B = `yBdotY P d d`
  have hpt : ∀ i : Fin n, (yBdotY P d d) * (chainConicPt P q₀ d) i
      = q₀ i * (yBdotY P d d) - 2 * yBdotY P q₀ d * d i := by
    intro i
    simp only [chainConicPt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hden]
  have key : ∀ i : Fin n, (q₀ i * (yBdotY P d d) - 2 * yBdotY P q₀ d * d i) ^ 3
      = ((chainConicPt P q₀ d) i) ^ 3 * (yBdotY P d d) ^ 3 := by
    intro i
    calc (q₀ i * (yBdotY P d d) - 2 * yBdotY P q₀ d * d i) ^ 3
        = ((yBdotY P d d) * (chainConicPt P q₀ d) i) ^ 3 := by rw [hpt i]
      _ = ((chainConicPt P q₀ d) i) ^ 3 * (yBdotY P d d) ^ 3 := by ring
  have hsum : ∑ i : Fin n, (q₀ i * (yBdotY P d d) - 2 * yBdotY P q₀ d * d i) ^ 3
      = (∑ i : Fin n, ((chainConicPt P q₀ d) i) ^ 3) * (yBdotY P d d) ^ 3 := by
    calc ∑ i : Fin n, (q₀ i * (yBdotY P d d) - 2 * yBdotY P q₀ d * d i) ^ 3
        = ∑ i : Fin n, ((chainConicPt P q₀ d) i) ^ 3 * (yBdotY P d d) ^ 3 :=
          Finset.sum_congr rfl (fun i _ => key i)
      _ = (∑ i : Fin n, ((chainConicPt P q₀ d) i) ^ 3) * (yBdotY P d d) ^ 3 := by
        rw [Finset.sum_mul]
  simp only [chainStep3Cleared, psumY, psumFinY]
  rw [hsum, mul_comm]

/-- The version that relates the cleared form to `chainStep3` itself. -/
theorem chainStep3Cleared_eq' {P q₀ w₁ w₃ : Fin n → ℝ} {mu : ℝ}
    (hden : yBdotY P (mu • w₁ + w₃) (mu • w₁ + w₃) ≠ 0) :
    chainStep3Cleared P q₀ (mu • w₁ + w₃)
      = (yBdotY P (mu • w₁ + w₃) (mu • w₁ + w₃)) ^ 3
        * chainStep3 P q₀ w₁ w₃ mu := by
  -- `chainStep3 P q0 w1 w3 mu` unfolds to `psumY (chainConicPt P q0 (mu • w1 + w3)) 3`
  exact chainStep3Cleared_eq hden

/-- Step 4: solve `S₅(YP + κ v) = 0` in `κ`. -/
def chainStep4 (P v : Fin n → ℝ) (kappa : ℝ) : ℝ := psumY (P + kappa • v) 5

/-! ### The algebra of the chain

**Proof pattern used throughout.** Each of these is proved by

1. a pointwise identity `key : ∀ i, … = …`, closed by `ring`;
2. summing it with `Finset.sum_congr rfl key` (or `Finset.sum_mul` / `Finset.mul_sum`
   together with `Finset.sum_add_distrib`) to get `hsum : ∑ i, … = …`;
3. `simp only [<the y-space defs>, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]`
   on the goal, so that the `def`s become explicit `∑`s and `hsum` matches, then `rw [hsum]`.

Each expansion is one `simp only` that unfolds the pairings, pushes scalar factors inside
the sums (`Finset.mul_sum`) and merges the resulting sums (`← Finset.sum_add_distrib` /
`← Finset.sum_sub_distrib`), followed by `Finset.sum_congr rfl` with a pointwise `ring`. -/

/-- The cubic power sum along a line, in the order the chain uses. -/
theorem psumY_cube_eq (P v : Fin n → ℝ) (s : ℝ) :
    psumY (P + s • v) 3
      = psumY P 3 + 3 * s * yNBY P v + 3 * s ^ 2 * yConicY P v + s ^ 3 * psumY v 3 := by
  simp only [psumY, psumFinY, yNBY, ymoment2Y, yConicY, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `S₁` is linear, so `S₁(P + s v) = S₁ P + s S₁ v`. -/
theorem psumY_one_eq (P v : Fin n → ℝ) (s : ℝ) :
    psumY (P + s • v) 1 = psumY P 1 + s * psumY v 1 := by
  simp only [psumY, psumFinY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pointwise expansion of the conic form along `q₀ − c d`. -/
theorem yConicY_sub_smul (P q₀ d : Fin n → ℝ) (c : ℝ) :
    yConicY P (q₀ - c • d) = yConicY P q₀ - 2 * c * yBdotY P q₀ d + c ^ 2 * yBdotY P d d := by
  simp only [yConicY, ymoment2Y, yBdotY, ymoment3Y, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The second intersection lies on the conic. -/
theorem chainConicPt_on_conic {P q₀ d : Fin n → ℝ} (hden : yBdotY P d d ≠ 0)
    (hq₀ : yConicY P q₀ = 0) : yConicY P (chainConicPt P q₀ d) = 0 := by
  simp only [chainConicPt]
  rw [yConicY_sub_smul, hq₀]
  field_simp [hden]; ring

/-- `yNBY` is additive/scalable in its *second* argument only — it squares the first. -/
theorem yNBY_add_right (P u v : Fin n → ℝ) : yNBY P (u + v) = yNBY P u + yNBY P v := by
  simp only [yNBY, ymoment2Y, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem yNBY_sub_right (P u v : Fin n → ℝ) : yNBY P (u - v) = yNBY P u - yNBY P v := by
  simp only [yNBY, ymoment2Y, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem yNBY_smul_right (P u : Fin n → ℝ) (s : ℝ) : yNBY P (s • u) = s * yNBY P u := by
  simp only [yNBY, ymoment2Y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The projection lands in `N_P`. -/
theorem chainProjN_mem_N {P g w : Fin n → ℝ} (hden : yNBY P g ≠ 0) :
    yNBY P (chainProjN P g w) = 0 := by
  rw [chainProjN, yNBY_sub_right, yNBY_smul_right]
  rw [div_mul_cancel₀ (yNBY P w) hden]
  ring

/-! ### The chain, bundled -/

/-- The six starting points of the chain, as y-vectors.

A nested product rather than a structure, so that the product topology and all the
`Prod` topology instances apply to it directly — Lemma C needs `IsOpen` and `Continuous`
on this type, and this Mathlib version has no `Equiv.inducedTopology` to transport a
topology onto a structure. Use the accessors `I.a`, `I.b`, `I.g`, `I.w1`, `I.w2`,
`I.w3` rather than the raw projections. -/
abbrev ChainYInputs (n : ℕ) :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

namespace ChainYInputs

/-- The first input, the direction `b` in step 1. -/
def a {n : ℕ} (I : ChainYInputs n) : Fin n → ℝ := I.1
/-- The second input. -/
def b {n : ℕ} (I : ChainYInputs n) : Fin n → ℝ := I.2.1
/-- The projection direction. -/
def g {n : ℕ} (I : ChainYInputs n) : Fin n → ℝ := I.2.2.1
/-- The first direction in step 2. -/
def w1 {n : ℕ} (I : ChainYInputs n) : Fin n → ℝ := I.2.2.2.1
/-- The second direction in step 2. -/
def w2 {n : ℕ} (I : ChainYInputs n) : Fin n → ℝ := I.2.2.2.2.1
/-- The third direction, used in step 3. -/
def w3 {n : ℕ} (I : ChainYInputs n) : Fin n → ℝ := I.2.2.2.2.2

/-- Rebuild a `ChainYInputs` from its six fields. -/
def mk {n : ℕ} (a : Fin n → ℝ) (b : Fin n → ℝ) (g : Fin n → ℝ) (w1 w2 w3 : Fin n → ℝ) :
    ChainYInputs n := (a, b, g, w1, w2, w3)

end ChainYInputs

/-- `P = a + λ₀ b`, the centre of the conic. -/
def chainP (I : ChainYInputs n) (lam : ℝ) : Fin n → ℝ := I.a + lam • I.b

/-- `w̃ⱼ = chainProjN P g Ywⱼ`. -/
def chainWt (I : ChainYInputs n) (lam : ℝ) (j : Fin 3) : Fin n → ℝ :=
  match j with
  | 0 => chainProjN (chainP I lam) I.g I.w1
  | 1 => chainProjN (chainP I lam) I.g I.w2
  | 2 => chainProjN (chainP I lam) I.g I.w3

def chainW1 (I : ChainYInputs n) (lam : ℝ) : Fin n → ℝ := chainWt I lam 0
def chainW2 (I : ChainYInputs n) (lam : ℝ) : Fin n → ℝ := chainWt I lam 1
def chainW3 (I : ChainYInputs n) (lam : ℝ) : Fin n → ℝ := chainWt I lam 2

/-- `q₀ = w̃₁ + x₂ w̃₂`, a point of the conic. -/
def chainQ0 (I : ChainYInputs n) (lam x : ℝ) : Fin n → ℝ := chainW1 I lam + x • chainW2 I lam

/-- The direction `d(μ) = μ w̃₁ + w̃₃`. -/
def chainD (I : ChainYInputs n) (lam mu : ℝ) : Fin n → ℝ :=
  mu • chainW1 I lam + chainW3 I lam

/-- `v = pt(μ)`, the second intersection of the line `chainD I lam mu` from `q₀` with
the conic. -/
def chainV (I : ChainYInputs n) (lam x mu : ℝ) : Fin n → ℝ :=
  chainConicPt (chainP I lam) (chainQ0 I lam x) (chainD I lam mu)

/-- The output y-vector `y = P + κ₀ v`. -/
def chainY (I : ChainYInputs n) (lam x mu kappa : ℝ) : Fin n → ℝ :=
  chainP I lam + kappa • chainV I lam x mu

def chainStep1' (I : ChainYInputs n) (lam : ℝ) : ℝ := chainStep1 I.a I.b lam

def chainStep2' (I : ChainYInputs n) (lam x : ℝ) : ℝ :=
  chainStep2 (chainP I lam) I.g (chainW1 I lam) (chainW2 I lam) x

def chainStep3' (I : ChainYInputs n) (lam x mu : ℝ) : ℝ :=
  chainStep3 (chainP I lam) (chainQ0 I lam x) (chainW1 I lam) (chainW3 I lam) mu

def chainStep4' (I : ChainYInputs n) (lam x mu kappa : ℝ) : ℝ :=
  chainStep4 (chainP I lam) (chainV I lam x mu) kappa

/-- A configuration is **good at** `(λ, x, μ, κ)` if all four steps vanish, the two
denominators are nonzero, and the output has pairwise distinct entries. -/
def ChainGood (I : ChainYInputs n) (lam x mu kappa : ℝ) : Prop :=
  chainStep1' I lam = 0 ∧ chainStep2' I lam x = 0 ∧ chainStep3' I lam x mu = 0 ∧
    chainStep4' I lam x mu kappa = 0 ∧ yNBY (chainP I lam) I.g ≠ 0 ∧
    yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu) ≠ 0 ∧
    Function.Injective (chainY I lam x mu kappa)

/-! ### Lemma C: chain openness (PLAN §2.5)



The statement below is "Lemma C" of the plan, instantiated at the four concrete step

functions. Working backwards through the chain: the endpoint values of step `k` are

continuous and of opposite signs at the centre, so their signs survive on a neighbourhood

of `(I₀, x*₁, …, x*_{k−1})`; shrinking the earlier radii and the neighbourhood puts

everything inside those neighbourhoods, and then the IVT applies forwards.



The only wrinkle is that `chainStep2'` and `chainStep3'` are not defined everywhere —

`chainProjN` and `chainConicPt` divide. Restrict to the open set where both

denominators are nonzero, which contains the centre, and everything below is ordinary

continuity plus `intermediate_value_Icc`. -/

/- #### The compactness lemmas that Lemma C needs

The sign conditions of step `k` are asserted *uniformly* over the box of the earlier step

parameters, so what has to be shown is that they hold *simultaneously* for a whole

neighbourhood of the centre configuration — and for that one needs compactness, in the two

places below. `exists_tube_prod` is the classical tube lemma; it is what turns "for every

earlier parameter" into "uniformly in the earlier parameters". -/

/-! ### Continuity of the four step functions in their own step variable

Lemma C is applied one step at a time. Once the input `I` and the *earlier* parameters are
fixed, each step function is a one-dimensional rational function of its own parameter, and
the only thing an `intermediate_value_Icc` needs is the continuity proved below. Continuity
in `I` is a separate matter: it is needed only to move *sign conditions* from `I₀` to a
neighbouring input, never to produce a root.

The non-degeneracy conditions are the obvious ones: step 2 divides by `yNBY P g` and step 3
by `yBdotY P d d`, so their statements carry them; steps 1 and 4 divide by nothing. In each
case the denominator does not involve the step's own variable, so the condition is one on
the *earlier* parameters alone. -/

/-- Step 1 is a cubic in `λ`; `chainStep1` has no denominator. -/
theorem continuous_chainStep1' (I : ChainYInputs n) : Continuous (chainStep1' I) := by
  unfold chainStep1' chainStep1
  simp only [psumY, psumFinY, Pi.add_apply, Pi.smul_apply]
  fun_prop

/-- Step 2 is a quadratic in `x` with constant coefficients, so it is continuous for every
`I` and every `lam` — the `chainProjN` division sits inside `chainW1`/`chainW2`, which do not
depend on `x`. The `yNBY P g ≠ 0` hypothesis is therefore not needed here (it is kept as the
usable form, and it *is* needed by `exists_chain_roots_at_centre` itself, because the
`lam`-root it produces is what step 3 then divides by). -/
theorem continuous_chainStep2' (I : ChainYInputs n) (lam : ℝ)
    (_hden : yNBY (chainP I lam) I.g ≠ 0) :
    Continuous fun x => chainStep2' I lam x := by
  unfold chainStep2' chainStep2
  simp only [yConicY, ymoment2Y, Pi.add_apply, Pi.smul_apply]
  fun_prop

/-- Step 3 is rational in `μ` with the single denominator `yBdotY P d d`, so it is continuous
on every set on which that denominator does not vanish. -/
theorem continuousOn_chainStep3' (I : ChainYInputs n) (lam x : ℝ) {S : Set ℝ}
    (hS : ∀ mu ∈ S, yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu) ≠ 0) :
    ContinuousOn (fun mu => chainStep3' I lam x mu) S := by
  -- the direction `d(μ)` is affine in `μ`, so the two pairings with it are continuous
  have hd : Continuous fun mu : ℝ => mu • chainW1 I lam + chainW3 I lam := by fun_prop
  have hnum : Continuous fun mu : ℝ =>
      2 * yBdotY (chainP I lam) (chainQ0 I lam x) (mu • chainW1 I lam + chainW3 I lam) := by
    unfold yBdotY ymoment3Y
    simp only [Pi.smul_apply, Pi.add_apply]
    fun_prop
  have hden : Continuous fun mu : ℝ =>
      yBdotY (chainP I lam) (mu • chainW1 I lam + chainW3 I lam)
        (mu • chainW1 I lam + chainW3 I lam) := by
    unfold yBdotY ymoment3Y
    simp only [Pi.smul_apply, Pi.add_apply]
    fun_prop
  -- one division, at the only place the step is not regular
  have hstep : ContinuousOn (fun mu : ℝ =>
      (2 * yBdotY (chainP I lam) (chainQ0 I lam x) (mu • chainW1 I lam + chainW3 I lam)) /
        yBdotY (chainP I lam) (mu • chainW1 I lam + chainW3 I lam)
          (mu • chainW1 I lam + chainW3 I lam)) S :=
    hnum.continuousOn.div hden.continuousOn hS
  have hpt : ContinuousOn (fun mu : ℝ =>
      chainQ0 I lam x - ((2 * yBdotY (chainP I lam) (chainQ0 I lam x)
        (mu • chainW1 I lam + chainW3 I lam)) /
        yBdotY (chainP I lam) (mu • chainW1 I lam + chainW3 I lam)
          (mu • chainW1 I lam + chainW3 I lam)) • (mu • chainW1 I lam + chainW3 I lam)) S :=
    continuousOn_const.sub (hstep.smul hd.continuousOn)
  -- `chainConicPt` is that point, and `psumY · 3` is continuous in the point
  have hc : Continuous (fun v : Fin n → ℝ => psumY v 3) := by
    unfold psumY psumFinY
    fun_prop
  exact hc.comp_continuousOn hpt

/-- Step 4 is a quintic in `κ`; `chainStep4` has no denominator. -/
theorem continuous_chainStep4' (I : ChainYInputs n) (lam x mu : ℝ) :
    Continuous fun kappa => chainStep4' I lam x mu kappa := by
  unfold chainStep4' chainStep4
  simp only [psumY, psumFinY, Pi.add_apply, Pi.smul_apply]
  fun_prop

/-! ### The part of Lemma C that *is* provable: a solution at the centre

Everything below is the `I₀`-half of `exists_chain_roots`: the four one-dimensional
`intermediate_value_Icc` applications that produce the four roots at the centre
configuration. The input direction, on which the rest of Lemma C depends, is where the
statement above fails. -/

/-- **A strict sign change at the two endpoints of an interval produces a root in its
interior.** Immediate from the open-interval intermediate value theorem: the endpoint values
are strictly opposite, so `0` lies in the open interval between them. -/
theorem exists_zero_of_sign_change_on {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hs : f a * f b < 0) :
    ∃ t ∈ Set.Ioo a b, f t = 0 := by
  rcases mul_neg_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hab hf ⟨h2, h1⟩
  · exact intermediate_value_Ioo hab hf ⟨h1, h2⟩

/-- **A solution of the four chain equations at the centre, in the four open boxes** — the
`I₀`-half of `exists_chain_roots`, and the whole of it once the sign conditions are known to
hold near `I₀`. The two extra hypotheses `hpole2`, `hpole3` are exactly the non-degeneracy
conditions of the WARNING above: without them the step-`μ` interval may contain a pole of
`yBdotY P d d`, and a strict sign change at its two endpoints then yields no root. -/
theorem exists_chain_roots_at_centre (I₀ : ChainYInputs n)
    (c₁ c₂ c₃ c₄ eps₁ eps₂ eps₃ eps₄ : ℝ)
    (heps : 0 < eps₁ ∧ 0 < eps₂ ∧ 0 < eps₃ ∧ 0 < eps₄)
    (h1 : chainStep1' I₀ (c₁ - eps₁) * chainStep1' I₀ (c₁ + eps₁) < 0)
    (h2 : ∀ lam : ℝ, |lam - c₁| < eps₁ →
        chainStep2' I₀ lam (c₂ - eps₂) * chainStep2' I₀ lam (c₂ + eps₂) < 0)
    (h3 : ∀ lam x : ℝ, |lam - c₁| < eps₁ → |x - c₂| < eps₂ →
        chainStep3' I₀ lam x (c₃ - eps₃) * chainStep3' I₀ lam x (c₃ + eps₃) < 0)
    (h4 : ∀ lam x mu : ℝ, |lam - c₁| < eps₁ → |x - c₂| < eps₂ → |mu - c₃| < eps₃ →
        chainStep4' I₀ lam x mu (c₄ - eps₄) * chainStep4' I₀ lam x mu (c₄ + eps₄) < 0)
    (hpole2 : ∀ lam : ℝ, |lam - c₁| ≤ eps₁ → yNBY (chainP I₀ lam) I₀.g ≠ 0)
    (hpole3 : ∀ lam x mu : ℝ, |lam - c₁| ≤ eps₁ → |x - c₂| ≤ eps₂ → |mu - c₃| ≤ eps₃ →
        yBdotY (chainP I₀ lam) (chainD I₀ lam mu) (chainD I₀ lam mu) ≠ 0) :
    ∃ lam x mu kappa : ℝ,
      |lam - c₁| < eps₁ ∧ |x - c₂| < eps₂ ∧ |mu - c₃| < eps₃ ∧ |kappa - c₄| < eps₄ ∧
      chainStep1' I₀ lam = 0 ∧ chainStep2' I₀ lam x = 0 ∧ chainStep3' I₀ lam x mu = 0 ∧
      chainStep4' I₀ lam x mu kappa = 0 := by
  -- step 1: `chainStep1` has no denominator
  obtain ⟨lam, hlam, hstep1⟩ :=
    exists_zero_of_sign_change_on (a := c₁ - eps₁) (b := c₁ + eps₁) (by linarith [heps.1])
      (continuous_chainStep1' I₀).continuousOn h1
  have hlam' : |lam - c₁| < eps₁ := by
    rw [abs_lt]; constructor <;> linarith [hlam.1, hlam.2]
  -- step 2: the only non-degeneracy needed is `hpole2`, and `h2` then applies
  obtain ⟨x, hx, hstep2⟩ :=
    exists_zero_of_sign_change_on (a := c₂ - eps₂) (b := c₂ + eps₂) (by linarith [heps.2.1])
      (continuous_chainStep2' I₀ lam (hpole2 lam hlam'.le)).continuousOn (h2 lam hlam')
  have hx' : |x - c₂| < eps₂ := by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  -- step 3: `hpole3` is needed on the whole closed interval, hence the `ContinuousOn`
  have hS : ∀ mu ∈ Set.Icc (c₃ - eps₃) (c₃ + eps₃),
      yBdotY (chainP I₀ lam) (chainD I₀ lam mu) (chainD I₀ lam mu) ≠ 0 := by
    intro mu hmu
    apply hpole3 lam x mu
    · exact hlam'.le
    · exact hx'.le
    · rw [abs_le]; obtain ⟨hm1, hm2⟩ := Set.mem_Icc.mp hmu
      exact ⟨by linarith, by linarith⟩
  obtain ⟨mu, hmu, hstep3⟩ :=
    exists_zero_of_sign_change_on (a := c₃ - eps₃) (b := c₃ + eps₃) (by linarith [heps.2.2.1])
      (continuousOn_chainStep3' I₀ lam x hS) (h3 lam x hlam' hx')
  have hmu' : |mu - c₃| < eps₃ := by
    rw [abs_lt]; constructor <;> linarith [hmu.1, hmu.2]
  -- step 4: `chainStep4` has no denominator
  obtain ⟨kappa, hkappa, hstep4⟩ :=
    exists_zero_of_sign_change_on (a := c₄ - eps₄) (b := c₄ + eps₄) (by linarith [heps.2.2.2])
      (continuous_chainStep4' I₀ lam x mu).continuousOn (h4 lam x mu hlam' hx' hmu')
  have hkappa' : |kappa - c₄| < eps₄ := by
    rw [abs_lt]; constructor <;> linarith [hkappa.1, hkappa.2]
  exact ⟨lam, x, mu, kappa, hlam', hx', hmu', hkappa', hstep1, hstep2, hstep3, hstep4⟩

end

end Pconstructible
