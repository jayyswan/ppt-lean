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

import Pptc.Algebraic.TotallyReal.Chain.Continuity
import Pptc.Algebraic.TotallyReal.Chain.SignChanges
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.TotallyReal.Chain.Inputs

The open sets of good inputs, and the chain lifted to `b`-vectors.
-/

namespace Pconstructible

open Polynomial

noncomputable section

variable {n : ℕ}

/-! ### The open sets of good inputs -/







/-! #### What the chain's data gives about the output's power sums

`ChainGood` is the four step equations, the two non-degeneracy conditions and injectivity of
the output. Two of the three power-sum conclusions of `exists_open_good7` are consequences
of that data, and are recorded below as proved lemmas:

* the **fifth** power sum *is* step 4, definitionally (`chainStep4'_psumY_eq`);
* the **third** power sum follows from steps 1 and 3, the conic condition of step 2 and the
  two denominators (`chainY_psumY_cube_eq`) — the content of `psumY_13_line` with its two
  `psumY … 1` hypotheses dropped.

The **first** power sum is a fifth equation and is *not* implied: `chainY_psumY_one_eq'`
identifies it as `S₁(P) + κ S₁(v)`, and `chainY_psumY_one_eq` gives the criterion under
which it does vanish. -/

/-- Step 4 *is* the vanishing of the fifth power sum of the output: `chainStep4'` unfolds to
`psumY (chainP I lam + kappa • chainV I lam x mu) 5`, which is
`psumY (chainY I lam x mu kappa) 5`. -/
theorem chainStep4'_psumY_eq (I : ChainYInputs n) (lam x mu kappa : ℝ) :
    chainStep4' I lam x mu kappa = psumY (chainY I lam x mu kappa) 5 := rfl

/-- The first power sum of the output, as a linear functional of the two vectors entering
the last step. This identity is what shows the `psumY … 1 = 0` conclusion of
`exists_open_good7` is an *extra* equation, not a consequence of `ChainGood`. -/
theorem chainY_psumY_one_eq' (I : ChainYInputs n) (lam x mu kappa : ℝ) :
    psumY (chainY I lam x mu kappa) 1
      = psumY (chainP I lam) 1 + kappa * psumY (chainV I lam x mu) 1 := by
  have h := psumY_one_eq (chainP I lam) (chainV I lam x mu) kappa
  simpa only [chainY] using h

/-- `psumY (P − s • v) 1 = S₁ P − s · S₁ v`, the `sub` counterpart of `psumY_one_eq`. -/
theorem psumY_sub_smul_eq (P v : Fin n → ℝ) (s : ℝ) :
    psumY (P - s • v) 1 = psumY P 1 - s * psumY v 1 := by
  have h := psumY_one_eq P v (-s)
  have key : P - s • v = P + (-s) • v := by
    rw [sub_eq_add_neg, neg_smul]
  rw [key, psumY_one_eq]
  ring

/-- **`S₁` is preserved by the whole chain** when it vanishes on all six inputs.

This is the missing hypothesis of `exists_open_good7`; see the `WARNING` there. It holds at
both centres, and it is what turns `S₁ y = 0` into an identity of the chain rather than a
fifth equation in the four unknowns `lam`, `x`, `mu`, `kappa`. -/
theorem chainY_psumY_one_eq {I : ChainYInputs n} {lam x mu kappa : ℝ}
    (ha : psumY I.a 1 = 0) (hb : psumY I.b 1 = 0) (hg : psumY I.g 1 = 0)
    (hw1 : psumY I.w1 1 = 0) (hw2 : psumY I.w2 1 = 0) (hw3 : psumY I.w3 1 = 0) :
    psumY (chainY I lam x mu kappa) 1 = 0 := by
  have hP : psumY (chainP I lam) 1 = 0 := by
    have key : chainP I lam = I.a + lam • I.b := rfl
    rw [key, psumY_one_eq, ha, hb]
    ring
  -- every `N_P`-projection of an input direction still has vanishing first power sum
  have hproj : ∀ w : Fin n → ℝ, psumY w 1 = 0 →
      psumY (chainProjN (chainP I lam) I.g w) 1 = 0 := by
    intro w hw
    have key : chainProjN (chainP I lam) I.g w
        = w - (yNBY (chainP I lam) w / yNBY (chainP I lam) I.g) • I.g := rfl
    rw [key, psumY_sub_smul_eq, hw, hg]
    ring
  have hW1 : psumY (chainW1 I lam) 1 = 0 := by
    have key : chainW1 I lam = chainProjN (chainP I lam) I.g I.w1 := rfl
    rw [key]
    exact hproj I.w1 hw1
  have hW2 : psumY (chainW2 I lam) 1 = 0 := by
    have key : chainW2 I lam = chainProjN (chainP I lam) I.g I.w2 := rfl
    rw [key]
    exact hproj I.w2 hw2
  have hW3 : psumY (chainW3 I lam) 1 = 0 := by
    have key : chainW3 I lam = chainProjN (chainP I lam) I.g I.w3 := rfl
    rw [key]
    exact hproj I.w3 hw3
  have hq0 : psumY (chainQ0 I lam x) 1 = 0 := by
    have key : chainQ0 I lam x = chainW1 I lam + x • chainW2 I lam := rfl
    rw [key, psumY_one_eq, hW1, hW2]
    ring
  have hd : psumY (chainD I lam mu) 1 = 0 := by
    have key : chainD I lam mu = mu • chainW1 I lam + chainW3 I lam := rfl
    rw [key, add_comm, psumY_one_eq, hW1, hW3]
    ring
  have hv : psumY (chainV I lam x mu) 1 = 0 := by
    have key : chainV I lam x mu = chainQ0 I lam x
        - (2 * yBdotY (chainP I lam) (chainQ0 I lam x) (chainD I lam mu)
          / yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu)) • chainD I lam mu := rfl
    rw [key, psumY_sub_smul_eq, hq0, hd]
    ring
  have h := chainY_psumY_one_eq' I lam x mu kappa
  rw [h, hP, hv]
  ring

/-- `chainProjN` is idempotent on the hyperplane `N_P`: a point of `N_P` is its own
projection. This is what reconciles `chainStep2'`, which projects `chainW1`/`chainW2` a
*second* time, with `chainQ0`, which uses the projected directions directly. -/
theorem chainProjN_of_mem_N {P g w : Fin n → ℝ} (hw : yNBY P w = 0) :
    chainProjN P g w = w := by
  have key : chainProjN P g w = w - (yNBY P w / yNBY P g) • g := rfl
  rw [key]
  ext i
  simp [hw]

/-- **The third power sum of the output is a consequence of the chain's data.**

`h1` is step 1, `h3` is step 3, `h2` read as "the conic point is on the conic", and
`hNv`/`hQv` are the two facts about the direction `v` that `psumY_cube_eq` needs. So this is
`psumY_13_line` with its two `psumY … 1` hypotheses dropped. -/
theorem chainY_psumY_cube_eq {I : ChainYInputs n} {lam x mu kappa : ℝ}
    (h1 : chainStep1' I lam = 0) (h2 : chainStep2' I lam x = 0)
    (h3 : chainStep3' I lam x mu = 0) (hden1 : yNBY (chainP I lam) I.g ≠ 0)
    (hden2 : yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu) ≠ 0) :
    psumY (chainY I lam x mu kappa) 3 = 0 := by
  have hP3 : psumY (chainP I lam) 3 = 0 := h1
  have hN1 : yNBY (chainP I lam) (chainW1 I lam) = 0 := chainProjN_mem_N hden1
  have hN2 : yNBY (chainP I lam) (chainW2 I lam) = 0 := chainProjN_mem_N hden1
  have hN3 : yNBY (chainP I lam) (chainW3 I lam) = 0 := chainProjN_mem_N hden1
  have hNq0 : yNBY (chainP I lam) (chainQ0 I lam x) = 0 := by
    have h := yNBY_add_right (chainP I lam) (chainW1 I lam) (x • chainW2 I lam)
    have h' := yNBY_smul_right (chainP I lam) (chainW2 I lam) x
    have key : chainQ0 I lam x = chainW1 I lam + x • chainW2 I lam := rfl
    rw [key, h, hN1, h', hN2]
    ring
  have hNd : yNBY (chainP I lam) (chainD I lam mu) = 0 := by
    have h := yNBY_add_right (chainP I lam) (mu • chainW1 I lam) (chainW3 I lam)
    have h' := yNBY_smul_right (chainP I lam) (chainW1 I lam) mu
    have key : chainD I lam mu = mu • chainW1 I lam + chainW3 I lam := rfl
    rw [key, h, h', hN1, hN3]
    ring
  have hQ0 : yConicY (chainP I lam) (chainQ0 I lam x) = 0 := by
    have key0 : chainQ0 I lam x = chainW1 I lam + x • chainW2 I lam := rfl
    have key1 : chainProjN (chainP I lam) I.g (chainW1 I lam) = chainW1 I lam :=
      chainProjN_of_mem_N hN1
    have key2 : chainProjN (chainP I lam) I.g (chainW2 I lam) = chainW2 I lam :=
      chainProjN_of_mem_N hN2
    have key3 : chainStep2' I lam x = yConicY (chainP I lam)
        (chainProjN (chainP I lam) I.g (chainW1 I lam)
          + x • chainProjN (chainP I lam) I.g (chainW2 I lam)) := rfl
    rw [key3, key1, key2] at h2
    rw [key0]
    exact h2
  have hNv : yNBY (chainP I lam) (chainV I lam x mu) = 0 := by
    have key : chainV I lam x mu = chainQ0 I lam x
        - (2 * yBdotY (chainP I lam) (chainQ0 I lam x) (chainD I lam mu)
          / yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu)) • chainD I lam mu := rfl
    have h := yNBY_sub_right (chainP I lam) (chainQ0 I lam x)
      ((2 * yBdotY (chainP I lam) (chainQ0 I lam x) (chainD I lam mu)
        / yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu)) • chainD I lam mu)
    have h' := yNBY_smul_right (chainP I lam) (chainD I lam mu)
      (2 * yBdotY (chainP I lam) (chainQ0 I lam x) (chainD I lam mu)
        / yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu))
    rw [key, h, hNq0, h', hNd]
    ring
  have hQv : yConicY (chainP I lam) (chainV I lam x mu) = 0 := by
    have key : chainV I lam x mu = chainConicPt (chainP I lam) (chainQ0 I lam x)
        (chainD I lam mu) := rfl
    rw [key]
    exact chainConicPt_on_conic hden2 hQ0
  have hv3 : psumY (chainV I lam x mu) 3 = 0 := by
    have key : chainStep3' I lam x mu = psumY (chainV I lam x mu) 3 := rfl
    rw [key] at h3
    exact h3
  have hlin : psumY (chainP I lam + kappa • chainV I lam x mu) 3 = 0 := by
    rw [psumY_cube_eq, hP3, hNv, hQv, hv3]
    ring
  simpa only [chainY] using hlin

/-! #### The `S₁` input conditions

`S₁(y) = ∑ᵢ yᵢ` is a *fifth* equation in the four step unknowns, and
`chainY_psumY_one_eq` discharges it from six conditions on the six input directions. Both
centres satisfy all six **exactly** (`centre7_s1`, `centre8_s1`), so PLAN §2.4's standing
assumption "its inputs are six vectors `a, b, g, w₁, w₂, w₃ ∈ V`" is available for them.

The conditions are **closed**, not open, in the input variables: they are therefore imposed
on the lifted P-constructible input by `exists_PC_inputs_s1`, not on an open set. -/

/-- All six input directions of `centre7` have vanishing first power sum. -/
theorem centre7_s1 :
    psumY centre7a 1 = 0 ∧ psumY centre7b 1 = 0 ∧ psumY centre7g 1 = 0 ∧
      psumY centre7w1 1 = 0 ∧ psumY centre7w2 1 = 0 ∧ psumY centre7w3 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [psumY, psumFinY, centre7a, centre7b, centre7g, centre7w1, centre7w2, centre7w3,
      Fin.sum_univ_succ]

/-- All six input directions of `centre8` have vanishing first power sum. -/
theorem centre8_s1 :
    psumY centre8a 1 = 0 ∧ psumY centre8b 1 = 0 ∧ psumY centre8g 1 = 0 ∧
      psumY centre8w1 1 = 0 ∧ psumY centre8w2 1 = 0 ∧ psumY centre8w3 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [psumY, psumFinY, centre8a, centre8b, centre8g, centre8w1, centre8w2, centre8w3,
      Fin.sum_univ_succ]

/-! #### The `hpole1` condition at the two rational centres

`hpole1` holds at every radius: the step-2 denominator is a quadratic in `lam` with negative
discriminant and positive leading coefficient, hence strictly positive for every `lam ∈ ℝ`,
and in particular nonzero on the closed box of any radius whatsoever. This promotes
`centre7_denom1`/`centre8_denom1` from "at the centre" to "everywhere". -/

/-- The Vandermonde product `∏_{i < j} (vᵢ - vⱼ)²`, which is nonzero exactly when `v` is
injective and is continuous in `v`. -/
private def vandermonde {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Finset.prod (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
    (fun p => (v p.1 - v p.2) ^ 2)

private lemma vandermonde_ne_zero_iff {n : ℕ} {v : Fin n → ℝ} :
    vandermonde v ≠ 0 ↔ Function.Injective v := by
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
        simp [hlt]
      have hz : (v i - v j) ^ 2 = 0 := by rw [hij, sub_self, zero_pow (by norm_num)]
      exact h (Finset.prod_eq_zero hmem hz)
    · have hmem : (j, i) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
        simp [hlt]
      have hz : (v j - v i) ^ 2 = 0 := by rw [hij, sub_self, zero_pow (by norm_num)]
      exact h (Finset.prod_eq_zero hmem hz)
  · intro h
    rw [vandermonde, Finset.prod_ne_zero_iff]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact pow_ne_zero 2 (sub_ne_zero.mpr fun heq => absurd (h heq) (ne_of_lt hp))

private lemma continuous_vandermonde {n : ℕ} :
    Continuous (vandermonde : (Fin n → ℝ) → ℝ) := by
  unfold vandermonde
  refine continuous_finsetProd _ fun p _ => ?_
  exact ((continuous_apply p.1).sub (continuous_apply p.2)).pow 2

/-- **The generic corrected openness lemma.** At a centre where the four step functions have
the sign changes `hs`, the two denominators are nonzero (`hden1`, `hden2`) and the chain
output is injective (`hinj`), an open neighbourhood of the centre consists of good
configurations, with each step function nonzero somewhere. The proof pins the roots to a
small box using `exists_chain_roots_local`, then evaluates the whole configuration map on a
ball around the centre, where continuity gives both injectivity (via `vandermonde`) and the
four nonvanishing statements. -/
private theorem exists_open_good_of_centre
    {n : ℕ} (I₀ : ChainYInputs n) (c₁ c₂ c₃ c₄ : ℝ)
    (hs : ∃ ε : ℝ, 0 < ε ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep1' I₀ (c₁ - δ) * chainStep1' I₀ (c₁ + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep2' I₀ c₁ (c₂ - δ) * chainStep2' I₀ c₁ (c₂ + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep3' I₀ c₁ c₂ (c₃ - δ) * chainStep3' I₀ c₁ c₂ (c₃ + δ) < 0) ∧
      (∀ δ, 0 < δ → δ < ε →
        chainStep4' I₀ c₁ c₂ c₃ (c₄ - δ) * chainStep4' I₀ c₁ c₂ c₃ (c₄ + δ) < 0))
    (hden1 : yNBY (chainP I₀ c₁) I₀.g ≠ 0)
    (hden2 : yBdotY (chainP I₀ c₁) (chainD I₀ c₁ c₃) (chainD I₀ c₁ c₃) ≠ 0)
    (hinj : Function.Injective (chainY I₀ c₁ c₂ c₃ c₄)) :
    ∃ U : Set (ChainYInputs n), IsOpen U ∧ I₀ ∈ U ∧
      ∀ I ∈ U, ∃ lam x mu kappa : ℝ, ChainGood I lam x mu kappa ∧
        (∃ t : ℝ, chainStep1' I t ≠ 0) ∧
        (∃ t : ℝ, chainStep2' I lam t ≠ 0) ∧
        (∃ t : ℝ, chainStep3Cleared (chainP I lam) (chainQ0 I lam x)
            (t • chainW1 I lam + chainW3 I lam) ≠ 0) ∧
        (∃ t : ℝ, chainStep4' I lam x mu t ≠ 0) := by
  obtain ⟨ε₀, hε₀, hs1, hs2, hs3, hs4⟩ := hs
  -- a radius on which the step-3 denominator is nonzero near `(c₁, c₃)`
  have hden2cont : ContinuousAt (fun y : ℝ × ℝ =>
      yBdotY (chainP I₀ y.1) (chainD I₀ y.1 y.2) (chainD I₀ y.1 y.2)) (c₁, c₃) := by
    exact (continuousAt_den2 I₀ c₁ c₃ hden1).comp
      (x := (c₁, c₃)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨ρ₂, hρ₂pos, hρ₂⟩ := Metric.mem_nhds_iff.mp
    (hden2cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hden2))
  -- the fixed one-sided witness offset
  set δ : ℝ := min ε₀ ρ₂ / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact div_pos (lt_min hε₀ hρ₂pos) (by norm_num)
  have hδε : δ < ε₀ := by
    rw [hδdef]; have h := min_le_left ε₀ ρ₂; linarith
  have hδρ : δ < ρ₂ := by
    rw [hδdef]; have h := min_le_right ε₀ ρ₂; linarith
  let P₀ : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) := (I₀, (c₁, (c₂, (c₃, c₄))))
  -- continuity of the five functions at the centre
  have hI : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) => p.1) P₀ := by fun_prop
  have hl : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) => p.2.1) P₀ := by fun_prop
  have hx : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) => p.2.2.1) P₀ := by
    fun_prop
  have hm : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) => p.2.2.2.1) P₀ := by
    fun_prop
  have hk : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) => p.2.2.2.2) P₀ := by
    fun_prop
  have hP := contAt_chainP hI hl
  have hV := contAt_chainConicPt hP (contAt_chainQ0 hI hl hx hden1)
    (contAt_chainD hI hl hm hden1) hden2
  have hcont1 : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) =>
      chainStep1' p.1 (c₁ - δ)) P₀ := by
    simp only [chainStep1', chainStep1, psumY, psumFinY, ChainYInputs.a, ChainYInputs.b,
      Pi.add_apply, Pi.smul_apply]
    fun_prop
  have hcont2 : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) =>
      chainStep2' p.1 p.2.1 (c₂ - δ)) P₀ := by
    have hg := contAt_inputG hI
    have h1 := contAt_chainProjN hP hg (contAt_chainW1 hI hl hden1) hden1
    have h2 := contAt_chainProjN hP hg (contAt_chainW2 hI hl hden1) hden1
    exact contAt_ymoment2Y hP (h1.add ((continuousAt_const (y := c₂ - δ)).smul h2)) 1 2
  have hcont3 : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) =>
      chainStep3Cleared (chainP p.1 p.2.1) (chainQ0 p.1 p.2.1 p.2.2.1)
        ((c₃ - δ) • chainW1 p.1 p.2.1 + chainW3 p.1 p.2.1)) P₀ := by
    exact contAt_chainStep3Cleared hP (contAt_chainQ0 hI hl hx hden1)
      (contAt_chainD (mu := fun _ => c₃ - δ) hI hl continuousAt_const hden1)
  have hcont4 : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) =>
      chainStep4' p.1 p.2.1 p.2.2.1 p.2.2.2.1 (c₄ - δ)) P₀ := by
    exact contAt_psumY (hP.add ((continuousAt_const (y := c₄ - δ)).smul hV)) 5
  have hcontY : ContinuousAt (fun p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) =>
      chainY p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) P₀ := by
    exact hP.add (hk.smul hV)
  -- the values at the centre
  have h1₀ : chainStep1' P₀.1 (c₁ - δ) ≠ 0 :=
    left_ne_zero_of_mul (ne_of_lt (hs1 δ hδpos hδε))
  have h2₀ : chainStep2' P₀.1 P₀.2.1 (c₂ - δ) ≠ 0 :=
    left_ne_zero_of_mul (ne_of_lt (hs2 δ hδpos hδε))
  have h4₀ : chainStep4' P₀.1 P₀.2.1 P₀.2.2.1 P₀.2.2.2.1 (c₄ - δ) ≠ 0 :=
    left_ne_zero_of_mul (ne_of_lt (hs4 δ hδpos hδε))
  have h3raw₀ : chainStep3' P₀.1 P₀.2.1 P₀.2.2.1 (c₃ - δ) ≠ 0 :=
    left_ne_zero_of_mul (ne_of_lt (hs3 δ hδpos hδε))
  have hden2δ : yBdotY (chainP I₀ c₁) (chainD I₀ c₁ (c₃ - δ))
      (chainD I₀ c₁ (c₃ - δ)) ≠ 0 := by
    have hmem : (c₁, c₃ - δ) ∈ Metric.ball (c₁, c₃) ρ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |c₁ - c₁| = 0 := by rw [sub_self, abs_zero]
      have h2 : |(c₃ - δ) - c₃| = δ := by
        rw [show c₃ - δ - c₃ = -δ by ring, abs_neg, abs_of_pos hδpos]
      rw [h1, h2]
      exact max_lt hρ₂pos hδρ
    have hmem' := hρ₂ hmem
    simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using hmem'
  have h3₀ : chainStep3Cleared (chainP I₀ c₁) (chainQ0 I₀ c₁ c₂)
      ((c₃ - δ) • chainW1 I₀ c₁ + chainW3 I₀ c₁) ≠ 0 := by
    have hden' : yBdotY (chainP I₀ c₁)
        ((c₃ - δ) • chainW1 I₀ c₁ + chainW3 I₀ c₁)
        ((c₃ - δ) • chainW1 I₀ c₁ + chainW3 I₀ c₁) ≠ 0 := by
      simpa only [chainD] using hden2δ
    rw [chainStep3Cleared_eq' hden']
    exact mul_ne_zero (pow_ne_zero 3 hden')
      (by simpa only [chainStep3'] using h3raw₀)
  have hV0 : vandermonde (chainY P₀.1 P₀.2.1 P₀.2.2.1 P₀.2.2.2.1 P₀.2.2.2.2) ≠ 0 :=
    vandermonde_ne_zero_iff.mpr hinj
  -- the corresponding neighbourhoods of the centre
  have hV1 : {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
      chainStep1' p.1 (c₁ - δ) ≠ 0} ∈ nhds P₀ :=
    hcont1.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h1₀)
  have hV2 : {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
      chainStep2' p.1 p.2.1 (c₂ - δ) ≠ 0} ∈ nhds P₀ :=
    hcont2.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h2₀)
  have hV3 : {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
      chainStep3Cleared (chainP p.1 p.2.1) (chainQ0 p.1 p.2.1 p.2.2.1)
        ((c₃ - δ) • chainW1 p.1 p.2.1 + chainW3 p.1 p.2.1) ≠ 0} ∈ nhds P₀ :=
    hcont3.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using h3₀))
  have hV4 : {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
      chainStep4' p.1 p.2.1 p.2.2.1 p.2.2.2.1 (c₄ - δ) ≠ 0} ∈ nhds P₀ :=
    hcont4.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h4₀)
  have hVinj : {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
      vandermonde (chainY p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ≠ 0} ∈ nhds P₀ :=
    (continuous_vandermonde.continuousAt.comp' hcontY).preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hV0)
  have hVall : ({p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
        chainStep1' p.1 (c₁ - δ) ≠ 0} ∩
      {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
        chainStep2' p.1 p.2.1 (c₂ - δ) ≠ 0} ∩
      {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
        chainStep3Cleared (chainP p.1 p.2.1) (chainQ0 p.1 p.2.1 p.2.2.1)
          ((c₃ - δ) • chainW1 p.1 p.2.1 + chainW3 p.1 p.2.1) ≠ 0} ∩
      {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
        chainStep4' p.1 p.2.1 p.2.2.1 p.2.2.2.1 (c₄ - δ) ≠ 0} ∩
      {p : ChainYInputs n × (ℝ × ℝ × ℝ × ℝ) |
        vandermonde (chainY p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ≠ 0}) ∈ nhds P₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hV1 hV2) hV3)
      hV4) hVinj
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.mem_nhds_iff.mp hVall
  -- shrink the radius for the local Lemma C
  set ε' : ℝ := min ε₀ (ρ / 2) with hε'def
  have hε'pos : 0 < ε' := by rw [hε'def]; exact lt_min hε₀ (by positivity)
  have hε'ε : ε' ≤ ε₀ := by rw [hε'def]; exact min_le_left _ _
  have hε'ρ : ε' < ρ := by
    rw [hε'def]; have h := min_le_right ε₀ (ρ / 2); linarith
  obtain ⟨U₀, hU₀open, hI₀U₀, hroots⟩ :=
    exists_chain_roots_local I₀ c₁ c₂ c₃ c₄ ε' ε' ε' ε'
      ⟨hε'pos, hε'pos, hε'pos, hε'pos⟩
      (fun δ hδ hδε => hs1 δ hδ (lt_of_lt_of_le hδε hε'ε))
      (fun δ hδ hδε => hs2 δ hδ (lt_of_lt_of_le hδε hε'ε))
      (fun δ hδ hδε => hs3 δ hδ (lt_of_lt_of_le hδε hε'ε))
      (fun δ hδ hδε => hs4 δ hδ (lt_of_lt_of_le hδε hε'ε))
      hden1 hden2
  refine ⟨U₀ ∩ Metric.ball I₀ ρ, hU₀open.inter Metric.isOpen_ball,
    ⟨hI₀U₀, Metric.mem_ball_self hρpos⟩, ?_⟩
  intro I hI
  obtain ⟨hIU₀, hIball⟩ := hI
  obtain ⟨lam, x, mu, kappa, hlam, hx, hmu, hkappa, e1, e2, e3, e4, hd1, hd2⟩ :=
    hroots I hIU₀
  have hp : dist (I, (lam, (x, (mu, kappa)))) (I₀, (c₁, (c₂, (c₃, c₄)))) < ρ := by
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.mp hIball) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]; exact lt_of_lt_of_le hlam (le_of_lt hε'ρ)
    · rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq]; exact lt_of_lt_of_le hx (le_of_lt hε'ρ)
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (lt_of_lt_of_le hmu (le_of_lt hε'ρ))
          (lt_of_lt_of_le hkappa (le_of_lt hε'ρ))
  obtain ⟨⟨⟨⟨hV1', hV2'⟩, hV3'⟩, hV4'⟩, hVinj'⟩ := hρ (Metric.mem_ball.mpr hp)
  exact ⟨lam, x, mu, kappa,
    ⟨e1, e2, e3, e4, hd1, hd2, vandermonde_ne_zero_iff.mp hVinj'⟩,
    ⟨c₁ - δ, hV1'⟩, ⟨c₂ - δ, hV2'⟩, ⟨c₃ - δ, hV3'⟩, ⟨c₄ - δ, hV4'⟩⟩

/-- For `n = 7` there is an open set of inputs, containing the rational centre, on which the
chain reaches a good configuration and each step function is nonzero somewhere in its own
step variable. The `PConstructible` conjuncts and the input `S₁` condition are supplied
downstream (`exists_PC_inputs_s1`); see `exists_open_good_of_centre`. -/
theorem exists_open_good7 :
    ∃ U : Set (ChainYInputs 7), IsOpen U ∧ centre7 ∈ U ∧
      ∀ I ∈ U, ∃ lam x mu kappa : ℝ, ChainGood I lam x mu kappa ∧
        (∃ t : ℝ, chainStep1' I t ≠ 0) ∧
        (∃ t : ℝ, chainStep2' I lam t ≠ 0) ∧
        (∃ t : ℝ, chainStep3Cleared (chainP I lam) (chainQ0 I lam x)
            (t • chainW1 I lam + chainW3 I lam) ≠ 0) ∧
        (∃ t : ℝ, chainStep4' I lam x mu t ≠ 0) := by
  exact exists_open_good_of_centre centre7 centre7roots.1 centre7roots.2.1
    centre7roots.2.2.1 centre7roots.2.2.2 centre7_chain_signs centre7_denom1 centre7_denom2
    centre7_inj



/-- The `n = 8` twin of `exists_open_good7`, proved by the same generic lemma
`exists_open_good_of_centre` with the `n = 8` centre data. -/
theorem exists_open_good8 :
    ∃ U : Set (ChainYInputs 8), IsOpen U ∧ centre8 ∈ U ∧
      ∀ I ∈ U, ∃ lam x mu kappa : ℝ, ChainGood I lam x mu kappa ∧
        (∃ t : ℝ, chainStep1' I t ≠ 0) ∧
        (∃ t : ℝ, chainStep2' I lam t ≠ 0) ∧
        (∃ t : ℝ, chainStep3Cleared (chainP I lam) (chainQ0 I lam x)
            (t • chainW1 I lam + chainW3 I lam) ≠ 0) ∧
        (∃ t : ℝ, chainStep4' I lam x mu t ≠ 0) := by
  exact exists_open_good_of_centre centre8 centre8roots.1 centre8roots.2.1
    centre8roots.2.2.1 centre8roots.2.2.2 centre8_chain_signs centre8_denom1 centre8_denom2
    centre8_inj



/-! ### The lift to `b`-coordinates



The chain is a `b`-linear construction: every one of its operations is a `b`-vector

combination of the inputs with a scalar coefficient that is a *symmetric* functional of

y-vectors, hence P-constructible. So a P-constructible input `b`-tuple plus four

P-constructible step roots give a P-constructible output `b`-vector — the reason the

inverse Vandermonde map is never needed (PLAN §2.6, last sentence). -/



/-- The six starting points of the chain, as `b`-vectors. The type is the same nested
product as `ChainYInputs`; only the interpretation of the coordinates differs. -/
abbrev ChainBInputs (n : ℕ) := ChainYInputs n

/-- The y-space chain inputs attached to a `b`-vector input tuple. -/
def chainBtoY (αs : Fin n → ℝ) (I : ChainBInputs n) : ChainYInputs n :=
  (yvec αs I.1, yvec αs I.2.1, yvec αs I.2.2.1, yvec αs I.2.2.2.1,
    yvec αs I.2.2.2.2.1, yvec αs I.2.2.2.2.2)


/-! #### The `b`-coordinate chain -/



namespace ChainB



variable {m : ℕ}



/-- `P = a + λ b`. -/
def P (I : ChainBInputs m) (lam : ℝ) : Fin m → ℝ := I.a + lam • I.b



/-- The projection of `w` into `N_P` along `g`, in `b`-coordinates. -/
def projN (αs : Fin m → ℝ) (P g w : Fin m → ℝ) : Fin m → ℝ :=
  w - (yNB αs P w / yNB αs P g) • g



/-- `w̃ⱼ`, in `b`-coordinates. -/
def Wt (αs : Fin m → ℝ) (I : ChainBInputs m) (lam : ℝ) (j : Fin 3) : Fin m → ℝ :=
  match j with
  | 0 => projN αs (P I lam) I.g I.w1
  | 1 => projN αs (P I lam) I.g I.w2
  | 2 => projN αs (P I lam) I.g I.w3



/-- `q₀ = w̃₁ + x w̃₂`, in `b`-coordinates. -/
def Q0 (αs : Fin m → ℝ) (I : ChainBInputs m) (lam x : ℝ) : Fin m → ℝ :=
  Wt αs I lam 0 + x • Wt αs I lam 1



/-- `d(μ) = μ w̃₁ + w̃₃`, in `b`-coordinates. -/
def D (αs : Fin m → ℝ) (I : ChainBInputs m) (lam mu : ℝ) : Fin m → ℝ :=
  mu • Wt αs I lam 0 + Wt αs I lam 2



/-- The second intersection of the conic, in `b`-coordinates. -/
def conicPt (αs : Fin m → ℝ) (P q₀ d : Fin m → ℝ) : Fin m → ℝ :=
  q₀ - (2 * yBdot αs P q₀ d / yBdot αs P d d) • d



/-- `v = pt(μ)`, in `b`-coordinates. -/
def V (αs : Fin m → ℝ) (I : ChainBInputs m) (lam x mu : ℝ) : Fin m → ℝ :=
  conicPt αs (P I lam) (Q0 αs I lam x) (D αs I lam mu)



/-- The output `b`-vector `b* = P + κ v`. -/
def out (αs : Fin m → ℝ) (I : ChainBInputs m) (lam x mu kappa : ℝ) : Fin m → ℝ :=
  P I lam + kappa • V αs I lam x mu



/-- `yvec` of a difference is the difference of the `yvec`s. -/
theorem yvec_sub (αs : Fin n → ℝ) (b c : Fin n → ℝ) :
    yvec αs (b - c) = yvec αs b - yvec αs c := by
  funext i
  simp only [yvec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]



/-- The `N_P`-projection of a `b`-vector maps to the y-space `chainProjN` of its
y-vector: the two constructions are the same, because the dividing coefficient
`yNB αs P w` is literally `yNBY (yvec αs P) (yvec αs w)` (`YSpace.yNB_eq_yNBY`). -/
theorem chainProjN_B {m : ℕ} (αs : Fin m → ℝ) (P g w : Fin m → ℝ)
    (_hden : yNB αs P g ≠ 0) :
    yvec αs (w - (yNB αs P w / yNB αs P g) • g)
      = chainProjN (yvec αs P) (yvec αs g) (yvec αs w) := by
  rw [yvec_sub, yvec_smul, chainProjN]
  simp only [← yNB_eq_yNBY]



theorem yvec_P (αs : Fin m → ℝ) (I : ChainBInputs m) (lam : ℝ) :
    yvec αs (P I lam) = chainP (n := m) (chainBtoY αs I) lam := by
  unfold P chainP chainBtoY ChainYInputs.a ChainYInputs.b
  rw [yvec_add, yvec_smul]



theorem yvec_Wt (αs : Fin m → ℝ) (I : ChainBInputs m) (lam : ℝ) (j : Fin 3)
    (hden : yNB αs (P I lam) I.g ≠ 0) :
    yvec αs (Wt αs I lam j) = chainWt (n := m) (chainBtoY αs I) lam j := by
  have key1 : yvec αs (projN αs (P I lam) I.g I.w1)
      = chainWt (n := m) (chainBtoY αs I) lam 0 := by
    have h := chainProjN_B αs (P I lam) I.g I.w1 hden
    rw [yvec_P] at h
    simpa [projN, chainWt, chainBtoY, ChainYInputs.g, ChainYInputs.w1] using h
  have key2 : yvec αs (projN αs (P I lam) I.g I.w2)
      = chainWt (n := m) (chainBtoY αs I) lam 1 := by
    have h := chainProjN_B αs (P I lam) I.g I.w2 hden
    rw [yvec_P] at h
    simpa [projN, chainWt, chainBtoY, ChainYInputs.g, ChainYInputs.w2] using h
  have key3 : yvec αs (projN αs (P I lam) I.g I.w3)
      = chainWt (n := m) (chainBtoY αs I) lam 2 := by
    have h := chainProjN_B αs (P I lam) I.g I.w3 hden
    rw [yvec_P] at h
    simpa [projN, chainWt, chainBtoY, ChainYInputs.g, ChainYInputs.w3] using h
  fin_cases j
  · exact key1
  · exact key2
  · exact key3



theorem yvec_Q0 (αs : Fin m → ℝ) (I : ChainBInputs m) (lam x : ℝ)
    (hden : yNB αs (P I lam) I.g ≠ 0) :
    yvec αs (Q0 αs I lam x) = chainQ0 (n := m) (chainBtoY αs I) lam x := by
  unfold Q0 chainQ0 chainW1 chainW2
  simp only [yvec_add, yvec_smul, yvec_Wt αs I lam 0 hden, yvec_Wt αs I lam 1 hden]



theorem yvec_D (αs : Fin m → ℝ) (I : ChainBInputs m) (lam mu : ℝ)
    (hden : yNB αs (P I lam) I.g ≠ 0) :
    yvec αs (D αs I lam mu) = chainD (n := m) (chainBtoY αs I) lam mu := by
  unfold D chainD
  simp only [yvec_add, yvec_smul, yvec_Wt αs I lam 0 hden, yvec_Wt αs I lam 2 hden]
  simp only [chainW1, chainW3, chainWt]


theorem yvec_conicPt (αs : Fin m → ℝ) (P q₀ d : Fin m → ℝ) (_hden : yBdot αs P d d ≠ 0) :
    yvec αs (conicPt αs P q₀ d)
      = chainConicPt (n := m) (yvec αs P) (yvec αs q₀) (yvec αs d) := by
  rw [conicPt, yvec_sub, yvec_smul, chainConicPt]
  simp only [← yBdot_eq_yBdotY]




theorem yvec_V (αs : Fin m → ℝ) (I : ChainBInputs m) (lam x mu : ℝ)
    (h1 : yNB αs (P I lam) I.g ≠ 0)
    (h2 : yBdot αs (P I lam) (D αs I lam mu) (D αs I lam mu) ≠ 0) :
    yvec αs (V αs I lam x mu) = chainV (n := m) (chainBtoY αs I) lam x mu := by
  have h2' : yBdotY (yvec αs (P I lam)) (yvec αs (D αs I lam mu))
      (yvec αs (D αs I lam mu)) ≠ 0 := by
    rw [← yBdot_eq_yBdotY]
    exact h2
  unfold V chainV
  rw [yvec_conicPt αs _ _ _ h2', yvec_P, yvec_Q0 αs I lam x h1, yvec_D αs I lam mu h1]



end ChainB



/-- **The two versions agree.** Every `b`-coordinate the chain produces has the y-vector

the y-space chain assigns it. -/
theorem chainBLift_yvec (αs : Fin n → ℝ) (I : ChainBInputs n)
    (lam x mu kappa : ℝ)
    (h1 : yNB αs (ChainB.P I lam) I.g ≠ 0)
    (h2 : yBdot αs (ChainB.P I lam) (ChainB.D αs I lam mu) (ChainB.D αs I lam mu) ≠ 0) :
    yvec αs (ChainB.out αs I lam x mu kappa) = chainY (chainBtoY αs I) lam x mu kappa := by
  unfold ChainB.out chainY
  rw [yvec_add, yvec_smul, ChainB.yvec_V αs I lam x mu h1 h2, ChainB.yvec_P]

end

end Pconstructible
