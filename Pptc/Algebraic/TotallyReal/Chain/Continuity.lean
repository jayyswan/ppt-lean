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
import Pptc.Algebraic.TotallyReal.OpenTube
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.TotallyReal.Chain.Continuity

The chain roots vary continuously, so they persist near the centres.
-/

namespace Pconstructible

open Polynomial

noncomputable section

variable {n : ℕ}

/-! ### Continuity ingredients for the local chain lemma

The step functions `chainStep2'`, `chainStep3'`, `chainStep4'` are rational: they are
continuous exactly where their denominators do not vanish. The lemmas below record that,
in the joint `(I, earlier parameters)` form the tube argument needs, together with the
elementary "a strict inequality at a point persists on a coordinate box" facts. -/

/-- From `U ∈ 𝓝 a` in `ℝ`, extract a positive radius whose open interval lies in `U`. -/
private lemma nhds_real_ball {a : ℝ} {U : Set ℝ} (hU : U ∈ nhds a) :
    ∃ δ > 0, ∀ t : ℝ, |t - a| < δ → t ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨ε, hε, fun t ht => hεU (by rwa [Metric.mem_ball, Real.dist_eq])⟩

/-- A strict inequality at a point of `ℝ × ℝ` persists on a coordinate box. -/
private lemma exists_box_pair {φ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hφ : ContinuousAt (Function.uncurry φ) (a, b)) (h0 : φ a b < 0) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ lam x : ℝ, |lam - a| < δ₁ → |x - b| < δ₂ → φ lam x < 0 := by
  have hs : (Function.uncurry φ) ⁻¹' (Set.Iio (0 : ℝ)) ∈ nhds (a, b) :=
    hφ.preimage_mem_nhds (isOpen_Iio.mem_nhds (show Function.uncurry φ (a, b) < 0 from h0))
  rw [nhds_prod_eq] at hs
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hs
  obtain ⟨δ₁, hδ₁, hU'⟩ := nhds_real_ball hU
  obtain ⟨δ₂, hδ₂, hV'⟩ := nhds_real_ball hV
  exact ⟨δ₁, hδ₁, δ₂, hδ₂, fun lam x hl hx => by
    have hmem : (lam, x) ∈ U ×ˢ V := ⟨hU' lam hl, hV' x hx⟩
    have := hUV hmem
    simpa [Function.uncurry] using this⟩

/-- The three-variable analogue of `exists_box_pair`. -/
private lemma exists_box_triple {ψ : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ}
    (hψ : ContinuousAt ψ (a, b, c)) (h0 : ψ (a, b, c) < 0) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∃ δ₃ > 0, ∀ lam x mu : ℝ,
      |lam - a| < δ₁ → |x - b| < δ₂ → |mu - c| < δ₃ → ψ (lam, x, mu) < 0 := by
  have hs : ψ ⁻¹' (Set.Iio (0 : ℝ)) ∈ nhds (a, b, c) :=
    hψ.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  rw [nhds_prod_eq] at hs
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hs
  obtain ⟨δ₁, hδ₁, hU'⟩ := nhds_real_ball hU
  rw [nhds_prod_eq] at hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := Filter.mem_prod_iff.mp hV
  obtain ⟨δ₂, hδ₂, hV₁'⟩ := nhds_real_ball hV₁
  obtain ⟨δ₃, hδ₃, hV₂'⟩ := nhds_real_ball hV₂
  exact ⟨δ₁, hδ₁, δ₂, hδ₂, δ₃, hδ₃, fun lam x mu hl hx hm => by
    have hmem : (lam, (x, mu)) ∈ U ×ˢ V := ⟨hU' lam hl, hV₁₂ ⟨hV₁' x hx, hV₂' mu hm⟩⟩
    exact hUV hmem⟩

/-! #### One continuity lemma per building block of the chain

Proving continuity of a whole chain step by unfolding it and calling `fun_prop` once takes
tens of seconds, because the unfolded rational function is very large. These lemmas follow
the way the chain is built, so no definition above the block in hand is ever unfolded. -/

section ContinuityBlocks

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {I : X → ChainYInputs n}
  {l x mu : X → ℝ} {P u v g w q d : X → Fin n → ℝ}

lemma contAt_ymoment2Y (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) (a b : ℕ) :
    ContinuousAt (fun t => ymoment2Y (u t) (v t) a b) x₀ := by
  unfold ymoment2Y
  exact tendsto_finsetSum _ fun i _ =>
    ((continuousAt_pi.1 hu i).pow a).mul ((continuousAt_pi.1 hv i).pow b)

private lemma contAt_yNBY (hP : ContinuousAt P x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun t => yNBY (P t) (v t)) x₀ := contAt_ymoment2Y hP hv 2 1

private lemma contAt_yBdotY (hP : ContinuousAt P x₀) (hu : ContinuousAt u x₀)
    (hv : ContinuousAt v x₀) : ContinuousAt (fun t => yBdotY (P t) (u t) (v t)) x₀ := by
  unfold yBdotY ymoment3Y
  exact tendsto_finsetSum _ fun i _ =>
    (((continuousAt_pi.1 hP i).pow 1).mul ((continuousAt_pi.1 hu i).pow 1)).mul
      ((continuousAt_pi.1 hv i).pow 1)

lemma contAt_psumY (hu : ContinuousAt u x₀) (m : ℕ) :
    ContinuousAt (fun t => psumY (u t) m) x₀ := by
  unfold psumY psumFinY
  exact tendsto_finsetSum _ fun i _ => (continuousAt_pi.1 hu i).pow m

lemma contAt_chainProjN (hP : ContinuousAt P x₀) (hg : ContinuousAt g x₀)
    (hw : ContinuousAt w x₀) (h : yNBY (P x₀) (g x₀) ≠ 0) :
    ContinuousAt (fun t => chainProjN (P t) (g t) (w t)) x₀ :=
  hw.sub (((contAt_yNBY hP hw).div (contAt_yNBY hP hg) h).smul hg)

lemma contAt_chainConicPt (hP : ContinuousAt P x₀) (hq : ContinuousAt q x₀)
    (hd : ContinuousAt d x₀) (h : yBdotY (P x₀) (d x₀) (d x₀) ≠ 0) :
    ContinuousAt (fun t => chainConicPt (P t) (q t) (d t)) x₀ :=
  hq.sub (((continuousAt_const.mul (contAt_yBdotY hP hq hd)).div
    (contAt_yBdotY hP hd hd) h).smul hd)

lemma contAt_chainP (hI : ContinuousAt I x₀) (hl : ContinuousAt l x₀) :
    ContinuousAt (fun t => chainP (I t) (l t)) x₀ := by
  unfold chainP ChainYInputs.a ChainYInputs.b; fun_prop

lemma contAt_inputG (hI : ContinuousAt I x₀) :
    ContinuousAt (fun t => (I t).g) x₀ := by
  unfold ChainYInputs.g; fun_prop

lemma contAt_chainW1 (hI : ContinuousAt I x₀) (hl : ContinuousAt l x₀)
    (h : yNBY (chainP (I x₀) (l x₀)) (I x₀).g ≠ 0) :
    ContinuousAt (fun t => chainW1 (I t) (l t)) x₀ :=
  contAt_chainProjN (w := fun t => (I t).w1) (contAt_chainP hI hl) (contAt_inputG hI)
    (by unfold ChainYInputs.w1; fun_prop) h

lemma contAt_chainW2 (hI : ContinuousAt I x₀) (hl : ContinuousAt l x₀)
    (h : yNBY (chainP (I x₀) (l x₀)) (I x₀).g ≠ 0) :
    ContinuousAt (fun t => chainW2 (I t) (l t)) x₀ :=
  contAt_chainProjN (w := fun t => (I t).w2) (contAt_chainP hI hl) (contAt_inputG hI)
    (by unfold ChainYInputs.w2; fun_prop) h

private lemma contAt_chainW3 (hI : ContinuousAt I x₀) (hl : ContinuousAt l x₀)
    (h : yNBY (chainP (I x₀) (l x₀)) (I x₀).g ≠ 0) :
    ContinuousAt (fun t => chainW3 (I t) (l t)) x₀ :=
  contAt_chainProjN (w := fun t => (I t).w3) (contAt_chainP hI hl) (contAt_inputG hI)
    (by unfold ChainYInputs.w3; fun_prop) h

lemma contAt_chainQ0 (hI : ContinuousAt I x₀) (hl : ContinuousAt l x₀)
    (hx : ContinuousAt x x₀) (h : yNBY (chainP (I x₀) (l x₀)) (I x₀).g ≠ 0) :
    ContinuousAt (fun t => chainQ0 (I t) (l t) (x t)) x₀ :=
  (contAt_chainW1 hI hl h).add (hx.smul (contAt_chainW2 hI hl h))

lemma contAt_chainD (hI : ContinuousAt I x₀) (hl : ContinuousAt l x₀)
    (hmu : ContinuousAt mu x₀) (h : yNBY (chainP (I x₀) (l x₀)) (I x₀).g ≠ 0) :
    ContinuousAt (fun t => chainD (I t) (l t) (mu t)) x₀ :=
  (hmu.smul (contAt_chainW1 hI hl h)).add (contAt_chainW3 hI hl h)

lemma contAt_chainStep3Cleared (hP : ContinuousAt P x₀) (hq : ContinuousAt q x₀)
    (hd : ContinuousAt d x₀) :
    ContinuousAt (fun t => chainStep3Cleared (P t) (q t) (d t)) x₀ := by
  unfold chainStep3Cleared
  exact tendsto_finsetSum _ fun i _ =>
    (((continuousAt_pi.1 hq i).mul (contAt_yBdotY hP hd hd)).sub
      ((continuousAt_const.mul (contAt_yBdotY hP hq hd)).mul (continuousAt_pi.1 hd i))).pow 3

end ContinuityBlocks

/-- The step-1 denominator `yNBY (chainP I lam) I.g`, jointly continuous in `(I, lam)`. -/
private lemma continuous_joint_den1 :
    Continuous (fun p : ChainYInputs n × ℝ => yNBY (chainP p.1 p.2) p.1.g) := by
  simp only [yNBY, ymoment2Y, chainP, ChainYInputs.g, ChainYInputs.a, ChainYInputs.b]
  fun_prop

/-- `chainStep2' I lam x`, continuous at a point where the `lam`-denominator is nonzero. -/
private lemma continuousAt_chainStep2'_fixed (I₀ : ChainYInputs n) (lam x : ℝ)
    (h : yNBY (chainP I₀ lam) I₀.g ≠ 0) :
    ContinuousAt (fun p : ChainYInputs n × ℝ => chainStep2' p.1 p.2 x) (I₀, lam) := by
  have hI : ContinuousAt (fun p : ChainYInputs n × ℝ => p.1) (I₀, lam) := by fun_prop
  have hl : ContinuousAt (fun p : ChainYInputs n × ℝ => p.2) (I₀, lam) := by fun_prop
  have hP := contAt_chainP hI hl
  have hg := contAt_inputG hI
  have h1 := contAt_chainProjN hP hg (contAt_chainW1 hI hl h) h
  have h2 := contAt_chainProjN hP hg (contAt_chainW2 hI hl h) h
  exact contAt_ymoment2Y hP (h1.add ((continuousAt_const (y := x)).smul h2)) 1 2

/-- `chainStep3' I lam x mu`, continuous at a point where both denominators are nonzero. -/
private lemma continuousAt_chainStep3'_fixed (I₀ : ChainYInputs n) (lam x mu : ℝ)
    (h1 : yNBY (chainP I₀ lam) I₀.g ≠ 0)
    (h2 : yBdotY (chainP I₀ lam) (chainD I₀ lam mu) (chainD I₀ lam mu) ≠ 0) :
    ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) =>
      chainStep3' q.1 q.2.1 q.2.2 mu) (I₀, (lam, x)) := by
  have hI : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) => q.1) (I₀, (lam, x)) := by
    fun_prop
  have hl : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) => q.2.1) (I₀, (lam, x)) := by
    fun_prop
  have hx : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) => q.2.2) (I₀, (lam, x)) := by
    fun_prop
  exact contAt_psumY (contAt_chainConicPt (contAt_chainP hI hl) (contAt_chainQ0 hI hl hx h1)
    (contAt_chainD (mu := fun _ => mu) hI hl continuousAt_const h1) h2) 3

/-- `chainStep4' I lam x mu kappa`, continuous at a point where both denominators are
nonzero. -/
private lemma continuousAt_chainStep4'_fixed (I₀ : ChainYInputs n) (lam x mu kappa : ℝ)
    (h1 : yNBY (chainP I₀ lam) I₀.g ≠ 0)
    (h2 : yBdotY (chainP I₀ lam) (chainD I₀ lam mu) (chainD I₀ lam mu) ≠ 0) :
    ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ × ℝ) =>
      chainStep4' q.1 q.2.1 q.2.2.1 q.2.2.2 kappa) (I₀, (lam, x, mu)) := by
  have hI : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ × ℝ) => q.1)
      (I₀, (lam, x, mu)) := by fun_prop
  have hl : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ × ℝ) => q.2.1)
      (I₀, (lam, x, mu)) := by fun_prop
  have hx : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ × ℝ) => q.2.2.1)
      (I₀, (lam, x, mu)) := by fun_prop
  have hm : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ × ℝ) => q.2.2.2)
      (I₀, (lam, x, mu)) := by fun_prop
  have hP := contAt_chainP hI hl
  have hV := contAt_chainConicPt hP (contAt_chainQ0 hI hl hx h1) (contAt_chainD hI hl hm h1) h2
  exact contAt_psumY (hP.add ((continuousAt_const (y := kappa)).smul hV)) 5

/-- The step-3 denominator expression, continuous at points where `yNBY (chainP I lam) I.g`
is nonzero. -/
lemma continuousAt_den2 (I₀ : ChainYInputs n) (lam mu : ℝ)
    (h : yNBY (chainP I₀ lam) I₀.g ≠ 0) :
    ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) =>
      yBdotY (chainP q.1 q.2.1) (chainD q.1 q.2.1 q.2.2)
        (chainD q.1 q.2.1 q.2.2)) (I₀, (lam, mu)) := by
  have hI : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) => q.1) (I₀, (lam, mu)) := by
    fun_prop
  have hl : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) => q.2.1) (I₀, (lam, mu)) := by
    fun_prop
  have hm : ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) => q.2.2) (I₀, (lam, mu)) := by
    fun_prop
  have hD := contAt_chainD hI hl hm h
  exact contAt_yBdotY (contAt_chainP hI hl) hD hD

/-- `exists_nhds_forall_ne` with only *pointwise* continuity at the points `(x₀, y)`,
`y ∈ K`; the nonvanishing counterpart of `exists_nhds_forall_lt_of_continuousAt`. -/
private theorem exists_nhds_forall_ne_of_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {φ : X → Y → ℝ} {x₀ : X}
    (hφ : ∀ y ∈ K, ContinuousAt (Function.uncurry φ) (x₀, y))
    (h0 : ∀ y ∈ K, φ x₀ y ≠ 0) :
    ∃ U ∈ nhds x₀, ∀ x ∈ U, ∀ y ∈ K, φ x y ≠ 0 := by
  rw [← Filter.eventually_iff_exists_mem]
  exact hK.eventually_forall_of_forall_eventually fun y hy =>
    (hφ y hy).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (h0 y hy))

/-- Membership in `Icc (c - δ) (c + δ)` is `|t - c| ≤ δ`. -/
private lemma mem_Icc_abs {c δ t : ℝ} (_hδ : 0 ≤ δ) :
    t ∈ Set.Icc (c - δ) (c + δ) ↔ |t - c| ≤ δ := by
  simp [abs_sub_le_iff, and_comm, add_comm]

/-- **Local Lemma C** (PLAN-addendum §2.1). Below the centre sign data `hs1`–`hs4` and the
two denominator nonvanishing conditions `hden1`, `hden2` at `I₀`, the four chain roots exist
for every configuration in an open neighbourhood `U` of `I₀`, within the prescribed open
boxes.

Unlike `exists_chain_roots`, no *uniform* sign data and no `hpole1`/`hpole2` are assumed:
the radii are shrunk adaptively so that the step-3 pole — the only obstruction at `I₀` — stays
outside the `μ`-window, and the centre sign data then opens up by continuity. -/
theorem exists_chain_roots_local (I₀ : ChainYInputs n)
    (c₁ c₂ c₃ c₄ ε₁ ε₂ ε₃ ε₄ : ℝ)
    (heps : 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧ 0 < ε₄)
    (hs1 : ∀ δ, 0 < δ → δ < ε₁ →
      chainStep1' I₀ (c₁ - δ) * chainStep1' I₀ (c₁ + δ) < 0)
    (hs2 : ∀ δ, 0 < δ → δ < ε₂ →
      chainStep2' I₀ c₁ (c₂ - δ) * chainStep2' I₀ c₁ (c₂ + δ) < 0)
    (hs3 : ∀ δ, 0 < δ → δ < ε₃ →
      chainStep3' I₀ c₁ c₂ (c₃ - δ) * chainStep3' I₀ c₁ c₂ (c₃ + δ) < 0)
    (hs4 : ∀ δ, 0 < δ → δ < ε₄ →
      chainStep4' I₀ c₁ c₂ c₃ (c₄ - δ) * chainStep4' I₀ c₁ c₂ c₃ (c₄ + δ) < 0)
    (hden1 : yNBY (chainP I₀ c₁) I₀.g ≠ 0)
    (hden2 : yBdotY (chainP I₀ c₁) (chainD I₀ c₁ c₃) (chainD I₀ c₁ c₃) ≠ 0) :
    ∃ U : Set (ChainYInputs n), IsOpen U ∧ I₀ ∈ U ∧
      ∀ I ∈ U, ∃ lam x mu kappa : ℝ,
        |lam - c₁| < ε₁ ∧ |x - c₂| < ε₂ ∧ |mu - c₃| < ε₃ ∧ |kappa - c₄| < ε₄ ∧
        chainStep1' I lam = 0 ∧ chainStep2' I lam x = 0 ∧ chainStep3' I lam x mu = 0 ∧
        chainStep4' I lam x mu kappa = 0 ∧
        yNBY (chainP I lam) I.g ≠ 0 ∧
        yBdotY (chainP I lam) (chainD I lam mu) (chainD I lam mu) ≠ 0 := by
  -- ## Continuity of the two centre denominators
  have hden1_cont : Continuous (fun lam : ℝ => yNBY (chainP I₀ lam) I₀.g) := by
    simp only [yNBY, ymoment2Y, chainP, ChainYInputs.g, ChainYInputs.a, ChainYInputs.b]
    fun_prop
  have hden2_cont : Continuous (fun mu : ℝ =>
      yBdotY (chainP I₀ c₁) (chainD I₀ c₁ mu) (chainD I₀ c₁ mu)) := by
    simp only [yBdotY, ymoment3Y, chainD, chainP, chainW1, chainW3, chainWt, chainProjN,
      ChainYInputs.g, ChainYInputs.a, ChainYInputs.b, ChainYInputs.w1, ChainYInputs.w3,
      yNBY, ymoment2Y]
    fun_prop (disch := assumption)
  -- ## The two radii supplied by the centre denominators
  have hU1 : {lam : ℝ | yNBY (chainP I₀ lam) I₀.g ≠ 0} ∈ nhds c₁ :=
    hden1_cont.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show yNBY (chainP I₀ c₁) I₀.g ≠ (0 : ℝ) from hden1))
  obtain ⟨r1, hr1pos, hr1⟩ := nhds_real_ball hU1
  have hU2 : {mu : ℝ | yBdotY (chainP I₀ c₁) (chainD I₀ c₁ mu) (chainD I₀ c₁ mu) ≠ 0}
      ∈ nhds c₃ :=
    hden2_cont.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds
        (show yBdotY (chainP I₀ c₁) (chainD I₀ c₁ c₃) (chainD I₀ c₁ c₃) ≠ (0 : ℝ)
          from hden2))
  obtain ⟨r2, hr2pos, hr2⟩ := nhds_real_ball hU2
  -- ## The outer radius `δ₄` and the step-4 box at the centre
  set δ₄ : ℝ := ε₄ / 2 with hδ₄def
  have hδ₄pos : 0 < δ₄ := by rw [hδ₄def]; linarith [heps.2.2.2]
  have hδ₄lt : δ₄ < ε₄ := by rw [hδ₄def]; linarith [heps.2.2.2]
  have hcont4 : ContinuousAt (fun y : ℝ × ℝ × ℝ =>
      chainStep4' I₀ y.1 y.2.1 y.2.2 (c₄ - δ₄) *
        chainStep4' I₀ y.1 y.2.1 y.2.2 (c₄ + δ₄)) (c₁, c₂, c₃) := by
    have h : ∀ κ, ContinuousAt (fun y : ℝ × ℝ × ℝ => chainStep4' I₀ y.1 y.2.1 y.2.2 κ)
        (c₁, c₂, c₃) := fun κ =>
      (continuousAt_chainStep4'_fixed I₀ c₁ c₂ c₃ κ hden1 hden2).comp
        (x := (c₁, c₂, c₃)) (continuousAt_const.prodMk continuousAt_id)
    exact (h _).mul (h _)
  obtain ⟨re1, hre1pos, re2, hre2pos, re3, hre3pos, hbox4⟩ :=
    exists_box_triple (a := c₁) (b := c₂) (c := c₃)
      (ψ := fun y : ℝ × ℝ × ℝ => chainStep4' I₀ y.1 y.2.1 y.2.2 (c₄ - δ₄) *
        chainStep4' I₀ y.1 y.2.1 y.2.2 (c₄ + δ₄)) hcont4
      (hs4 δ₄ hδ₄pos hδ₄lt)
  -- ## The step-3 window radius `δ₃`
  set δ₃ : ℝ := min (min (ε₃ / 2) (r2 / 2)) (re3 / 2) with hδ₃def
  have hδ₃pos : 0 < δ₃ := by
    rw [hδ₃def]
    exact lt_min (lt_min (by linarith [heps.2.2.1]) (by linarith)) (by linarith)
  have hδ₃ltε : δ₃ < ε₃ := by
    rw [hδ₃def]
    have h1 := min_le_left (min (ε₃ / 2) (r2 / 2)) (re3 / 2)
    have h2 := min_le_left (ε₃ / 2) (r2 / 2)
    linarith [heps.2.2.1]
  have hδ₃ltr2 : δ₃ < r2 := by
    rw [hδ₃def]
    have h1 := min_le_left (min (ε₃ / 2) (r2 / 2)) (re3 / 2)
    have h2 := min_le_right (ε₃ / 2) (r2 / 2)
    linarith [hr2pos]
  have hδ₃ltre3 : δ₃ < re3 := by
    rw [hδ₃def]
    have h1 := min_le_right (min (ε₃ / 2) (r2 / 2)) (re3 / 2)
    linarith [hre3pos]
  set K₃ : Set ℝ := Set.Icc (c₃ - δ₃) (c₃ + δ₃) with hK₃def
  have hK3 : IsCompact K₃ := by rw [hK₃def]; exact isCompact_Icc
  have hδ₃nn : (0 : ℝ) ≤ δ₃ := le_of_lt hδ₃pos
  -- ## The step-3 sign box at the centre, fixing `δ₃`
  have hden2m : yBdotY (chainP I₀ c₁) (chainD I₀ c₁ (c₃ - δ₃))
      (chainD I₀ c₁ (c₃ - δ₃)) ≠ 0 := by
    refine hr2 (c₃ - δ₃) ?_
    rw [show c₃ - δ₃ - c₃ = -δ₃ by ring, abs_neg, abs_of_pos hδ₃pos]
    exact hδ₃ltr2
  have hden2p : yBdotY (chainP I₀ c₁) (chainD I₀ c₁ (c₃ + δ₃))
      (chainD I₀ c₁ (c₃ + δ₃)) ≠ 0 := by
    refine hr2 (c₃ + δ₃) ?_
    rw [show c₃ + δ₃ - c₃ = δ₃ by ring, abs_of_pos hδ₃pos]
    exact hδ₃ltr2
  have hcont3 : ContinuousAt (Function.uncurry (fun lam x : ℝ =>
      chainStep3' I₀ lam x (c₃ - δ₃) * chainStep3' I₀ lam x (c₃ + δ₃))) (c₁, c₂) := by
    have h : ∀ mu, yBdotY (chainP I₀ c₁) (chainD I₀ c₁ mu) (chainD I₀ c₁ mu) ≠ 0 →
        ContinuousAt (fun p : ℝ × ℝ => chainStep3' I₀ p.1 p.2 mu) (c₁, c₂) := fun mu hmu =>
      (continuousAt_chainStep3'_fixed I₀ c₁ c₂ mu hden1 hmu).comp
        (x := (c₁, c₂)) (continuousAt_const.prodMk continuousAt_id)
    exact (h _ hden2m).mul (h _ hden2p)
  obtain ⟨rd1, hrd1pos, rd2, hrd2pos, hbox3⟩ :=
    exists_box_pair (a := c₁) (b := c₂)
      (φ := fun lam x : ℝ => chainStep3' I₀ lam x (c₃ - δ₃) *
        chainStep3' I₀ lam x (c₃ + δ₃)) hcont3
      (hs3 δ₃ hδ₃pos hδ₃ltε)
  -- ## The second radius `δ₂`
  set δ₂ : ℝ := min (min (ε₂ / 2) (rd2 / 2)) (re2 / 2) with hδ₂def
  have hδ₂pos : 0 < δ₂ := by
    rw [hδ₂def]
    exact lt_min (lt_min (by linarith [heps.2.1]) (by linarith)) (by linarith)
  have hδ₂ltε : δ₂ < ε₂ := by
    rw [hδ₂def]
    have h1 := min_le_left (min (ε₂ / 2) (rd2 / 2)) (re2 / 2)
    have h2 := min_le_left (ε₂ / 2) (rd2 / 2)
    linarith [heps.2.1]
  have hδ₂ltrd2 : δ₂ < rd2 := by
    rw [hδ₂def]
    have h1 := min_le_left (min (ε₂ / 2) (rd2 / 2)) (re2 / 2)
    have h2 := min_le_right (ε₂ / 2) (rd2 / 2)
    linarith [hrd2pos]
  have hδ₂ltre2 : δ₂ < re2 := by
    rw [hδ₂def]
    have h1 := min_le_right (min (ε₂ / 2) (rd2 / 2)) (re2 / 2)
    linarith [hre2pos]
  -- ## The step-2 sign neighbourhood at the centre
  have hstep2_cont : ContinuousAt (fun lam : ℝ =>
      chainStep2' I₀ lam (c₂ - δ₂) * chainStep2' I₀ lam (c₂ + δ₂)) c₁ := by
    have h : ∀ x, ContinuousAt (fun lam : ℝ => chainStep2' I₀ lam x) c₁ := fun x =>
      (continuousAt_chainStep2'_fixed I₀ c₁ x hden1).comp
        (x := c₁) (continuousAt_const.prodMk continuousAt_id)
    exact (h _).mul (h _)
  have hstep2_val : chainStep2' I₀ c₁ (c₂ - δ₂) * chainStep2' I₀ c₁ (c₂ + δ₂) < 0 :=
    hs2 δ₂ hδ₂pos hδ₂ltε
  have hU2s : {lam : ℝ |
      chainStep2' I₀ lam (c₂ - δ₂) * chainStep2' I₀ lam (c₂ + δ₂) < 0} ∈ nhds c₁ :=
    hstep2_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hstep2_val)
  obtain ⟨rs1, hrs1pos, hrs1⟩ := nhds_real_ball hU2s
  -- ## `yBdotY` stays nonzero on `K₃` for `lam` near `c₁`
  obtain ⟨Ut, hUt, hUt'⟩ :=
    exists_nhds_forall_ne_of_continuousAt (K := K₃) hK3
      (φ := fun lam mu => yBdotY (chainP I₀ lam) (chainD I₀ lam mu) (chainD I₀ lam mu))
      (x₀ := c₁)
      (fun mu hmu => by
        exact (continuousAt_den2 I₀ c₁ mu hden1).comp
          (x := (c₁, mu)) (continuousAt_const.prodMk continuousAt_id))
      (fun mu hmu => hr2 mu (lt_of_le_of_lt ((mem_Icc_abs hδ₃nn).mp hmu) hδ₃ltr2))
  obtain ⟨rt1, hrt1pos, hrt1⟩ := nhds_real_ball hUt
  -- ## The first radius `δ₁`
  set δ₁ : ℝ :=
    min (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    with hδ₁def
  have hδ₁pos : 0 < δ₁ := by
    rw [hδ₁def]
    exact lt_min
      (lt_min (lt_min (lt_min (lt_min (by linarith [heps.1]) (by linarith)) (by linarith))
        (by linarith)) (by linarith)) (by linarith)
  have hδ₁ltε : δ₁ < ε₁ := by
    rw [hδ₁def]
    have h1 := min_le_left
      (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    have h2 := min_le_left
      (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)
    have h3 := min_le_left (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)
    have h4 := min_le_left (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)
    have h5 := min_le_left (ε₁ / 2) (r1 / 2)
    linarith [heps.1]
  have hδ₁ltr1 : δ₁ < r1 := by
    rw [hδ₁def]
    have h1 := min_le_left
      (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    have h2 := min_le_left
      (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)
    have h3 := min_le_left (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)
    have h4 := min_le_left (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)
    have h5 := min_le_right (ε₁ / 2) (r1 / 2)
    linarith [hr1pos]
  have hδ₁ltrt1 : δ₁ < rt1 := by
    rw [hδ₁def]
    have h1 := min_le_left
      (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    have h2 := min_le_left
      (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)
    have h3 := min_le_left (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)
    have h4 := min_le_right (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)
    linarith [hrt1pos]
  have hδ₁ltrd1 : δ₁ < rd1 := by
    rw [hδ₁def]
    have h1 := min_le_left
      (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    have h2 := min_le_left
      (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)
    have h3 := min_le_right (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)
    linarith [hrd1pos]
  have hδ₁ltre1 : δ₁ < re1 := by
    rw [hδ₁def]
    have h1 := min_le_left
      (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    have h2 := min_le_right
      (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)
    linarith [hre1pos]
  have hδ₁ltrs1 : δ₁ < rs1 := by
    rw [hδ₁def]
    have h1 := min_le_right
      (min (min (min (min (ε₁ / 2) (r1 / 2)) (rt1 / 2)) (rd1 / 2)) (re1 / 2)) (rs1 / 2)
    linarith [hrs1pos]
  -- ## The final boxes and the membership rewrites
  set K₁ : Set ℝ := Set.Icc (c₁ - δ₁) (c₁ + δ₁) with hK₁def
  set K₂ : Set ℝ := Set.Icc (c₂ - δ₂) (c₂ + δ₂) with hK₂def
  have hK1 : IsCompact K₁ := by rw [hK₁def]; exact isCompact_Icc
  have hK2 : IsCompact K₂ := by rw [hK₂def]; exact isCompact_Icc
  have hδ₁nn : (0 : ℝ) ≤ δ₁ := le_of_lt hδ₁pos
  have hδ₂nn : (0 : ℝ) ≤ δ₂ := le_of_lt hδ₂pos
  have hK1m : ∀ lam, lam ∈ K₁ ↔ |lam - c₁| ≤ δ₁ := by
    intro lam; rw [hK₁def]; exact mem_Icc_abs hδ₁nn
  have hK2m : ∀ x, x ∈ K₂ ↔ |x - c₂| ≤ δ₂ := by
    intro x; rw [hK₂def]; exact mem_Icc_abs hδ₂nn
  have hK3m : ∀ mu, mu ∈ K₃ ↔ |mu - c₃| ≤ δ₃ := by
    intro mu; rw [hK₃def]; exact mem_Icc_abs hδ₃nn
  -- ## The centre conditions over the closed boxes
  have j1 : ∀ lam, |lam - c₁| ≤ δ₁ → yNBY (chainP I₀ lam) I₀.g ≠ 0 :=
    fun lam hl => hr1 lam (lt_of_le_of_lt hl hδ₁ltr1)
  have j2 : ∀ lam mu, |lam - c₁| ≤ δ₁ → |mu - c₃| ≤ δ₃ →
      yBdotY (chainP I₀ lam) (chainD I₀ lam mu) (chainD I₀ lam mu) ≠ 0 :=
    fun lam mu hl hm => hUt' lam (hrt1 lam (lt_of_le_of_lt hl hδ₁ltrt1)) mu ((hK3m mu).mpr hm)
  have j3 : ∀ lam, |lam - c₁| ≤ δ₁ →
      chainStep2' I₀ lam (c₂ - δ₂) * chainStep2' I₀ lam (c₂ + δ₂) < 0 :=
    fun lam hl => hrs1 lam (lt_of_le_of_lt hl hδ₁ltrs1)
  have j4 : ∀ lam x, |lam - c₁| ≤ δ₁ → |x - c₂| ≤ δ₂ →
      chainStep3' I₀ lam x (c₃ - δ₃) * chainStep3' I₀ lam x (c₃ + δ₃) < 0 :=
    fun lam x hl hx => hbox3 lam x (lt_of_le_of_lt hl hδ₁ltrd1) (lt_of_le_of_lt hx hδ₂ltrd2)
  have j5 : ∀ lam x mu, |lam - c₁| ≤ δ₁ → |x - c₂| ≤ δ₂ → |mu - c₃| ≤ δ₃ →
      chainStep4' I₀ lam x mu (c₄ - δ₄) * chainStep4' I₀ lam x mu (c₄ + δ₄) < 0 :=
    fun lam x mu hl hx hm => hbox4 lam x mu (lt_of_le_of_lt hl hδ₁ltre1)
      (lt_of_le_of_lt hx hδ₂ltre2) (lt_of_le_of_lt hm hδ₃ltre3)
  -- (a) step-2 sign, uniform over `K₁`
  obtain ⟨Ua, hUa, hUa'⟩ :=
    exists_nhds_forall_lt_of_continuousAt (K := K₁) hK1
      (φ := fun I lam => chainStep2' I lam (c₂ - δ₂) * chainStep2' I lam (c₂ + δ₂))
      (x₀ := I₀)
      (fun lam hlam => by
        change ContinuousAt (fun q : ChainYInputs n × ℝ =>
          chainStep2' q.1 q.2 (c₂ - δ₂) * chainStep2' q.1 q.2 (c₂ + δ₂)) (I₀, lam)
        have hden := j1 lam ((hK1m lam).mp hlam)
        exact (continuousAt_chainStep2'_fixed I₀ lam (c₂ - δ₂) hden).mul
          (continuousAt_chainStep2'_fixed I₀ lam (c₂ + δ₂) hden))
      (fun lam hlam => j3 lam ((hK1m lam).mp hlam))
  -- (b) `yNBY` nonvanishing, uniform over `K₁`
  obtain ⟨Ub, hUb, hUb'⟩ :=
    exists_nhds_forall_ne (K := K₁) hK1
      (φ := fun I lam => yNBY (chainP I lam) I.g) continuous_joint_den1
      (fun lam hlam => j1 lam ((hK1m lam).mp hlam))
  -- (c) step-3 sign, uniform over `K₁ × K₂`
  obtain ⟨Uc, hUc, hUc'⟩ :=
    exists_nhds_forall_lt_of_continuousAt (K := K₁ ×ˢ K₂) (hK1.prod hK2)
      (φ := fun I y => chainStep3' I y.1 y.2 (c₃ - δ₃) * chainStep3' I y.1 y.2 (c₃ + δ₃))
      (x₀ := I₀)
      (fun y hy => by
        change ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) =>
          chainStep3' q.1 q.2.1 q.2.2 (c₃ - δ₃) *
            chainStep3' q.1 q.2.1 q.2.2 (c₃ + δ₃)) (I₀, y)
        obtain ⟨hl, hx⟩ := hy
        have hden := j1 y.1 ((hK1m y.1).mp hl)
        exact (continuousAt_chainStep3'_fixed I₀ y.1 y.2 (c₃ - δ₃) hden
            (j2 y.1 (c₃ - δ₃) ((hK1m y.1).mp hl) (by
              rw [show c₃ - δ₃ - c₃ = -δ₃ by ring, abs_neg, abs_of_pos hδ₃pos]))).mul
          (continuousAt_chainStep3'_fixed I₀ y.1 y.2 (c₃ + δ₃) hden
            (j2 y.1 (c₃ + δ₃) ((hK1m y.1).mp hl) (by
              rw [show c₃ + δ₃ - c₃ = δ₃ by ring, abs_of_pos hδ₃pos]))))
      (fun y hy => by
        obtain ⟨hl, hx⟩ := hy
        exact j4 y.1 y.2 ((hK1m y.1).mp hl) ((hK2m y.2).mp hx))
  -- (d) step-3 denominator nonvanishing, uniform over `K₁ × K₃`
  obtain ⟨Ud, hUd, hUd'⟩ :=
    exists_nhds_forall_ne_of_continuousAt (K := K₁ ×ˢ K₃) (hK1.prod hK3)
      (φ := fun I y => yBdotY (chainP I y.1) (chainD I y.1 y.2) (chainD I y.1 y.2))
      (x₀ := I₀)
      (fun y hy => by
        change ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ) =>
          yBdotY (chainP q.1 q.2.1) (chainD q.1 q.2.1 q.2.2)
            (chainD q.1 q.2.1 q.2.2)) (I₀, y)
        exact continuousAt_den2 I₀ y.1 y.2 (j1 y.1 ((hK1m y.1).mp hy.1)))
      (fun y hy => j2 y.1 y.2 ((hK1m y.1).mp hy.1) ((hK3m y.2).mp hy.2))
  -- (e) step-4 sign, uniform over `K₁ × (K₂ × K₃)`
  obtain ⟨Ue, hUe, hUe'⟩ :=
    exists_nhds_forall_lt_of_continuousAt (K := K₁ ×ˢ (K₂ ×ˢ K₃)) (hK1.prod (hK2.prod hK3))
      (φ := fun I y => chainStep4' I y.1 y.2.1 y.2.2 (c₄ - δ₄) *
        chainStep4' I y.1 y.2.1 y.2.2 (c₄ + δ₄))
      (x₀ := I₀)
      (fun (y : ℝ × ℝ × ℝ) hy => by
        change ContinuousAt (fun q : ChainYInputs n × (ℝ × ℝ × ℝ) =>
          chainStep4' q.1 q.2.1 q.2.2.1 q.2.2.2 (c₄ - δ₄) *
            chainStep4' q.1 q.2.1 q.2.2.1 q.2.2.2 (c₄ + δ₄)) (I₀, y)
        have hden := j1 y.1 ((hK1m y.1).mp hy.1)
        exact (continuousAt_chainStep4'_fixed I₀ y.1 y.2.1 y.2.2 (c₄ - δ₄) hden
            (j2 y.1 y.2.2 ((hK1m y.1).mp hy.1) ((hK3m y.2.2).mp hy.2.2))).mul
          (continuousAt_chainStep4'_fixed I₀ y.1 y.2.1 y.2.2 (c₄ + δ₄) hden
            (j2 y.1 y.2.2 ((hK1m y.1).mp hy.1) ((hK3m y.2.2).mp hy.2.2))))
      (fun (y : ℝ × ℝ × ℝ) hy => by
        exact j5 y.1 y.2.1 y.2.2 ((hK1m y.1).mp hy.1) ((hK2m y.2.1).mp hy.2.1)
          ((hK3m y.2.2).mp hy.2.2))
  -- (f) step-1 sign at the two fixed points
  have hf_cont : Continuous (fun I : ChainYInputs n =>
      chainStep1' I (c₁ - δ₁) * chainStep1' I (c₁ + δ₁)) := by
    simp only [chainStep1', chainStep1, psumY, psumFinY, ChainYInputs.a, ChainYInputs.b,
      Pi.add_apply, Pi.smul_apply]
    fun_prop
  have hf_val : chainStep1' I₀ (c₁ - δ₁) * chainStep1' I₀ (c₁ + δ₁) < 0 :=
    hs1 δ₁ hδ₁pos hδ₁ltε
  set Uf : Set (ChainYInputs n) :=
    {I | chainStep1' I (c₁ - δ₁) * chainStep1' I (c₁ + δ₁) < 0} with hUfdef
  have hUf : Uf ∈ nhds I₀ := by
    rw [hUfdef]
    exact hf_cont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_val)
  -- ## Assemble the neighbourhood and apply the forward IVT lemma
  have hV : (Ua ∩ Ub ∩ Uc ∩ Ud ∩ Ue ∩ Uf) ∈ nhds I₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem hUa hUb) hUc) hUd) hUe) hUf
  refine ⟨interior (Ua ∩ Ub ∩ Uc ∩ Ud ∩ Ue ∩ Uf), isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hV, ?_⟩
  intro I hI
  have hIV : I ∈ Ua ∩ Ub ∩ Uc ∩ Ud ∩ Ue ∩ Uf := interior_subset hI
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inter_iff,
    Set.mem_inter_iff] at hIV
  obtain ⟨⟨⟨⟨⟨hIa, hIb⟩, hIc⟩, hId⟩, hIe⟩, hIf⟩ := hIV
  obtain ⟨lam, x, mu, kappa, hlam, hx, hmu, hkappa, e1, e2, e3, e4⟩ :=
    exists_chain_roots_at_centre I c₁ c₂ c₃ c₄ δ₁ δ₂ δ₃ δ₄
      ⟨hδ₁pos, hδ₂pos, hδ₃pos, hδ₄pos⟩
      (by simpa [hUfdef] using hIf)
      (fun lam hl => hUa' I hIa lam ((hK1m lam).mpr (le_of_lt hl)))
      (fun lam x hl hx => hUc' I hIc (lam, x) ⟨(hK1m lam).mpr (le_of_lt hl),
        (hK2m x).mpr (le_of_lt hx)⟩)
      (fun lam x mu hl hx hm => hUe' I hIe (lam, (x, mu))
        ⟨(hK1m lam).mpr (le_of_lt hl), (hK2m x).mpr (le_of_lt hx),
          (hK3m mu).mpr (le_of_lt hm)⟩)
      (fun lam hl => hUb' I hIb lam ((hK1m lam).mpr hl))
      (fun lam x mu hl hx hm => hUd' I hId (lam, mu)
        ⟨(hK1m lam).mpr hl, (hK3m mu).mpr hm⟩)
  exact ⟨lam, x, mu, kappa, lt_trans hlam hδ₁ltε, lt_trans hx hδ₂ltε,
    lt_trans hmu hδ₃ltε, lt_trans hkappa hδ₄lt, e1, e2, e3, e4,
    hUb' I hIb lam ((hK1m lam).mpr (le_of_lt hlam)),
    hUd' I hId (lam, mu)
      ⟨(hK1m lam).mpr (le_of_lt hlam), (hK3m mu).mpr (le_of_lt hmu)⟩⟩

end

end Pconstructible
