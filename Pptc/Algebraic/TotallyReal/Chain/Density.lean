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

import Pptc.Algebraic.TotallyReal.Chain.StepPolynomials
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue

/-! # Pptc.Algebraic.TotallyReal.Chain.Density

The odd Tschirnhaus lemma: a P-constructible `b`-vector whose y-vector has
`S₁ = S₃ = S₅ = 0` and distinct entries (`exists_oddTschirnhaus`).

## What is being built

Let `X = V ∩ {S₃ = 0}` be the set of y-vectors with `S₁ = S₃ = 0`, where `V = {S₁ = 0}`
and `S_k(y) = Σᵢ yᵢ^k`. The goal is a y-vector `y ∈ X` with `S₅(y) = 0` whose entries are
pairwise distinct, reached from a P-constructible `b`-vector. Newton
(`Algebraic/TotallyReal/Newton.lean`) then turns that into the resolvent shape
`t·R(t²) − e₇` resp. `Q(t²) − e₇·t`, which `TotallyReal/RootExtraction.lean` inverts.

| step | equation | degree |
|---|---|---|
| 1 | `S₃(a + λ b) = 0` | 3 |
| 2 | `Q(w̃₁ + x w̃₂) = 0`, with `w̃ⱼ = Ywⱼ − (⟨YP², Ywⱼ⟩/⟨YP², Yg⟩)·Yg` | 2 |
| 3 | `S₃(pt(μ)) = 0`, with `pt(μ) = Yq₀ − (2⟨YP, Yq₀, d⟩/⟨YP, d, d⟩)·d`, `d = μ w̃₁ + w̃₃` | 6 |
| 4 | `S₅(YP + κ v) = 0` | 5 |

Steps 1–3 put the whole line `YP + κ v` inside `X`; step 4 cuts that line with `S₅ = 0`.

## Why the degrees are what they are

The forms `S_k` and the conic `Q_P` live in *y-space*, and the `y`-vectors are affine in
the six inputs with P-constructible scalars, so each step is a genuine polynomial in the
step variable: `S₃` is cubic, `Q_P` is quadratic in `x` (it is a quadratic form
evaluated at an affine function of `x`), step 3 is `S₃` of a rational function of a
degree-1-in-`μ` direction — so after clearing the denominator `⟨P, d(μ), d(μ)⟩³`, which is
degree `≤ 6` — and `S₅` is quintic. `chainStep3Cleared` is the polynomial form;
`root_Pconstructible_le_six_coeffs` is the engine that `≤ 6` demands.

## Non-degeneracy

`chainProjN` and `chainConicPt` divide, so the chain is only defined near configurations
with `⟨YP², Yg⟩ ≠ 0` and `⟨YP, d, d⟩ ≠ 0`. Both are open conditions and both hold at the
certified centres (`⟨P², g⟩ = 244` for `n = 7` and `71/2` for `n = 8`).

## The chain is written twice

Once in y-space (`ChainYInputs`, `chainStepᵢ`) — that is what the algebra, the
certificate and the openness argument talk about, and what the rational centre data of
PLAN §2.4 describes. Once as a lift to `b`-vectors (`ChainBInputs`, `ChainB.out`) — that
is what carries P-constructibility, since the input y-vectors are generally *not*
P-constructible entrywise while the `b`-vectors are. `chainBLift_yvec` says the two
agree.

## A note on names

The four step roots are called `lam`, `x`, `mu`, `kappa` rather than `λ`, `x`, `μ`, `κ`,
because `λ` is a reserved token in Lean 4 and cannot be used as a binder name.
-/

namespace Pconstructible

open Polynomial

noncomputable section

variable {n : ℕ}

/-! #### The `b`-space density argument -/

/-- `b ↦ chainBtoY αs b` is onto: `yvec αs` is a bijection of the two vector spaces, so every

y-space input is the image of a `b`-input. This is the one place surjectivity is used: it is

what makes the open set `(chainBtoY αs) ⁻¹' U` of `b`-inputs nonempty. -/
private theorem chainBtoY_surjective {m : ℕ} {αs : Fin m → ℝ} (hnd : Function.Injective αs)
    (Y : ChainYInputs m) : ∃ I : ChainBInputs m, chainBtoY αs I = Y := by
  obtain ⟨A, B, C, D, E, F⟩ := Y
  obtain ⟨b₁, h₁⟩ : ∃ b : Fin m → ℝ, yvec αs b = A := yvecL_surjective hnd A
  obtain ⟨b₂, h₂⟩ : ∃ b : Fin m → ℝ, yvec αs b = B := yvecL_surjective hnd B
  obtain ⟨b₃, h₃⟩ : ∃ b : Fin m → ℝ, yvec αs b = C := yvecL_surjective hnd C
  obtain ⟨b₄, h₄⟩ : ∃ b : Fin m → ℝ, yvec αs b = D := yvecL_surjective hnd D
  obtain ⟨b₅, h₅⟩ : ∃ b : Fin m → ℝ, yvec αs b = E := yvecL_surjective hnd E
  obtain ⟨b₆, h₆⟩ : ∃ b : Fin m → ℝ, yvec αs b = F := yvecL_surjective hnd F
  refine ⟨(b₁, (b₂, (b₃, (b₄, (b₅, b₆))))), ?_⟩
  unfold chainBtoY
  simp only [Prod.mk.injEq]
  simp [h₁, h₂, h₃, h₄, h₅, h₆]

/-- `b ↦ yvec αs b` is continuous: each entry is a finite sum of products of continuous functions,
and a map into a `Pi` type is continuous when all of its entries are. -/
private theorem continuous_yvec {m : ℕ} (αs : Fin m → ℝ) :
    Continuous fun b : Fin m → ℝ => yvec αs b := by
  refine continuous_pi fun i => ?_
  simp only [yvec]
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const

/-- `I ↦ chainBtoY αs I` is continuous: it is the six-fold product of the continuous map
`b ↦ yvec αs b` with the coordinate projections. -/
private theorem continuous_chainBtoY {m : ℕ} (αs : Fin m → ℝ) :
    Continuous (chainBtoY (n := m) αs) := by
  have hyv : Continuous fun b : Fin m → ℝ => yvec αs b := continuous_yvec αs
  unfold chainBtoY
  exact (hyv.comp continuous_fst).prodMk
    ((hyv.comp continuous_snd.fst).prodMk
      ((hyv.comp continuous_snd.snd.fst).prodMk
        ((hyv.comp continuous_snd.snd.snd.fst).prodMk
          ((hyv.comp continuous_snd.snd.snd.snd.fst).prodMk
            (hyv.comp continuous_snd.snd.snd.snd.snd)))))

/-- **Density, for an arbitrary continuous map into y-space.** The six-step argument of
the P-constructible `b`-input density proof, with `chainBtoY αs` replaced by an arbitrary
continuous `G`.
Fixing five slots and varying the sixth is a continuous map (a `G`-preimage of a slice), so
each slice of the open set is open and nonempty, and density of rational vectors fills it
with a P-constructible slot. -/
private theorem exists_PC_tuple_mem {m : ℕ} {G : ChainYInputs m → ChainYInputs m}
    {U : Set (ChainYInputs m)} (hG : Continuous G) (hU : IsOpen U)
    (hne : ∃ I : ChainYInputs m, G I ∈ U) :
    ∃ I : ChainYInputs m,
      (∀ k, PConstructible (I.a k)) ∧ (∀ k, PConstructible (I.b k)) ∧
      (∀ k, PConstructible (I.g k)) ∧ (∀ k, PConstructible (I.w1 k)) ∧
      (∀ k, PConstructible (I.w2 k)) ∧ (∀ k, PConstructible (I.w3 k)) ∧ G I ∈ U := by
  obtain ⟨I₀, hI₀⟩ := hne
  obtain ⟨B₁, B₂, B₃, B₄, B₅, B₆⟩ := I₀
  have hmem : G (B₁, (B₂, (B₃, (B₄, (B₅, B₆))))) ∈ U := hI₀
  have g₁ : Continuous fun v : Fin m → ℝ => G (v, (B₂, (B₃, (B₄, (B₅, B₆))))) :=
    hG.comp (continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const)))))
  obtain ⟨b₁, hb₁, hd₁⟩ :=
    exists_Pconstructible_mem_isOpen (hU.preimage g₁) ⟨B₁, Set.mem_preimage.mpr hmem⟩
  have h₁ : G (b₁, (B₂, (B₃, (B₄, (B₅, B₆))))) ∈ U := Set.mem_preimage.mp hd₁
  have g₂ : Continuous fun v : Fin m → ℝ => G (b₁, (v, (B₃, (B₄, (B₅, B₆))))) :=
    hG.comp (continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const)))))
  obtain ⟨b₂, hb₂, hd₂⟩ :=
    exists_Pconstructible_mem_isOpen (hU.preimage g₂) ⟨B₂, Set.mem_preimage.mpr h₁⟩
  have h₂ : G (b₁, (b₂, (B₃, (B₄, (B₅, B₆))))) ∈ U := Set.mem_preimage.mp hd₂
  have g₃ : Continuous fun v : Fin m → ℝ => G (b₁, (b₂, (v, (B₄, (B₅, B₆))))) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const)))))
  obtain ⟨b₃, hb₃, hd₃⟩ :=
    exists_Pconstructible_mem_isOpen (hU.preimage g₃) ⟨B₃, Set.mem_preimage.mpr h₂⟩
  have h₃ : G (b₁, (b₂, (b₃, (B₄, (B₅, B₆))))) ∈ U := Set.mem_preimage.mp hd₃
  have g₄ : Continuous fun v : Fin m → ℝ => G (b₁, (b₂, (b₃, (v, (B₅, B₆))))) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)))))
  obtain ⟨b₄, hb₄, hd₄⟩ :=
    exists_Pconstructible_mem_isOpen (hU.preimage g₄) ⟨B₄, Set.mem_preimage.mpr h₃⟩
  have h₄ : G (b₁, (b₂, (b₃, (b₄, (B₅, B₆))))) ∈ U := Set.mem_preimage.mp hd₄
  have g₅ : Continuous fun v : Fin m → ℝ => G (b₁, (b₂, (b₃, (b₄, (v, B₆))))) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))))
  obtain ⟨b₅, hb₅, hd₅⟩ :=
    exists_Pconstructible_mem_isOpen (hU.preimage g₅) ⟨B₅, Set.mem_preimage.mpr h₄⟩
  have h₅ : G (b₁, (b₂, (b₃, (b₄, (b₅, B₆))))) ∈ U := Set.mem_preimage.mp hd₅
  have g₆ : Continuous fun v : Fin m → ℝ => G (b₁, (b₂, (b₃, (b₄, (b₅, v))))) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
  obtain ⟨b₆, hb₆, hd₆⟩ :=
    exists_Pconstructible_mem_isOpen (hU.preimage g₆) ⟨B₆, Set.mem_preimage.mpr h₅⟩
  exact ⟨(b₁, (b₂, (b₃, (b₄, (b₅, b₆))))), fun k => hb₁ k, fun k => hb₂ k, fun k => hb₃ k,
    fun k => hb₄ k, fun k => hb₅ k, fun k => hb₆ k, Set.mem_preimage.mp hd₆⟩

/-! ### The trace correction onto `V = {S₁ = 0}` -/

/-- Subtract `S₁(y(b))/m` from the `0`-th coordinate of `b`. This is the per-slot correction of
`YSpace.exists_b_Pconstructible_near`, packaged on its own; by construction the corrected
`y`-vector lies in `V = {S₁ = 0}`. -/
def correctSlot {m : ℕ} (αs : Fin m → ℝ) (hm : 0 < m) (b : Fin m → ℝ) : Fin m → ℝ :=
  bcorrect b ⟨0, hm⟩ (psumY (yvec αs b) 1 / m)

/-- Apply `correctSlot` to all six slots of a `b`-input. -/
def correctAll {m : ℕ} (αs : Fin m → ℝ) (hm : 0 < m) (I : ChainBInputs m) : ChainBInputs m :=
  (correctSlot αs hm I.1, correctSlot αs hm I.2.1, correctSlot αs hm I.2.2.1,
    correctSlot αs hm I.2.2.2.1, correctSlot αs hm I.2.2.2.2.1, correctSlot αs hm I.2.2.2.2.2)

/-- `chainBtoY αs` after the trace correction on every slot. Its image is exactly the set of
y-space inputs all six of whose slots have vanishing first power sum. -/
def correctPhi {m : ℕ} (αs : Fin m → ℝ) (hm : 0 < m) : ChainBInputs m → ChainYInputs m :=
  fun I => chainBtoY αs (correctAll αs hm I)

private theorem continuous_correctSlot {m : ℕ} {αs : Fin m → ℝ} (hm : 0 < m) :
    Continuous (correctSlot αs hm) := by
  have hyv : ∀ i : Fin m, Continuous fun b : Fin m → ℝ => yvec αs b i := by
    intro i
    simp only [yvec]
    exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
  have hpc : Continuous fun b : Fin m → ℝ => psumY (yvec αs b) 1 := by
    simp only [psumY, psumFinY]
    refine continuous_finsetSum _ fun i _ => ?_
    simpa using (hyv i).pow 1
  have hc : Continuous fun b : Fin m → ℝ => psumY (yvec αs b) 1 / m := hpc.div_const _
  unfold correctSlot
  refine continuous_pi fun k => ?_
  by_cases hk : k = (⟨0, hm⟩ : Fin m)
  · have heq : (fun b : Fin m → ℝ => bcorrect b ⟨0, hm⟩ (psumY (yvec αs b) 1 / m) k)
        = fun b : Fin m → ℝ => b k - psumY (yvec αs b) 1 / m := by
      funext b
      simp only [bcorrect, hk, if_true]
    rw [heq]
    exact (continuous_apply k).sub hc
  · have heq : (fun b : Fin m → ℝ => bcorrect b ⟨0, hm⟩ (psumY (yvec αs b) 1 / m) k)
        = fun b : Fin m → ℝ => b k := by
      funext b
      simp only [bcorrect, hk, if_false, sub_zero]
    rw [heq]
    exact continuous_apply k

private theorem continuous_correctAll {m : ℕ} {αs : Fin m → ℝ} (hm : 0 < m) :
    Continuous (correctAll αs hm) := by
  have hcs : Continuous (correctSlot αs hm) := continuous_correctSlot hm
  unfold correctAll
  exact (hcs.comp continuous_fst).prodMk
    ((hcs.comp continuous_snd.fst).prodMk
      ((hcs.comp continuous_snd.snd.fst).prodMk
        ((hcs.comp continuous_snd.snd.snd.fst).prodMk
          ((hcs.comp continuous_snd.snd.snd.snd.fst).prodMk
            (hcs.comp continuous_snd.snd.snd.snd.snd)))))

private theorem continuous_correctPhi {m : ℕ} {αs : Fin m → ℝ} (hm : 0 < m) :
    Continuous (correctPhi αs hm) :=
  (continuous_chainBtoY αs).comp (continuous_correctAll hm)

private theorem psumY_yvec_correctSlot {m : ℕ} {αs : Fin m → ℝ} (hm : 0 < m)
    (b : Fin m → ℝ) : psumY (yvec αs (correctSlot αs hm b)) 1 = 0 := by
  have h1 : yvec αs (correctSlot αs hm b)
      = fun i => yvec αs b i - psumY (yvec αs b) 1 / m := by
    funext i
    unfold correctSlot
    rw [yvec_correct]
    simp
  rw [h1]
  simp only [psumY, psumFinY, pow_one, Finset.sum_sub_distrib]
  have h2 : (∑ i : Fin m, (∑ x, yvec αs b x) / (m : ℝ)) = ∑ x, yvec αs b x := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    field_simp
  rw [h2]
  ring

private theorem correctSlot_eq_self {m : ℕ} {αs : Fin m → ℝ} {hm : 0 < m} {b : Fin m → ℝ}
    (h : psumY (yvec αs b) 1 = 0) : correctSlot αs hm b = b := by
  funext k
  unfold correctSlot bcorrect
  rw [h]
  simp

private theorem correctSlot_Pconstructible {m : ℕ} {q : ℝ[X]} {αs : Fin m → ℝ}
    {b : Fin m → ℝ} (hm : 0 < m) (hmon : q.Monic) (hnat : q.natDegree = m)
    (hsep : q.Separable) (hcoef : ∀ k, PConstructible (q.coeff k))
    (hαs : ∀ i : Fin m, q.eval (αs i) = 0) (hnd : Function.Injective αs)
    (hb : ∀ k, PConstructible (b k)) : ∀ k, PConstructible (correctSlot αs hm b k) := by
  intro k
  have hpc : PConstructible (psumY (yvec αs b) 1) :=
    psum_yvec_Pconstructible hmon hm hnat hsep hcoef hαs hnd hb 1
  by_cases hk : k = (⟨0, hm⟩ : Fin m)
  · unfold correctSlot bcorrect
    rw [if_pos hk]
    exact PConstructible.sub (hb k) (PConstructible.div hpc (nat_Pconstructible m))
  · unfold correctSlot bcorrect
    rw [if_neg hk]
    simp only [sub_zero]
    exact hb k

/-- **PLAN-addendum §2.3 / §3 item E.** Every nonempty open set of y-space inputs meeting
`V⁶ = {all six slots have S₁ = 0}` contains the `chainBtoY`-image of a P-constructible
`b`-input whose six y-slots lie in `V`. The trace correction `correctAll` retracts onto the
preimage of `V⁶`, so running the six-step density argument for the composite
`correctPhi = chainBtoY ∘ correctAll` and correcting the result yields both P-constructible
entries and the six linear conditions. -/
theorem exists_PC_inputs_s1 {m : ℕ} {q : ℝ[X]} {αs : Fin m → ℝ} {U : Set (ChainYInputs m)}
    (hm : 0 < m) (hU : IsOpen U)
    (hne : (U ∩ {Y : ChainYInputs m | psumY Y.a 1 = 0 ∧ psumY Y.b 1 = 0 ∧ psumY Y.g 1 = 0 ∧
        psumY Y.w1 1 = 0 ∧ psumY Y.w2 1 = 0 ∧ psumY Y.w3 1 = 0}).Nonempty)
    (hmon : q.Monic) (hnat : q.natDegree = m) (hsep : q.Separable)
    (hcoef : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin m, q.eval (αs i) = 0)
    (hnd : Function.Injective αs) :
    ∃ I : ChainBInputs m, (∀ k, PConstructible (I.a k)) ∧ (∀ k, PConstructible (I.b k)) ∧
      (∀ k, PConstructible (I.g k)) ∧ (∀ k, PConstructible (I.w1 k)) ∧
      (∀ k, PConstructible (I.w2 k)) ∧ (∀ k, PConstructible (I.w3 k)) ∧
      chainBtoY αs I ∈ U ∧ psumY (yvec αs I.a) 1 = 0 ∧ psumY (yvec αs I.b) 1 = 0 ∧
      psumY (yvec αs I.g) 1 = 0 ∧ psumY (yvec αs I.w1) 1 = 0 ∧
      psumY (yvec αs I.w2) 1 = 0 ∧ psumY (yvec αs I.w3) 1 = 0 := by
  have hneG : ∃ I : ChainYInputs m, correctPhi αs hm I ∈ U := by
    obtain ⟨Y, hYU, hYV⟩ := hne
    obtain ⟨hYa, hYb, hYg, hYw1, hYw2, hYw3⟩ := hYV
    obtain ⟨I, hI⟩ := chainBtoY_surjective hnd Y
    refine ⟨I, ?_⟩
    have e1 : yvec αs I.1 = Y.a := by
      simpa [chainBtoY, ChainYInputs.a] using congrArg (fun Z : ChainYInputs m => Z.1) hI
    have e2 : yvec αs I.2.1 = Y.b := by
      simpa [chainBtoY, ChainYInputs.b] using congrArg (fun Z : ChainYInputs m => Z.2.1) hI
    have e3 : yvec αs I.2.2.1 = Y.g := by
      simpa [chainBtoY, ChainYInputs.g] using congrArg (fun Z : ChainYInputs m => Z.2.2.1) hI
    have e4 : yvec αs I.2.2.2.1 = Y.w1 := by
      simpa [chainBtoY, ChainYInputs.w1] using
        congrArg (fun Z : ChainYInputs m => Z.2.2.2.1) hI
    have e5 : yvec αs I.2.2.2.2.1 = Y.w2 := by
      simpa [chainBtoY, ChainYInputs.w2] using
        congrArg (fun Z : ChainYInputs m => Z.2.2.2.2.1) hI
    have e6 : yvec αs I.2.2.2.2.2 = Y.w3 := by
      simpa [chainBtoY, ChainYInputs.w3] using
        congrArg (fun Z : ChainYInputs m => Z.2.2.2.2.2) hI
    have h1 : psumY (yvec αs I.1) 1 = 0 := by rw [e1]; exact hYa
    have h2 : psumY (yvec αs I.2.1) 1 = 0 := by rw [e2]; exact hYb
    have h3 : psumY (yvec αs I.2.2.1) 1 = 0 := by rw [e3]; exact hYg
    have h4 : psumY (yvec αs I.2.2.2.1) 1 = 0 := by rw [e4]; exact hYw1
    have h5 : psumY (yvec αs I.2.2.2.2.1) 1 = 0 := by rw [e5]; exact hYw2
    have h6 : psumY (yvec αs I.2.2.2.2.2) 1 = 0 := by rw [e6]; exact hYw3
    have hfix : correctAll αs hm I = I := by
      unfold correctAll
      rw [correctSlot_eq_self (hm := hm) h1, correctSlot_eq_self (hm := hm) h2,
        correctSlot_eq_self (hm := hm) h3, correctSlot_eq_self (hm := hm) h4,
        correctSlot_eq_self (hm := hm) h5, correctSlot_eq_self (hm := hm) h6]
    unfold correctPhi
    rw [hfix, hI]
    exact hYU
  obtain ⟨I, hIa, hIb, hIg, hIw1, hIw2, hIw3, hIU⟩ :=
    exists_PC_tuple_mem (continuous_correctPhi hm) hU hneG
  refine ⟨correctAll αs hm I, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact correctSlot_Pconstructible hm hmon hnat hsep hcoef hαs hnd hIa k
  · intro k; exact correctSlot_Pconstructible hm hmon hnat hsep hcoef hαs hnd hIb k
  · intro k; exact correctSlot_Pconstructible hm hmon hnat hsep hcoef hαs hnd hIg k
  · intro k; exact correctSlot_Pconstructible hm hmon hnat hsep hcoef hαs hnd hIw1 k
  · intro k; exact correctSlot_Pconstructible hm hmon hnat hsep hcoef hαs hnd hIw2 k
  · intro k; exact correctSlot_Pconstructible hm hmon hnat hsep hcoef hαs hnd hIw3 k
  · exact hIU
  · exact psumY_yvec_correctSlot hm I.1
  · exact psumY_yvec_correctSlot hm I.2.1
  · exact psumY_yvec_correctSlot hm I.2.2.1
  · exact psumY_yvec_correctSlot hm I.2.2.2.1
  · exact psumY_yvec_correctSlot hm I.2.2.2.2.1
  · exact psumY_yvec_correctSlot hm I.2.2.2.2.2

/-- **The assembly, given an open set of good y-space inputs carrying the four nonzero-step
witnesses.** `exists_PC_inputs_s1` puts a `b`-input `I` with P-constructible entries inside the
good open set `U` and with all six y-slots in `V = {S₁ = 0}`; the four nonzero-step witnesses
then make the step roots `lam x mu kappa` P-constructible via `stepRoots_Pconstructible`, and
`chainBLift_Pconstructible_of_roots` lifts them to the output `b`-vector. `chainBLift_yvec`
identifies that output's y-vector with the chain output, so `ChainGood` together with the input
`S₁ = 0` transfers `Function.Injective` and `S₁ = S₃ = S₅ = 0` to it.

`hgood` is exactly the conclusion of `exists_open_good7`/`exists_open_good8`. -/
private theorem exists_b_good_of_PC_roots {q : ℝ[X]} {αs : Fin n → ℝ} {U : Set (ChainYInputs n)}
    (hU : IsOpen U)
    (hneU : (U ∩ {Y : ChainYInputs n | psumY Y.a 1 = 0 ∧ psumY Y.b 1 = 0 ∧
      psumY Y.g 1 = 0 ∧ psumY Y.w1 1 = 0 ∧ psumY Y.w2 1 = 0 ∧ psumY Y.w3 1 = 0}).Nonempty)
    (hgood : ∀ Y ∈ U, ∃ lam x mu kappa : ℝ, ChainGood Y lam x mu kappa ∧
      (∃ t : ℝ, chainStep1' Y t ≠ 0) ∧
      (∃ t : ℝ, chainStep2' Y lam t ≠ 0) ∧
      (∃ t : ℝ, chainStep3Cleared (chainP Y lam) (chainQ0 Y lam x)
          (t • chainW1 Y lam + chainW3 Y lam) ≠ 0) ∧
      (∃ t : ℝ, chainStep4' Y lam x mu t ≠ 0))
    (hmon : q.Monic) (hpos : 0 < n) (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoeff : ∀ k, PConstructible (q.coeff k)) (hαs : ∀ i : Fin n, q.eval (αs i) = 0)
    (hnd : Function.Injective αs) :
    ∃ b : Fin n → ℝ, (∀ k, PConstructible (b k)) ∧ Function.Injective (yvec αs b) ∧
      psumY (yvec αs b) 1 = 0 ∧ psumY (yvec αs b) 3 = 0 ∧ psumY (yvec αs b) 5 = 0 := by
  obtain ⟨I, hIa, hIb, hIg, hIw1, hIw2, hIw3, hIU, hVa, hVb, hVg, hVw1, hVw2, hVw3⟩ :=
    exists_PC_inputs_s1 hpos hU hneU hmon hnat hsep hcoeff hαs hnd
  obtain ⟨lam, x, mu, kappa, hchain, hne1, hne2, hne3, hne4⟩ := hgood (chainBtoY αs I) hIU
  have hI6 : ∀ k, PConstructible (I.a k) ∧ PConstructible (I.b k) ∧ PConstructible (I.g k) ∧
      PConstructible (I.w1 k) ∧ PConstructible (I.w2 k) ∧ PConstructible (I.w3 k) :=
    fun k => ⟨hIa k, hIb k, hIg k, hIw1 k, hIw2 k, hIw3 k⟩
  have hroots : PConstructible lam ∧ PConstructible x ∧ PConstructible mu ∧
      PConstructible kappa :=
    stepRoots_Pconstructible hmon hpos hnat hsep hcoeff hαs hnd hI6 lam x mu kappa hchain
      hne1 hne2 hne3 hne4
  have hpcout : ∀ k, PConstructible (ChainB.out αs I lam x mu kappa k) :=
    chainBLift_Pconstructible_of_roots hmon hpos hnat hsep hcoeff hαs hnd hI6 lam x mu kappa
      hroots
  have hden1 : yNB αs (ChainB.P I lam) I.g ≠ 0 := by
    rw [yNB_eq_yNBY, ChainB.yvec_P αs I lam]
    exact hchain.2.2.2.2.1
  have hden2 : yBdot αs (ChainB.P I lam) (ChainB.D αs I lam mu) (ChainB.D αs I lam mu) ≠ 0 := by
    rw [yBdot_eq_yBdotY, ChainB.yvec_P αs I lam, ChainB.yvec_D αs I lam mu hden1]
    exact hchain.2.2.2.2.2.1
  have key : yvec αs (ChainB.out αs I lam x mu kappa) = chainY (chainBtoY αs I) lam x mu kappa :=
    chainBLift_yvec αs I lam x mu kappa hden1 hden2
  refine ⟨ChainB.out αs I lam x mu kappa, hpcout, ?_, ?_, ?_, ?_⟩
  · rw [key]
    exact hchain.2.2.2.2.2.2
  · rw [key]
    exact chainY_psumY_one_eq (I := chainBtoY αs I) hVa hVb hVg hVw1 hVw2 hVw3
  · rw [key]
    exact chainY_psumY_cube_eq hchain.1 hchain.2.1 hchain.2.2.1 hchain.2.2.2.2.1
      hchain.2.2.2.2.2.1
  · rw [key, ← chainStep4'_psumY_eq]
    exact hchain.2.2.2.1

/-! ### The odd Tschirnhaus lemma -/



/-- **The odd Tschirnhaus lemma.** For `n ∈ {7, 8}` and `q` monic of degree `n` with
P-constructible coefficients and pairwise distinct real roots, there is a P-constructible
`b`-vector whose y-vector has vanishing `S₁, S₃, S₅` and pairwise distinct entries.

**Route.** `exists_open_good7` / `exists_open_good8` give an open set `U` of good y-space
inputs containing the rational centre `centre7`/`centre8`, in which every member has a good
chain together with the four nonzero-step witnesses. The centre lies in `V = {all six slots
have S₁ = 0}` by `centre7_s1`/`centre8_s1`, so `U ∩ V` is nonempty; `exists_PC_inputs_s1`
then produces a `b`-input with P-constructible entries, with all six y-slots in `V`, and with
`chainBtoY αs I ∈ U`. `exists_b_good_of_PC_roots` closes the remaining steps: the nonzero-step
witnesses make the four step roots P-constructible, `chainBLift_Pconstructible_of_roots` lifts
them to a P-constructible output `b`-vector, `chainBLift_yvec` identifies its y-vector with the
chain output, and `ChainGood` plus `S₁ = 0` gives `Function.Injective` and `S₁ = S₃ = S₅ = 0`. -/
theorem exists_oddTschirnhaus (hn : n = 7 ∨ n = 8) {q : ℝ[X]} (hmon : q.Monic)
    (hnat : q.natDegree = n) (hsep : q.Separable)
    (hcoeff : ∀ k, PConstructible (q.coeff k)) {αs : Fin n → ℝ}
    (hαs : ∀ i : Fin n, q.eval (αs i) = 0) (hnd : Function.Injective αs) :
    ∃ b : Fin n → ℝ, (∀ k, PConstructible (b k)) ∧
      Function.Injective (yvec αs b) ∧ psumY (yvec αs b) 1 = 0 ∧
      psumY (yvec αs b) 3 = 0 ∧ psumY (yvec αs b) 5 = 0 := by
  rcases hn with h7 | h8
  · subst h7
    obtain ⟨U, hU, hc, hgood⟩ := exists_open_good7
    exact exists_b_good_of_PC_roots hU ⟨centre7, hc, centre7_s1⟩ hgood hmon (by norm_num)
      hnat hsep hcoeff hαs hnd
  · subst h8
    obtain ⟨U, hU, hc, hgood⟩ := exists_open_good8
    exact exists_b_good_of_PC_roots hU ⟨centre8, hc, centre8_s1⟩ hgood hmon (by norm_num)
      hnat hsep hcoeff hαs hnd

end



end Pconstructible
