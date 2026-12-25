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
import Pptc.Geometry.Coordinates
import Pptc.Geometry.Intersections
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Algebraic.DegreeAtMost5

Every real root of a polynomial of degree at most 5 with P-constructible coefficients is
P-constructible.
-/

namespace Pconstructible

/-! ### Polynomials with P-constructible coefficients

Everything above solves polynomials with *rational* coefficients. `cubic_bezier` handles
more: its control points are
P-constructible, and the Bernstein basis is an invertible rational change of basis, so
choosing the four abscissae in arithmetic progression makes the curve the graph of an
*arbitrary* cubic with P-constructible coefficients, over any interval with P-constructible
endpoints. That is `cubicGraph_PConstructibleCurve`, and it is what lets the coefficients
leave ℚ.

Two constructions come out of it. Crossing that graph with the horizontal axis solves any
cubic; crossing it with the power curve `y = x ^ n` solves `x ^ n = (cubic in x)` for any
`n > 3`. Together they reach every polynomial of degree at most `5`. Degree `4` needs
nothing beyond a division by the leading coefficient, since everything below `x ^ 4` is
already a cubic. Degree `5` first shifts the variable by `s = p₄ / (5 p₅)` to remove the
`X ^ 4` term — the ordinary depression, which costs nothing in P-constructibility — and
that is what leaves a cubic tail behind.

The pattern behind both this section and the last is the same. Solving `x ^ n = p x` needs
the coefficients between the tail and the leading term to vanish, so with a graph of degree
`d` and `r` coefficients removable by a change of variable,

  `n ≤ d + r + 1`.

Over ℚ that reads `6 + 1 + 1 = 8`: `poly_graph_rat` gives `d = 6`, and only the depression
is rational. Here it reads `3 + 1 + 1 = 5`: the Bézier gives `d = 3`, and the depression again
gives `r = 1`. The Bézier is a cubic graph, so this argument stops at `d = 3`; `poly_graph`
itself now draws P-constructible coefficients up to `d = 6`, which this section does not
use.

Unlike the degree-8 theorem this one takes P-constructible coefficients, so it iterates:
the P-constructible reals are closed under solving any polynomial of degree at most 5 over
themselves. -/

section BezierGraph

open Polynomial

@[pconstructible]
theorem pow_Pconstructible {x : ℝ} (hx : PConstructible x) :
    ∀ n : ℕ, PConstructible (x ^ n)
  | 0 => by simpa using PConstructible.base_one
  | n + 1 => by rw [pow_succ]; exact PConstructible.mul (pow_Pconstructible hx n) hx

/-- The cubic `c₃ x³ + c₂ x² + c₁ x + c₀`. -/
def cubicVal (c₀ c₁ c₂ c₃ x : ℝ) : ℝ := c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀

/-- Its derivative, which is where the Bézier handles go. -/
def cubicDer (c₁ c₂ c₃ x : ℝ) : ℝ := 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁

/-- The graph of that cubic over the interval `[u, v]`. -/
def cubicGraph (c₀ c₁ c₂ c₃ u v : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | u ≤ p.1 ∧ p.1 ≤ v ∧ p.2 = cubicVal c₀ c₁ c₂ c₃ p.1}

theorem cubicVal_Pconstructible {c₀ c₁ c₂ c₃ x : ℝ} (h₀ : PConstructible c₀)
    (h₁ : PConstructible c₁) (h₂ : PConstructible c₂) (h₃ : PConstructible c₃)
    (hx : PConstructible x) : PConstructible (cubicVal c₀ c₁ c₂ c₃ x) := by
  simp only [cubicVal]; pconstructible

theorem cubicDer_Pconstructible {c₁ c₂ c₃ x : ℝ} (h₁ : PConstructible c₁)
    (h₂ : PConstructible c₂) (h₃ : PConstructible c₃) (hx : PConstructible x) :
    PConstructible (cubicDer c₁ c₂ c₃ x) := by
  simp only [cubicDer]; pconstructible

-- Theorem: the graph of a cubic with P-constructible coefficients, over any interval with
-- P-constructible endpoints, is a constructible curve. The control points are the two
-- endpoints of the arc together with the two handles at a third of the tangent.
theorem cubicGraph_PConstructibleCurve {c₀ c₁ c₂ c₃ u v : ℝ}
    (h₀ : PConstructible c₀) (h₁ : PConstructible c₁) (h₂ : PConstructible c₂)
    (h₃ : PConstructible c₃) (hu : PConstructible u) (hv : PConstructible v)
    (huv : u < v) :
    PConstructibleCurve (cubicGraph c₀ c₁ c₂ c₃ u v) := by
  have hvu : v - u ≠ 0 := by linarith
  have hh : PConstructible (v - u) := PConstructible.sub hv hu
  have hthree : PConstructible (3 : ℝ) := three_Pconstructible
  set P₁ : ℝ × ℝ := (u, cubicVal c₀ c₁ c₂ c₃ u) with hP₁
  set P₂ : ℝ × ℝ :=
    (u + (v - u) / 3, cubicVal c₀ c₁ c₂ c₃ u + (v - u) * cubicDer c₁ c₂ c₃ u / 3) with hP₂
  set P₃ : ℝ × ℝ :=
    (v - (v - u) / 3, cubicVal c₀ c₁ c₂ c₃ v - (v - u) * cubicDer c₁ c₂ c₃ v / 3) with hP₃
  set P₄ : ℝ × ℝ := (v, cubicVal c₀ c₁ c₂ c₃ v) with hP₄
  have hbez := PConstructibleCurve.cubic_bezier P₁ P₂ P₃ P₄
    hu (cubicVal_Pconstructible h₀ h₁ h₂ h₃ hu)
    (PConstructible.add hu (PConstructible.div hh hthree))
    (PConstructible.add (cubicVal_Pconstructible h₀ h₁ h₂ h₃ hu)
      (PConstructible.div (PConstructible.mul hh (cubicDer_Pconstructible h₁ h₂ h₃ hu))
        hthree))
    (PConstructible.sub hv (PConstructible.div hh hthree))
    (PConstructible.sub (cubicVal_Pconstructible h₀ h₁ h₂ h₃ hv)
      (PConstructible.div (PConstructible.mul hh (cubicDer_Pconstructible h₁ h₂ h₃ hv))
        hthree))
    hv (cubicVal_Pconstructible h₀ h₁ h₂ h₃ hv)
  -- The Bézier traces exactly the graph: its abscissa is affine in `t` and its ordinate is
  -- the cubic of that abscissa.
  have hparam : ∀ t : ℝ, bezierParam P₁ P₂ P₃ P₄ t =
      (u + (v - u) * t, cubicVal c₀ c₁ c₂ c₃ (u + (v - u) * t)) := by
    intro t
    simp only [bezierParam, hP₁, hP₂, hP₃, hP₄, cubicVal, cubicDer, Prod.mk.injEq]
    constructor <;> ring
  convert hbez using 1
  ext ⟨a, b⟩
  simp only [cubicGraph, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hle, hge, hb⟩
    refine ⟨(a - u) / (v - u), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [hparam]
      have hx : u + (v - u) * ((a - u) / (v - u)) = a := by field_simp; ring
      rw [hx, ← hb]
  · rintro ⟨t, ⟨ht0, ht1⟩, hpt⟩
    rw [hparam t, Prod.mk.injEq] at hpt
    obtain ⟨ha, hb⟩ := hpt
    subst ha
    subst hb
    exact ⟨by nlinarith, by nlinarith, rfl⟩

-- Theorem: crossing the power curve `y = x ^ n` with the graph of a cubic whose
-- coefficients are P-constructible solves `x ^ n = c x`, for a positive root.
theorem powerLaw_cubic_root_pos_Pconstructible {n : ℕ} (hn : 3 < n) {c₀ c₁ c₂ c₃ β : ℝ}
    (h₀ : PConstructible c₀) (h₁ : PConstructible c₁) (h₂ : PConstructible c₂)
    (h₃ : PConstructible c₃) (hβ : 0 < β) (heq : β ^ n = cubicVal c₀ c₁ c₂ c₃ β) :
    PConstructible β := by
  set P : Polynomial ℝ :=
    X ^ n - (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) with hPdef
  have hevalP : ∀ t : ℝ, P.eval t = t ^ n - cubicVal c₀ c₁ c₂ c₃ t := by
    intro t
    simp [hPdef, cubicVal]
  have hPne : P ≠ 0 := by
    intro hc
    have hcn : P.coeff n = 1 := by
      simp [hPdef, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X,
        show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 0 by omega,
        show (1 : ℕ) ≠ n by omega]
    rw [hc] at hcn
    simp at hcn
  have hroot : P.IsRoot β := by
    rw [Polynomial.IsRoot, hevalP, heq, sub_self]
  have hAfin : {t : ℝ | P.IsRoot t ∧ t ≠ β}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hPne).subset (fun t ht => ht.1)
  obtain ⟨q₁, q₂, hq₁b, hq₂a, huniq⟩ := exists_rat_isolating hAfin
  have hT := cubicGraph_PConstructibleCurve h₀ h₁ h₂ h₃
    (rat_Pconstructible q₁) (rat_Pconstructible q₂) (by linarith : (q₁ : ℝ) < q₂)
  refine PConstructible.inter_x (PConstructibleCurve.power_law 1 (n : ℚ)) hT
    (x := β) (y := β ^ n) ?_
  have hpow : ∀ t : ℝ, t ^ (((n : ℚ) : ℝ)) = t ^ n := by
    intro t
    push_cast
    exact Real.rpow_natCast t n
  have hmem : ((β, β ^ n) : ℝ × ℝ) ∈
      {pt : ℝ × ℝ | (0 < pt.1 ∨ (pt.1 = 0 ∧ 0 < (n : ℚ))) ∧
          pt.2 = ((1 : ℚ) : ℝ) * pt.1 ^ (((n : ℚ)) : ℝ)} ∩
        cubicGraph c₀ c₁ c₂ c₃ (q₁ : ℝ) (q₂ : ℝ) := by
    refine ⟨⟨Or.inl hβ, ?_⟩, hq₁b.le, hq₂a.le, heq⟩
    rw [hpow β]
    push_cast
    ring
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cubicGraph, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, hb⟩, hlo, hhi, hgraph⟩
    rw [hpow a] at hb
    norm_num at hb
    have hra : P.IsRoot a := by
      rw [Polynomial.IsRoot, hevalP, ← hgraph, ← hb, sub_self]
    have ha : a = β := huniq a hra hlo hhi
    exact ⟨ha, by rw [hb, ha]⟩
  · rintro ⟨rfl, rfl⟩
    exact hmem

-- Theorem: the same for any root, positive, negative or zero. Reflecting in the `y` axis
-- turns the cubic `c` into `x ↦ (-1) ^ n * c (-x)`, whose coefficients are again
-- P-constructible.
theorem powerLaw_cubic_root_Pconstructible {n : ℕ} (hn : 3 < n) {c₀ c₁ c₂ c₃ β : ℝ}
    (h₀ : PConstructible c₀) (h₁ : PConstructible c₁) (h₂ : PConstructible c₂)
    (h₃ : PConstructible c₃) (heq : β ^ n = cubicVal c₀ c₁ c₂ c₃ β) :
    PConstructible β := by
  rcases lt_trichotomy β 0 with hneg | rfl | hpos
  · have hsign : PConstructible (((-1 : ℝ)) ^ n) :=
      pow_Pconstructible (neg_Pconstructible PConstructible.base_one) n
    have heq' : (-β) ^ n =
        cubicVal ((-1) ^ n * c₀) ((-1) ^ n * (-c₁)) ((-1) ^ n * c₂) ((-1) ^ n * (-c₃)) (-β) := by
      simp only [cubicVal] at heq ⊢
      have hb : (-β) ^ n = (-1 : ℝ) ^ n * β ^ n := by
        rw [← neg_one_mul, mul_pow]
      rw [hb, heq]
      ring
    have := powerLaw_cubic_root_pos_Pconstructible hn
      (PConstructible.mul hsign h₀) (PConstructible.mul hsign (neg_Pconstructible h₁))
      (PConstructible.mul hsign h₂) (PConstructible.mul hsign (neg_Pconstructible h₃))
      (by linarith : (0 : ℝ) < -β) heq'
    simpa using neg_Pconstructible this
  · exact zero_Pconstructible
  · exact powerLaw_cubic_root_pos_Pconstructible hn h₀ h₁ h₂ h₃ hpos heq

-- Theorem: a cubic with P-constructible coefficients has P-constructible real roots — its
-- graph is a constructible curve, and the roots are where that curve crosses the axis.
theorem cubicVal_root_Pconstructible {c₀ c₁ c₂ c₃ β : ℝ} (h₀ : PConstructible c₀)
    (h₁ : PConstructible c₁) (h₂ : PConstructible c₂) (h₃ : PConstructible c₃)
    (hne : c₃ ≠ 0 ∨ c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ c₀ ≠ 0)
    (hroot : cubicVal c₀ c₁ c₂ c₃ β = 0) :
    PConstructible β := by
  set P : Polynomial ℝ := C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ with hPdef
  have hevalP : ∀ t : ℝ, P.eval t = cubicVal c₀ c₁ c₂ c₃ t := by
    intro t
    simp [hPdef, cubicVal]
  have hPne : P ≠ 0 := by
    intro hc
    have e3 : P.coeff 3 = c₃ := by simp [hPdef]
    have e2 : P.coeff 2 = c₂ := by simp [hPdef]
    have e1 : P.coeff 1 = c₁ := by simp [hPdef]
    have e0 : P.coeff 0 = c₀ := by simp [hPdef]
    rw [hc] at e3 e2 e1 e0
    simp only [Polynomial.coeff_zero] at e3 e2 e1 e0
    rcases hne with h | h | h | h
    exacts [h e3.symm, h e2.symm, h e1.symm, h e0.symm]
  have hrootP : P.IsRoot β := by rw [Polynomial.IsRoot, hevalP, hroot]
  have hAfin : {t : ℝ | P.IsRoot t ∧ t ≠ β}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hPne).subset (fun t ht => ht.1)
  obtain ⟨q₁, q₂, hq₁b, hq₂a, huniq⟩ := exists_rat_isolating hAfin
  have hS := cubicGraph_PConstructibleCurve h₀ h₁ h₂ h₃
    (rat_Pconstructible q₁) (rat_Pconstructible q₂) (by linarith : (q₁ : ℝ) < q₂)
  refine abscissa_Pconstructible hS zero_Pconstructible ?_
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cubicGraph, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hlo, hhi, hgraph⟩, hzero⟩
    have hra : P.IsRoot a := by
      rw [Polynomial.IsRoot, hevalP, ← hgraph, hzero]
    exact ⟨huniq a hra hlo hhi, hzero⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨hq₁b.le, hq₂a.le, hroot.symm⟩, rfl⟩

/-! Past degree 3 the tail of the polynomial has to be carried by the cubic graph while the
power curve `y = x ^ n` supplies the leading term. Two things are needed for that: the
coefficients must stay P-constructible under the polynomial operations involved — evaluating
at a point, and shifting the variable — and the root equation must be rearranged into the
form `w ^ n = (cubic in w)` that `powerLaw_cubic_root_Pconstructible` expects. -/

-- Theorem: a polynomial whose coefficients are all P-constructible takes P-constructible
-- values at P-constructible points.
theorem eval_Pconstructible {q : Polynomial ℝ} (hq : ∀ i, PConstructible (q.coeff i))
    {x : ℝ} (hx : PConstructible x) : PConstructible (q.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_induction _ PConstructible (fun _ _ ha hb => PConstructible.add ha hb)
    zero_Pconstructible (fun i _ => ?_)
  exact PConstructible.mul (hq i) (pow_Pconstructible hx i)

-- Theorem: shifting the variable by a P-constructible amount keeps every coefficient
-- P-constructible. `Polynomial.taylor s q` is `q (X + s)`, and its `i`th coefficient is the
-- `i`th Hasse derivative evaluated at `s`, whose own coefficients are natural multiples of
-- those of `q`.
theorem taylor_coeff_Pconstructible {q : Polynomial ℝ}
    (hq : ∀ i, PConstructible (q.coeff i)) {s : ℝ} (hs : PConstructible s) (i : ℕ) :
    PConstructible ((Polynomial.taylor s q).coeff i) := by
  rw [Polynomial.taylor_coeff]
  refine eval_Pconstructible (fun j => ?_) hs
  rw [Polynomial.hasseDeriv_coeff]
  exact PConstructible.mul (nat_Pconstructible _) (hq _)

-- Theorem: a quartic relation rearranges into `w ^ 4 = (cubic in w)`.
theorem quartic_eq_cubicVal {a₀ a₁ a₂ a₃ a₄ w : ℝ} (ha : a₄ ≠ 0)
    (h : a₀ + a₁ * w + a₂ * w ^ 2 + a₃ * w ^ 3 + a₄ * w ^ 4 = 0) :
    w ^ 4 = cubicVal (-a₀ / a₄) (-a₁ / a₄) (-a₂ / a₄) (-a₃ / a₄) w := by
  rw [cubicVal]
  field_simp
  linear_combination h

-- Theorem: and a quintic one whose quartic term is absent into `w ^ 5 = (cubic in w)`.
theorem quintic_eq_cubicVal {a₀ a₁ a₂ a₃ a₅ w : ℝ} (ha : a₅ ≠ 0)
    (h : a₀ + a₁ * w + a₂ * w ^ 2 + a₃ * w ^ 3 + a₅ * w ^ 5 = 0) :
    w ^ 5 = cubicVal (-a₀ / a₅) (-a₁ / a₅) (-a₂ / a₅) (-a₃ / a₅) w := by
  rw [cubicVal]
  field_simp
  linear_combination h

-- Theorem: every real root of every polynomial of degree at most 5 whose coefficients are
-- P-constructible is itself P-constructible. Degrees up to 3 are read straight off the
-- cubic graph. Degree 4 needs nothing further: dividing by the leading coefficient leaves
-- `x ^ 4 = (cubic)`, and the power curve meets the cubic graph there. Degree 5 first shifts
-- the variable by `s = p₄ / (5 p₅)` to kill the `X ^ 4` coefficient, which is exactly what
-- leaves a cubic tail behind.
theorem root_Pconstructible_le_five_coeffs {p : Polynomial ℝ} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 5) (hcoeff : ∀ i, PConstructible (p.coeff i)) {β : ℝ}
    (hroot : p.eval β = 0) :
    PConstructible β := by
  by_cases h3 : p.natDegree ≤ 3
  · -- Degree at most 3: the graph of `p` is a Bézier, and `β` is where it meets the axis.
    have hval : cubicVal (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) β = 0 := by
      rw [← hroot, Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
      simp [cubicVal, Finset.sum_range_succ]
      ring
    have hne : p.coeff 3 ≠ 0 ∨ p.coeff 2 ≠ 0 ∨ p.coeff 1 ≠ 0 ∨ p.coeff 0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨e3, e2, e1, e0⟩ := hcon
      refine hp (Polynomial.ext fun i => ?_)
      rcases lt_or_ge i 4 with hi | hi
      · interval_cases i <;> simp [e0, e1, e2, e3]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact cubicVal_root_Pconstructible (hcoeff 0) (hcoeff 1) (hcoeff 2) (hcoeff 3) hne hval
  · by_cases h4 : p.natDegree = 4
    · -- Degree 4: the tail below `x ^ 4` is already a cubic.
      have ha : p.coeff 4 ≠ 0 := by
        rw [← h4]; exact Polynomial.leadingCoeff_ne_zero.mpr hp
      have hval : p.coeff 0 + p.coeff 1 * β + p.coeff 2 * β ^ 2 + p.coeff 3 * β ^ 3
          + p.coeff 4 * β ^ 4 = 0 := by
        rw [← hroot, Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
        simp [Finset.sum_range_succ]
      exact powerLaw_cubic_root_Pconstructible (by norm_num)
        (PConstructible.div (neg_Pconstructible (hcoeff 0)) (hcoeff 4))
        (PConstructible.div (neg_Pconstructible (hcoeff 1)) (hcoeff 4))
        (PConstructible.div (neg_Pconstructible (hcoeff 2)) (hcoeff 4))
        (PConstructible.div (neg_Pconstructible (hcoeff 3)) (hcoeff 4))
        (quartic_eq_cubicVal ha hval)
    · -- Degree 5: kill the `X ^ 4` coefficient by a shift, then cross as before.
      have h5 : p.natDegree = 5 := by omega
      have ha : p.coeff 5 ≠ 0 := by
        rw [← h5]; exact Polynomial.leadingCoeff_ne_zero.mpr hp
      have h5R : PConstructible (5 : ℝ) := by simpa using nat_Pconstructible 5
      set s : ℝ := p.coeff 4 / (5 * p.coeff 5) with hsdef
      have hs : PConstructible s := by
        rw [hsdef]
        exact PConstructible.div (hcoeff 4) (PConstructible.mul h5R (hcoeff 5))
      set r : Polynomial ℝ := Polynomial.taylor (-s) p with hrdef
      have hrcoeff : ∀ i, PConstructible (r.coeff i) := fun i =>
        taylor_coeff_Pconstructible hcoeff (neg_Pconstructible hs) i
      have hr5 : r.coeff 5 = p.coeff 5 := by
        rw [hrdef, Polynomial.taylor_coeff]
        have hd : (Polynomial.hasseDeriv 5 p).natDegree < 1 := by
          have := Polynomial.natDegree_hasseDeriv_le p 5
          omega
        rw [Polynomial.eval_eq_sum_range' hd]
        simp [Polynomial.hasseDeriv_coeff]
      have hr5ne : r.coeff 5 ≠ 0 := by rw [hr5]; exact ha
      have hr4 : r.coeff 4 = 0 := by
        rw [hrdef, Polynomial.taylor_coeff]
        have hd : (Polynomial.hasseDeriv 4 p).natDegree < 2 := by
          have := Polynomial.natDegree_hasseDeriv_le p 4
          omega
        rw [Polynomial.eval_eq_sum_range' hd]
        simp [Finset.sum_range_succ, Polynomial.hasseDeriv_coeff, hsdef]
        field_simp
        ring
      have hrdeg : r.natDegree = 5 := by
        rw [hrdef, Polynomial.natDegree_taylor]; exact h5
      have hrz : r.eval (β + s) = 0 := by
        rw [hrdef, Polynomial.taylor_apply, Polynomial.eval_comp]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [show β + s + -s = β by ring]
        exact hroot
      have hval : r.coeff 0 + r.coeff 1 * (β + s) + r.coeff 2 * (β + s) ^ 2
          + r.coeff 3 * (β + s) ^ 3 + r.coeff 5 * (β + s) ^ 5 = 0 := by
        rw [← hrz, Polynomial.eval_eq_sum_range' (n := 6) (by omega)]
        simp [Finset.sum_range_succ, hr4]
      have hz : PConstructible (β + s) :=
        powerLaw_cubic_root_Pconstructible (by norm_num)
          (PConstructible.div (neg_Pconstructible (hrcoeff 0)) (hrcoeff 5))
          (PConstructible.div (neg_Pconstructible (hrcoeff 1)) (hrcoeff 5))
          (PConstructible.div (neg_Pconstructible (hrcoeff 2)) (hrcoeff 5))
          (PConstructible.div (neg_Pconstructible (hrcoeff 3)) (hrcoeff 5))
          (quintic_eq_cubicVal hr5ne hval)
      have hβ : β = (β + s) - s := by ring
      rw [hβ]
      exact PConstructible.sub hz hs

end BezierGraph

end Pconstructible
