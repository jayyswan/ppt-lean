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
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Geometry.Coordinates

Coordinates of drawn points are P-constructible, and so are square roots and distances.
-/

namespace Pconstructible

/-! ### Reading a coordinate off a curve -/

-- Theorem: the ordinate of a single crossing with a vertical line is P-constructible.
theorem ordinate_Pconstructible {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
    {c y : ℝ} (hc : PConstructible c)
    (h : S ∩ {p : ℝ × ℝ | p.1 = c} = {(c, y)}) :
    PConstructible y := by
  obtain ⟨n, hn⟩ := exists_nat_gt |y|
  obtain ⟨hylo, hyhi⟩ := abs_lt.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (abs_nonneg y) hn
  have hnP : PConstructible ((n : ℝ)) := nat_Pconstructible n
  have hnegn : PConstructible (-(n : ℝ)) := neg_Pconstructible hnP
  have hmem : ((c, y) : ℝ × ℝ) ∈ S := (h.ge rfl).1
  -- Rectangle of centre `(c + 1, 0)`, width `2`, height `2n`; its left edge is the
  -- segment `{c} × [-n, n]`, isolated by cropping to abscissae at most `c`.
  have hRect := PConstructibleCurve.rectangle (c + 1) 0 2 (2 * (n : ℝ))
    (PConstructible.add hc PConstructible.base_one) zero_Pconstructible
    two_Pconstructible (PConstructible.mul two_Pconstructible hnP)
    (by norm_num) (by linarith)
  have hT := PConstructibleCurve.restrict hRect (c - 1) c (-(n : ℝ)) (n : ℝ)
    (PConstructible.sub hc PConstructible.base_one) hc hnegn hnP
  refine PConstructible.inter_y (x := c) hS hT ?_
  ext ⟨u, v⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hSmem, hR, hb1, hb2, hb3, hb4⟩
    have hu : u = c := by
      rcases hR with ⟨h1, _, _⟩ | ⟨_, _, h3⟩
      · linarith
      · rcases h3 with h3 | h3 <;> linarith
    have hpt : ((u, v) : ℝ × ℝ) ∈ S ∩ {p : ℝ × ℝ | p.1 = c} := ⟨hSmem, hu⟩
    rw [h] at hpt
    simpa using hpt
  · rintro ⟨rfl, rfl⟩
    exact ⟨hmem, Or.inr ⟨by linarith, by linarith, Or.inl (by ring)⟩,
      by linarith, le_rfl, by linarith, by linarith⟩

-- Theorem: the abscissa of a single crossing with a horizontal line is P-constructible.
theorem abscissa_Pconstructible {S : Set (ℝ × ℝ)} (hS : PConstructibleCurve S)
    {x c : ℝ} (hc : PConstructible c)
    (h : S ∩ {p : ℝ × ℝ | p.2 = c} = {(x, c)}) :
    PConstructible x := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  obtain ⟨hxlo, hxhi⟩ := abs_lt.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (abs_nonneg x) hn
  have hnP : PConstructible ((n : ℝ)) := nat_Pconstructible n
  have hnegn : PConstructible (-(n : ℝ)) := neg_Pconstructible hnP
  have hmem : ((x, c) : ℝ × ℝ) ∈ S := (h.ge rfl).1
  -- Rectangle of centre `(0, c + 1)`, width `2n`, height `2`; its bottom edge is the
  -- segment `[-n, n] × {c}`, isolated by cropping to ordinates at most `c`.
  have hRect := PConstructibleCurve.rectangle 0 (c + 1) (2 * (n : ℝ)) 2
    zero_Pconstructible (PConstructible.add hc PConstructible.base_one)
    (PConstructible.mul two_Pconstructible hnP) two_Pconstructible
    (by linarith) (by norm_num)
  have hT := PConstructibleCurve.restrict hRect (-(n : ℝ)) (n : ℝ) (c - 1) c
    hnegn hnP (PConstructible.sub hc PConstructible.base_one) hc
  refine PConstructible.inter_x (y := c) hS hT ?_
  ext ⟨u, v⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hSmem, hR, hb1, hb2, hb3, hb4⟩
    have hv : v = c := by
      rcases hR with ⟨_, _, h3⟩ | ⟨h1, _, _⟩
      · rcases h3 with h3 | h3 <;> linarith
      · linarith
    have hpt : ((u, v) : ℝ × ℝ) ∈ S ∩ {p : ℝ × ℝ | p.2 = c} := ⟨hSmem, hv⟩
    rw [h] at hpt
    simpa using hpt
  · rintro ⟨rfl, rfl⟩
    exact ⟨hmem, Or.inl ⟨by linarith, by linarith, Or.inl (by ring)⟩,
      by linarith, by linarith, by linarith, le_rfl⟩

-- Theorem: the square root of a P-constructible number is P-constructible.
@[pconstructible]
theorem sqrt_Pconstructible {x : ℝ} (hx : PConstructible x) :
    PConstructible (Real.sqrt x) := by
  by_cases h : x ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    exact zero_Pconstructible
  · push Not at h
    -- `√x` is just the ordinate of the curve `y = t ^ (1/2)` above `t = x`. No bound on
    -- `√x` is needed; `ordinate_Pconstructible` supplies a large enough rectangle.
    refine ordinate_Pconstructible (PConstructibleCurve.power_law 1 (1 / 2)) hx ?_
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    push_cast
    constructor
    · rintro ⟨⟨ha, hb⟩, hline⟩
      subst hline
      exact ⟨rfl, by rw [hb, one_mul, Real.sqrt_eq_rpow]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨Or.inl h, by rw [one_mul, Real.sqrt_eq_rpow]⟩, rfl⟩

-- Theorem: the square of a P-constructible number is P-constructible.
@[pconstructible]
theorem sq_Pconstructible {x : ℝ} (hx : PConstructible x) : PConstructible (x ^ 2) := by
  have := PConstructible.mul hx hx
  rwa [← sq] at this

-- Theorem: the distance between two P-constructible points is P-constructible.
-- This needs no appeal to `PConstructible.arc_length`; it is just the distance formula
-- fed through `sqrt_Pconstructible`.
theorem dist_Pconstructible {x₀ y₀ x₁ y₁ : ℝ}
    (hx₀ : PConstructible x₀) (hy₀ : PConstructible y₀)
    (hx₁ : PConstructible x₁) (hy₁ : PConstructible y₁) :
    PConstructible (Real.sqrt ((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2)) :=
  sqrt_Pconstructible
    (PConstructible.add (sq_Pconstructible (PConstructible.sub hx₁ hx₀))
      (sq_Pconstructible (PConstructible.sub hy₁ hy₀)))

end Pconstructible
