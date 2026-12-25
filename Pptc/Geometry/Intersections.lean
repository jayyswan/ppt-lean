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

/-! # Pptc.Geometry.Intersections

A point where two drawn curves cross is P-constructible once it can be isolated.
-/

namespace Pconstructible

/-! ### The isolation argument

Several constructions below cross a curve family against a "bad" set of points other than
the one they want — the other roots of a polynomial, the other crossings of two curves —
and need a rational window around the wanted point that excludes every bad one. The bad
set is always finite (finitely many roots, finitely many crossings), hence closed, so the
wanted point has an open ball around it disjoint from the bad set; `exists_rat_btwn` then
supplies rational bounds strictly inside that ball, straddling the wanted point. The three
lemmas below package that argument once: `exists_ball_isolating` for the topological step
(finite avoiding set ⇒ isolating ball, in any metric space), and `exists_rat_isolating` /
`exists_rat_box_isolating` for the rational window on top of it, in `ℝ` and `ℝ × ℝ`
respectively.

No positivity variant is needed. The `power_law` sites below draw only the half-line
`x > 0`, so it is tempting to shrink the window to keep it there, but the constraint is
already carried by the curve itself: a point of the intersection satisfies `0 < p.1`
because it lies on `power_law`, not because the cropping window says so. -/

-- Theorem: a finite set avoiding a point has some ball around that point missing the
-- whole set.
theorem exists_ball_isolating {X : Type*} [MetricSpace X] {p₀ : X} {A : Set X}
    (hfin : A.Finite) (hp₀ : p₀ ∉ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : X, dist p p₀ < ε → p ∉ A := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl p₀ hp₀
  exact ⟨ε, hε, fun p hd => hball (Metric.mem_ball.mpr hd)⟩

-- Theorem: if the points other than `x` satisfying `P` are finite, some rational window
-- around `x` contains no other point satisfying `P`.
theorem exists_rat_isolating {x : ℝ} {P : ℝ → Prop} (hfin : {t : ℝ | P t ∧ t ≠ x}.Finite) :
    ∃ q₁ q₂ : ℚ, (q₁ : ℝ) < x ∧ x < (q₂ : ℝ) ∧
      ∀ t : ℝ, P t → (q₁ : ℝ) ≤ t → t ≤ (q₂ : ℝ) → t = x := by
  obtain ⟨ε, hε, hiso⟩ := exists_ball_isolating hfin (fun h => h.2 rfl)
  obtain ⟨q₁, hq₁a, hq₁⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨q₂, hq₂, hq₂b⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨q₁, q₂, hq₁, hq₂, fun t ht hlo hhi => ?_⟩
  by_contra hne
  exact hiso t (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩) ⟨ht, hne⟩

-- Theorem: the planar analogue, isolating a point of `ℝ × ℝ` inside a rational box rather
-- than an interval.
theorem exists_rat_box_isolating {p₀ : ℝ × ℝ} {A : Set (ℝ × ℝ)}
    (hfin : A.Finite) (hp₀ : p₀ ∉ A) :
    ∃ q₁ q₂ r₁ r₂ : ℚ, (q₁ : ℝ) < p₀.1 ∧ p₀.1 < (q₂ : ℝ) ∧
      (r₁ : ℝ) < p₀.2 ∧ p₀.2 < (r₂ : ℝ) ∧
      ∀ p : ℝ × ℝ, (q₁ : ℝ) ≤ p.1 → p.1 ≤ (q₂ : ℝ) → (r₁ : ℝ) ≤ p.2 → p.2 ≤ (r₂ : ℝ) → p ∉ A := by
  obtain ⟨ε, hε, hiso⟩ := exists_ball_isolating hfin hp₀
  obtain ⟨q₁, hq₁a, hq₁⟩ := exists_rat_btwn (show p₀.1 - ε < p₀.1 by linarith)
  obtain ⟨q₂, hq₂, hq₂b⟩ := exists_rat_btwn (show p₀.1 < p₀.1 + ε by linarith)
  obtain ⟨r₁, hr₁a, hr₁⟩ := exists_rat_btwn (show p₀.2 - ε < p₀.2 by linarith)
  obtain ⟨r₂, hr₂, hr₂b⟩ := exists_rat_btwn (show p₀.2 < p₀.2 + ε by linarith)
  refine ⟨q₁, q₂, r₁, r₂, hq₁, hq₂, hr₁, hr₂, fun p hp1 hp2 hp3 hp4 => hiso p ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Crossing two drawn curves

Every root construction below has the same shape. The polynomial `p` whose root is wanted
is rewritten as

  `p t = F (Γ t).1 (Γ t).2`

where `Γ` traces one drawable curve — at parameter `t` the pen is at the point `Γ t` — and
`F` is the *implicit* equation of another, a two-variable function vanishing exactly on it.
The identity turns an algebraic statement into a geometric one:

  `t` is a root of `p`  ↔  the point `Γ t` lies on the second curve  ↔  the two drawn
  curves cross there,

and reading a coordinate off a crossing is what `PConstructible.inter_x` / `inter_y` do.

What stands in the way is their demand that the two curves meet in a *single* point, and
that is what finiteness of the root set buys: every crossing is the image `Γ t` of a root,
so all but the wanted one are finitely many points of the plane, which
`exists_rat_box_isolating` crops away. A box rather than an interval, because `Γ` is
parametric and may revisit an abscissa. Several roots colliding onto one crossing point is
harmless, the intersection being a set of points.

Note what the second curve is *not* asked to do. `hTzero` only says its points satisfy
`F = 0`, not that it is all of `{F = 0}`; and `hSrange` only says the first curve is
covered by `Γ`, not that `Γ` covers no more. Both directions of slack are needed, since in
practice each curve is a bounded arc — a Bézier is drawn only over `[0, 1]` — cut out of an
unbounded locus.

The conclusion is about the *coordinates* of the crossing rather than the root `β`, because
recovering `β` from them is not generic: `sextic_root_Pconstructible` takes the ordinate and
then solves a cubic for `β`, while a construction whose `Γ` has the identity for its
abscissa gets `β` back for nothing. The degree of the equation solved is likewise not this
lemma's business. It is `max (i * deg x + j * deg y)` over the monomials `X ^ i * Y ^ j` of
`F`, where `Γ t = (x t, y t)`, and each construction buys its degree by choosing `F` and
`Γ`: with `x` quadratic, `y` cubic and `F X Y = X + Y ^ 2 + a₃ * Y` it is `6`, the sextic
below. -/

-- Theorem: if the values of `p` are the implicit equation `F` of one drawable curve read
-- along a parametrization `Γ` of another, then both coordinates of the crossing at a root
-- of `p` are P-constructible.
theorem crossing_Pconstructible {S T : Set (ℝ × ℝ)}
    (hS : PConstructibleCurve S) (hT : PConstructibleCurve T)
    {Γ : ℝ → ℝ × ℝ} {F : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {β : ℝ}
    -- Every point of the first curve is traced by `Γ` ...
    (hSrange : S ⊆ Set.range Γ)
    -- ... and every point of the second satisfies `F = 0`.
    (hTzero : ∀ q ∈ T, F q.1 q.2 = 0)
    -- `p` is `F` read along `Γ`, and has finitely many roots.
    (hp : ∀ t, p t = F (Γ t).1 (Γ t).2)
    (hfin : {t : ℝ | p t = 0}.Finite)
    -- The two curves genuinely meet at `Γ β`. That `β` is a root of `p` is not assumed
    -- separately: it follows from `hβT` through `hTzero` and `hp`.
    (hβS : Γ β ∈ S) (hβT : Γ β ∈ T) :
    PConstructible (Γ β).1 ∧ PConstructible (Γ β).2 := by
  -- The crossings other than `Γ β` lie among the images of the other roots, so they are
  -- finitely many and a rational box around `Γ β` excludes them all.
  set A : Set (ℝ × ℝ) := Γ '' {t : ℝ | p t = 0} \ {Γ β} with hAdef
  have hAfin : A.Finite := (hfin.image Γ).sdiff
  have hApt : Γ β ∉ A := by simp [hAdef]
  obtain ⟨q₁, q₂, r₁, r₂, hq₁, hq₂, hr₁, hr₂, hbox⟩ := exists_rat_box_isolating hAfin hApt
  have hS' := PConstructibleCurve.restrict hS (q₁ : ℝ) (q₂ : ℝ) (r₁ : ℝ) (r₂ : ℝ)
    (rat_Pconstructible q₁) (rat_Pconstructible q₂)
    (rat_Pconstructible r₁) (rat_Pconstructible r₂)
  have hT' := PConstructibleCurve.restrict hT (q₁ : ℝ) (q₂ : ℝ) (r₁ : ℝ) (r₂ : ℝ)
    (rat_Pconstructible q₁) (rat_Pconstructible q₂)
    (rat_Pconstructible r₁) (rat_Pconstructible r₂)
  have hsing : (S ∩ {q : ℝ × ℝ | (q₁ : ℝ) ≤ q.1 ∧ q.1 ≤ (q₂ : ℝ) ∧
        (r₁ : ℝ) ≤ q.2 ∧ q.2 ≤ (r₂ : ℝ)}) ∩
      (T ∩ {q : ℝ × ℝ | (q₁ : ℝ) ≤ q.1 ∧ q.1 ≤ (q₂ : ℝ) ∧
        (r₁ : ℝ) ≤ q.2 ∧ q.2 ≤ (r₂ : ℝ)}) = {((Γ β).1, (Γ β).2)} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hqS, hb1, hb2, hb3, hb4⟩, hqT, -⟩
      obtain ⟨t, hΓt⟩ := hSrange hqS
      have hpt : p t = 0 := by rw [hp t, hΓt]; exact hTzero q hqT
      have hnot := hbox q hb1 hb2 hb3 hb4
      rw [hAdef, Set.mem_sdiff, not_and, not_not] at hnot
      have hq := hnot ⟨t, hpt, hΓt⟩
      simp only [Set.mem_singleton_iff] at hq
      rw [hq]
    · rintro rfl
      exact ⟨⟨hβS, hq₁.le, hq₂.le, hr₁.le, hr₂.le⟩, hβT, hq₁.le, hq₂.le, hr₁.le, hr₂.le⟩
  exact ⟨PConstructible.inter_x hS' hT' hsing, PConstructible.inter_y hS' hT' hsing⟩

end Pconstructible
