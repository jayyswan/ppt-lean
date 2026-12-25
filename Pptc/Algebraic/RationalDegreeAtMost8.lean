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
import Pptc.Geometry.Coordinates
import Pptc.Geometry.Intersections
import Pptc.Geometry.Rationals
import Pptc.Tactic

/-! # Pptc.Algebraic.RationalDegreeAtMost8

Every real root of a rational polynomial of degree at most 8 is P-constructible.
-/

namespace Pconstructible

section AlgebraicNumbers

/-! ### Algebraic numbers of degree at most 6

The drawing program can plot the graph of any rational polynomial of degree at most `6`,
and that one curve family already reaches every real algebraic number of degree at
most `6`. The construction is the obvious one: plot a polynomial that kills `x` and read
off where its graph crosses the horizontal axis.

All of the work is in making that crossing *unique*, since `abscissa_Pconstructible`
(and behind it `PConstructible.inter_x`) demands that the two curves meet in a single
point, while a degree-`6` polynomial may cross the axis six times. A nonzero
polynomial has only finitely many roots, so the roots other than `x` form a finite —
hence closed — set that `x` avoids, and some ball of radius `ε` around `x` misses all of
them. Cropping the graph to a window `[q₁, q₂] × [-1, 1]` whose abscissa bounds are
rationals drawn from inside that gap therefore leaves exactly one crossing, the wanted
one. Rationals are used for the bounds only because `PConstructibleCurve.restrict` needs
`PConstructible` ones and `rat_Pconstructible` is the cheapest supply; any
P-constructible pair inside the gap would serve equally well.

The degree bound is inherited verbatim from `PConstructibleCurve.poly_graph`; nothing
else in the argument is sensitive to it — and the next section lifts it to `8` by bringing
a second curve family to the crossing. -/

-- Theorem: a root of a nonzero rational polynomial of degree at most 6 is
-- P-constructible.
theorem root_Pconstructible_le_six {x : ℝ} {p : Polynomial ℚ} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 6) (hroot : Polynomial.aeval x p = 0) :
    PConstructible x := by
  -- Move to `ℝ[X]`, where Mathlib's finiteness of the root set is stated.
  set P : Polynomial ℝ := p.map (algebraMap ℚ ℝ) with hPdef
  have hPne : P ≠ 0 := by
    rw [hPdef]
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hp
  have heval : ∀ t : ℝ, Polynomial.aeval t p = P.eval t := by
    intro t
    simp [hPdef, Polynomial.eval_map, Polynomial.aeval_def]
  -- The roots other than `x` form a finite set avoiding `x`; isolate `x` from them in a
  -- rational window.
  have hAfin : {t : ℝ | P.IsRoot t ∧ t ≠ x}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hPne).subset (fun t ht => ht.1)
  obtain ⟨q₁, q₂, hq₁b, hq₂a, hunroot⟩ := exists_rat_isolating hAfin
  have huniq : ∀ t : ℝ, Polynomial.aeval t p = 0 → (q₁ : ℝ) ≤ t → t ≤ (q₂ : ℝ) → t = x :=
    fun t ht hlo hhi => hunroot t (by rw [Polynomial.IsRoot, ← heval]; exact ht) hlo hhi
  -- The graph of `p`, cropped to that window, meets the horizontal axis exactly once.
  have hS := PConstructibleCurve.restrict (PConstructibleCurve.poly_graph_rat p hdeg)
    (q₁ : ℝ) (q₂ : ℝ) (-1) 1 (rat_Pconstructible q₁) (rat_Pconstructible q₂)
    (neg_Pconstructible PConstructible.base_one) PConstructible.base_one
  refine abscissa_Pconstructible hS zero_Pconstructible ?_
  ext ⟨u, v⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hgraph, hb1, hb2, -, -⟩, hline⟩
    exact ⟨huniq u (by rw [← hgraph]; exact hline) hb1 hb2, hline⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨hroot.symm, hq₁b.le, hq₂a.le, by norm_num, by norm_num⟩, rfl⟩

-- Theorem: every real algebraic number of degree at most 6 over ℚ is P-constructible.
-- Its minimal polynomial is a nonzero rational polynomial of degree at most 6 that
-- kills it, so `root_Pconstructible_le_six` applies directly.
theorem algebraic_Pconstructible_le_six {x : ℝ} (hx : IsAlgebraic ℚ x)
    (hdeg : (minpoly ℚ x).natDegree ≤ 6) :
    PConstructible x :=
  root_Pconstructible_le_six (minpoly.ne_zero hx.isIntegral) hdeg (minpoly.aeval ℚ x)

/-! ### Algebraic numbers of degree at most 8

The degree-6 ceiling above belongs to `poly_graph`, not to the drawing program.
`power_law` will plot `y = x ^ n` for any `n`, and that one extra curve family lifts the
ceiling by two.

Cross `y = x ^ 7` with the graph of a rational `p` of degree at most 6: the crossings are
the roots of `x ^ 7 - p x`, and as `p` ranges over the rational polynomials of degree at
most 6 that is *every* monic rational septic. The power curve supplies the leading term and
the graph supplies everything below it, so nothing is asked of `poly_graph` beyond what it
draws. A leading coefficient other than `1` costs nothing either, since `power_law` carries
its own factor `a`.

Degree 8 needs one more idea. Crossing `y = x ^ 8` with a degree-6 graph reaches the octics
whose `X ^ 7` coefficient vanishes — but that coefficient can always be removed first.
Substituting `X = Z - c₇ / (8 c₈)` shifts every root by a rational and kills the second
coefficient, and a rational shift costs nothing in P-constructibility. That substitution is
`Polynomial.taylor`, and `taylor_coeff_seven` below is the computation that it works.

Degree 9 is where this stops. Crossing `y = x ^ 9` with a degree-6 graph would need the
`X ^ 8` *and* `X ^ 7` coefficients to vanish, and one shift kills only one of them. Getting
past it needs a graph of degree 7 or more, which is exactly what `poly_graph` will not draw.

That ceiling is not an artifact of using a *shift* to kill the second coefficient; no real
substitution of any degree does better. A Tschirnhaus map `φ` kills the top two coefficients
of its resolvent exactly when `Σ φ(xᵢ) = 0` and `Σ φ(xᵢ) ^ 2 = 0`, summed over all roots.
The second sum is Hermite's trace form `Tr (φ ^ 2)` on `ℝ[X] / (q)`, whose signature is the
number of real roots of `q` (Sylvester). So for a *totally real* `q` it is positive definite
and forces `φ = 0`: over `ℝ` one coefficient is all that can ever be killed, and the bound
`n ≤ (degree of the drawable graph) + 2` is structural. The same fact caps the
P-constructible-coefficient story below, where the best drawable graph is the cubic Bézier.

One wrinkle throughout: `power_law` draws only the branch `x > 0`. A negative root is
reached by reflecting the whole picture in the `y` axis, which replaces `p` by `p (-X)` and
leaves the degree bound intact. -/

open Polynomial

-- Theorem: the power curve `y = a * x ^ n` meets the graph of a rational polynomial `p` of
-- degree at most 6 exactly where `a * x ^ n = p x`. A *positive* root is P-constructible.
theorem powerLaw_root_pos_Pconstructible {n : ℕ} (hn : 6 < n) {a : ℚ} (ha : a ≠ 0)
    {p : Polynomial ℚ} (hdeg : p.natDegree ≤ 6) {β : ℝ} (hβ : 0 < β)
    (heq : (a : ℝ) * β ^ n = aeval β p) :
    PConstructible β := by
  -- `a * X ^ n - p` is nonzero, because `n` exceeds the degree of `p`.
  set P : Polynomial ℝ := C (a : ℝ) * X ^ n - p.map (algebraMap ℚ ℝ) with hPdef
  have hane : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hmapdeg : (p.map (algebraMap ℚ ℝ)).natDegree ≤ 6 := by
    rw [Polynomial.natDegree_map]; exact hdeg
  have hPne : P ≠ 0 := by
    intro h
    have hEq : (C (a : ℝ) * X ^ n : Polynomial ℝ) = p.map (algebraMap ℚ ℝ) := by
      rwa [hPdef, sub_eq_zero] at h
    have h1 : (C (a : ℝ) * X ^ n : Polynomial ℝ).natDegree = n := by
      rw [Polynomial.natDegree_C_mul hane, Polynomial.natDegree_X_pow]
    rw [hEq] at h1
    omega
  have hevalP : ∀ t : ℝ, P.eval t = (a : ℝ) * t ^ n - aeval t p := by
    intro t
    simp [hPdef, Polynomial.eval_map, ← Polynomial.aeval_def]
  have hroot : P.IsRoot β := by
    rw [Polynomial.IsRoot, hevalP, heq, sub_self]
  -- Isolate `β` from the finitely many other roots. The window need not be kept inside
  -- `x > 0`: `power_law` carries that constraint itself.
  have hAfin : {t : ℝ | P.IsRoot t ∧ t ≠ β}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hPne).subset (fun t ht => ht.1)
  obtain ⟨q₁, q₂, hq₁b, hq₂a, huniq⟩ := exists_rat_isolating hAfin
  -- A window tall enough to hold the crossing, whichever sign `a` has.
  obtain ⟨M, hM⟩ := exists_nat_gt (|(a : ℝ)| * (q₂ : ℝ) ^ n)
  have hS := PConstructibleCurve.restrict (PConstructibleCurve.power_law a (n : ℚ))
    (q₁ : ℝ) (q₂ : ℝ) (-(M : ℝ)) (M : ℝ) (rat_Pconstructible q₁) (rat_Pconstructible q₂)
    (neg_Pconstructible (nat_Pconstructible M)) (nat_Pconstructible M)
  refine PConstructible.inter_x hS (PConstructibleCurve.poly_graph_rat p hdeg)
    (x := β) (y := (a : ℝ) * β ^ n) ?_
  have hpow : ∀ u : ℝ, u ^ (((n : ℚ) : ℝ)) = u ^ n := by
    intro u
    push_cast
    exact Real.rpow_natCast u n
  have hbound : |(a : ℝ) * β ^ n| < (M : ℝ) := by
    have h1 : β ^ n ≤ (q₂ : ℝ) ^ n := pow_le_pow_left₀ hβ.le hq₂a.le n
    have h2 : (0 : ℝ) < β ^ n := pow_pos hβ n
    calc |(a : ℝ) * β ^ n| = |(a : ℝ)| * β ^ n := by rw [abs_mul, abs_of_pos h2]
      _ ≤ |(a : ℝ)| * (q₂ : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ < (M : ℝ) := hM
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hbound
  have hmem : ((β, (a : ℝ) * β ^ n) : ℝ × ℝ) ∈
      ({pt : ℝ × ℝ | (0 < pt.1 ∨ (pt.1 = 0 ∧ 0 < (n : ℚ))) ∧
          pt.2 = (a : ℝ) * pt.1 ^ (((n : ℚ)) : ℝ)} ∩
        {pt : ℝ × ℝ | (q₁ : ℝ) ≤ pt.1 ∧ pt.1 ≤ (q₂ : ℝ) ∧
          -(M : ℝ) ≤ pt.2 ∧ pt.2 ≤ (M : ℝ)}) ∩
      {pt : ℝ × ℝ | pt.2 = aeval pt.1 p} :=
    ⟨⟨⟨Or.inl hβ, by rw [hpow β]⟩, hq₁b.le, hq₂a.le, hlo.le, hhi.le⟩, heq⟩
  ext ⟨u, v⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨-, hv⟩, hb1, hb2, -, -⟩, hgraph⟩
    rw [hpow u] at hv
    have hru : P.IsRoot u := by
      rw [Polynomial.IsRoot, hevalP, ← hgraph, ← hv, sub_self]
    have hu : u = β := huniq u hru hb1 hb2
    exact ⟨hu, by rw [hv, hu]⟩
  · rintro ⟨rfl, rfl⟩
    exact hmem

-- Theorem: the same for a negative root. `power_law` only ever draws `x > 0`, so the
-- left-hand crossing is found by reflecting the picture in the `y` axis, which replaces
-- `p` by `p (-X)`.
theorem powerLaw_root_Pconstructible {n : ℕ} (hn : 6 < n) {a : ℚ} (ha : a ≠ 0)
    {p : Polynomial ℚ} (hdeg : p.natDegree ≤ 6) {β : ℝ} (hβ : β ≠ 0)
    (heq : (a : ℝ) * β ^ n = aeval β p) :
    PConstructible β := by
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · have hγ : 0 < -β := by linarith
    have hdeg' : (p.comp (-X)).natDegree ≤ 6 := by
      rw [Polynomial.natDegree_comp]
      simpa using hdeg
    have hane : a * (-1) ^ n ≠ 0 := mul_ne_zero ha (pow_ne_zero n (by norm_num))
    have heq' : ((a * (-1) ^ n : ℚ) : ℝ) * (-β) ^ n = aeval (-β) (p.comp (-X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_neg, Polynomial.aeval_X, neg_neg]
      rw [neg_pow, ← heq]
      push_cast
      have hsq : ((-1 : ℝ)) ^ n * ((-1 : ℝ)) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination ((a : ℝ) * β ^ n) * hsq
    have h := powerLaw_root_pos_Pconstructible hn hane hdeg' hγ heq'
    simpa using neg_Pconstructible h
  · exact powerLaw_root_pos_Pconstructible hn ha hdeg hpos heq

-- Theorem: every real root of a nonzero rational polynomial of degree at most 7 is
-- P-constructible. The power curve `y = a * x ^ 7` supplies the leading term, so the
-- degree-6 graph carries the whole tail and no depression is needed.
theorem root_Pconstructible_le_seven {x : ℝ} {q : Polynomial ℚ} (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ 7) (hroot : aeval x q = 0) :
    PConstructible x := by
  by_cases h6 : q.natDegree ≤ 6
  · exact root_Pconstructible_le_six hq h6 hroot
  · have h7' : q.natDegree = 7 := by omega
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_Pconstructible
    · set a : ℚ := q.leadingCoeff with hadef
      have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      have hq7 : q.coeff 7 = a := by rw [hadef, Polynomial.leadingCoeff, h7']
      set p : Polynomial ℚ := C a * X ^ 7 - q with hpdef
      have hpdeg : p.natDegree ≤ 6 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with h | h
        · simp [hpdef, ← h, hq7]
        · have hqN : q.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hpdef, hqN, Polynomial.coeff_X_pow, show N ≠ 7 by omega]
      have heq : (a : ℝ) * x ^ 7 = aeval x p := by
        rw [hpdef]
        simp [hroot]
      exact powerLaw_root_Pconstructible (by norm_num) ha hpdeg hx0 heq

-- Theorem: the coefficient of `X ^ 7` in the shifted polynomial `q (X + s)`.
theorem taylor_coeff_seven {q : Polynomial ℚ} (h8 : q.natDegree = 8) (s : ℚ) :
    (taylor s q).coeff 7 = q.coeff 7 + 8 * q.coeff 8 * s := by
  rw [Polynomial.taylor_coeff]
  have hd : (Polynomial.hasseDeriv 7 q).natDegree < 2 := by
    have := Polynomial.natDegree_hasseDeriv_le q 7
    omega
  rw [Polynomial.eval_eq_sum_range' hd]
  simp [Finset.sum_range_succ, Polynomial.hasseDeriv_coeff]

-- Theorem: shifting does not disturb the leading coefficient.
theorem taylor_coeff_eight {q : Polynomial ℚ} (h8 : q.natDegree = 8) (s : ℚ) :
    (taylor s q).coeff 8 = q.coeff 8 := by
  rw [Polynomial.taylor_coeff]
  have hd : (Polynomial.hasseDeriv 8 q).natDegree < 1 := by
    have := Polynomial.natDegree_hasseDeriv_le q 8
    omega
  rw [Polynomial.eval_eq_sum_range' hd]
  simp [Polynomial.hasseDeriv_coeff]

-- Theorem: every real root of a nonzero rational polynomial of degree at most 8 is
-- P-constructible.
theorem root_Pconstructible_le_eight {x : ℝ} {q : Polynomial ℚ} (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ 8) (hroot : aeval x q = 0) :
    PConstructible x := by
  by_cases h7 : q.natDegree ≤ 7
  · exact root_Pconstructible_le_seven hq h7 hroot
  · have h8 : q.natDegree = 8 := by omega
    have ha : q.coeff 8 ≠ 0 := by
      rw [← h8]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    set s : ℚ := -(q.coeff 7) / (8 * q.coeff 8) with hsdef
    set r : Polynomial ℚ := taylor s q with hrdef
    have hr8 : r.coeff 8 = q.coeff 8 := taylor_coeff_eight h8 s
    have hr7 : r.coeff 7 = 0 := by
      rw [hrdef, taylor_coeff_seven h8 s, hsdef]
      field_simp
      ring
    have hrdeg : r.natDegree = 8 := by rw [hrdef, Polynomial.natDegree_taylor]; exact h8
    -- `z = x - s` is a root of `r`, and `r` has no `X ^ 7` term.
    have hrz : aeval (x - s) r = 0 := by
      rw [hrdef, Polynomial.taylor_apply, Polynomial.aeval_comp]
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
      rw [show x - (s : ℝ) + (s : ℝ) = x by ring]
      exact hroot
    rcases eq_or_ne (x - s) 0 with hz | hz
    · have : x = (s : ℝ) := by linarith [hz]
      rw [this]
      exact rat_Pconstructible s
    · set p : Polynomial ℚ := C (q.coeff 8) * X ^ 8 - r with hpdef
      have hpdeg : p.natDegree ≤ 6 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with h | h
        · simp [hpdef, ← h, hr7]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
          · simp [hpdef, ← h', hr8]
          · have hrN : r.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hpdef, hrN, Polynomial.coeff_X_pow, show N ≠ 8 by omega]
      have heq : ((q.coeff 8 : ℚ) : ℝ) * (x - s) ^ 8 = aeval (x - s) p := by
        rw [hpdef]
        simp [hrz]
      have hzP := powerLaw_root_Pconstructible (by norm_num) ha hpdeg hz heq
      have : x = (x - (s : ℝ)) + (s : ℝ) := by ring
      rw [this]
      exact PConstructible.add hzP (rat_Pconstructible s)

-- Theorem: every real algebraic number of degree at most 8 over ℚ is P-constructible.
theorem algebraic_Pconstructible_le_eight {x : ℝ} (hx : IsAlgebraic ℚ x)
    (hdeg : (minpoly ℚ x).natDegree ≤ 8) :
    PConstructible x :=
  root_Pconstructible_le_eight (minpoly.ne_zero hx.isIntegral) hdeg (minpoly.aeval ℚ x)

end AlgebraicNumbers

end Pconstructible
