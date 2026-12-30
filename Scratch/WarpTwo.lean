import Pptc.Shapes.BilinearWarp

open Pconstructible

namespace Pconstructible.Warp

/-! Two equal black-circle glyphs in one row: normalization facts for the left disc.

These are the ingredients of the bridge from `PConstructibleCurve.text` to
`triangleWarp ... '' glyphCircle a`.  The remaining step (isolating the left disc by a
rectangular `restrict`) is not proved here. -/

/-- The raw black-circle outline in font units. -/
def rawBlackCircle : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ((z.1 - 882) / 742) ^ 2 + ((z.2 - 1433 / 2) / (1483 / 2)) ^ 2 = 1 ∧
    140 ≤ z.1 ∧ z.1 ≤ 1624 ∧ -25 ≤ z.2 ∧ z.2 ≤ 1458}

lemma blackCircle_toSet_pen (g : RowGlyph) (hg : g.glyph = .blackCircle)
    (hoff : g.offsetPercent = 0) (pen : ℚ) :
    g.toSet false pen =
      (fun z : ℝ × ℝ => ((pen : ℝ) + g.size / 2048 * z.1, -(g.size / 2048 * z.2))) ''
        rawBlackCircle := by
  simp only [rawBlackCircle]
  simp only [RowGlyph.toSet]
  rw [hg]
  simp only [Glyph.pieces, List.mem_singleton, Set.iUnion_iUnion_eq_left,
    GlyphPiece.toSet, Glyph.unitsPerEm, Glyph.inkBottom]
  simp only [RowGlyph.yScale, RowGlyph.rise, hoff, Bool.false_eq_true, if_false, lt_irrefl,
    Int.cast_zero]
  rw [hg]
  simp only [Glyph.unitsPerEm]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, by simpa using hz, by push_cast; ring⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, by simpa using hz, by push_cast; ring⟩

lemma rawBlackCircle_fst_range {p : ℝ × ℝ} (h : p ∈ rawBlackCircle) :
    140 ≤ p.1 ∧ p.1 ≤ 1624 := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq] at h
  constructor <;>
    nlinarith [sq_nonneg ((p.2 - 1433 / 2) / (1483 / 2)),
      sq_nonneg ((p.1 - 882) / 742)]

lemma rawBlackCircle_snd_range {p : ℝ × ℝ} (h : p ∈ rawBlackCircle) :
    -25 ≤ p.2 ∧ p.2 ≤ 1458 := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq] at h
  constructor <;>
    nlinarith [sq_nonneg ((p.1 - 882) / 742),
      sq_nonneg ((p.2 - 1433 / 2) / (1483 / 2))]

lemma rawBlackCircle_left_mem : ((140 : ℝ), (1433 : ℝ) / 2) ∈ rawBlackCircle := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq]
  norm_num

lemma rawBlackCircle_right_mem : ((1624 : ℝ), (1433 : ℝ) / 2) ∈ rawBlackCircle := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq]
  norm_num

lemma rawBlackCircle_bottom_mem : ((882 : ℝ), (-25 : ℝ)) ∈ rawBlackCircle := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq]
  norm_num

lemma rawBlackCircle_top_mem : ((882 : ℝ), (1458 : ℝ)) ∈ rawBlackCircle := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq]
  norm_num

lemma rowInk_two_black (g : RowGlyph) :
    rowInk false [g, g] 0 = g.toSet false 0 ∪ g.toSet false (0 + g.penStep) := by
  simp [rowInk]

lemma two_black_toSet (g : RowGlyph) (hg : g.glyph = .blackCircle)
    (hoff : g.offsetPercent = 0) :
    rowInk false [g, g] 0 =
      (fun z : ℝ × ℝ => (g.size / 2048 * z.1, -(g.size / 2048 * z.2))) '' rawBlackCircle ∪
      (fun z : ℝ × ℝ =>
        ((g.penStep : ℝ) + g.size / 2048 * z.1, -(g.size / 2048 * z.2))) '' rawBlackCircle := by
  rw [rowInk_two_black]
  simp only [zero_add]
  rw [blackCircle_toSet_pen g hg hoff 0, blackCircle_toSet_pen g hg hoff g.penStep]
  congr 1
  ext p
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by push_cast; ring⟩

lemma two_black_bbox (g : RowGlyph) (hg : g.glyph = .blackCircle)
    (hoff : g.offsetPercent = 0) (hsize : 0 < g.size) (hP : 0 < (g.penStep : ℝ)) :
    sInf (Prod.fst '' rowInk false [g, g] 0) = 140 * (g.size / 2048) ∧
    sSup (Prod.fst '' rowInk false [g, g] 0) =
      (g.penStep : ℝ) + 1624 * (g.size / 2048) ∧
    sInf (Prod.snd '' rowInk false [g, g] 0) = -1458 * (g.size / 2048) ∧
    sSup (Prod.snd '' rowInk false [g, g] 0) = 25 * (g.size / 2048) := by
  rw [two_black_toSet g hg hoff]
  set s : ℝ := g.size / 2048 with hs
  set P : ℝ := (g.penStep : ℝ) with hPs
  have hs_pos : 0 < s := by rw [hs]; positivity
  have hfst : Prod.fst '' ((fun z : ℝ × ℝ => (s * z.1, -(s * z.2))) '' rawBlackCircle ∪
      (fun z : ℝ × ℝ => (P + s * z.1, -(s * z.2))) '' rawBlackCircle) =
      (fun z : ℝ × ℝ => s * z.1) '' rawBlackCircle ∪
        (fun z : ℝ × ℝ => P + s * z.1) '' rawBlackCircle := by
    ext x
    constructor
    · rintro ⟨_, (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩), rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩
  have hsnd : Prod.snd '' ((fun z : ℝ × ℝ => (s * z.1, -(s * z.2))) '' rawBlackCircle ∪
      (fun z : ℝ × ℝ => (P + s * z.1, -(s * z.2))) '' rawBlackCircle) =
      (fun z : ℝ × ℝ => -(s * z.2)) '' rawBlackCircle := by
    ext y
    constructor
    · rintro ⟨_, (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩), rfl⟩ <;> exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
  rw [hfst, hsnd]
  constructor
  · apply IsLeast.csInf_eq
    constructor
    · refine Or.inl ⟨(140, 1433 / 2), rawBlackCircle_left_mem, ?_⟩
      ring
    · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have := rawBlackCircle_fst_range hz; nlinarith
      · have := rawBlackCircle_fst_range hz; nlinarith
  constructor
  · apply IsGreatest.csSup_eq
    constructor
    · refine Or.inr ⟨((1624 : ℝ), (1433 : ℝ) / 2), rawBlackCircle_right_mem, ?_⟩
      ring
    · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have := rawBlackCircle_fst_range hz; nlinarith
      · have := rawBlackCircle_fst_range hz; nlinarith
  constructor
  · apply IsLeast.csInf_eq
    constructor
    · refine ⟨((882 : ℝ), (1458 : ℝ)), rawBlackCircle_top_mem, ?_⟩
      ring
    · rintro _ ⟨z, hz, rfl⟩
      have := rawBlackCircle_snd_range hz
      nlinarith
  · apply IsGreatest.csSup_eq
    constructor
    · refine ⟨((882 : ℝ), (-25 : ℝ)), rawBlackCircle_bottom_mem, ?_⟩
      ring
    · rintro _ ⟨z, hz, rfl⟩
      have := rawBlackCircle_snd_range hz
      nlinarith

lemma inkNormalize_two_formula (g : RowGlyph) (hg : g.glyph = .blackCircle)
    (hoff : g.offsetPercent = 0) (hsize : 0 < g.size) (hP : 0 < (g.penStep : ℝ))
    (x y : ℝ) :
    inkNormalize (rowInk false [g, g] 0) (x, y) =
      ((x - 140 * (g.size / 2048)) / ((g.penStep : ℝ) + 1484 * (g.size / 2048)),
       (y + 1458 * (g.size / 2048)) / (1483 * (g.size / 2048))) := by
  simp only [inkNormalize]
  have hb := two_black_bbox g hg hoff hsize hP
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  ring

end Pconstructible.Warp
