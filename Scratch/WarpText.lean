import Pptc.Shapes.BilinearWarp

open Pconstructible

namespace Pconstructible.Warp

-- Exploratory scratch: bridge between `PConstructibleCurve.text` and `triangleWarp`.

/-- The raw black-circle outline in font units (the `ellArc` piece of `Glyph.blackCircle`). -/
def rawBlackCircle : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ((z.1 - 882) / 742) ^ 2 + ((z.2 - 1433 / 2) / (1483 / 2)) ^ 2 = 1 ∧
    140 ≤ z.1 ∧ z.1 ≤ 1624 ∧ -25 ≤ z.2 ∧ z.2 ≤ 1458}

lemma blackCircle_toSet (g : RowGlyph) (hg : g.glyph = .blackCircle) (hoff : g.offsetPercent = 0)
    (hsize : 0 < g.size) :
    g.toSet false 0 =
      (fun z : ℝ × ℝ => (g.size / 2048 * z.1, -(g.size / 2048 * z.2))) '' rawBlackCircle := by
  simp only [rawBlackCircle]
  simp only [RowGlyph.toSet]
  rw [hg]
  simp only [Glyph.pieces, List.mem_singleton, Set.iUnion_iUnion_eq_left,
    GlyphPiece.toSet, Glyph.unitsPerEm, Glyph.inkBottom]
  simp only [RowGlyph.yScale, RowGlyph.rise, hoff, Bool.false_eq_true, if_false]
  rw [hg]
  simp only [Glyph.unitsPerEm]
  norm_num

lemma rawBlackCircle_fst_range {p : ℝ × ℝ} (h : p ∈ rawBlackCircle) :
    140 ≤ p.1 ∧ p.1 ≤ 1624 := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq] at h
  constructor
  · nlinarith [sq_nonneg ((p.2 - 1433 / 2) / (1483 / 2)),
      sq_nonneg ((p.1 - 882) / 742)]
  · nlinarith [sq_nonneg ((p.2 - 1433 / 2) / (1483 / 2)),
      sq_nonneg ((p.1 - 882) / 742)]

lemma rawBlackCircle_snd_range {p : ℝ × ℝ} (h : p ∈ rawBlackCircle) :
    -25 ≤ p.2 ∧ p.2 ≤ 1458 := by
  simp only [rawBlackCircle, Set.mem_ofPred_eq] at h
  constructor
  · nlinarith [sq_nonneg ((p.1 - 882) / 742),
      sq_nonneg ((p.2 - 1433 / 2) / (1483 / 2))]
  · nlinarith [sq_nonneg ((p.1 - 882) / 742),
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

lemma bbox_blackCircle (g : RowGlyph) (hg : g.glyph = .blackCircle) (hoff : g.offsetPercent = 0)
    (hsize : 0 < g.size) :
    sInf (Prod.fst '' g.toSet false 0) = 140 * (g.size / 2048) ∧
    sSup (Prod.fst '' g.toSet false 0) = 1624 * (g.size / 2048) ∧
    sInf (Prod.snd '' g.toSet false 0) = -1458 * (g.size / 2048) ∧
    sSup (Prod.snd '' g.toSet false 0) = 25 * (g.size / 2048) := by
  rw [blackCircle_toSet g hg hoff hsize]
  set s : ℝ := g.size / 2048 with hs
  have hs_pos : 0 < s := by
    rw [hs]
    positivity
  -- the image set is `A '' rawBlackCircle`, `A z = (s z.1, -s z.2)`
  have hfst : Prod.fst '' ((fun z : ℝ × ℝ => (s * z.1, -(s * z.2))) '' rawBlackCircle) =
      (fun z : ℝ × ℝ => s * z.1) '' rawBlackCircle := by
    ext x; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hsnd : Prod.snd '' ((fun z : ℝ × ℝ => (s * z.1, -(s * z.2))) '' rawBlackCircle) =
      (fun z : ℝ × ℝ => -(s * z.2)) '' rawBlackCircle := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [hfst, hsnd]
  constructor
  · apply IsLeast.csInf_eq
    constructor
    · refine Exists.intro (140, 1433 / 2) ?_
      exact ⟨rawBlackCircle_left_mem, by ring⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := rawBlackCircle_fst_range hz
      nlinarith
  constructor
  · apply IsGreatest.csSup_eq
    constructor
    · refine Exists.intro (1624, 1433 / 2) ?_
      exact ⟨rawBlackCircle_right_mem, by ring⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := rawBlackCircle_fst_range hz
      nlinarith
  constructor
  · apply IsLeast.csInf_eq
    constructor
    · refine Exists.intro (882, 1458) ?_
      exact ⟨rawBlackCircle_top_mem, by ring⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := rawBlackCircle_snd_range hz
      nlinarith
  · apply IsGreatest.csSup_eq
    constructor
    · refine Exists.intro (882, -25) ?_
      exact ⟨rawBlackCircle_bottom_mem, by ring⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := rawBlackCircle_snd_range hz
      nlinarith

lemma inkNormalize_blackCircle (g : RowGlyph) (hg : g.glyph = .blackCircle)
    (hoff : g.offsetPercent = 0) (hsize : 0 < g.size) :
    inkNormalize (g.toSet false 0) '' g.toSet false 0 = glyphCircle (1 / 2) := by
  rw [blackCircle_toSet g hg hoff hsize]
  rw [Set.image_image]
  have hb := bbox_blackCircle g hg hoff hsize
  rw [blackCircle_toSet g hg hoff hsize] at hb
  simp only [inkNormalize, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [rawBlackCircle, Set.mem_ofPred_eq] at hz
    simp only [glyphCircle, Set.mem_ofPred_eq]
    have hspos : 0 < g.size / 2048 := by positivity
    field_simp
    nlinarith [hz.1]
  · intro hp
    simp only [glyphCircle, Set.mem_ofPred_eq] at hp
    refine ⟨((140 : ℝ) + 1484 * p.1, (1458 : ℝ) - 1483 * p.2), ?_, ?_⟩
    · simp only [rawBlackCircle, Set.mem_ofPred_eq]
      constructor
      · have hspos : 0 < g.size / 2048 := by positivity
        field_simp
        nlinarith [hp]
      · have h1 : 0 ≤ p.1 ∧ p.1 ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg (p.1 - 1 / 2), sq_nonneg (2 * p.2 - 1)]
        have h2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg (p.1 - 1 / 2), sq_nonneg (2 * p.2 - 1)]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    · have hspos : 0 < g.size / 2048 := by positivity
      field_simp
      ring

/-- A one-glyph `●` text box with the Triangle: Up warp. -/
def triangleCircleBox : TextBox :=
  { glyphs := [{ glyph := .blackCircle, sizeTenths := 720, spacingTenths := 0 }],
    wSteps := 50, hSteps := 50, warp := .preset .triangleUp .default }

lemma triangleUp_map_eq (a b w h : ℝ) :
    WarpPreset.map .triangleUp a b w h = triangleWarp 0 0 w h a := by
  funext p
  simp only [WarpPreset.map, triangleWarp]
  unfold Pconstructible.ruledWarp Pconstructible.Warp.ruledWarp segGuide
  simp only [zero_add, mul_zero, Prod.mk.injEq]
  constructor
  · trivial
  · ring

lemma triangleCircleBox_ink :
    triangleCircleBox.ink =
      ({ glyph := .blackCircle, sizeTenths := 720, spacingTenths := 0 } : RowGlyph).toSet false 0 := by
  simp [TextBox.ink, triangleCircleBox, rowInk]

lemma triangleCircleBox_outlineAt (a b w h : ℝ) :
    triangleCircleBox.outlineAt a b w h =
      triangleWarp 0 0 w h a '' glyphCircle (1 / 2) := by
  simp only [TextBox.outlineAt, triangleCircleBox]
  rw [triangleUp_map_eq]
  change triangleWarp 0 0 w h a ''
    (inkNormalize triangleCircleBox.ink '' triangleCircleBox.ink) = _
  rw [triangleCircleBox_ink]
  rw [inkNormalize_blackCircle
    ({ glyph := .blackCircle, sizeTenths := 720, spacingTenths := 0 } : RowGlyph) rfl rfl]
  · norm_num [RowGlyph.size, RowGlyph.storedSize, snap]

end Pconstructible.Warp
