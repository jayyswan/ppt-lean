import Mo214693Skel.Bridge
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
noncomputable local instance:DecidableEq K3:=Classical.decEq _
private lemma nrm_add_eq_max {x y:K3} (h:nrm x ≠ nrm y) :
    nrm (x+y)=max (nrm x) (nrm y) :=
  IsNonarchimedean.add_eq_max_of_ne' _ (PadicAlgCl.isNonarchimedean 3)
    (fun a=>(norm_neg a).symm) h
private noncomputable def val (x:K3):WithTop ℝ :=
  if x=0 then ⊤ else ↑(-Real.log (nrm x)/Real.log 3)
private lemma log_three_pos:0 < Real.log 3:=Real.log_pos (by norm_num)
private lemma val_coe {x:K3} (hx:x ≠ 0) :
    val x=↑(-Real.log (nrm x)/Real.log 3):=by
  simp [val, hx]
private lemma val_zero:val 0=⊤:=by simp [val]
private lemma val_one:val (1:K3)=0:=by
  rw [val_coe one_ne_zero, nrm_eq_norm, norm_one, Real.log_one]
  simp
private lemma val_mul {x y:K3} (hx:x ≠ 0) (hy:y ≠ 0) :
    val (x*y)=val x+val y:=by
  rw [val_coe (mul_ne_zero hx hy), val_coe hx, val_coe hy]
  rw [← WithTop.coe_add]
  congr 1
  simp only [nrm_eq_norm]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  field_simp
  ring
private lemma val_neg (x:K3):val (-x)=val x:=by
  by_cases hx:x=0
  · subst x; simp [val_zero]
  · have hnx:-x ≠ 0:=neg_ne_zero.mpr hx
    rw [val_coe hnx, val_coe hx]
    congr 1
    simp only [nrm_eq_norm, norm_neg]
private lemma val_pow {x:K3} (hx:x ≠ 0) (n:ℕ) :
    val (x ^ n)=n • val x:=by
  induction n with
  | zero=>simpa using val_one
  | succ n ih =>
    rw [pow_succ, val_mul (pow_ne_zero n hx) hx, ih, succ_nsmul]
private lemma val_natCast {n:ℕ} (hn:n ≠ 0) :
    val (n:K3)=↑(padicValNat 3 n:ℝ):=by
  have hnK:(n:K3) ≠ 0:=Nat.cast_ne_zero.mpr hn
  have hnQ:(n:ℚ_[3]) ≠ 0:=Nat.cast_ne_zero.mpr hn
  rw [val_coe hnK]
  congr 1
  have hnorm:nrm (n:K3)=(3:ℝ) ^ (-(Padic.valuation (n:ℚ_[3]))):=by
    rw [nrm_natCast, Padic.norm_eq_zpow_neg_valuation hnQ]
    norm_num
  have hval_int:=Padic.valuation_natCast (p:=3) n
  have hval:(Padic.valuation (n:ℚ_[3]):ℝ)=(padicValNat 3 n:ℝ):=by
    simpa using congrArg (fun z:ℤ=>(z:ℝ)) hval_int
  rw [hnorm, Real.log_zpow, Int.cast_neg, hval]
  field_simp
private lemma val_le_iff {x y:K3} (hx:x ≠ 0) (hy:y ≠ 0) :
    val x ≤ val y ↔ nrm y ≤ nrm x:=by
  rw [val_coe hx, val_coe hy, WithTop.coe_le_coe (α:=ℝ),
    div_le_div_iff_of_pos_right log_three_pos]
  have hxpos:0 < nrm x:=by rw [nrm_eq_norm]; exact norm_pos_iff.mpr hx
  have hypos:0 < nrm y:=by rw [nrm_eq_norm]; exact norm_pos_iff.mpr hy
  rw [neg_le_neg_iff, Real.log_le_log_iff hypos hxpos]
private lemma val_lt_iff {x y:K3} (hx:x ≠ 0) (hy:y ≠ 0) :
    val x < val y ↔ nrm y < nrm x:=by
  rw [val_coe hx, val_coe hy, WithTop.coe_lt_coe (α:=ℝ),
    div_lt_div_iff_of_pos_right log_three_pos]
  have hxpos:0 < nrm x:=by rw [nrm_eq_norm]; exact norm_pos_iff.mpr hx
  have hypos:0 < nrm y:=by rw [nrm_eq_norm]; exact norm_pos_iff.mpr hy
  rw [neg_lt_neg_iff, Real.log_lt_log_iff hypos hxpos]
private lemma val_eq_iff {x y:K3} (hx:x ≠ 0) (hy:y ≠ 0) :
    val x=val y ↔ nrm x=nrm y:=by
  constructor
  · intro h
    have h1:nrm y ≤ nrm x:=(val_le_iff hx hy).mp (le_of_eq h)
    have h2:nrm x ≤ nrm y:=(val_le_iff hy hx).mp (ge_of_eq h)
    exact le_antisymm h2 h1
  · intro h
    rw [val_coe hx, val_coe hy, h]
private lemma val_add_ge_min (x y:K3) :
    min (val x) (val y) ≤ val (x+y):=by
  by_cases hx:x=0
  · subst x; simp [val_zero, val]
  by_cases hy:y=0
  · subst y; simp [val_zero, val]
  by_cases hxy:x+y=0
  · rw [hxy, val_zero]; exact le_top
  have hnorm:nrm (x+y) ≤ max (nrm x) (nrm y):=by
    rw [nrm_eq_norm, nrm_eq_norm, nrm_eq_norm]
    exact IsUltrametricDist.norm_add_le_max x y
  rcases le_total (nrm x) (nrm y) with hxy_norm | hxy_norm
  · have hmin:min (val x) (val y)=val y:=by
      apply le_antisymm
      · exact min_le_right _ _
      · have hle:val y ≤ val x:=(val_le_iff hy hx).mpr hxy_norm
        rw [min_eq_right hle]
    rw [hmin]
    exact (val_le_iff hy hxy).mpr (by simpa [max_eq_right hxy_norm] using hnorm)
  · have hmin:min (val x) (val y)=val x:=by
      apply le_antisymm
      · exact min_le_left _ _
      · have hle:val x ≤ val y:=(val_le_iff hx hy).mpr hxy_norm
        rw [min_eq_left hle]
    rw [hmin]
    exact (val_le_iff hx hxy).mpr (by simpa [max_eq_left hxy_norm] using hnorm)
private lemma val_add_eq_of_ne {x y:K3} (hx:x ≠ 0) (hy:y ≠ 0)
    (hne:nrm x ≠ nrm y) :
    val (x+y)=min (val x) (val y):=by
  have hxy:x+y ≠ 0:=by
    intro h0
    apply hne
    have:x=-y:=eq_neg_of_add_eq_zero_left h0
    rw [this, nrm_eq_norm, nrm_eq_norm, norm_neg]
  have hnorm:nrm (x+y)=max (nrm x) (nrm y):=nrm_add_eq_max hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmax:max (nrm x) (nrm y)=nrm y:=max_eq_right hlt.le
    have hmin:min (val x) (val y)=val y:=by
      have:val y < val x:=(val_lt_iff hy hx).mpr hlt
      exact min_eq_right this.le
    rw [hmin]
    exact (val_eq_iff hxy hy).mpr (by rw [hnorm, hmax])
  · have hmax:max (nrm x) (nrm y)=nrm x:=max_eq_left hgt.le
    have hmin:min (val x) (val y)=val x:=by
      have:val x < val y:=(val_lt_iff hx hy).mpr hgt
      exact min_eq_left this.le
    rw [hmin]
    exact (val_eq_iff hxy hx).mpr (by rw [hnorm, hmax])
private lemma val_of_Q3 (q:ℚ_[3]) (hq:q ≠ 0) :
    val (algebraMap ℚ_[3] K3 q) =
      ↑(-Real.log ‖q‖/Real.log 3):=by
  have hK:algebraMap ℚ_[3] K3 q ≠ 0:=by
    intro h
    exact hq ((algebraMap ℚ_[3] K3).injective (by simpa using h))
  rw [val_coe hK]
  congr 1
  have hnorm:nrm (algebraMap ℚ_[3] K3 q)=‖q‖:=by
    rw [nrm_eq_norm]
    change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 q)=‖q‖
    exact spectralNorm_extends (K:=ℚ_[3]) (L:=K3) q
  rw [hnorm]
private lemma val_natCast_nonneg (n:ℕ):0 ≤ val (n:K3):=by
  by_cases hn:n=0
  · subst n
    simp [val_zero]
  · rw [val_natCast hn]
    exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)
private lemma val_intCast_nonneg (u:ℤ):0 ≤ val (u:K3):=by
  obtain ⟨n, rfl | rfl⟩:=u.eq_nat_or_neg
  · have h:((n:ℤ):K3)=(n:K3):=by push_cast; ring
    rw [h]
    exact val_natCast_nonneg n
  · have h:((-(n:ℤ):ℤ):K3)=-(n:K3):=by push_cast; ring
    rw [h, val_neg]
    exact val_natCast_nonneg n
private lemma val_pos_iff {x:K3} (hx:x ≠ 0) :
    0 < val x ↔ nrm x < 1:=by
  rw [val_coe hx, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  have hpos:0 < nrm x:=by
    rw [nrm_eq_norm]
    exact norm_pos_iff.mpr hx
  have hlogiff:Real.log (nrm x) < 0 ↔ nrm x < 1:=by
    rw [← Real.log_one, Real.log_lt_log_iff hpos zero_lt_one]
  constructor
  · intro h
    have hm:=mul_pos h log_three_pos
    rw [div_mul_cancel₀ _ (ne_of_gt log_three_pos)] at hm
    exact hlogiff.mp (by linarith)
  · intro h
    have hlog:Real.log (nrm x) < 0:=hlogiff.mpr h
    have hneg:0 < -Real.log (nrm x):=by linarith
    exact div_pos hneg log_three_pos
private lemma val_lt_zero_iff {x:K3} (hx:x ≠ 0) :
    val x < 0 ↔ 1 < nrm x:=by
  rw [val_coe hx, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  have hpos:0 < nrm x:=by
    rw [nrm_eq_norm]
    exact norm_pos_iff.mpr hx
  have hlogiff:0 < Real.log (nrm x) ↔ 1 < nrm x:=by
    rw [← Real.log_one, Real.log_lt_log_iff zero_lt_one hpos]
  constructor
  · intro h
    have hlog:0 < Real.log (nrm x):=by
      by_contra hle
      push_neg at hle
      have hge:0 ≤ -Real.log (nrm x):=by linarith
      have hnonneg:0 ≤ -Real.log (nrm x)/Real.log 3 :=
        div_nonneg hge (le_of_lt log_three_pos)
      linarith
    exact hlogiff.mp hlog
  · intro h
    have hlog:0 < Real.log (nrm x):=hlogiff.mpr h
    have hneg:-Real.log (nrm x) < 0:=by linarith
    exact div_neg_of_neg_of_pos hneg log_three_pos
private lemma val_eq_zero_iff {x:K3} (hx:x ≠ 0) :
    val x=0 ↔ nrm x=1:=by
  constructor
  · intro h
    have h1:¬ 1 < nrm x:=by
      rw [← val_lt_zero_iff hx]
      exact not_lt.mpr (le_of_eq h.symm)
    have h2:¬ nrm x < 1:=by
      rw [← val_pos_iff hx]
      exact not_lt.mpr (le_of_eq h)
    exact le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
  · intro h
    rw [val_coe hx, h, Real.log_one]
    simp
private lemma val_pos_of_nrm_lt_one {x:K3} (hx:x ≠ 0) (h:nrm x < 1) :
    0 < val x :=
  (val_pos_iff hx).mpr h
private lemma nrm_sub_one_eq_one_of_nrm_lt_one {x:K3} (hx:nrm x < 1) :
    nrm (x-1)=1:=by
  have h1:nrm (1:K3)=1:=by rw [nrm_eq_norm, norm_one]
  apply le_antisymm
  · by_contra hnot
    have hgt:1 < nrm (x-1):=not_le.mp hnot
    have hne:nrm (x-1) ≠ nrm (1:K3):=by
      rw [h1]
      exact ne_of_gt hgt
    have heq:=nrm_add_eq_max (x:=x-1) (y:=(1:K3)) hne
    have hid:(x-1)+1=x:=by ring
    rw [hid, h1] at heq
    have hmax:max (nrm (x-1)) 1=nrm (x-1):=max_eq_left (le_of_lt hgt)
    rw [hmax] at heq
    linarith
  · by_contra hnot
    have hlt:nrm (x-1) < 1:=not_le.mp hnot
    have hle:nrm (1:K3) ≤ max (nrm (x-1)) (nrm x):=by
      have he:(-1:K3)=(x-1)+(-x):=by ring
      have hneg1:nrm (-1:K3)=nrm (1:K3):=by
        simpa [nrm_eq_norm] using norm_neg (1:K3)
      calc nrm (1:K3)=nrm (-1:K3):=hneg1.symm
        _=nrm ((x-1)+(-x)):=congrArg nrm he
        _ ≤ max (nrm (x-1)) (nrm (-x)):=by
          rw [nrm_eq_norm, nrm_eq_norm, nrm_eq_norm]
          exact IsUltrametricDist.norm_add_le_max (x-1) (-x)
        _=max (nrm (x-1)) (nrm x):=by
          have hxneg:nrm (-x)=nrm x:=by
            simpa [nrm_eq_norm] using norm_neg x
          rw [hxneg]
    have hmax:max (nrm (x-1)) (nrm x) < 1:=max_lt hlt hx
    linarith
private lemma val_sub_one_eq_zero_of_pos {x:K3} (hx:x ≠ 0)
    (hpos:0 < val x):val (x-1)=0:=by
  have hxlt:nrm x < 1:=(val_pos_iff hx).mp hpos
  have hn:nrm (x-1)=1:=nrm_sub_one_eq_one_of_nrm_lt_one hxlt
  have hsub0:x-1 ≠ 0:=by
    intro h
    have hx1:x=1:=sub_eq_zero.mp h
    subst x
    rw [nrm_eq_norm, norm_one] at hxlt
    exact lt_irrefl _ hxlt
  exact (val_eq_zero_iff hsub0).mpr hn
private lemma val_one_sub_eq_zero {eps:K3} (h:0 < val eps) :
    val (1-eps)=0:=by
  by_cases h0:eps=0
  · subst eps
    rw [sub_zero, val_one]
  · have hz:=val_sub_one_eq_zero_of_pos h0 h
    have he:1-eps=-(eps-1):=by ring
    rw [he, val_neg, hz]
private lemma val_add_eq_of_lt_left {x y:K3} (h:val x < val y) :
    val (x+y)=val x:=by
  by_cases hy:y=0
  · subst y
    simp
  have hx:x ≠ 0:=by
    intro hx0
    subst x
    rw [val_zero] at h
    exact absurd h (not_lt.mpr le_top)
  have hne:nrm x ≠ nrm y:=by
    intro heq
    exact (ne_of_lt h) ((val_eq_iff hx hy).mpr heq)
  rw [val_add_eq_of_ne hx hy hne]
  exact min_eq_left (le_of_lt h)
private lemma val_sub_ge_min (x y:K3) :
    min (val x) (val y) ≤ val (x-y):=by
  rw [sub_eq_add_neg, ← val_neg y]
  exact val_add_ge_min x (-y)
private lemma val_sub_eq_of_lt {x y:K3} (h:val x < val y) :
    val (x-y)=val x:=by
  rw [sub_eq_add_neg]
  have h':val x < val (-y):=by rwa [val_neg]
  exact val_add_eq_of_lt_left h'
private lemma val_mul_ge_right {x y:K3} (hx:0 ≤ val x) :
    val y ≤ val (x*y):=by
  by_cases hx0:x=0
  · subst x
    rw [zero_mul, val_zero]
    exact le_top
  · by_cases hy0:y=0
    · subst y
      rw [mul_zero, val_zero]
    · rw [val_mul hx0 hy0]
      calc val y=0+val y:=(zero_add _).symm
        _ ≤ val x+val y:=add_le_add hx (le_refl _)
private lemma val_mul_ge_left {x y:K3} (hy:0 ≤ val y) :
    val x ≤ val (x*y):=by
  by_cases hx0:x=0
  · subst x
    rw [zero_mul, val_zero]
  · by_cases hy0:y=0
    · subst y
      rw [mul_zero, val_zero]
      exact le_top
    · rw [val_mul hx0 hy0]
      calc val x=val x+0:=(add_zero _).symm
        _ ≤ val x+val y:=add_le_add (le_refl _) hy
private lemma val_mul_nonneg {x y:K3} (hx:0 ≤ val x) (hy:0 ≤ val y) :
    0 ≤ val (x*y):=by
  by_cases hx0:x=0
  · subst x
    simp [val_zero]
  · by_cases hy0:y=0
    · subst y
      simp [val_zero]
    · rw [val_mul hx0 hy0]
      exact add_nonneg hx hy
private lemma val_add_nonneg {x y:K3} (hx:0 ≤ val x) (hy:0 ≤ val y) :
    0 ≤ val (x+y) :=
  le_trans (le_min hx hy) (val_add_ge_min x y)
private lemma val_pow_two_eq {x:K3} (hx:x ≠ 0) :
    val (x ^ 2)=val x+val x:=by
  rw [val_pow hx 2, two_nsmul]
private lemma val_add_self_gt {e:WithTop ℝ} (h:0 < e) (hne:e ≠ ⊤) :
    e < e+e:=by
  obtain ⟨r, rfl⟩:=WithTop.ne_top_iff_exists.mp hne
  rw [← WithTop.coe_add, WithTop.coe_lt_coe]
  have hr:(0:ℝ) < r:=by simpa using h
  linarith
private lemma val_sum_ge {ι:Type*} (s:Finset ι) (f:ι → K3) {w:WithTop ℝ}
    (h:∀ i ∈ s, w ≤ val (f i)):w ≤ val (∑ i ∈ s, f i):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, val_zero]
    exact le_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))) (val_add_ge_min _ _)
private lemma val_sum_gt {ι:Type*} (t:Finset ι) (f:ι → K3) {a:WithTop ℝ}
    (ha:a ≠ ⊤) (h:∀ i ∈ t, a < val (f i)):a < val (∑ i ∈ t, f i):=by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, val_zero]
    exact lt_top_iff_ne_top.mpr ha
  | insert b t hb ih =>
    rw [Finset.sum_insert hb]
    have hrest:=ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    have hb':=h b (Finset.mem_insert_self b t)
    exact lt_of_lt_of_le (lt_min hb' hrest) (val_add_ge_min _ _)
private lemma val_sum_eq_of_lt_all {ι:Type*} (s:Finset ι) (f:ι → K3) {j:ι}
    (hj:j ∈ s) (h:∀ i ∈ s, i ≠ j → val (f j) < val (f i)) :
    val (∑ i ∈ s, f i)=val (f j):=by
  classical
  have hsum:∑ i ∈ s, f i=f j+∑ i ∈ s.erase j, f i:=by
    rw [← Finset.sum_erase_add s f hj]
    exact add_comm _ _
  rw [hsum]
  by_cases herase:s.erase j=∅
  · rw [herase, Finset.sum_empty, add_zero]
  · have hmem:(s.erase j).Nonempty:=Finset.nonempty_iff_ne_empty.mpr herase
    obtain ⟨i0, hi0⟩:=hmem
    have hi0s:i0 ∈ s:=Finset.mem_of_mem_erase hi0
    have hne0:i0 ≠ j:=Finset.ne_of_mem_erase hi0
    have hlt0:val (f j) < val (f i0):=h i0 hi0s hne0
    have hne_top:val (f j) ≠ ⊤:=ne_top_of_lt hlt0
    have hrest_gt:val (f j) < val (∑ i ∈ s.erase j, f i) :=
      val_sum_gt (s.erase j) f hne_top (fun i hi =>
        h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    have hfj0:f j ≠ 0:=by
      intro hz
      rw [hz, val_zero] at hlt0
      exact absurd hlt0 (not_lt.mpr le_top)
    by_cases hrest0:(∑ i ∈ s.erase j, f i)=0
    · rw [hrest0, add_zero]
    · have hrest_gt':val (f j) < val (∑ i ∈ s.erase j, f i):=hrest_gt
      have hnrm:nrm (f j) ≠ nrm (∑ i ∈ s.erase j, f i):=by
        exact ne_of_gt ((val_lt_iff hfj0 hrest0).mp hrest_gt')
      rw [val_add_eq_of_ne hfj0 hrest0 hnrm]
      exact min_eq_left (le_of_lt hrest_gt')
private lemma one_sub_pow_expansion {eps:K3} (h:0 < val eps) (m:ℕ) :
    ∃ g:K3, 0 ≤ val g ∧
      (1-eps) ^ m=1 - (m:K3)*eps+eps ^ 2*g:=by
  induction m with
  | zero=>exact ⟨0, by simp [val_zero], by simp⟩
  | succ m ih =>
    obtain ⟨g, hg, hg_eq⟩:=ih
    refine ⟨(m:K3)+g*(1-eps), ?_, ?_⟩
    · have hm:0 ≤ val (m:K3):=val_natCast_nonneg m
      have hgterm:0 ≤ val (g*(1-eps)):=by
        by_cases hg0:g=0
        · simp [hg0, val_zero]
        · have h1e:1-eps ≠ 0:=by
            intro hz
            have hv:=val_one_sub_eq_zero h
            rw [hz, val_zero] at hv
            exact absurd hv (by simp)
          rw [val_mul hg0 h1e, val_one_sub_eq_zero h, add_zero]
          exact hg
      exact val_add_nonneg hm hgterm
    · rw [pow_succ, hg_eq]
      push_cast
      ring
private lemma one_sub_zpow_expansion {eps:K3} (h:0 < val eps) (u:ℤ) :
    ∃ g:K3, 0 ≤ val g ∧
      (1-eps) ^ u=1 - (u:K3)*eps+eps ^ 2*g:=by
  obtain ⟨m, rfl | rfl⟩:=u.eq_nat_or_neg
  · obtain ⟨g, hg, heq⟩:=one_sub_pow_expansion h m
    refine ⟨g, hg, ?_⟩
    rw [zpow_natCast, heq]
    push_cast
    ring
  · by_cases heps0:eps=0
    · subst eps
      refine ⟨0, by simp [val_zero], ?_⟩
      simp
    · by_cases hm0:m=0
      · subst m
        refine ⟨0, by simp [val_zero], ?_⟩
        simp
      have h1e0:1-eps ≠ 0:=by
        intro hz
        have hv:=val_one_sub_eq_zero h
        rw [hz, val_zero] at hv
        exact absurd hv (by simp)
      have hinv0:(1-eps)⁻¹ ≠ 0:=inv_ne_zero h1e0
      have hvalinv:val ((1-eps)⁻¹)=0:=by
        have hmul:=val_mul h1e0 hinv0
        rw [mul_inv_cancel₀ h1e0, val_one, val_one_sub_eq_zero h, zero_add] at hmul
        exact hmul.symm
      let eps':K3:=1 - (1-eps)⁻¹
      have heps'_eq:eps'=-(eps*(1-eps)⁻¹):=by
        dsimp [eps']
        field_simp [h1e0]
        ring
      have heps'_ne:eps' ≠ 0:=by
        rw [heps'_eq]
        exact neg_ne_zero.mpr (mul_ne_zero heps0 hinv0)
      have hval_eps':val eps'=val eps:=by
        rw [heps'_eq, val_neg, val_mul heps0 hinv0, hvalinv, add_zero]
      have heps'pos:0 < val eps':=by rw [hval_eps']; exact h
      obtain ⟨g', hg', heq'⟩:=one_sub_pow_expansion heps'pos m
      have hL:(1-eps) ^ (-(m:ℤ))=(1-eps') ^ m:=by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        congr 1
        dsimp [eps']
        ring
      refine ⟨(m:K3)*(1-eps)⁻¹+g'*((1-eps)⁻¹) ^ 2, ?_, ?_⟩
      · have h1:0 ≤ val ((m:K3)*(1-eps)⁻¹) :=
          val_mul_nonneg (val_natCast_nonneg m) (le_of_eq hvalinv.symm)
        have hinv2:0 ≤ val (((1-eps)⁻¹) ^ 2):=by
          rw [val_pow hinv0 2, hvalinv]
          simp
        have h2:0 ≤ val (g'*((1-eps)⁻¹) ^ 2):=val_mul_nonneg hg' hinv2
        exact val_add_nonneg h1 h2
      · rw [hL, heq']
        dsimp [eps']
        push_cast
        field_simp [h1e0]
        ring
private lemma val_one_sub_zpow_sub_one_ge {eps:K3} (h:0 < val eps) (u:ℤ) :
    val eps ≤ val ((1-eps) ^ u-1):=by
  obtain ⟨g, hg, heq⟩:=one_sub_zpow_expansion h u
  by_cases heps0:eps=0
  · subst eps
    simp [val_zero]
  have hsub:(1-eps) ^ u-1=-((u:K3)*eps)+eps ^ 2*g:=by
    rw [heq]
    ring
  rw [hsub]
  have h1:val eps ≤ val (-((u:K3)*eps)):=by
    rw [val_neg]
    exact val_mul_ge_right (val_intCast_nonneg u)
  have h2:val eps ≤ val (eps ^ 2*g):=by
    have hfin:val eps ≠ ⊤:=by
      rw [val_coe heps0]
      exact WithTop.coe_ne_top
    have hgt:val eps < val eps+val eps:=val_add_self_gt h hfin
    have hp2:val (eps ^ 2)=val eps+val eps:=val_pow_two_eq heps0
    have hle:val (eps ^ 2) ≤ val (eps ^ 2*g):=val_mul_ge_left hg
    exact le_trans (le_of_lt (hp2 ▸ hgt)) hle
  exact le_trans (le_min h1 h2) (val_add_ge_min _ _)
private lemma val_one_sub_zpow_sub_one_eq_of_val_eq_zero {eps:K3}
    (h:0 < val eps) {u:ℤ} (hu:val (u:K3)=0) :
    val ((1-eps) ^ u-1)=val eps:=by
  by_cases heps0:eps=0
  · subst eps
    simp [val_zero]
  obtain ⟨g, hg, heq⟩:=one_sub_zpow_expansion h u
  have hsub:(1-eps) ^ u-1=-((u:K3)*eps)+eps ^ 2*g:=by
    rw [heq]
    ring
  rw [hsub]
  have hu0:(u:K3) ≠ 0:=by
    intro hz
    rw [hz, val_zero] at hu
    exact absurd hu (by simp)
  have ha_val:val (-((u:K3)*eps))=val eps:=by
    rw [val_neg, val_mul hu0 heps0, hu, zero_add]
  have hb_gt:val eps < val (eps ^ 2*g):=by
    have hfin:val eps ≠ ⊤:=by
      rw [val_coe heps0]
      exact WithTop.coe_ne_top
    have hgt:val eps < val eps+val eps:=val_add_self_gt h hfin
    by_cases hg0:g=0
    · rw [hg0, mul_zero, val_zero, val_coe heps0]
      exact WithTop.coe_lt_top _
    · have hp2:val (eps ^ 2)=val eps+val eps:=val_pow_two_eq heps0
      rw [val_mul (pow_ne_zero 2 heps0) hg0]
      have hle:val eps+val eps ≤ val (eps ^ 2)+val g:=by
        rw [hp2]
        simpa using add_le_add (le_refl (val eps+val eps)) hg
      exact lt_of_lt_of_le hgt hle
  rw [val_add_eq_of_lt_left (by rw [ha_val]; exact hb_gt), ha_val]
private lemma val_one_sub_zpow_add_ge {eps:K3} (h:0 < val eps) (u:ℤ) :
    val eps+val eps ≤
      val ((1-eps) ^ u-1+(u:K3)*eps):=by
  obtain ⟨g, hg, heq⟩:=one_sub_zpow_expansion h u
  have hsub:(1-eps) ^ u-1+(u:K3)*eps=eps ^ 2*g:=by
    rw [heq]
    ring
  rw [hsub]
  by_cases heps0:eps=0
  · subst eps
    simp [val_zero]
  by_cases hg0:g=0
  · rw [hg0, mul_zero, val_zero]
    exact le_top
  · rw [val_mul (pow_ne_zero 2 heps0) hg0, val_pow_two_eq heps0]
    simpa using add_le_add (le_refl (val eps+val eps)) hg
private lemma pow_sub_one_mod_pow_eq_sub_one {i l:ℕ} (hl1:1 ≤ l) (hli:l ≤ i) :
    (3 ^ i-1) % 3 ^ l=3 ^ l-1:=by
  have hpow:3 ^ i=3 ^ (i-l)*3 ^ l:=by
    rw [← pow_add, Nat.sub_add_cancel hli]
  have hq:1 ≤ 3 ^ (i-l):=Nat.one_le_pow _ _ (by norm_num)
  have hb:1 ≤ 3 ^ l:=Nat.one_le_pow _ _ (by norm_num)
  have hdec:3 ^ i-1=(3 ^ (i-l)-1)*3 ^ l+(3 ^ l-1):=by
    rw [hpow]
    have hq':3 ^ (i-l)=(3 ^ (i-l)-1)+1 :=
      (Nat.sub_add_cancel hq).symm
    conv_lhs=>rw [hq']
    rw [Nat.add_mul, one_mul]
    omega
  rw [hdec, add_comm ((3 ^ (i-l)-1)*3 ^ l) (3 ^ l-1),
    mul_comm (3 ^ (i-l)-1) (3 ^ l), Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt
    (Nat.sub_lt (pow_pos (by norm_num:(0:ℕ) < 3) l) zero_lt_one)
private lemma rem_sum_lt_pow {N i l:ℕ} (hN:1 ≤ N)
    (hi:i ≤ padicValNat 3 N) (hl1:1 ≤ l) :
    (3 ^ i-1) % 3 ^ l+(N-1 - (3 ^ i-1)) % 3 ^ l < 3 ^ l:=by
  have hNpos:0 < N:=hN
  have hNne:N ≠ 0:=by omega
  have h3iDvdN:3 ^ i ∣ N:=(padicValNat_dvd_iff_le (p:=3) (a:=N) hNne).mpr hi
  have h3i_le_N:3 ^ i ≤ N:=Nat.le_of_dvd hNpos h3iDvdN
  have hsubeq:N-1 - (3 ^ i-1)=N-3 ^ i:=by omega
  rw [hsubeq]
  rcases lt_or_ge l i with hli | hli
  · have hli_le:l ≤ i:=le_of_lt hli
    rw [pow_sub_one_mod_pow_eq_sub_one hl1 hli_le]
    have hdvdN:3 ^ l ∣ N :=
      (padicValNat_dvd_iff_le (p:=3) (a:=N) hNne).mpr (le_trans hli_le hi)
    have hdvd:3 ^ l ∣ N-3 ^ i :=
      Nat.dvd_sub hdvdN (pow_dvd_pow 3 hli_le)
    rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero]
    exact Nat.sub_lt (pow_pos (by norm_num:(0:ℕ) < 3) l) zero_lt_one
  · have hmodk:(3 ^ i-1) % 3 ^ l=3 ^ i-1:=by
      apply Nat.mod_eq_of_lt
      have hpcle:3 ^ i ≤ 3 ^ l :=
        pow_le_pow_right' (a:=(3:ℕ)) (by norm_num) hli
      have hpos:0 < 3 ^ i:=pow_pos (by norm_num) i
      omega
    rw [hmodk]
    have h3iDvdNsub:3 ^ i ∣ N-3 ^ i:=Nat.dvd_sub h3iDvdN (dvd_refl _)
    have hpow_l:3 ^ l=3 ^ i*3 ^ (l-i):=by
      rw [← pow_add, Nat.add_sub_of_le hli]
    let M:ℕ:=(N-3 ^ i)/3 ^ i
    have hNsub:N-3 ^ i=3 ^ i*M:=by
      dsimp [M]
      rw [mul_comm]
      exact (Nat.div_mul_cancel h3iDvdNsub).symm
    let t:ℕ:=M % 3 ^ (l-i)
    have hmodr:(N-3 ^ i) % 3 ^ l=3 ^ i*t:=by
      dsimp [t]
      rw [hNsub, hpow_l, Nat.mul_mod_mul_left]
    have htlt:t < 3 ^ (l-i):=Nat.mod_lt _ (pow_pos (by norm_num) _)
    have htle:t ≤ 3 ^ (l-i)-1:=by omega
    have hbound:(N-3 ^ i) % 3 ^ l ≤ 3 ^ l-3 ^ i:=by
      rw [hmodr]
      calc 3 ^ i*t ≤ 3 ^ i*(3 ^ (l-i)-1) :=
            Nat.mul_le_mul_left _ htle
        _=3 ^ i*3 ^ (l-i)-3 ^ i:=by
            rw [Nat.mul_sub_left_distrib, mul_one]
        _=3 ^ l-3 ^ i:=by rw [← hpow_l]
    omega
private lemma padicValNat_choose_pred_pow_sub_one_eq_zero {N i:ℕ} (hN:1 ≤ N)
    (hi:i ≤ padicValNat 3 N) :
    padicValNat 3 (Nat.choose (N-1) (3 ^ i-1))=0:=by
  have hkn:3 ^ i-1 ≤ N-1:=by
    have hNne:N ≠ 0:=by omega
    have hdvd:3 ^ i ∣ N:=(padicValNat_dvd_iff_le (p:=3) (a:=N) hNne).mpr hi
    have hle:3 ^ i ≤ N:=Nat.le_of_dvd (by omega) hdvd
    omega
  let b:=Nat.log 3 (N-1)+1
  have hnb:Nat.log 3 (N-1) < b:=Nat.lt_succ_self _
  have hkum:=padicValNat_choose (p:=3) (n:=N-1) (k:=3 ^ i-1)
    (b:=b) hkn hnb
  rw [hkum]
  have hempty:(Finset.Ico 1 b).filter (fun l =>
      3 ^ l ≤ (3 ^ i-1) % 3 ^ l+(N-1 - (3 ^ i-1)) % 3 ^ l)=∅:=by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty]
    constructor
    · rintro ⟨⟨hl1, _⟩, hle⟩
      have hlt:=rem_sum_lt_pow hN hi hl1
      exact absurd hle (not_le.mpr hlt)
    · intro h
      exact h.elim
  rw [hempty, Finset.card_empty]
private lemma padicValNat_choose_ge {N j:ℕ} (hN:1 ≤ N) (hj1:1 ≤ j)
    (hjN:j ≤ N) :
    padicValNat 3 N ≤
      padicValNat 3 (Nat.choose N j) +
        min (padicValNat 3 j) (padicValNat 3 N):=by
  have hNne:N ≠ 0:=by omega
  have hjid:j-1 ≤ N-1:=by omega
  have hid:=Nat.add_one_mul_choose_eq (N-1) (j-1)
  have hNm1:(N-1)+1=N:=Nat.sub_add_cancel hN
  have hjm1:(j-1)+1=j:=Nat.sub_add_cancel hj1
  rw [hNm1, hjm1] at hid
  have hc1:Nat.choose (N-1) (j-1) ≠ 0 :=
    ne_of_gt (Nat.choose_pos hjid)
  have hcj:Nat.choose N j ≠ 0:=ne_of_gt (Nat.choose_pos hjN)
  have hjne:j ≠ 0:=by omega
  have hv:=congrArg (padicValNat 3) hid
  rw [padicValNat.mul hNne hc1, padicValNat.mul hcj hjne] at hv
  have hle:padicValNat 3 N ≤
      padicValNat 3 (Nat.choose N j)+padicValNat 3 j:=by omega
  rcases lt_or_ge (padicValNat 3 j) (padicValNat 3 N) with hlt1 | hge1
  · have hle1:padicValNat 3 j ≤ padicValNat 3 N:=le_of_lt hlt1
    rw [min_eq_left hle1]
    exact hle
  · have hmin:min (padicValNat 3 j) (padicValNat 3 N)=padicValNat 3 N :=
      min_eq_right hge1
    rw [hmin]
    omega
private lemma padicValNat_choose_pow {N i:ℕ} (hN:1 ≤ N)
    (hi:i ≤ padicValNat 3 N) :
    padicValNat 3 (Nat.choose N (3 ^ i))=padicValNat 3 N-i:=by
  have hNne:N ≠ 0:=by omega
  have h3i_le_N:3 ^ i ≤ N:=by
    have hdvd:3 ^ i ∣ N:=(padicValNat_dvd_iff_le (p:=3) (a:=N) hNne).mpr hi
    exact Nat.le_of_dvd (by omega) hdvd
  have h3i_pos:0 < 3 ^ i:=pow_pos (by norm_num) i
  have hid:=Nat.add_one_mul_choose_eq (N-1) (3 ^ i-1)
  have hNm1:(N-1)+1=N:=Nat.sub_add_cancel hN
  have hjm1:(3 ^ i-1)+1=3 ^ i:=Nat.sub_add_cancel (by omega)
  rw [hNm1, hjm1] at hid
  have hc1:Nat.choose (N-1) (3 ^ i-1) ≠ 0 :=
    ne_of_gt (Nat.choose_pos (by omega))
  have hcj:Nat.choose N (3 ^ i) ≠ 0:=ne_of_gt (Nat.choose_pos h3i_le_N)
  have hpowne:3 ^ i ≠ 0:=by omega
  have hv:=congrArg (padicValNat 3) hid
  rw [padicValNat.mul hNne hc1, padicValNat.mul hcj hpowne,
    padicValNat.prime_pow, padicValNat_choose_pred_pow_sub_one_eq_zero hN hi] at hv
  omega
private noncomputable def T (a i:ℕ) (h:ℝ):ℝ :=
  (a:ℝ) - (i:ℝ)+(3:ℝ) ^ i*h
private noncomputable def hk (i:ℕ):ℝ :=
  1/(2*(3:ℝ) ^ (i-1))
private lemma T_sub (a i:ℕ) (h:ℝ) (hi:1 ≤ i) :
    T a (i-1) h-T a i h=2*(3:ℝ) ^ (i-1)*(hk i-h):=by
  dsimp [T, hk]
  have hcast:((i-1:ℕ):ℝ)=(i:ℝ)-1:=by
    rw [Nat.cast_sub hi]
    norm_num
  have hpow:(3:ℝ) ^ i=3*(3:ℝ) ^ (i-1):=by
    have hie:i=(i-1)+1:=by omega
    conv_lhs=>rw [hie]
    rw [pow_succ]
    ring
  have hb:(3:ℝ) ^ (i-1) ≠ 0:=pow_ne_zero _ (by norm_num)
  rw [hcast, hpow]
  field_simp [hb]
  ring
private lemma T_succ_le {a j:ℕ} {h:ℝ} (hj:1 ≤ j) (hle:h ≤ hk j) :
    T a j h ≤ T a (j-1) h:=by
  have hsub:=T_sub a j h hj
  have hpos:0 < 2*(3:ℝ) ^ (j-1):=by positivity
  have hnonneg:0 ≤ 2*(3:ℝ) ^ (j-1)*(hk j-h) :=
    mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr hle)
  linarith
private lemma T_succ_lt {a j:ℕ} {h:ℝ} (hj:1 ≤ j) (hlt:hk j < h) :
    T a (j-1) h < T a j h:=by
  have hsub:=T_sub a j h hj
  have hpos:0 < 2*(3:ℝ) ^ (j-1):=by positivity
  have hneg:2*(3:ℝ) ^ (j-1)*(hk j-h) < 0 :=
    mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
  linarith
private lemma hk_pos {i:ℕ} (hi:1 ≤ i):0 < hk i:=by
  dsimp [hk]
  positivity
private lemma hk_anti {i j:ℕ} (hi:1 ≤ i) (hij:i ≤ j):hk j ≤ hk i:=by
  dsimp [hk]
  apply one_div_le_one_div_of_le
  · positivity
  · have hpow:(3:ℝ) ^ (i-1) ≤ (3:ℝ) ^ (j-1) :=
      pow_le_pow_right₀ (a:=(3:ℝ)) (by norm_num) (by omega)
    have hpos:0 < (3:ℝ) ^ (i-1):=by positivity
    nlinarith
private lemma hk_one:hk 1=1/2:=by
  norm_num [hk]
private lemma hk_two:hk 2=1/6:=by
  norm_num [hk]
private lemma hk_le_sixth {i:ℕ} (hi:2 ≤ i):hk i ≤ 1/6:=by
  rw [← hk_two]
  exact hk_anti (by norm_num) hi
private lemma chain_le {f:ℕ → ℝ} {i K:ℕ}
    (hstep:∀ j, i < j → j ≤ K → f j ≤ f (j-1)) :
    ∀ m, i ≤ m → m ≤ K → f m ≤ f i:=by
  intro m him
  induction m, him using Nat.le_induction with
  | base =>
    intro _
    exact le_rfl
  | succ n hn ih =>
    intro hnK
    have hstepn:f (n+1) ≤ f n:=hstep (n+1) (by omega) hnK
    exact le_trans hstepn (ih (by omega))
private lemma chain_lt {f:ℕ → ℝ} {i K:ℕ}
    (hstep:∀ j, i < j → j ≤ K → f j < f (j-1)) :
    ∀ m, i < m → m ≤ K → f m < f i:=by
  intro m him
  have hstart:i+1 ≤ m:=by omega
  induction m, hstart using Nat.le_induction with
  | base =>
    intro hmK
    have hs:=hstep (i+1) (by omega) hmK
    have hi1:i+1-1=i:=by omega
    rwa [hi1] at hs
  | succ n hn ih =>
    intro hnK
    have hstepn:f (n+1) < f n:=by
      have hs:=hstep (n+1) (by omega) hnK
      have hne:n+1-1=n:=by omega
      rwa [hne] at hs
    have ih':f n < f i:=ih hn (by omega)
    exact lt_trans hstepn ih'
private lemma T_min_of_interval {a k:ℕ} {h:ℝ}
    (hk_le:k ≤ a)
    (hlo:∀ j, k < j → j ≤ a → hk j < h)
    (hhi:∀ j, 1 ≤ j → j ≤ k → h ≤ hk j) :
    ∀ i, i ≤ a → T a k h ≤ T a i h:=by
  intro i hi
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact chain_le (f:=fun m=>T a m h) (i:=i) (K:=k)
      (fun j hj1 hj2=>T_succ_le (a:=a) (h:=h) (by omega)
        (hhi j (by omega) hj2)) k (le_of_lt hik) le_rfl
  · exact le_rfl
  · have h:=chain_le (f:=fun m=>-T a m h) (i:=k) (K:=i)
      (fun j hkj hji=>by
        have hlt:T a (j-1) h < T a j h :=
          T_succ_lt (a:=a) (h:=h) (j:=j) (by omega)
            (hlo j hkj (le_trans hji hi))
        linarith)
      i (le_of_lt hki) le_rfl
    linarith
private lemma T_desc_lt {a j:ℕ} {h:ℝ} (hj:1 ≤ j) (hlt:h < hk j) :
    T a j h < T a (j-1) h:=by
  have hsub:=T_sub a j h hj
  have hpos:0 < 2*(3:ℝ) ^ (j-1):=by positivity
  have hposdiff:0 < 2*(3:ℝ) ^ (j-1)*(hk j-h) :=
    mul_pos hpos (sub_pos.mpr hlt)
  linarith
private lemma T_min_strict_of_interval {a k:ℕ} {h:ℝ}
    (hk_le:k ≤ a)
    (hlo:∀ j, k < j → j ≤ a → hk j < h)
    (hhi:∀ j, 1 ≤ j → j ≤ k → h < hk j) :
    ∀ i, i ≤ a → i ≠ k → T a k h < T a i h:=by
  intro i hi hne
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact chain_lt (f:=fun m=>T a m h) (i:=i) (K:=k)
      (fun j hj1 hj2=>T_desc_lt (a:=a) (h:=h) (j:=j) (by omega)
        (hhi j (by omega) hj2)) k hik le_rfl
  · exact absurd rfl hne
  · have h:=chain_lt (f:=fun m=>-T a m h) (i:=k) (K:=i)
      (fun j hkj hji=>by
        have hlt:T a (j-1) h < T a j h :=
          T_succ_lt (a:=a) (h:=h) (j:=j) (by omega)
            (hlo j hkj (le_trans hji hi))
        linarith)
      i hki le_rfl
    linarith
private lemma one_add_pow_sub_one_eq_sum {w:K3} {N:ℕ} (hN:0 < N) :
    (1+w) ^ N-1 =
      ∑ m ∈ Finset.range N, (Nat.choose N (m+1):K3)*w ^ (m+1):=by
  have h:=add_pow w 1 N
  have h':(1+w) ^ N =
      ∑ m ∈ Finset.range (N+1), w ^ m*(Nat.choose N m:K3):=by
    rw [add_comm 1 w, h]
    apply Finset.sum_congr rfl
    intro m hm
    simp [mul_comm, mul_left_comm, mul_assoc]
  rw [h', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
  rw [add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro m hm
  ring
private lemma val_choose_mul_pow {N j:ℕ} (hj:j ≤ N) {w:K3} (hw0:w ≠ 0)
    {h:ℝ} (hw:val w=↑h) :
    val ((Nat.choose N j:K3)*w ^ j) =
      ↑((padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*h):=by
  have hpos:0 < Nat.choose N j:=Nat.choose_pos hj
  have hc:(Nat.choose N j:K3) ≠ 0:=Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  rw [val_mul hc (pow_ne_zero j hw0),
    val_natCast (ne_of_gt hpos), val_pow hw0 j, hw]
  rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
  congr 1
  simp [nsmul_eq_mul]
private lemma pow_three_le_of_le_padicValNat {N k:ℕ} (hN:1 ≤ N)
    (hk:k ≤ padicValNat 3 N):3 ^ k ≤ N:=by
  have hNne:N ≠ 0:=by omega
  have hdvd:3 ^ padicValNat 3 N ∣ N :=
    (padicValNat_dvd_iff_le_of_ne_one (by norm_num:(3:ℕ) ≠ 1) hNne).mpr le_rfl
  have hle:3 ^ padicValNat 3 N ≤ N:=Nat.le_of_dvd (by omega) hdvd
  have hp:3 ^ k ≤ 3 ^ padicValNat 3 N :=
    pow_le_pow_right₀ (a:=(3:ℕ)) (by norm_num) hk
  omega
private lemma T_le_choose_add {N j k:ℕ} (hN:1 ≤ N) (hj1:1 ≤ j)
    (hjN:j ≤ N) {h:ℝ} (hh:0 < h)
    (hk:k ≤ padicValNat 3 N)
    (hmin:T (padicValNat 3 N) k h ≤
      T (padicValNat 3 N) (min (padicValNat 3 j) (padicValNat 3 N)) h) :
    T (padicValNat 3 N) k h ≤
      (padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*h:=by
  let a:=padicValNat 3 N
  let i':=min (padicValNat 3 j) a
  have hi'a:i' ≤ a:=min_le_right _ _
  have hleNat:=padicValNat_choose_ge hN hj1 hjN
  have hleR:(a:ℝ) ≤ (padicValNat 3 (Nat.choose N j):ℝ)+(i':ℝ):=by
    exact_mod_cast hleNat
  have hvge:(a:ℝ) - (i':ℝ) ≤ (padicValNat 3 (Nat.choose N j):ℝ):=by
    linarith
  have hjne:j ≠ 0:=by omega
  have hdvd:3 ^ i' ∣ j :=
    (padicValNat_dvd_iff_le (p:=3) (a:=j) hjne).mpr (min_le_left _ _)
  have hjgeN:3 ^ i' ≤ j:=Nat.le_of_dvd (by omega) hdvd
  have hjge:(3:ℝ) ^ i' ≤ (j:ℝ):=by
    have hcast:((3 ^ i':ℕ):ℝ) ≤ (j:ℝ):=by exact_mod_cast hjgeN
    simpa using hcast
  have hjh:(3:ℝ) ^ i'*h ≤ (j:ℝ)*h :=
    mul_le_mul_of_nonneg_right hjge (le_of_lt hh)
  have hT:T a i' h ≤ (padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*h:=by
    dsimp [T]
    linarith
  exact le_trans hmin hT
private lemma term_val_eq_T_imp_eq_pow {N j k:ℕ} (hN:1 ≤ N)
    (hj1:1 ≤ j) (hjN:j ≤ N) {h:ℝ} (hh:0 < h)
    (hk:k ≤ padicValNat 3 N)
    (hmin:∀ i, i ≤ padicValNat 3 N →
      T (padicValNat 3 N) k h ≤ T (padicValNat 3 N) i h)
    (huniq:∀ i, i ≤ padicValNat 3 N → i ≠ k →
      T (padicValNat 3 N) k h < T (padicValNat 3 N) i h)
    (heq:T (padicValNat 3 N) k h =
      (padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*h) :
    j=3 ^ k:=by
  let a:=padicValNat 3 N
  let i':=min (padicValNat 3 j) a
  have hi'a:i' ≤ a:=min_le_right _ _
  have hTle:T a i' h ≤
      (padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*h:=by
    exact T_le_choose_add (k:=i') hN hj1 hjN hh hi'a (le_refl _)
  have hk_le_i':T a k h ≤ T a i' h:=hmin i' hi'a
  have hTeq:T a i' h=T a k h:=by
    apply le_antisymm
    · linarith
    · exact hk_le_i'
  have hi'k:i'=k:=by
    by_contra hne
    have hlt:=huniq i' hi'a hne
    linarith
  have hminik:min (padicValNat 3 j) (padicValNat 3 N)=k:=by
    rw [← hi'k]
  have hleNat:=padicValNat_choose_ge hN hj1 hjN
  rw [hminik] at hleNat
  have hvge:(a:ℝ) - (k:ℝ) ≤ (padicValNat 3 (Nat.choose N j):ℝ):=by
    have hleR:(a:ℝ) ≤ (padicValNat 3 (Nat.choose N j):ℝ)+(k:ℝ):=by
      exact_mod_cast hleNat
    linarith
  have hjne:j ≠ 0:=by omega
  have hdvd:3 ^ k ∣ j:=by
    have hleval:k ≤ padicValNat 3 j:=by
      rw [← hminik]
      exact min_le_left _ _
    exact (padicValNat_dvd_iff_le (p:=3) (a:=j) hjne).mpr hleval
  have hjgeN:3 ^ k ≤ j:=Nat.le_of_dvd (by omega) hdvd
  have hjge:(3:ℝ) ^ k ≤ (j:ℝ):=by
    have hcast:((3 ^ k:ℕ):ℝ) ≤ (j:ℝ):=by exact_mod_cast hjgeN
    simpa using hcast
  have hjhle:(3:ℝ) ^ k*h ≤ (j:ℝ)*h :=
    mul_le_mul_of_nonneg_right hjge (le_of_lt hh)
  have hdiff:(j:ℝ)*h - (3:ℝ) ^ k*h ≤ 0:=by
    have hTdef:T a k h=(a:ℝ) - (k:ℝ)+(3:ℝ) ^ k*h:=rfl
    linarith
  have hjeq:(j:ℝ)*h=(3:ℝ) ^ k*h:=by linarith
  have hjd:(j:ℝ)=(3:ℝ) ^ k:=mul_right_cancel₀ (ne_of_gt hh) hjeq
  have hjd':(j:ℝ)=((3 ^ k:ℕ):ℝ):=by simpa using hjd
  exact_mod_cast hjd'
private lemma val_one_add_pow_sub_one_ge {N k:ℕ} (hN:1 ≤ N)
    {w:K3} (hw0:w ≠ 0) {h:ℝ} (hw:val w=↑h) (hh:0 < h)
    (hk:k ≤ padicValNat 3 N)
    (hmin:∀ i, i ≤ padicValNat 3 N →
      T (padicValNat 3 N) k h ≤ T (padicValNat 3 N) i h) :
    ↑(T (padicValNat 3 N) k h) ≤ val ((1+w) ^ N-1):=by
  rw [one_add_pow_sub_one_eq_sum (by omega)]
  apply val_sum_ge
  intro m hm
  have hmN:m < N:=by simpa using hm
  have hj1:1 ≤ m+1:=by omega
  have hjN:m+1 ≤ N:=by omega
  rw [val_choose_mul_pow hjN hw0 hw]
  exact WithTop.coe_le_coe.mpr (T_le_choose_add (k:=k) hN hj1 hjN hh hk
    (hmin (min (padicValNat 3 (m+1)) (padicValNat 3 N)) (min_le_right _ _)))
private lemma val_one_add_pow_sub_one_eq {N k:ℕ} (hN:1 ≤ N)
    {w:K3} (hw0:w ≠ 0) {h:ℝ} (hw:val w=↑h) (hh:0 < h)
    (hk:k ≤ padicValNat 3 N)
    (hmin:∀ i, i ≤ padicValNat 3 N →
      T (padicValNat 3 N) k h ≤ T (padicValNat 3 N) i h)
    (huniq:∀ i, i ≤ padicValNat 3 N → i ≠ k →
      T (padicValNat 3 N) k h < T (padicValNat 3 N) i h) :
    val ((1+w) ^ N-1)=↑(T (padicValNat 3 N) k h):=by
  rw [one_add_pow_sub_one_eq_sum (by omega)]
  let m0:=3 ^ k-1
  have h3pow1:1 ≤ 3 ^ k:=Nat.one_le_pow _ _ (by norm_num)
  have h3k_le:3 ^ k ≤ N:=pow_three_le_of_le_padicValNat hN hk
  have hm0mem:m0 ∈ Finset.range N:=by
    rw [Finset.mem_range]
    dsimp [m0]
    omega
  let f:ℕ → K3:=fun m =>
    (Nat.choose N (m+1):K3)*w ^ (m+1)
  have hval0:val (f m0)=↑(T (padicValNat 3 N) k h):=by
    dsimp [f]
    have hjN:m0+1 ≤ N:=by dsimp [m0]; omega
    rw [val_choose_mul_pow hjN hw0 hw]
    congr 1
    have hjm0:m0+1=3 ^ k:=by dsimp [m0]; omega
    rw [hjm0, padicValNat_choose_pow hN hk]
    dsimp [T]
    rw [Nat.cast_sub hk]
    norm_num [Nat.cast_pow]
  have hlt:∀ m ∈ Finset.range N, m ≠ m0 → val (f m0) < val (f m):=by
    intro m hm hmne
    have hmN:m < N:=by simpa using hm
    have hj1:1 ≤ m+1:=by omega
    have hjN:m+1 ≤ N:=by omega
    rw [hval0]
    dsimp [f]
    rw [val_choose_mul_pow hjN hw0 hw]
    apply WithTop.coe_lt_coe.mpr
    have hle:=T_le_choose_add (k:=k) hN hj1 hjN hh hk
      (hmin (min (padicValNat 3 (m+1)) (padicValNat 3 N)) (min_le_right _ _))
    have hne:T (padicValNat 3 N) k h ≠
        (padicValNat 3 (Nat.choose N (m+1)):ℝ)+((m+1:ℕ):ℝ)*h:=by
      intro heq
      have hp:=term_val_eq_T_imp_eq_pow hN hj1 hjN hh hk hmin huniq heq
      have hm_eq:m=m0:=by dsimp [m0]; omega
      exact hmne hm_eq
    exact lt_of_le_of_ne hle hne
  rw [val_sum_eq_of_lt_all (s:=Finset.range N) (f:=f) hm0mem hlt]
  exact hval0
private lemma val_mul_gen (x y:K3):val (x*y)=val x+val y:=by
  by_cases hx:x=0
  · subst x
    simp [zero_mul, val_zero]
  · by_cases hy:y=0
    · subst y
      simp [mul_zero, val_zero]
    · exact val_mul hx hy
private lemma val_pow_gen (x:K3) (n:ℕ):val (x ^ n)=n • val x:=by
  induction n with
  | zero=>simp [val_one]
  | succ n ih =>
    rw [pow_succ, val_mul_gen, ih, succ_nsmul]
private lemma val_pow_nonneg {x:K3} (hx:0 ≤ val x) (n:ℕ) :
    0 ≤ val (x ^ n):=by
  by_cases hx0:x=0
  · subst x
    cases n with
    | zero=>simp [val_one]
    | succ n=>simp [pow_succ, val_zero]
  · rw [val_pow hx0 n, val_coe hx0]
    have hx':=hx
    rw [val_coe hx0] at hx'
    have hr:(0:ℝ) ≤ -Real.log (nrm x)/Real.log 3:=by simpa using hx'
    rw [← WithTop.coe_nsmul]
    exact WithTop.coe_le_coe.mpr (nsmul_nonneg hr n)
private lemma val_inv_eq_of_val_eq {x:K3} (hx:x ≠ 0) {r:ℝ}
    (hv:val x=↑r):val x⁻¹=↑(-r):=by
  have hmul:=val_mul_gen x x⁻¹
  rw [mul_inv_cancel₀ hx, val_one, hv] at hmul
  have hne:val x⁻¹ ≠ ⊤:=by
    intro h
    rw [h] at hmul
    simp at hmul
  obtain ⟨s, hs⟩:=WithTop.ne_top_iff_exists.mp hne
  rw [← hs, ← WithTop.coe_add, ← WithTop.coe_zero] at hmul
  have hsum:r+s=0:=by
    have:=WithTop.coe_inj.mp hmul
    linarith
  rw [← hs]
  congr 1
  linarith
private lemma val_inv_pos_of_neg {x:K3} (hx:val x < 0):0 < val x⁻¹:=by
  have hxne:x ≠ 0:=by
    intro h
    subst x
    rw [val_zero] at hx
    exact absurd hx (not_lt.mpr le_top)
  have hne:val x ≠ ⊤:=by
    intro h
    rw [h] at hx
    exact absurd hx (not_lt.mpr le_top)
  obtain ⟨r, hr⟩:=WithTop.ne_top_iff_exists.mp hne
  rw [← hr] at hx
  have hr0:r < 0:=by simpa using hx
  rw [val_inv_eq_of_val_eq hxne hr.symm]
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
  linarith
private lemma val_add_eq_zero_of_nonneg {u v:WithTop ℝ}
    (hu:0 ≤ u) (hv:0 ≤ v) (h:u+v=0):u=0 ∧ v=0:=by
  have hune:u ≠ ⊤:=by
    intro htop
    rw [htop] at h
    simp at h
  have hvne:v ≠ ⊤:=by
    intro htop
    rw [htop] at h
    simp at h
  obtain ⟨ru, hru⟩:=WithTop.ne_top_iff_exists.mp hune
  obtain ⟨rv, hrv⟩:=WithTop.ne_top_iff_exists.mp hvne
  rw [← hru, ← hrv, ← WithTop.coe_add, ← WithTop.coe_zero] at h
  have hs:ru+rv=0:=WithTop.coe_inj.mp h
  have hru0:0 ≤ ru:=by rw [← hru] at hu; simpa using hu
  have hrv0:0 ≤ rv:=by rw [← hrv] at hv; simpa using hv
  constructor
  · rw [← hru]
    have:ru=0:=by linarith
    rw [this]
    simp
  · rw [← hrv]
    have:rv=0:=by linarith
    rw [this]
    simp
private def Ocoef (w:WithTop ℝ) (f:K3[X]):Prop :=
  ∀ j, w ≤ val (f.coeff j)
private lemma Ocoef.mul {w1 w2:WithTop ℝ} {f g:K3[X]}
    (hf:Ocoef w1 f) (hg:Ocoef w2 g):Ocoef (w1+w2) (f*g):=by
  intro n
  rw [Polynomial.coeff_mul]
  apply val_sum_ge
  intro ij hij
  rw [val_mul_gen]
  exact add_le_add (hf ij.1) (hg ij.2)
private lemma Ocoef_one:Ocoef 0 (1:K3[X]):=by
  intro j
  by_cases hj:j=0
  · subst j
    simp [val_one]
  · simp [Polynomial.coeff_one, hj, val_zero]
private lemma Ocoef_X_sub_C {x:K3} (hx:0 ≤ val x) :
    Ocoef 0 ((Polynomial.X:K3[X])-Polynomial.C x):=by
  intro j
  rcases j with _ | j
  · have hcoeff:((Polynomial.X:K3[X])-Polynomial.C x).coeff 0=-x:=by
      simp [Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hcoeff, val_neg]
    exact hx
  · rcases j with _ | j
    · have hcoeff:((Polynomial.X:K3[X])-Polynomial.C x).coeff 1=1:=by
        simp [Polynomial.coeff_X, Polynomial.coeff_C]
      rw [hcoeff, val_one]
    · have hcoeff:((Polynomial.X:K3[X])-Polynomial.C x).coeff (j+2)=0:=by
        simp [Polynomial.coeff_X, Polynomial.coeff_C]
      rw [hcoeff, val_zero]
      exact le_top
private lemma Ocoef_prod_X_sub_C (s:Multiset K3) (hs:∀ x ∈ s, 0 ≤ val x) :
    Ocoef 0 ((s.map fun x=>(Polynomial.X:K3[X])-Polynomial.C x).prod):=by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using (Ocoef_one:Ocoef 0 (1:K3[X]))
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hmul:=(Ocoef_X_sub_C (hs x (Multiset.mem_cons_self x s))).mul
      (ih (fun y hy=>hs y (Multiset.mem_cons_of_mem hy)))
    simpa using hmul
private def NearOne (q:K3[X]):Prop :=
  q.coeff 0=1 ∧ ∀ j, 0 < j → 0 < val (q.coeff j)
private lemma NearOne.Ocoef {q:K3[X]} (hq:NearOne q):Ocoef 0 q:=by
  intro j
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst j
    rw [hq.1, val_one]
  · exact le_of_lt (hq.2 j hj)
private lemma NearOne.one:NearOne (1:K3[X]):=by
  constructor
  · simp [Polynomial.coeff_one]
  · intro j hj
    have hcoeff:(1:K3[X]).coeff j=0:=by
      simp [Polynomial.coeff_one, hj.ne']
    rw [hcoeff, val_zero]
    exact WithTop.coe_lt_top 0
private lemma NearOne.mul {p q:K3[X]} (hp:NearOne p) (hq:NearOne q) :
    NearOne (p*q):=by
  constructor
  · rw [Polynomial.mul_coeff_zero, hp.1, hq.1, one_mul]
  · intro j hj
    rw [Polynomial.coeff_mul]
    refine val_sum_gt (Finset.HasAntidiagonal.antidiagonal j)
      (fun ij=>p.coeff ij.1*q.coeff ij.2) (a:=0) (by simp) ?_
    intro ij hij
    have hsum:ij.1+ij.2=j:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [val_mul_gen]
    by_cases hi:ij.1=0
    · have hlpos:0 < ij.2:=by omega
      rw [hi, hp.1, val_one, zero_add]
      exact hq.2 ij.2 hlpos
    · by_cases hl:ij.2=0
      · have hipos:0 < ij.1:=by omega
        rw [hl, hq.1, val_one, add_zero]
        exact hp.2 ij.1 hipos
      · have hipos:0 < ij.1:=by omega
        have hlpos:0 < ij.2:=by omega
        have h1:=hp.2 ij.1 hipos
        have h2:=hq.2 ij.2 hlpos
        have hle:val (p.coeff ij.1) ≤ val (p.coeff ij.1)+val (q.coeff ij.2):=by
          have:=add_le_add (le_refl (val (p.coeff ij.1))) (le_of_lt h2)
          simpa using this
        exact lt_of_lt_of_le h1 hle
private lemma X_sub_C_eq_mul {x:K3} (hx:x ≠ 0) :
    (Polynomial.X:K3[X])-Polynomial.C x =
      Polynomial.C (-x)*((1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X):=by
  have hprod:(-x)*x⁻¹=-1:=by field_simp [hx]
  have hstep:Polynomial.C (-x)*((1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X)
     =Polynomial.C (-x)-Polynomial.C ((-x)*x⁻¹)*Polynomial.X:=by
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul]
  rw [hstep, hprod]
  have hC1:Polynomial.C (-1:K3)=(-1:K3[X]):=by simp
  rw [hC1, Polynomial.C_neg]
  ring
private lemma NearOne_factor {x:K3} (hx:val x < 0) :
    NearOne ((1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X):=by
  have hxne:x ≠ 0:=by
    intro h
    subst x
    rw [val_zero] at hx
    exact absurd hx (not_lt.mpr le_top)
  have hinv:0 < val (x⁻¹):=val_inv_pos_of_neg hx
  constructor
  · have h10:(1:K3[X]).coeff 0=1:=by simp [Polynomial.coeff_one]
    have h20:(Polynomial.C (x⁻¹)*Polynomial.X).coeff 0=0:=by
      rw [Polynomial.coeff_C_mul_X]
      simp
    rw [Polynomial.coeff_sub, h10, h20, sub_zero]
  · intro j hj
    rcases j with _ | j
    · omega
    · rcases j with _ | j
      · have h1:(1:K3[X]).coeff 1=0:=by simp [Polynomial.coeff_one]
        have h2:(Polynomial.C (x⁻¹)*Polynomial.X).coeff 1=x⁻¹:=by
          rw [Polynomial.coeff_C_mul_X]
          simp
        have hcoeff:((1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X).coeff 1 =
            -x⁻¹:=by
          rw [Polynomial.coeff_sub, h1, h2]
          ring
        rw [hcoeff, val_neg]
        exact hinv
      · have h1:(1:K3[X]).coeff (j+2)=0:=by
          simp [Polynomial.coeff_one]
        have h2:(Polynomial.C (x⁻¹)*Polynomial.X).coeff (j+2)=0:=by
          rw [Polynomial.coeff_C_mul_X]
          simp
        have hcoeff:((1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X).coeff (j+2)
           =0:=by
          rw [Polynomial.coeff_sub, h1, h2, sub_self]
        rw [hcoeff, val_zero]
        exact WithTop.coe_lt_top 0
private lemma NearOne_prod_factors (s:Multiset K3) (hs:∀ x ∈ s, val x < 0) :
    NearOne ((s.map fun x=>(1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X).prod):=by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using (NearOne.one:NearOne (1:K3[X]))
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (NearOne_factor (hs x (Multiset.mem_cons_self x s))).mul
      (ih (fun y hy=>hs y (Multiset.mem_cons_of_mem hy)))
private lemma prod_X_sub_C_eq_C_mul_Q (s:Multiset K3) (hs:∀ x ∈ s, x ≠ 0) :
    (s.map fun x=>(Polynomial.X:K3[X])-Polynomial.C x).prod =
      Polynomial.C (s.map fun x=>-x).prod *
        (s.map fun x=>(1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X).prod:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons x s ih =>
    have hx0:x ≠ 0:=hs x (Multiset.mem_cons_self x s)
    have ihs:=ih (fun y hy=>hs y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [X_sub_C_eq_mul hx0, ihs, map_mul]
    ring
private lemma NearOne.eval_ne_zero {Q:K3[X]} (hQ:NearOne Q) {x:K3}
    (hx:0 ≤ val x):Q.eval x ≠ 0:=by
  intro heval
  set n:=Q.natDegree
  have hsum:=Polynomial.eval_eq_sum_range' (p:=Q) (n:=n+1)
    (Nat.lt_succ_self n) x
  rw [heval] at hsum
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero, mul_one, hQ.1] at hsum
  rw [add_comm] at hsum
  have hrest:0 < val (∑ k ∈ Finset.range n,
      Q.coeff (k+1)*x ^ (k+1)):=by
    refine val_sum_gt (Finset.range n)
      (fun k=>Q.coeff (k+1)*x ^ (k+1)) (a:=0) (by simp) ?_
    intro k hk
    rw [val_mul_gen]
    have hqpos:0 < val (Q.coeff (k+1)):=hQ.2 (k+1) (by omega)
    have hpow:0 ≤ val (x ^ (k+1)):=val_pow_nonneg hx _
    have hle:val (Q.coeff (k+1)) ≤
        val (Q.coeff (k+1))+val (x ^ (k+1)):=by
      have:=add_le_add (le_refl (val (Q.coeff (k+1)))) hpow
      simpa using this
    exact lt_of_lt_of_le hqpos hle
  have hsum:0=1+∑ k ∈ Finset.range n,
      Q.coeff (k+1)*x ^ (k+1):=by simpa using hsum
  have hv1:val (1+∑ k ∈ Finset.range n, Q.coeff (k+1)*x ^ (k+1)) =
      val (1:K3):=by
    apply val_add_eq_of_lt_left
    rw [val_one]
    exact hrest
  have hcontra:val (0:K3) =
      val (1+∑ k ∈ Finset.range n, Q.coeff (k+1)*x ^ (k+1)) :=
    congrArg val hsum
  rw [val_zero, hv1, val_one] at hcontra
  exact absurd hcontra (by simp)
private lemma val_S_N {P Q:K3[X]} {r:ℕ}
    (hPmonic:P.Monic) (hPdeg:P.natDegree=r) (hPO:Ocoef 0 P)
    (hQ:NearOne Q) :
    val ((P*Q).coeff r)=0 ∧
      ∀ j, r < j → 0 < val ((P*Q).coeff j):=by
  constructor
  · rw [Polynomial.coeff_mul]
    have hmem:(r, 0) ∈ Finset.HasAntidiagonal.antidiagonal r:=by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    have hPr:P.coeff r=1:=by
      rw [← hPdeg]
      exact hPmonic.coeff_natDegree
    have hval0:val (P.coeff r*Q.coeff 0)=0:=by
      rw [hPr, hQ.1, val_mul_gen, val_one, add_zero]
    rw [val_sum_eq_of_lt_all (s:=Finset.HasAntidiagonal.antidiagonal r)
      (f:=fun ij=>P.coeff ij.1*Q.coeff ij.2) hmem ?_]
    · exact hval0
    · intro ij hij hne
      rw [hval0, val_mul_gen]
      have hsum:ij.1+ij.2=r:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hlpos:0 < ij.2:=by
        by_contra hz
        have hl0:ij.2=0:=by omega
        have hi:ij.1=r:=by omega
        apply hne
        ext <;> simp [hi, hl0]
      have hqpos:0 < val (Q.coeff ij.2):=hQ.2 ij.2 hlpos
      have hpn:=hPO ij.1
      have hle:val (Q.coeff ij.2) ≤ val (P.coeff ij.1)+val (Q.coeff ij.2):=by
        have:=add_le_add hpn (le_refl (val (Q.coeff ij.2)))
        simpa using this
      exact lt_of_lt_of_le hqpos hle
  · intro j hj
    rw [Polynomial.coeff_mul]
    refine val_sum_gt (Finset.HasAntidiagonal.antidiagonal j)
      (fun ij=>P.coeff ij.1*Q.coeff ij.2) (a:=0) (by simp) ?_
    intro ij hij
    have hsum:ij.1+ij.2=j:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [val_mul_gen]
    by_cases hi:r < ij.1
    · have hPzero:P.coeff ij.1=0:=by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [hPdeg]
        exact hi
      rw [hPzero, val_zero]
      simp
    · have hile:ij.1 ≤ r:=le_of_not_gt hi
      have hlpos:0 < ij.2:=by omega
      have hqpos:0 < val (Q.coeff ij.2):=hQ.2 ij.2 hlpos
      have hpn:=hPO ij.1
      have hle:val (Q.coeff ij.2) ≤ val (P.coeff ij.1)+val (Q.coeff ij.2):=by
        have:=add_le_add hpn (le_refl (val (Q.coeff ij.2)))
        simpa using this
      exact lt_of_lt_of_le hqpos hle
private lemma LC4_count {h:K3[X]} (hO:Ocoef 0 h)
    (hJ:∃ j, val (h.coeff j)=0) :
    ∃ m:ℕ, val (h.coeff m)=0 ∧
      (∀ j, m < j → 0 < val (h.coeff j)) ∧
      (h.roots.filter (fun x=>0 ≤ val x)).card=m:=by
  have hne:h ≠ 0:=by
    obtain ⟨j, hj⟩:=hJ
    intro h0
    subst h0
    simp [val_zero] at hj
  have hlc0:h.leadingCoeff ≠ 0:=by
    intro hz
    exact hne (Polynomial.leadingCoeff_eq_zero.mp hz)
  have hsplit:h.Splits:=IsAlgClosed.splits h
  let B:Multiset K3:=h.roots.filter (fun x=>0 ≤ val x)
  let G:Multiset K3:=h.roots.filter (fun x=>¬ 0 ≤ val x)
  have hGneg:∀ x ∈ G, val x < 0:=by
    intro x hx
    have hx':=hx
    simp only [G, Multiset.mem_filter] at hx'
    exact lt_of_not_ge hx'.2
  have hGne:∀ x ∈ G, x ≠ 0:=by
    intro x hx hx0
    have hneg:=hGneg x hx
    rw [hx0, val_zero] at hneg
    exact absurd hneg (not_lt.mpr le_top)
  have hBnonneg:∀ x ∈ B, 0 ≤ val x:=by
    intro x hx
    simp only [B, Multiset.mem_filter] at hx
    exact hx.2
  let P:K3[X]:=(B.map fun x=>(Polynomial.X:K3[X])-Polynomial.C x).prod
  let Q:K3[X]:=(G.map fun x =>
    (1:K3[X])-Polynomial.C (x⁻¹)*Polynomial.X).prod
  let L:K3:=(G.map fun x=>-x).prod
  let W:K3[X]:=P*Q
  let c:K3:=h.leadingCoeff*L
  have hroots:h.roots=B+G:=by
    dsimp [B, G]
    exact (Multiset.filter_add_not (fun x=>0 ≤ val x) h.roots).symm
  have hfac:h=Polynomial.C c*W:=by
    have h0:=hsplit.eq_prod_roots
    rw [hroots, Multiset.map_add, Multiset.prod_add] at h0
    have hGfac:=prod_X_sub_C_eq_C_mul_Q G hGne
    rw [hGfac] at h0
    change h=Polynomial.C (h.leadingCoeff*L)*(P*Q)
    calc h=Polynomial.C h.leadingCoeff*(P*(Polynomial.C L*Q)):=h0
      _=(Polynomial.C h.leadingCoeff*Polynomial.C L)*(P*Q):=by ring
      _=Polynomial.C (h.leadingCoeff*L)*(P*Q):=by
            rw [Polynomial.C_mul]
  have hPmonic:P.Monic:=Polynomial.monic_multisetProd_X_sub_C B
  have hPdeg:P.natDegree=B.card :=
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card B
  have hPO:Ocoef 0 P:=Ocoef_prod_X_sub_C B hBnonneg
  have hQ:NearOne Q:=NearOne_prod_factors G hGneg
  have hWprop:=val_S_N hPmonic hPdeg hPO hQ
  have hQO:Ocoef 0 Q:=NearOne.Ocoef hQ
  have hWO:Ocoef 0 W:=by
    have:=hPO.mul hQO
    simpa [W] using this
  have hcoeff:∀ j, h.coeff j=c*W.coeff j:=by
    intro j
    rw [hfac, Polynomial.coeff_C_mul]
  obtain ⟨j0, hj0⟩:=hJ
  have hcW0:val c+val (W.coeff j0)=0:=by
    have:=hj0
    rw [hcoeff j0, val_mul_gen] at this
    exact this
  have hc_nonneg:0 ≤ val c:=by
    have hO_r:=hO B.card
    have hcr:h.coeff B.card=c*W.coeff B.card:=hcoeff B.card
    rw [hcr, val_mul_gen, hWprop.1, add_zero] at hO_r
    exact hO_r
  have hW0_nonneg:0 ≤ val (W.coeff j0):=hWO j0
  obtain ⟨hc0, _⟩:=val_add_eq_zero_of_nonneg hc_nonneg hW0_nonneg hcW0
  refine ⟨B.card, ?_, ?_, ?_⟩
  · have hcr:h.coeff B.card=c*W.coeff B.card:=hcoeff B.card
    rw [hcr, val_mul_gen, hc0, hWprop.1, add_zero]
  · intro j hj
    have hcr:h.coeff j=c*W.coeff j:=hcoeff j
    rw [hcr, val_mul_gen, hc0, zero_add]
    exact hWprop.2 j hj
  · have hPne:P ≠ 0:=hPmonic.ne_zero
    have hQne:Q ≠ 0:=by
      intro hQ0
      have:=hQ.1
      rw [hQ0] at this
      simp at this
    have hWne:W ≠ 0:=mul_ne_zero hPne hQne
    have hrootsW:h.roots=W.roots:=by
      rw [hfac]
      exact Polynomial.roots_C_mul W (by
        intro hc_zero
        apply hne
        rw [hfac, hc_zero, Polynomial.C_0, zero_mul])
    have hWroots:W.roots=P.roots+Q.roots:=by
      dsimp [W]
      exact Polynomial.roots_mul (mul_ne_zero hPne hQne)
    have hProots:P.roots=B:=by
      dsimp [P]
      exact Polynomial.roots_multiset_prod_X_sub_C B
    have hQroots_filter:Q.roots.filter (fun x=>0 ≤ val x)=0:=by
      rw [Multiset.filter_eq_nil]
      intro x hx hxval
      have hxroot:=hx
      rw [Polynomial.mem_roots hQne] at hxroot
      have hev:Q.eval x=0:=hxroot
      exact hQ.eval_ne_zero hxval hev
    have hBfilter:B.filter (fun x=>0 ≤ val x)=B:=by
      rw [Multiset.filter_eq_self]
      exact hBnonneg
    have hcard:(h.roots.filter (fun x=>0 ≤ val x)).card=B.card:=by
      rw [hrootsW, hWroots, Multiset.filter_add, hProots, hQroots_filter, add_zero,
        hBfilter]
    exact hcard
private lemma Ocoef.sub {f g:K3[X]} (hf:Ocoef 0 f) (hg:Ocoef 0 g) :
    Ocoef 0 (f-g):=by
  intro j
  rw [Polynomial.coeff_sub]
  exact le_trans (le_min (hf j) (hg j)) (val_sub_ge_min _ _)
private lemma Ocoef.pow {f:K3[X]} (hf:Ocoef 0 f) (n:ℕ) :
    Ocoef 0 (f ^ n):=by
  induction n with
  | zero=>simpa using (Ocoef_one:Ocoef 0 (1:K3[X]))
  | succ n ih =>
    rw [pow_succ]
    have:=ih.mul hf
    simpa using this
private lemma Ocoef_X_pow (n:ℕ):Ocoef 0 ((Polynomial.X:K3[X]) ^ n):=by
  intro j
  by_cases h:j=n
  · subst h
    rw [Polynomial.coeff_X_pow_self, val_one]
  · rw [Polynomial.coeff_X_pow, if_neg h, val_zero]
    exact le_top
private lemma Ocoef_C_mul {t:K3} (ht:val t=0) {p:K3[X]} (hp:Ocoef 0 p) :
    Ocoef 0 (Polynomial.C t*p):=by
  intro j
  rw [Polynomial.coeff_C_mul, val_mul_gen, ht, zero_add]
  exact hp j
private lemma Ocoef.eval_nonneg {f:K3[X]} (hf:Ocoef 0 f) {x:K3}
    (hx:0 ≤ val x):0 ≤ val (f.eval x):=by
  have hsum:=Polynomial.eval_eq_sum_range' (p:=f) (n:=f.natDegree+1)
    (Nat.lt_succ_self _) x
  rw [hsum]
  apply val_sum_ge
  intro j hj
  rw [val_mul_gen]
  exact add_nonneg (hf j) (val_pow_nonneg hx j)
private lemma Ocoef_hasseDeriv (k:ℕ) {f:K3[X]} (hf:Ocoef 0 f) :
    Ocoef 0 (Polynomial.hasseDeriv k f):=by
  intro n
  rw [Polynomial.hasseDeriv_coeff, val_mul_gen]
  exact add_nonneg (val_natCast_nonneg _) (hf (n+k))
private lemma taylor_coeff_val_nonneg {f:K3[X]} (hf:Ocoef 0 f) {x:K3}
    (hx:0 ≤ val x) (j:ℕ) :
    0 ≤ val ((Polynomial.taylor x f).coeff j):=by
  rw [Polynomial.taylor_coeff]
  exact Ocoef.eval_nonneg (Ocoef_hasseDeriv j hf) hx
private noncomputable def fLC (n r:ℕ) (t:K3):K3[X] :=
  Polynomial.X ^ n-Polynomial.C t*((Polynomial.X:K3[X])-1) ^ r
private lemma fLC_Ocoef {n r:ℕ} {t:K3} (ht:val t=0) :
    Ocoef 0 (fLC n r t):=by
  have hone:Ocoef 0 ((Polynomial.X:K3[X])-1):=by
    have h:=Ocoef_X_sub_C (x:=(1:K3)) (by simp [val_one])
    simpa using h
  dsimp [fLC]
  exact (Ocoef_X_pow n).sub (Ocoef_C_mul ht (hone.pow r))
private lemma fLC_eval_eq_zero {n r:ℕ} {t z:K3}
    (hz:z ^ n=t*(z-1) ^ r):(fLC n r t).eval z=0:=by
  simp [fLC, hz]
private lemma fLC_derivative (n r:ℕ) (t:K3) :
    (fLC n r t).derivative =
      Polynomial.C (n:K3)*Polynomial.X ^ (n-1) -
        Polynomial.C (t*(r:K3))*((Polynomial.X:K3[X])-1) ^ (r-1):=by
  dsimp [fLC]
  have h1:((Polynomial.X:K3[X])-1).derivative=1:=by simp
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
    Polynomial.derivative_pow, h1, mul_one, ← mul_assoc, ← Polynomial.C_mul]
private lemma fLC_derivative_eval (n r:ℕ) (t z:K3) :
    (fLC n r t).derivative.eval z =
      (n:K3)*z ^ (n-1) - (r:K3)*t*(z-1) ^ (r-1):=by
  rw [fLC_derivative]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  ring
private lemma fLC_second_derivative_eval (n r:ℕ) (t z:K3) (hr:0 < r) (hn:2 ≤ n) :
    (Polynomial.derivative (Polynomial.derivative (fLC n r t))).eval z =
      (n:K3)*((n:K3)-1)*z ^ (n-2) -
        (r:K3)*((r:K3)-1)*t*(z-1) ^ (r-2):=by
  have hder:=fLC_derivative n r t
  have h1:((Polynomial.X:K3[X])-1).derivative=1:=by simp
  have h2:(Polynomial.derivative (Polynomial.derivative (fLC n r t))).eval z =
      (Polynomial.derivative ((Polynomial.C (n:K3)*Polynomial.X ^ (n-1)) -
        Polynomial.C (t*(r:K3))*((Polynomial.X:K3[X])-1) ^ (r-1))).eval z:=by
    rw [← hder]
  rw [h2]
  rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_pow, h1, mul_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast]
  have hsub1:n-1-1=n-2:=by omega
  have hsub2:r-1-1=r-2:=by omega
  have hcast1:((n-1:ℕ):K3)=(n:K3)-1:=by
    rw [Nat.cast_sub (by omega:1 ≤ n)]
    norm_num
  have hcast2:((r-1:ℕ):K3)=(r:K3)-1:=by
    rw [Nat.cast_sub (show 1 ≤ r from hr)]
    norm_num
  rw [hsub1, hsub2, hcast1, hcast2]
  ring
private lemma three_dvd_of_val_natCast_pos {m:ℕ} (hm:m ≠ 0)
    (h:0 < val (m:K3)):3 ∣ m:=by
  rw [val_natCast hm] at h
  have hr:(0:ℝ) < padicValNat 3 m:=by simpa using h
  have hnat:0 < padicValNat 3 m:=by exact_mod_cast hr
  exact dvd_of_one_le_padicValNat hnat
private lemma LC5_unit_vals {n r:ℕ} (hr:0 < r) (hrn:r < n) {t z:K3}
    (ht:t ≠ 0) (ht0:val t=0) (hz:z ^ n=t*(z-1) ^ r) :
    z ≠ 0 ∧ z ≠ 1 ∧ val z=0 ∧ val (z-1)=0:=by
  have hn:0 < n:=lt_trans hr hrn
  have hz0:z ≠ 0:=by
    intro h0
    rw [h0, zero_pow (ne_of_gt hn)] at hz
    have hne:t*((-1:K3) ^ r) ≠ 0:=mul_ne_zero ht (pow_ne_zero r (by norm_num))
    have hz':(0:K3)=t*((-1:K3) ^ r):=by simpa using hz
    exact hne hz'.symm
  have hz1:z ≠ 1:=by
    intro h0
    rw [h0, sub_self, zero_pow (ne_of_gt hr), mul_zero] at hz
    norm_num at hz
  have hzm1:z-1 ≠ 0:=sub_ne_zero.mpr hz1
  let A:ℝ:=-Real.log (nrm z)/Real.log 3
  let B:ℝ:=-Real.log (nrm (z-1))/Real.log 3
  have hA:val z=↑A:=val_coe hz0
  have hB:val (z-1)=↑B:=val_coe hzm1
  have hAB:(n:ℝ)*A=(r:ℝ)*B:=by
    have hv:=congrArg val hz
    rw [val_pow_gen, val_mul_gen, val_pow_gen, hA, hB, ht0] at hv
    rw [zero_add, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul] at hv
    have hv':=WithTop.coe_inj.mp hv
    simpa [nsmul_eq_mul] using hv'
  have hnpos:(0:ℝ) < n:=by exact_mod_cast hn
  have hrpos:(0:ℝ) < r:=by exact_mod_cast hr
  have hA0:A=0:=by
    rcases lt_trichotomy A 0 with hlt | heq | hgt
    · have hvz:val z < 0:=by rw [hA, ← WithTop.coe_zero]; exact WithTop.coe_lt_coe.mpr hlt
      have hzsub:val (z-1)=val z:=by
        have hneg1:val (-1:K3)=0:=by rw [val_neg, val_one]
        have hlt1:val z < val (-1:K3):=by
          rw [hneg1, hA, ← WithTop.coe_zero]
          exact WithTop.coe_lt_coe.mpr hlt
        have:=val_add_eq_of_lt_left (x:=z) (y:=(-1:K3)) hlt1
        simpa [sub_eq_add_neg] using this
      have hBz:B=A:=by
        have hcoeeq:(↑B:WithTop ℝ)=↑A:=by
          rw [← hB, hzsub, hA]
        exact WithTop.coe_inj.mp hcoeeq
      have hAB':(n:ℝ)*A=(r:ℝ)*A:=by
        rw [hBz] at hAB
        exact hAB
      have hdiff:((n:ℝ)-r)*A=0:=by linarith
      have hnr:(0:ℝ) < (n:ℝ)-r:=by
        have:(r:ℝ) < n:=by exact_mod_cast hrn
        linarith
      have hAeq:A=0:=by
        rcases mul_eq_zero.mp hdiff with h | h
        · linarith
        · exact h
      linarith
    · exact heq
    · have hvz:0 < val z:=by rw [hA]; exact WithTop.coe_lt_coe.mpr hgt
      have hsub0:val (z-1)=0:=val_sub_one_eq_zero_of_pos hz0 hvz
      have hB0':B=0:=by
        have hcoeeq:(↑B:WithTop ℝ)=↑(0:ℝ):=by
          rw [← hB]
          simpa using hsub0
        exact WithTop.coe_inj.mp hcoeeq
      have:(n:ℝ)*A=0:=by rw [hAB, hB0', mul_zero]
      have:A=0:=by
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      linarith
  have hB0:B=0:=by
    have hrB:(r:ℝ)*B=0:=by
      rw [← hAB, hA0, mul_zero]
    exact (mul_eq_zero.mp hrB).resolve_left (ne_of_gt hrpos)
  refine ⟨hz0, hz1, ?_, ?_⟩
  · rw [hA, hA0]
    simp
  · rw [hB, hB0]
    simp
private lemma add_pos_of_pos_of_nonneg {a b:WithTop ℝ} (ha:0 < a) (hb:0 ≤ b) :
    0 < a+b:=by
  by_cases hbT:b=⊤
  · rw [hbT]
    simp
  · obtain ⟨s, hs⟩:=WithTop.ne_top_iff_exists.mp hbT
    rw [← hs] at hb ⊢
    by_cases haT:a=⊤
    · rw [haT]
      simp
    · obtain ⟨r, hr⟩:=WithTop.ne_top_iff_exists.mp haT
      rw [← hr] at ha ⊢
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      have hr0:0 < r:=by simpa using ha
      have hs0:0 ≤ s:=by simpa using hb
      linarith
private lemma val_two:val (2:K3)=0:=by
  have h0:(2:K3) ≠ 0:=by norm_num
  rw [val_eq_zero_iff h0]
  exact nrm_two
private lemma LC5_second_deriv {n r:ℕ} (hr:0 < r) (hrn:r < n)
    (hcop:Nat.Coprime n r) {t z:K3} (ht0:val t=0)
    (hz:z ^ n=t*(z-1) ^ r) (hzval:val z=0 ∧ val (z-1)=0)
    (hf'pos:0 < val ((fLC n r t).derivative.eval z)) :
    val ((Polynomial.hasseDeriv 2 (fLC n r t)).eval z)=0:=by
  have hn2:2 ≤ n:=by omega
  have hnpos:0 < n:=by omega
  let eta:K3:=((n:K3) - (r:K3))*z - (n:K3)
  let eK:K3:=((n-r:ℕ):K3)
  have heK_eq:eK=(n:K3) - (r:K3):=by
    dsimp [eK]
    exact Nat.cast_sub (le_of_lt hrn)
  have hnK_eq:(n:K3)=eK*z-eta:=by
    dsimp [eta]
    rw [heK_eq]
    ring
  have hrK_eq:(r:K3)=eK*(z-1)-eta:=by
    dsimp [eta]
    rw [heK_eq]
    ring
  have hder00:(z-1)*(fLC n r t).derivative.eval z =
      z ^ (n-1)*eta:=by
    rw [fLC_derivative_eval]
    have hrec:(z-1) ^ r=(z-1) ^ (r-1)*(z-1):=by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r from hr)]
    have hzpow:z ^ n=z ^ (n-1)*z:=by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n from hnpos)]
    calc (z-1)*((n:K3)*z ^ (n-1) - (r:K3)*t*(z-1) ^ (r-1))
       =(n:K3)*z ^ (n-1)*(z-1) -
            (r:K3)*t*((z-1) ^ (r-1)*(z-1)):=by ring
      _=(n:K3)*z ^ (n-1)*(z-1) - (r:K3)*(t*(z-1) ^ r):=by
            rw [← hrec]
            ring
      _=(n:K3)*z ^ (n-1)*(z-1) - (r:K3)*z ^ n:=by rw [hz]
      _=z ^ (n-1)*eta:=by
            dsimp [eta]
            rw [hzpow]
            ring
  have hderiv_val:=congrArg val hder00
  rw [val_mul_gen, val_mul_gen, val_pow_gen, hzval.1, hzval.2] at hderiv_val
  have heta_eq:val eta=val ((fLC n r t).derivative.eval z):=by
    simpa using hderiv_val.symm
  have heta_pos:0 < val eta:=by
    rw [heta_eq]
    exact hf'pos
  have heK_zero:val eK=0:=by
    have hnonneg:0 ≤ val eK:=val_natCast_nonneg (n-r)
    apply le_antisymm _ hnonneg
    by_contra hnot
    have hposK:0 < val eK:=lt_of_not_ge hnot
    have h3nr:3 ∣ n-r:=by
      apply three_dvd_of_val_natCast_pos (m:=n-r)
      · omega
      · simpa [eK] using hposK
    have hnK_pos:0 < val (n:K3):=by
      rw [hnK_eq]
      have h1:0 < val (eK*z):=by
        rw [val_mul_gen, hzval.1, add_zero]
        exact hposK
      have h2:=val_sub_ge_min (eK*z) eta
      exact lt_of_lt_of_le (lt_min h1 heta_pos) h2
    have h3n:3 ∣ n:=three_dvd_of_val_natCast_pos (by omega) hnK_pos
    have h3r:3 ∣ r:=by
      have hsub:=Nat.dvd_sub h3n h3nr
      have heq:n - (n-r)=r:=by omega
      rwa [heq] at hsub
    have h3one:3 ∣ 1:=by
      have hgcd:=Nat.dvd_gcd h3n h3r
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hgcd
      exact hgcd
    norm_num at h3one
  have hnval:val (n:K3)=0:=by
    have hbase:val (eK*z)=0:=by
      rw [val_mul_gen, heK_zero, hzval.1, add_zero]
    have hlt:val (eK*z) < val eta:=by
      rw [hbase]
      exact heta_pos
    have h:=val_sub_eq_of_lt (x:=eK*z) (y:=eta) hlt
    rw [hbase] at h
    rw [hnK_eq]
    exact h
  have hrval:val (r:K3)=0:=by
    have hbase:val (eK*(z-1))=0:=by
      rw [val_mul_gen, heK_zero, hzval.2, add_zero]
    have hlt:val (eK*(z-1)) < val eta:=by
      rw [hbase]
      exact heta_pos
    have h:=val_sub_eq_of_lt (x:=eK*(z-1)) (y:=eta) hlt
    rw [hbase] at h
    rw [hrK_eq]
    exact h
  let B:K3:=(n:K3)*((n:K3)-1)*(z-1) ^ 2 -
    (r:K3)*((r:K3)-1)*z ^ 2
  have hn_eq:eK*z=(n:K3)+eta:=by
    rw [hnK_eq]
    ring
  have hnsub_eq:eK*(z-1)=(r:K3)+eta:=by
    rw [hrK_eq]
    ring
  let D:K3:=(2:K3)*(n:K3)*(r:K3)*eK +
    ((n:K3)*((n:K3)-1) - (r:K3)*((r:K3)-1))*eta
  have hBrel:eK ^ 2*B =
      (n:K3)*(r:K3)*eK+eta*D:=by
    dsimp [B, D]
    rw [heK_eq]
    have h1:((n:K3) - (r:K3))*z=(n:K3)+eta:=by
      dsimp [eta]; ring
    have h2:((n:K3) - (r:K3))*(z-1)=(r:K3)+eta:=by
      dsimp [eta]; ring
    linear_combination (n:K3)*((n:K3)-1) *
        ((r:K3)+eta+((n:K3) - (r:K3))*(z-1))*h2 -
      (r:K3)*((r:K3)-1) *
        ((n:K3)+eta+((n:K3) - (r:K3))*z)*h1
  have hnre_val:val ((n:K3)*(r:K3)*eK)=0:=by
    rw [val_mul_gen, val_mul_gen, hnval, hrval, heK_zero]
    simp
  have hn1_nonneg:0 ≤ val ((n:K3)-1):=by
    have heq:((n-1:ℕ):K3)=(n:K3)-1:=by
      rw [Nat.cast_sub (show 1 ≤ n from by omega)]
      norm_num
    rw [← heq]
    exact val_natCast_nonneg _
  have hr1_nonneg:0 ≤ val ((r:K3)-1):=by
    have heq:((r-1:ℕ):K3)=(r:K3)-1:=by
      rw [Nat.cast_sub (show 1 ≤ r from hr)]
      norm_num
    rw [← heq]
    exact val_natCast_nonneg _
  have hnterm_nonneg:0 ≤ val ((n:K3)*((n:K3)-1)):=by
    rw [val_mul_gen]
    exact add_nonneg (le_of_eq hnval.symm) hn1_nonneg
  have hrterm_nonneg:0 ≤ val ((r:K3)*((r:K3)-1)):=by
    rw [val_mul_gen]
    exact add_nonneg (le_of_eq hrval.symm) hr1_nonneg
  have hbr_nonneg:0 ≤ val ((n:K3)*((n:K3)-1) -
      (r:K3)*((r:K3)-1)) :=
    le_trans (le_min hnterm_nonneg hrterm_nonneg)
      (val_sub_ge_min _ _)
  have hbracket_pos:0 < val
      (((n:K3)*((n:K3)-1) - (r:K3)*((r:K3)-1))*eta):=by
    rw [val_mul_gen, add_comm]
    exact add_pos_of_pos_of_nonneg heta_pos hbr_nonneg
  have hD_nonneg:0 ≤ val D:=by
    dsimp [D]
    have h2ne:val ((2:K3)*(n:K3)*(r:K3)*eK)=0:=by
      rw [val_mul_gen, val_mul_gen, val_mul_gen, val_two, hnval, hrval, heK_zero]
      simp
    have h1n:0 ≤ val ((2:K3)*(n:K3)*(r:K3)*eK):=le_of_eq h2ne.symm
    exact le_trans (le_min h1n (le_of_lt hbracket_pos)) (val_add_ge_min _ _)
  have hetaD_pos:0 < val (eta*D):=by
    rw [val_mul_gen]
    exact add_pos_of_pos_of_nonneg heta_pos hD_nonneg
  have hBval:val B=0:=by
    have hLval:val (eK ^ 2*B)=val B:=by
      rw [val_mul_gen, val_pow_gen, heK_zero]
      simp
    have hRval:val ((n:K3)*(r:K3)*eK+eta*D)=0:=by
      have hlt:val ((n:K3)*(r:K3)*eK) < val (eta*D):=by
        rw [hnre_val]
        exact hetaD_pos
      rw [val_add_eq_of_lt_left hlt]
      exact hnre_val
    have hv:=congrArg val hBrel
    rw [hLval, hRval] at hv
    exact hv
  have hBid:(z-1) ^ 2 *
      (Polynomial.derivative (Polynomial.derivative (fLC n r t))).eval z =
      z ^ (n-2)*B:=by
    rw [fLC_second_derivative_eval n r t z hr hn2]
    dsimp [B]
    by_cases hr1:r=1
    · subst r
      norm_num
      ring
    · have hr2:2 ≤ r:=by omega
      have h1:(z-1) ^ 2*(z-1) ^ (r-2)=(z-1) ^ r:=by
        rw [← pow_add, show 2+(r-2)=r by omega]
      have h2:z ^ (n-2)*z ^ 2=z ^ n:=by
        rw [← pow_add, show (n-2)+2=n by omega]
      calc (z-1) ^ 2*((n:K3)*((n:K3)-1)*z ^ (n-2) -
            (r:K3)*((r:K3)-1)*t*(z-1) ^ (r-2))
         =(n:K3)*((n:K3)-1)*z ^ (n-2)*(z-1) ^ 2 -
              (r:K3)*((r:K3)-1)*t*((z-1) ^ 2*(z-1) ^ (r-2)):=by
              ring
        _=(n:K3)*((n:K3)-1)*z ^ (n-2)*(z-1) ^ 2 -
              ((r:K3)*((r:K3)-1)*t)*(z-1) ^ r:=by rw [h1]
        _=(n:K3)*((n:K3)-1)*z ^ (n-2)*(z-1) ^ 2 -
              (r:K3)*((r:K3)-1)*(t*(z-1) ^ r):=by ring
        _=(n:K3)*((n:K3)-1)*z ^ (n-2)*(z-1) ^ 2 -
              (r:K3)*((r:K3)-1)*z ^ n:=by rw [← hz]
        _=z ^ (n-2)*((n:K3)*((n:K3)-1)*(z-1) ^ 2 -
              (r:K3)*((r:K3)-1)*z ^ 2):=by
              rw [← h2]
              ring
  have hf2val:val ((Polynomial.derivative
      (Polynomial.derivative (fLC n r t))).eval z)=0:=by
    have hv:=congrArg val hBid
    rw [val_mul_gen, val_mul_gen, val_pow_gen, val_pow_gen, hzval.1, hzval.2,
      hBval] at hv
    simpa using hv
  have hrel:(2:K3)*(Polynomial.hasseDeriv 2 (fLC n r t)).eval z =
      (Polynomial.derivative (Polynomial.derivative (fLC n r t))).eval z:=by
    have h:=congrArg (fun p:K3[X]=>p.eval z)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R:=K3) (k:=2)) (fLC n r t))
    simpa [Nat.factorial_two, two_nsmul, Function.iterate_succ,
      Function.iterate_zero] using h
  have hv2:=congrArg val hrel
  rw [val_mul_gen, val_two, zero_add, hf2val] at hv2
  exact hv2
private lemma nsmul_pos {a:WithTop ℝ} {n:ℕ} (hn:0 < n) (ha:0 < a) :
    0 < n • a:=by
  by_cases htop:a=⊤
  · subst htop
    obtain ⟨m, rfl⟩:=Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    have hsucc:(m+1) • (⊤:WithTop ℝ)=⊤:=by
      rw [succ_nsmul]
      simp
    rw [hsucc]
    exact WithTop.coe_lt_top 0
  · obtain ⟨r, hr⟩:=WithTop.ne_top_iff_exists.mp htop
    rw [← hr] at ha ⊢
    rw [← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hr0:0 < r:=by simpa using ha
    have hn0:(0:ℝ) < n:=by exact_mod_cast hn
    simpa [nsmul_eq_mul] using mul_pos hn0 hr0
private lemma nsmul_nonneg {a:WithTop ℝ} (ha:0 ≤ a) (n:ℕ) :
    0 ≤ n • a:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [succ_nsmul]
    exact add_nonneg ih ha
private lemma eval_sub_eval_factor (p:K3[X]) (x y:K3) :
    p.eval x-p.eval y=(x-y)*∑ j ∈ Finset.range p.natDegree,
      p.coeff (j+1)*∑ l ∈ Finset.range (j+1), x ^ l*y ^ (j-l):=by
  have hdiff:p.eval x-p.eval y =
      ∑ j ∈ Finset.range p.natDegree,
        p.coeff (j+1)*(x ^ (j+1)-y ^ (j+1)):=by
    rw [Polynomial.eval_eq_sum_range' (p:=p) (n:=p.natDegree+1)
        (Nat.lt_succ_self p.natDegree) x,
      Polynomial.eval_eq_sum_range' (p:=p) (n:=p.natDegree+1)
        (Nat.lt_succ_self p.natDegree) y]
    simp_rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, add_sub_add_right_eq_sub]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hdiff]
  calc ∑ j ∈ Finset.range p.natDegree,
        p.coeff (j+1)*(x ^ (j+1)-y ^ (j+1))
     =∑ j ∈ Finset.range p.natDegree, p.coeff (j+1) *
          ((x-y)*∑ l ∈ Finset.range (j+1), x ^ l*y ^ (j-l)):=by
        apply Finset.sum_congr rfl
        intro j hj
        have hg:=(Commute.all x y).mul_geom_sum₂ (j+1)
        rw [← hg]
        simp only [Nat.add_sub_cancel]
    _=(x-y)*∑ j ∈ Finset.range p.natDegree,
          p.coeff (j+1)*∑ l ∈ Finset.range (j+1), x ^ l*y ^ (j-l):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
private lemma LC5_no_three {n r:ℕ} (hr:0 < r) (hrn:r < n)
    (hcop:Nat.Coprime n r) {t z1 z2 z3:K3} (ht:t ≠ 0) (ht0:val t=0)
    (hz1:z1 ^ n=t*(z1-1) ^ r) (hz2:z2 ^ n=t*(z2-1) ^ r)
    (hz3:z3 ^ n=t*(z3-1) ^ r)
    (h12:z1 ≠ z2) (h13:z1 ≠ z3) (h23:z2 ≠ z3)
    (hd12:0 < val (z2-z1)) (hd13:0 < val (z3-z1))
    (hd23:0 < val (z3-z2)):False:=by
  have hv1:=LC5_unit_vals hr hrn ht ht0 hz1
  have hv2:=LC5_unit_vals hr hrn ht ht0 hz2
  have hv3:=LC5_unit_vals hr hrn ht ht0 hz3
  let f:K3[X]:=fLC n r t
  have hfO:Ocoef 0 f:=fLC_Ocoef ht0
  have hroot1:f.eval z1=0:=fLC_eval_eq_zero hz1
  have hroot2:f.eval z2=0:=fLC_eval_eq_zero hz2
  have hroot3:f.eval z3=0:=fLC_eval_eq_zero hz3
  let g:K3[X]:=Polynomial.taylor z1 f
  have hg0:g.coeff 0=0:=by
    dsimp [g]
    rw [Polynomial.taylor_coeff_zero]
    exact hroot1
  let h:K3[X]:=g.divX
  have hgeq:g=Polynomial.X*h:=by
    dsimp [h]
    have hh:=Polynomial.X_mul_divX_add g
    rw [hg0, Polynomial.C_0, add_zero] at hh
    exact hh.symm
  let δ2:K3:=z2-z1
  let δ3:K3:=z3-z1
  have hδ2:δ2 ≠ 0:=sub_ne_zero.mpr (Ne.symm h12)
  have hδ3:δ3 ≠ 0:=sub_ne_zero.mpr (Ne.symm h13)
  have hδ23:δ2 ≠ δ3:=by
    intro heq
    have hz23:z2=z3:=by dsimp [δ2, δ3] at heq; linear_combination heq
    exact h23 hz23
  have hd2:0 < val δ2:=hd12
  have hd3:0 < val δ3:=hd13
  have hcoeff_nonneg:∀ j, 0 ≤ val (h.coeff j):=by
    intro j
    have hc:h.coeff j=g.coeff (j+1):=by
      dsimp [h]
      exact Polynomial.coeff_divX (p:=g) (n:=j)
    rw [hc]
    dsimp [g]
    exact taylor_coeff_val_nonneg hfO (by simp [hv1.2.2.1]) (j+1)
  have hgeval2:g.eval δ2=0:=by
    dsimp [g, δ2]
    rw [Polynomial.taylor_eval]
    have hz2eq:z2-z1+z1=z2:=by ring
    rw [hz2eq]
    exact hroot2
  have hgeval3:g.eval δ3=0:=by
    dsimp [g, δ3]
    rw [Polynomial.taylor_eval]
    have hz3eq:z3-z1+z1=z3:=by ring
    rw [hz3eq]
    exact hroot3
  have hheval2:h.eval δ2=0:=by
    have hgEval:g.eval δ2=δ2*h.eval δ2:=by
      rw [hgeq]
      simp [Polynomial.eval_mul]
    rw [hgEval] at hgeval2
    exact (mul_eq_zero.mp hgeval2).resolve_left hδ2
  have hheval3:h.eval δ3=0:=by
    have hgEval:g.eval δ3=δ3*h.eval δ3:=by
      rw [hgeq]
      simp [Polynomial.eval_mul]
    rw [hgEval] at hgeval3
    exact (mul_eq_zero.mp hgeval3).resolve_left hδ3
  have hδdiff:δ2-δ3 ≠ 0:=sub_ne_zero.mpr hδ23
  let F:ℕ → K3:=fun j=>h.coeff (j+1) *
      ∑ l ∈ Finset.range (j+1), δ2 ^ l*δ3 ^ (j-l)
  have hBsum0:∑ j ∈ Finset.range h.natDegree, F j=0:=by
    have hfact:=eval_sub_eval_factor h δ2 δ3
    rw [hheval2, hheval3, sub_self] at hfact
    exact (mul_eq_zero.mp hfact.symm).resolve_left hδdiff
  have hinner_pos:∀ j, 0 < j → 0 < val (∑ l ∈ Finset.range (j+1),
      δ2 ^ l*δ3 ^ (j-l)):=by
    intro j hj
    refine val_sum_gt (Finset.range (j+1))
      (fun l=>δ2 ^ l*δ3 ^ (j-l)) (a:=0) (by simp) ?_
    intro l hl
    rw [val_mul_gen, val_pow_gen, val_pow_gen]
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · subst hl0
      have hpos:=nsmul_pos (n:=j) hj hd3
      simpa using hpos
    · have hpos1:=nsmul_pos hlpos hd2
      have hnonneg2:=nsmul_nonneg (le_of_lt hd3) (j-l)
      exact add_pos_of_pos_of_nonneg hpos1 hnonneg2
  have hcoeff1_pos:0 < val (h.coeff 1):=by
    by_cases hN0:h.natDegree=0
    · have hc:h.coeff 1=0:=by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      rw [hc, val_zero]
      exact WithTop.coe_lt_top 0
    · obtain ⟨M, hM⟩:=Nat.exists_eq_succ_of_ne_zero hN0
      have hBsplit:=hBsum0
      rw [hM, Finset.sum_range_succ'] at hBsplit
      have hF0:F 0=h.coeff 1:=by
        dsimp [F]
        simp
      let rest:=∑ m ∈ Finset.range M, F (m+1)
      have hrestpos:0 < val rest:=by
        refine val_sum_gt (Finset.range M) (fun m=>F (m+1))
          (a:=0) (by simp) ?_
        intro m hm
        dsimp [F]
        rw [val_mul_gen, add_comm]
        exact add_pos_of_pos_of_nonneg (hinner_pos (m+1) (by omega))
          (hcoeff_nonneg (m+2))
      have hsumzero:h.coeff 1+rest=0:=by
        rw [← hF0]
        rw [add_comm]
        exact hBsplit
      have hneg:h.coeff 1=-rest:=by linear_combination hsumzero
      rw [hneg, val_neg]
      exact hrestpos
  have hSpos:0 < val (∑ j ∈ Finset.range h.natDegree,
      h.coeff (j+1)*δ2 ^ j):=by
    refine val_sum_gt (Finset.range h.natDegree)
      (fun j=>h.coeff (j+1)*δ2 ^ j) (a:=0) (by simp) ?_
    intro j hj
    rw [val_mul_gen, val_pow_gen]
    by_cases hj0:j=0
    · subst hj0
      simpa using hcoeff1_pos
    · have hjpos:0 < j:=Nat.pos_of_ne_zero hj0
      have hpow:=nsmul_pos hjpos hd2
      have hcn:=hcoeff_nonneg (j+1)
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg hpow hcn
  have heval_split:h.eval δ2=h.coeff 0+δ2 *
      ∑ j ∈ Finset.range h.natDegree, h.coeff (j+1)*δ2 ^ j:=by
    rw [Polynomial.eval_eq_sum_range' (p:=h) (n:=h.natDegree+1)
      (Nat.lt_succ_self h.natDegree) δ2]
    rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero, mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have h0eq:h.coeff 0=- (δ2*∑ j ∈ Finset.range h.natDegree,
      h.coeff (j+1)*δ2 ^ j):=by
    have hzero:=hheval2
    rw [heval_split] at hzero
    linear_combination hzero
  have h0pos:0 < val (h.coeff 0):=by
    rw [h0eq, val_neg, val_mul_gen]
    exact add_pos_of_pos_of_nonneg hd2 (le_of_lt hSpos)
  have hf'pos:0 < val ((fLC n r t).derivative.eval z1):=by
    have hh0:h.coeff 0=g.coeff 1:=by
      dsimp [h]
      exact Polynomial.coeff_divX (p:=g) (n:=0)
    have hg1:g.coeff 1=f.derivative.eval z1:=by
      dsimp [g, f]
      exact Polynomial.taylor_coeff_one (r:=z1) (f:=fLC n r t)
    rw [hh0, hg1] at h0pos
    exact h0pos
  have hsecond0:=LC5_second_deriv hr hrn hcop ht0 hz1
    ⟨hv1.2.2.1, hv1.2.2.2⟩ hf'pos
  have hcoeff1_eq:h.coeff 1=(Polynomial.hasseDeriv 2 (fLC n r t)).eval z1:=by
    have hh1:h.coeff 1=g.coeff 2:=by
      dsimp [h]
      have:=Polynomial.coeff_divX (p:=g) (n:=1)
      simpa using this
    rw [hh1]
    dsimp [g, f]
    rw [Polynomial.taylor_coeff]
  rw [hcoeff1_eq] at hcoeff1_pos
  rw [hsecond0] at hcoeff1_pos
  exact lt_irrefl _ hcoeff1_pos
private lemma val_sigma (σ:Gal3) (x:K3):val (σ x)=val x:=by
  by_cases hx:x=0
  · subst x
    simp [val_zero]
  · have hσx:σ x ≠ 0:=by
      intro h
      exact hx (σ.injective (by simpa using h))
    rw [val_coe hσx, val_coe hx, nrm_sigma]
private lemma val_wild_pos {σ:Gal3} (hσ:IsWild σ) {x:K3} (hx:x ≠ 0) :
    0 < val (σ x/x-1):=by
  have hn:=hσ x hx
  by_cases h0:σ x/x-1=0
  · rw [h0, val_zero]
    exact WithTop.coe_lt_top 0
  · exact val_pos_of_nrm_lt_one h0 hn
private lemma LC5_fix {σ:Gal3} (hσ:σ ∈ Rsub) {n r:ℕ} (hr:0 < r)
    (hrn:r < n) (hcop:Nat.Coprime n r) {t z:K3} (ht:t ≠ 0)
    (ht0:val t=0) (htfix:σ t=t) (hz:z ^ n=t*(z-1) ^ r) :
    σ z=z:=by
  have hroot_of:∀ w, w ^ n=t*(w-1) ^ r →
      (σ w) ^ n=t*(σ w-1) ^ r:=by
    intro w hw
    rw [← map_pow, hw, map_mul, map_pow, map_sub, map_one, htfix]
  have hvz:=LC5_unit_vals hr hrn ht ht0 hz
  have hroot2:=hroot_of z hz
  have hroot3:=hroot_of (σ z) hroot2
  by_contra hne
  have hval_z'z:0 < val (σ z-z):=by
    have hw:=val_wild_pos hσ.1.1 hvz.1
    have heq:σ z-z=(σ z/z-1)*z:=by
      field_simp [hvz.1]
    rw [heq, val_mul_gen, hvz.2.2.1, add_zero]
    exact hw
  have hd23:0 < val (σ (σ z)-σ z):=by
    have heq:σ (σ z)-σ z=σ (σ z-z):=by rw [map_sub]
    rw [heq, val_sigma]
    exact hval_z'z
  have hd13:0 < val (σ (σ z)-z):=by
    have hsum:σ (σ z)-z=(σ (σ z)-σ z)+(σ z-z):=by ring
    rw [hsum]
    exact lt_of_lt_of_le (lt_min hd23 hval_z'z) (val_add_ge_min _ _)
  have hσ2z:σ (σ z)=z:=by
    by_contra hne2
    have h12:z ≠ σ z:=fun h=>hne h.symm
    have h13:z ≠ σ (σ z):=fun h=>hne2 h.symm
    have h23:σ z ≠ σ (σ z):=by
      intro heq
      have:z=σ z:=σ.injective heq
      exact hne this.symm
    exact LC5_no_three hr hrn hcop ht ht0 hz hroot2 hroot3 h12 h13 h23
      hval_z'z hd13 hd23
  have hdelta0:σ z-z ≠ 0:=sub_ne_zero.mpr hne
  have hwild:=val_wild_pos hσ.1.1 hdelta0
  have hsigndelta:σ (σ z-z)=-(σ z-z):=by
    rw [map_sub, hσ2z]
    ring
  have hratio:σ (σ z-z)/(σ z-z)-1=(-2:K3):=by
    rw [hsigndelta]
    field_simp [hdelta0]
    ring
  rw [hratio, val_neg, val_two] at hwild
  exact lt_irrefl _ hwild
private lemma val_zpow_eq {x:K3} (hx:x ≠ 0) {r:ℝ} (hv:val x=↑r)
    (u:ℤ):val (x ^ u)=↑((u:ℝ)*r):=by
  obtain ⟨n, rfl | rfl⟩:=u.eq_nat_or_neg
  · rw [zpow_natCast, val_pow_gen, hv]
    rw [← WithTop.coe_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  · have hx0:x ^ n ≠ 0:=pow_ne_zero n hx
    have hvaln:val (x ^ n)=↑((n:ℝ)*r):=by
      rw [val_pow_gen, hv, ← WithTop.coe_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    rw [zpow_neg, zpow_natCast, val_inv_eq_of_val_eq hx0 hvaln]
    congr 1
    push_cast
    ring
private lemma val_three:val (3:K3)=1:=by
  have h:(3:K3)=((3:ℕ):K3):=by norm_num
  rw [h, val_natCast (by norm_num:3 ≠ 0)]
  have hv:padicValNat 3 3=1:=padicValNat_self
  rw [hv]
  norm_num
private lemma exists_val_eq_rat (M:ℤ) (Q:ℕ) (hQ:0 < Q) :
    ∃ D:K3, val D=↑((M:ℝ)/(Q:ℝ)):=by
  have h3:(3:K3) ≠ 0:=by norm_num
  have hQne:Q ≠ 0:=ne_of_gt hQ
  have hbase:(3:K3) ^ M ≠ 0:=zpow_ne_zero M h3
  obtain ⟨D, hD⟩:=IsAlgClosed.exists_pow_nat_eq ((3:K3) ^ M) hQ
  have hD0:D ≠ 0:=by
    intro h0
    rw [h0, zero_pow hQne] at hD
    exact hbase hD.symm
  have hval:val (D ^ Q)=↑(M:ℝ):=by
    rw [hD]
    rw [val_zpow_eq h3 val_three M]
    simp
  rw [val_pow_gen] at hval
  rw [val_coe hD0] at hval
  rw [← WithTop.coe_nsmul] at hval
  have hval2:(Q:ℝ)*(-Real.log (nrm D)/Real.log 3)=(M:ℝ):=by
    have hcoeeq:=WithTop.coe_inj.mp hval
    simpa [nsmul_eq_mul] using hcoeeq
  refine ⟨D, ?_⟩
  have hrval:-Real.log (nrm D)/Real.log 3=(M:ℝ)/(Q:ℝ):=by
    have hQR:(0:ℝ) < Q:=by exact_mod_cast hQ
    rw [eq_div_iff (ne_of_gt hQR)]
    have hcomm:(-Real.log (nrm D)/Real.log 3)*(Q:ℝ) =
        (Q:ℝ)*(-Real.log (nrm D)/Real.log 3):=by ring
    rw [hcomm]
    exact hval2
  rw [val_coe hD0, hrval]
private noncomputable def LC7k (a:ℕ) (s:ℝ):ℕ :=
  min a (Nat.floor ((a:ℝ)+3/2-s))
private lemma LC7_k_bounds {a:ℕ} {s:ℝ} (hs:0 < s) :
    LC7k a s ≤ a ∧
    (LC7k a s < a → (a:ℝ) - (LC7k a s:ℝ)+1/2 < s) ∧
    (0 < LC7k a s → s ≤ (a:ℝ) - (LC7k a s:ℝ)+3/2):=by
  let q:=Nat.floor ((a:ℝ)+3/2-s)
  let k:=LC7k a s
  have hk_def:k=min a q:=rfl
  have hk_le:k ≤ a:=by rw [hk_def]; exact min_le_left _ _
  refine ⟨hk_le, ?_, ?_⟩
  · intro hklt
    have hka_ne:k ≠ a:=ne_of_lt hklt
    have hqle:q ≤ a:=by
      by_contra hnot
      have hlt:a < q:=not_le.mp hnot
      have hmin:min a q=a:=min_eq_left (le_of_lt hlt)
      rw [hk_def] at hka_ne
      exact hka_ne hmin
    have hkq:k=q:=by
      rw [hk_def]
      exact min_eq_right hqle
    have hlt1:(a:ℝ)+3/2-s < (k:ℝ)+1:=by
      rw [hkq]
      exact Nat.lt_floor_add_one _
    linarith
  · intro hkpos
    have ha_pos:0 < a:=lt_of_lt_of_le hkpos hk_le
    by_cases hqa:q ≤ a
    · have hkq:k=q:=by
        rw [hk_def]
        exact min_eq_right hqa
      have hqpos:0 < q:=by rw [← hkq]; exact hkpos
      have htpos:0 < (a:ℝ)+3/2-s:=Nat.pos_of_floor_pos hqpos
      have hqlet:(q:ℝ) ≤ (a:ℝ)+3/2-s:=Nat.floor_le (le_of_lt htpos)
      have hkcast:(k:ℝ)=(q:ℝ):=by rw [hkq]
      linarith
    · have hlt:a < q:=not_le.mp hqa
      have hmin:k=a:=by
        rw [hk_def]
        exact min_eq_left (le_of_lt hlt)
      have htpos:0 < (a:ℝ)+3/2-s :=
        Nat.pos_of_floor_pos (lt_of_lt_of_le ha_pos (le_of_lt hlt))
      have hqlet:(q:ℝ) ≤ (a:ℝ)+3/2-s:=Nat.floor_le (le_of_lt htpos)
      have ha_le_q:(a:ℝ) ≤ (q:ℝ):=by exact_mod_cast (le_of_lt hlt)
      have ha_le_t:(a:ℝ) ≤ (a:ℝ)+3/2-s:=le_trans ha_le_q hqlet
      rw [show LC7k a s=a from hmin]
      linarith
private lemma LC7_main {N M:ℕ} (hN:1 ≤ N) (hM:0 < M) {s:ℝ}
    (hs:0 < s) (hNs:(N:ℝ)*s=(M:ℝ)) :
    ∃ (k:ℕ) (hstar rho:ℝ) (D:K3),
      k=LC7k (padicValNat 3 N) s ∧
      hstar=(s - ((padicValNat 3 N:ℝ) - (k:ℝ)))/(3:ℝ) ^ k ∧
      rho=(((if k=padicValNat 3 N then (0:ℝ) else
          1/(2*(3:ℝ) ^ k))+hstar)/2) ∧
      k ≤ padicValNat 3 N ∧
      0 < rho ∧ val D=↑rho ∧
      (∀ i, i ≤ padicValNat 3 N → i ≠ k →
        T (padicValNat 3 N) k rho < T (padicValNat 3 N) i rho) ∧
      (∀ i, i ≤ padicValNat 3 N →
        T (padicValNat 3 N) k rho ≤ T (padicValNat 3 N) i rho) ∧
      T (padicValNat 3 N) k rho < s ∧
      T (padicValNat 3 N) k hstar=s ∧
      rho < hstar ∧
      (k < padicValNat 3 N →
        (padicValNat 3 N:ℝ) - (k:ℝ)+1/2 < s) ∧
      (0 < k → s ≤ (padicValNat 3 N:ℝ) - (k:ℝ)+3/2):=by
  let a:=padicValNat 3 N
  let k:=LC7k a s
  let hlow:ℝ:=if k=a then 0 else 1/(2*(3:ℝ) ^ k)
  let hstar:ℝ:=(s - ((a:ℝ) - (k:ℝ)))/(3:ℝ) ^ k
  let rho:ℝ:=(hlow+hstar)/2
  have hbounds:=LC7_k_bounds (a:=a) hs
  have hk_le:k ≤ a:=hbounds.1
  have hlower:=hbounds.2.1
  have hupper:=hbounds.2.2
  have hlow_nonneg:0 ≤ hlow:=by
    dsimp [hlow]
    split_ifs with h
    · norm_num
    · positivity
  have hstar_gt_hlow:hlow < hstar:=by
    by_cases hka:k=a
    · have hlow0:hlow=0:=by dsimp [hlow]; rw [if_pos hka]
      have hnumpos:0 < s - ((a:ℝ) - (k:ℝ)):=by rw [hka]; linarith
      have h3pos:0 < (3:ℝ) ^ k:=by positivity
      rw [hlow0]
      dsimp [hstar]
      exact div_pos hnumpos h3pos
    · have hklt:k < a:=lt_of_le_of_ne hk_le hka
      have hlow_eq:hlow=(1/2)/(3:ℝ) ^ k:=by
        dsimp [hlow]
        rw [if_neg hka]
        have h3ne:(3:ℝ) ^ k ≠ 0:=pow_ne_zero _ (by norm_num)
        field_simp [h3ne]
      have hnum:(1:ℝ)/2 < s - ((a:ℝ) - (k:ℝ)):=by
        have:=hlower hklt
        linarith
      have h3pos:0 < (3:ℝ) ^ k:=by positivity
      rw [hlow_eq]
      dsimp [hstar]
      exact (div_lt_div_iff_of_pos_right h3pos).mpr hnum
  have hrho_pos:0 < rho:=by
    have hlow_rho:hlow < rho:=by dsimp [rho]; linarith
    exact lt_of_le_of_lt hlow_nonneg hlow_rho
  have hrho_lt_hstar:rho < hstar:=by dsimp [rho]; linarith
  have hstar_le_hk:∀ (hk1:1 ≤ k), hstar ≤ hk k:=by
    intro hk1
    have hkpos:0 < k:=by omega
    have hup:=hupper hkpos
    have hnum_le:s - ((a:ℝ) - (k:ℝ)) ≤ 3/2:=by linarith
    have h3pos:0 < (3:ℝ) ^ k:=by positivity
    have hdiv:hstar ≤ (3/2)/(3:ℝ) ^ k:=by
      dsimp [hstar]
      exact (div_le_div_iff_of_pos_right h3pos).mpr hnum_le
    have heq:(3/2)/(3:ℝ) ^ k=hk k:=by
      dsimp [hk]
      have hpow:(3:ℝ) ^ k=3*(3:ℝ) ^ (k-1):=by
        have hkexp:k=(k-1)+1:=by omega
        conv_lhs=>rw [hkexp]
        rw [pow_succ]
        ring
      rw [hpow]
      have hb:(3:ℝ) ^ (k-1) ≠ 0:=pow_ne_zero _ (by norm_num)
      field_simp [hb]
    rwa [heq] at hdiv
  have hhi:∀ j, 1 ≤ j → j ≤ k → rho < hk j:=by
    intro j hj1 hjk
    have hk1:1 ≤ k:=le_trans hj1 hjk
    exact lt_of_lt_of_le hrho_lt_hstar
      (le_trans (hstar_le_hk hk1) (hk_anti hj1 hjk))
  have hlo:∀ j, k < j → j ≤ a → hk j < rho:=by
    intro j hkj hja
    by_cases hka:k=a
    · omega
    · have hklt:k < a:=lt_of_le_of_ne hk_le hka
      have hlow_eq:hlow=1/(2*(3:ℝ) ^ k):=by
        dsimp [hlow]
        rw [if_neg hka]
      have hlow_rho:hlow < rho:=by dsimp [rho]; linarith
      have hk_bound:hk j ≤ 1/(2*(3:ℝ) ^ k):=by
        have hk1:1 ≤ k+1:=by omega
        have hjk':k+1 ≤ j:=by omega
        have hle:=hk_anti (i:=k+1) (j:=j) hk1 hjk'
        have heq:hk (k+1)=1/(2*(3:ℝ) ^ k):=by
          dsimp [hk]
        rwa [heq] at hle
      rw [hlow_eq] at hlow_rho
      exact lt_of_le_of_lt hk_bound hlow_rho
  have hmin_strict:∀ i, i ≤ a → i ≠ k → T a k rho < T a i rho :=
    T_min_strict_of_interval hk_le hlo hhi
  have hmin_weak:∀ i, i ≤ a → T a k rho ≤ T a i rho:=by
    intro i hi
    by_cases hik:i=k
    · subst hik
      exact le_rfl
    · exact le_of_lt (hmin_strict i hi hik)
  have hTstar:T a k hstar=s:=by
    dsimp [T, hstar]
    have h3ne:(3:ℝ) ^ k ≠ 0:=pow_ne_zero _ (by norm_num)
    field_simp [h3ne]
    ring
  have hTrho_lt:T a k rho < s:=by
    have hlt:T a k rho < T a k hstar:=by
      dsimp [T]
      have h3pos:0 < (3:ℝ) ^ k:=by positivity
      nlinarith
    rwa [hTstar] at hlt
  have hNpos:0 < N:=hN
  have hNR:(0:ℝ) < N:=by exact_mod_cast hN
  have hMR:(0:ℝ) < M:=by exact_mod_cast hM
  have hs_eq:s=(M:ℝ)/(N:ℝ):=by
    rw [eq_div_iff (ne_of_gt hNR)]
    rw [mul_comm]
    exact hNs
  have hDexists:∃ D:K3, val D=↑rho:=by
    by_cases hka:k=a
    · let Q:ℕ:=2*N*3 ^ k
      have hQpos:0 < Q:=by positivity
      have hrho_eq:rho=(M:ℝ)/(Q:ℝ):=by
        dsimp [rho, hlow, hstar, Q]
        rw [if_pos hka]
        rw [show (a:ℝ) - (k:ℝ)=0 by rw [← hka]; norm_num]
        rw [sub_zero, hs_eq]
        push_cast
        have h3ne:(3:ℝ) ^ k ≠ 0:=pow_ne_zero _ (by norm_num)
        have hNne:(N:ℝ) ≠ 0:=ne_of_gt hNR
        field_simp [h3ne, hNne]
        ring
      obtain ⟨D, hD⟩:=exists_val_eq_rat (M:ℤ) Q hQpos
      refine ⟨D, ?_⟩
      rw [hD]
      congr 1
      rw [hrho_eq]
      push_cast
      ring
    · have hklt:k < a:=lt_of_le_of_ne hk_le hka
      let Q:ℕ:=4*N*3 ^ k
      let Z:ℤ:=(N:ℤ)+2*(M:ℤ)-2*(N:ℤ)*((a:ℤ) - (k:ℤ))
      have hQpos:0 < Q:=by positivity
      have hrho_eq:rho=(Z:ℝ)/(Q:ℝ):=by
        dsimp [rho, hlow, hstar, Q, Z]
        rw [if_neg hka]
        rw [hs_eq]
        push_cast
        have hNne:(N:ℝ) ≠ 0:=ne_of_gt hNR
        have h3ne:(3:ℝ) ^ k ≠ 0:=pow_ne_zero _ (by norm_num)
        field_simp [hNne, h3ne]
        ring
      obtain ⟨D, hD⟩:=exists_val_eq_rat Z Q hQpos
      refine ⟨D, ?_⟩
      rw [hD, hrho_eq]
  obtain ⟨D, hD⟩:=hDexists
  refine ⟨k, hstar, rho, D, rfl, rfl, rfl, hk_le, hrho_pos, hD, ?_, ?_, hTrho_lt,
    hTstar, hrho_lt_hstar, ?_, ?_⟩
  · exact hmin_strict
  · exact hmin_weak
  · exact hlower
  · exact hupper
private lemma le_add_self_of_nonneg {w:WithTop ℝ} (hw:0 ≤ w):w ≤ w+w:=by
  by_cases htop:w=⊤
  · rw [htop]
    simp
  · obtain ⟨r, hr⟩:=WithTop.ne_top_iff_exists.mp htop
    rw [← hr] at hw ⊢
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    have hr0:0 ≤ r:=by simpa using hw
    linarith
private lemma Ocoef.mono {w w':WithTop ℝ} {f:K3[X]} (hle:w' ≤ w)
    (hf:Ocoef w f):Ocoef w' f :=
  fun j=>le_trans hle (hf j)
private lemma Ocoef.zero (w:WithTop ℝ):Ocoef w (0:K3[X]):=by
  intro j
  rw [Polynomial.coeff_zero, val_zero]
  exact le_top
private lemma Ocoef.one:Ocoef 0 (1:K3[X]):=Ocoef_one
private lemma Ocoef.add {w:WithTop ℝ} {f g:K3[X]} (hf:Ocoef w f)
    (hg:Ocoef w g):Ocoef w (f+g):=by
  intro j
  rw [Polynomial.coeff_add]
  exact le_trans (le_min (hf j) (hg j)) (val_add_ge_min _ _)
private lemma Ocoef.sum {ι:Type*} (s:Finset ι) (f:ι → K3[X]) {w:WithTop ℝ}
    (hf:∀ i ∈ s, Ocoef w (f i)):Ocoef w (∑ i ∈ s, f i):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Ocoef.zero w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Ocoef.add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi)))
private lemma Ocoef.neg {w:WithTop ℝ} {f:K3[X]} (hf:Ocoef w f) :
    Ocoef w (-f):=by
  intro j
  rw [Polynomial.coeff_neg, val_neg]
  exact hf j
private lemma Ocoef.sub_w {w1 w2:WithTop ℝ} {f g:K3[X]} (hf:Ocoef w1 f)
    (hg:Ocoef w2 g):Ocoef (min w1 w2) (f-g):=by
  intro j
  rw [Polynomial.coeff_sub]
  refine le_trans ?_ (val_sub_ge_min (f.coeff j) (g.coeff j))
  exact le_min (le_trans (min_le_left _ _) (hf j))
    (le_trans (min_le_right _ _) (hg j))
private lemma Ocoef.C_const (c:K3) {w:WithTop ℝ} (hw:w ≤ val c) :
    Ocoef w (Polynomial.C c):=by
  intro j
  by_cases hj:j=0
  · subst j
    rw [Polynomial.coeff_C_zero]
    exact hw
  · rw [Polynomial.coeff_C, if_neg hj, val_zero]
    exact le_top
private lemma Ocoef_C_mul_X (D:K3) (hD:0 ≤ val D) :
    Ocoef 0 (Polynomial.C D*Polynomial.X):=by
  intro j
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact hD
  · rw [val_zero]
    exact le_top
private lemma Ocoef.pow_pos {w:WithTop ℝ} (hw:0 ≤ w) {f:K3[X]}
    (hf:Ocoef w f):∀ {n:ℕ}, 0 < n → Ocoef w (f ^ n):=by
  intro n hn
  induction n with
  | zero=>omega
  | succ n ih =>
    rcases n with _ | m
    · simpa using hf
    · rw [pow_succ]
      have hprev:Ocoef w (f ^ (m+1)):=ih (by omega)
      have hmul:=hprev.mul hf
      exact hmul.mono (le_add_self_of_nonneg hw)
private lemma coeff_one_add_C_mul_X_pow (D:K3) (hD:D ≠ 0) (N j:ℕ) :
    (((1:K3[X])+Polynomial.C D*Polynomial.X) ^ N).coeff j =
      (Nat.choose N j:K3)*D ^ j:=by
  have hfac:(1:K3[X])+Polynomial.C D*Polynomial.X =
      Polynomial.C D*(Polynomial.X+Polynomial.C D⁻¹):=by
    rw [mul_add, ← Polynomial.C_mul, mul_inv_cancel₀ hD, Polynomial.C_1]
    ring
  rw [hfac, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  by_cases hj:j ≤ N
  · have hpow:D ^ N*D⁻¹ ^ (N-j)=D ^ j:=by
      rw [inv_pow]
      have hDpow:D ^ N=D ^ j*D ^ (N-j):=by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hDpow]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD), mul_one]
    rw [← hpow]
    ring
  · have hlt:N < j:=not_le.mp hj
    rw [Nat.choose_eq_zero_of_lt hlt]
    ring
private lemma coeff_Q_sub_one (D:K3) (hD:D ≠ 0) (N j:ℕ) :
    (((1:K3[X])+Polynomial.C D*Polynomial.X) ^ N-1).coeff j =
      if j=0 then 0 else if j ≤ N then (Nat.choose N j:K3)*D ^ j else 0:=by
  rw [Polynomial.coeff_sub, coeff_one_add_C_mul_X_pow D hD N j]
  by_cases hj:j=0
  · subst j
    rw [if_pos rfl]
    simp [Polynomial.coeff_one]
  · have hcoeff1:(1:K3[X]).coeff j=0:=by simp [Polynomial.coeff_one, hj]
    rw [if_neg hj, hcoeff1, sub_zero]
    by_cases hjN:j ≤ N
    · rw [if_pos hjN]
    · have hlt:N < j:=not_le.mp hjN
      rw [if_neg hjN, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
private lemma sub_mul_pow_sum (x:K3[X]) (m:ℕ) :
    (x-1)*∑ i ∈ Finset.range m, x ^ i=x ^ m-1:=by
  induction m with
  | zero=>simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring
private lemma Ocoef_one_sub_pow_sub_one {α:K3[X]} {s:WithTop ℝ} (hs:0 ≤ s)
    (hα:Ocoef s α) (m:ℕ):Ocoef s ((1-α) ^ m-1):=by
  have hα0:Ocoef 0 α:=hα.mono hs
  have hbase0:Ocoef 0 (1-α) :=
    (Ocoef.one).sub_w hα0 |> fun h=>by simpa using h
  have hsum0:Ocoef 0 (∑ i ∈ Finset.range m, (1-α) ^ i):=by
    apply Ocoef.sum
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      simpa using (Ocoef.one:Ocoef 0 (1:K3[X]))
    · exact hbase0.pow_pos le_rfl hipos
  have hgeom:=sub_mul_pow_sum (1-α) m
  have hgeom':(-α)*∑ i ∈ Finset.range m, (1-α) ^ i=(1-α) ^ m-1:=by
    have hsub:((1-α)-1)=-α:=by ring
    rw [← hsub]
    exact hgeom
  rw [← hgeom']
  have hnegα:Ocoef s (-α):=Ocoef.neg hα
  have hmul:=hnegα.mul hsum0
  simpa using hmul
private noncomputable def Qpoly (D:K3):K3[X] :=
  (1:K3[X])+Polynomial.C D*Polynomial.X
private noncomputable def Apoly (β D:K3):K3[X] :=
  Polynomial.C β*Qpoly D
private noncomputable def Hpoly (N:ℕ) (u:ℤ) (β D:K3):K3[X] :=
  Qpoly D ^ N*(1-Apoly β D) ^ (Int.toNat (-u)) -
    (1-Apoly β D) ^ (Int.toNat u)
private lemma Qpoly_Ocoef (D:K3) (hD:0 ≤ val D):Ocoef 0 (Qpoly D):=by
  dsimp [Qpoly]
  exact Ocoef.add Ocoef_one (Ocoef_C_mul_X D hD)
private lemma coeff_Qpoly_sub_one (D:K3) (hD:D ≠ 0) (N j:ℕ) :
    (Qpoly D ^ N-1).coeff j =
      if j=0 then 0 else if j ≤ N then (Nat.choose N j:K3)*D ^ j else 0:=by
  dsimp [Qpoly]
  exact coeff_Q_sub_one D hD N j
private lemma coeff_Qpoly_pow (D:K3) (hD:D ≠ 0) (N j:ℕ) :
    (Qpoly D ^ N).coeff j=(Nat.choose N j:K3)*D ^ j:=by
  dsimp [Qpoly]
  exact coeff_one_add_C_mul_X_pow D hD N j
private lemma Apoly_Ocoef (β D:K3) {s:WithTop ℝ} (hβ:s ≤ val β)
    (hD:0 ≤ val D):Ocoef s (Apoly β D):=by
  dsimp [Apoly]
  have h1:=(Ocoef.C_const β hβ).mul (Qpoly_Ocoef D hD)
  simpa using h1
private lemma Hpoly_eq (N:ℕ) (u:ℤ) (β D:K3) :
    Hpoly N u β D =
      (Qpoly D ^ N-1) +
        (Qpoly D ^ N*((1-Apoly β D) ^ (Int.toNat (-u))-1) -
          ((1-Apoly β D) ^ (Int.toNat u)-1)):=by
  dsimp [Hpoly]
  ring
private lemma Qpoly_eval (D x:K3) :
    (Qpoly D).eval x=1+D*x:=by
  dsimp [Qpoly]
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
private lemma Apoly_eval (β D x:K3) :
    (Apoly β D).eval x=β*(1+D*x):=by
  dsimp [Apoly]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Qpoly_eval]
private lemma Hpoly_eval (N:ℕ) (u:ℤ) (β D x:K3) :
    (Hpoly N u β D).eval x =
      (1+D*x) ^ N*(1-β*(1+D*x)) ^ (Int.toNat (-u)) -
        (1-β*(1+D*x)) ^ (Int.toNat u):=by
  dsimp [Hpoly]
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_pow, Polynomial.eval_pow, Qpoly_eval]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Apoly_eval]
private lemma int_add_toNat_neg (u:ℤ) :
    u+(Int.toNat (-u):ℤ)=(Int.toNat u:ℤ):=by
  obtain ⟨n, rfl | rfl⟩:=u.eq_nat_or_neg
  · have h1:Int.toNat (-(n:ℤ))=0 :=
      Int.toNat_of_nonpos (by omega)
    rw [h1, Int.toNat_natCast]
    norm_num
  · have h1:Int.toNat (-(-(n:ℤ)))=n:=by
      rw [neg_neg, Int.toNat_natCast]
    have h2:Int.toNat (-(n:ℤ))=0 :=
      Int.toNat_of_nonpos (by omega)
    rw [h1, h2]
    omega
private lemma zpow_toNat_decomp {x:K3} (hx:x ≠ 0) (u:ℤ) :
    x ^ (Int.toNat u)=x ^ u*x ^ (Int.toNat (-u)):=by
  rw [← zpow_natCast (a:=x) (n:=Int.toNat (-u))]
  rw [← zpow_add₀ hx u ((Int.toNat (-u)):ℤ)]
  rw [int_add_toNat_neg]
  exact (zpow_natCast (a:=x) (n:=Int.toNat u)).symm
private lemma add_neg_pos_of_lt {T:ℝ} {x:WithTop ℝ} (h:(↑T:WithTop ℝ) < x) :
    0 < ↑(-T)+x:=by
  by_cases hx:x=⊤
  · rw [hx]
    simp
  · obtain ⟨v, hv⟩:=WithTop.ne_top_iff_exists.mp hx
    rw [← hv] at h ⊢
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hTv:T < v:=WithTop.coe_lt_coe.mp h
    linarith
private lemma nonneg_of_add_coe_le {T:ℝ} {x:WithTop ℝ}
    (h:(↑T:WithTop ℝ) ≤ ↑T+x):0 ≤ x:=by
  by_cases hx:x=⊤
  · rw [hx]
    exact le_top
  · obtain ⟨r, hr⟩:=WithTop.ne_top_iff_exists.mp hx
    have hR:T ≤ T+r:=by
      rw [← hr, ← WithTop.coe_add, WithTop.coe_le_coe] at h
      exact h
    rw [← hr]
    exact WithTop.coe_le_coe.mpr (by linarith)
private def RowEq (N:ℕ) (u:ℤ) (c y:K3):Prop :=
  y ^ N=c*(1-y) ^ u
private lemma Hpoly_eval_rowEq {N:ℕ} {u:ℤ} {β c y D:K3}
    (hβ0:β ≠ 0) (hD0:D ≠ 0) (hβN:β ^ N=c)
    (hyroot:RowEq N u c y) (h1y:1-y ≠ 0) :
    (Hpoly N u β D).eval ((y/β-1)/D)=0:=by
  have hc0:c ≠ 0:=by
    rw [← hβN]
    exact pow_ne_zero N hβ0
  have hq:1+D*((y/β-1)/D)=y/β:=by
    field_simp [hD0]
    ring
  have hβq:β*(1+D*((y/β-1)/D))=y:=by
    rw [hq]
    field_simp [hβ0]
  rw [Hpoly_eval, hβq, hq]
  have hpow:(y/β) ^ N=(1-y) ^ u:=by
    rw [div_pow, hβN, hyroot]
    field_simp [hc0]
  rw [hpow, zpow_toNat_decomp h1y u]
  ring
private lemma rowEq_of_Hpoly_eval_zero {N:ℕ} {u:ℤ} {β c x y D:K3}
    (hβ0:β ≠ 0) (hD0:D ≠ 0) (hβN:β ^ N=c)
    (hydef:y=β*(1+D*x))
    (hH0:(Hpoly N u β D).eval x=0) (h1y:1-y ≠ 0) :
    RowEq N u c y:=by
  have hq:1+D*x=y/β:=by
    rw [hydef]
    field_simp [hβ0]
  have hβq:β*(1+D*x)=y:=hydef.symm
  have hH:=Hpoly_eval N u β D x
  rw [hH0, hβq, hq] at hH
  have hEq:(y/β) ^ N*(1-y) ^ Int.toNat (-u)=(1-y) ^ Int.toNat u:=by
    have:=hH.symm
    linear_combination this
  rw [zpow_toNat_decomp h1y u] at hEq
  have hB:(1-y) ^ Int.toNat (-u) ≠ 0:=pow_ne_zero _ h1y
  have hqN:(y/β) ^ N=(1-y) ^ u :=
    mul_right_cancel₀ hB hEq
  have hyq:y=β*(y/β):=by field_simp [hβ0]
  calc y ^ N=(β*(y/β)) ^ N:=congrArg (fun z:K3=>z ^ N) hyq
    _=β ^ N*(y/β) ^ N:=by rw [mul_pow]
    _=c*(1-y) ^ u:=by rw [hβN, hqN]
private lemma LC8_count {N k:ℕ} (hN:1 ≤ N) (hk:k ≤ padicValNat 3 N)
    {u:ℤ} {c β D:K3} {s rho:ℝ}
    (hc:c ≠ 0) (hβN:β ^ N=c) (hβval:val β=↑s) (hs:0 < s)
    (hDval:val D=↑rho) (hrho:0 < rho)
    (hmin:∀ i, i ≤ padicValNat 3 N →
      T (padicValNat 3 N) k rho ≤ T (padicValNat 3 N) i rho)
    (huniq:∀ i, i ≤ padicValNat 3 N → i ≠ k →
      T (padicValNat 3 N) k rho < T (padicValNat 3 N) i rho)
    (hTlt:T (padicValNat 3 N) k rho < s) :
    ∃ S:Finset K3,
      S.card ≤ 3 ^ k ∧
      (∀ y ∈ S, RowEq N u c y ∧ ↑rho ≤ val (y/β-1)) ∧
      (∀ y, RowEq N u c y → ↑rho ≤ val (y/β-1) → y ∈ S):=by
  have hNpos:0 < N:=by omega
  have hβ0:β ≠ 0:=by
    intro h0
    rw [h0, zero_pow (ne_of_gt hNpos)] at hβN
    exact hc hβN.symm
  have hD0:D ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hDval
    exact WithTop.coe_ne_top hDval.symm
  have hsT:(0:WithTop ℝ) ≤ ↑s:=by
    rw [← WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr (le_of_lt hs)
  have hD_nonneg:0 ≤ val D:=by
    rw [hDval, ← WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr (le_of_lt hrho)
  have hDpos:0 < val D:=by
    rw [hDval, ← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr hrho
  have hQO:Ocoef 0 (Qpoly D):=Qpoly_Ocoef D hD_nonneg
  have hQN:Ocoef 0 (Qpoly D ^ N):=hQO.pow N
  have hαO:Ocoef (↑s) (Apoly β D) :=
    Apoly_Ocoef β D (le_of_eq hβval.symm) hD_nonneg
  let un:=Int.toNat (-u)
  let up:=Int.toNat u
  let A:K3[X]:=Qpoly D ^ N-1
  let Err:K3[X]:=Qpoly D ^ N*((1-Apoly β D) ^ un-1) -
    ((1-Apoly β D) ^ up-1)
  have hErrO:Ocoef (↑s) Err:=by
    have hEm:Ocoef (↑s) ((1-Apoly β D) ^ un-1) :=
      Ocoef_one_sub_pow_sub_one hsT hαO un
    have hEp:Ocoef (↑s) ((1-Apoly β D) ^ up-1) :=
      Ocoef_one_sub_pow_sub_one hsT hαO up
    have hprod:Ocoef (↑s) (Qpoly D ^ N*((1-Apoly β D) ^ un-1)):=by
      have:=hQN.mul hEm
      simpa using this
    have hsub:=hprod.sub_w hEp
    simpa [Err] using hsub
  have hH_eq:Hpoly N u β D=A+Err:=by
    dsimp [A, Err, un, up]
    rw [Hpoly_eq]
  let a:=padicValNat 3 N
  let Tk:ℝ:=T a k rho
  let j0:ℕ:=3 ^ k
  have hj0_le_N:j0 ≤ N:=pow_three_le_of_le_padicValNat hN hk
  have hj0_ne:j0 ≠ 0:=pow_ne_zero k (by norm_num)
  have hj0_one:1 ≤ j0:=Nat.one_le_pow _ _ (by norm_num)
  let b:K3:=(Nat.choose N j0:K3)*D ^ j0
  have hchoose_pos:0 < Nat.choose N j0:=Nat.choose_pos hj0_le_N
  have hchooseK:(Nat.choose N j0:K3) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hchoose_pos)
  have hDpow0:D ^ j0 ≠ 0:=pow_ne_zero _ hD0
  have hb0:b ≠ 0:=mul_ne_zero hchooseK hDpow0
  have hbval:val b=↑Tk:=by
    have hcast:((j0:ℕ):ℝ)=(3:ℝ) ^ k:=by
      dsimp [j0]
      rw [Nat.cast_pow]
      norm_num
    have h1:val (Nat.choose N j0:K3) =
        ↑((padicValNat 3 (Nat.choose N j0):ℝ)) :=
      val_natCast (ne_of_gt hchoose_pos)
    have h2:val (D ^ j0)=↑(((j0:ℕ):ℝ)*rho):=by
      rw [val_pow_gen, hDval, ← WithTop.coe_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    rw [val_mul hchooseK hDpow0, h1, h2, padicValNat_choose_pow hN hk,
      ← WithTop.coe_add]
    congr 1
    rw [Nat.cast_sub hk, hcast]
    dsimp [Tk, T, a]
  have hb_inv_val:val b⁻¹=↑(-Tk) :=
    val_inv_eq_of_val_eq hb0 hbval
  have hA_j0:val (A.coeff j0)=↑Tk:=by
    have hcoeff:A.coeff j0=b:=by
      dsimp [A, b]
      rw [coeff_Qpoly_sub_one D hD0 N j0, if_neg (by exact hj0_ne),
        if_pos hj0_le_N]
    rw [hcoeff, hbval]
  have hA_gt:∀ j, j ≠ j0 → (↑Tk:WithTop ℝ) < val (A.coeff j):=by
    intro j hjne
    by_cases hj0v:j=0
    · subst j
      have hcoeff:A.coeff 0=0:=by
        dsimp [A]
        rw [coeff_Qpoly_sub_one D hD0 N 0, if_pos rfl]
      rw [hcoeff, val_zero]
      exact WithTop.coe_lt_top _
    · by_cases hjle:j ≤ N
      · have hj1:1 ≤ j:=Nat.pos_of_ne_zero hj0v
        have hcoeff:A.coeff j=(Nat.choose N j:K3)*D ^ j:=by
          dsimp [A]
          rw [coeff_Qpoly_sub_one D hD0 N j, if_neg hj0v, if_pos hjle]
        rw [hcoeff, val_choose_mul_pow hjle hD0 hDval]
        have hle:=T_le_choose_add (k:=k) hN hj1 hjle hrho hk
          (hmin (min (padicValNat 3 j) (padicValNat 3 N)) (min_le_right _ _))
        have hne:T (padicValNat 3 N) k rho ≠
            (padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*rho:=by
          intro heq
          have:=term_val_eq_T_imp_eq_pow hN hj1 hjle hrho hk hmin huniq heq
          exact hjne this
        have hstrict:=lt_of_le_of_ne hle hne
        exact WithTop.coe_lt_coe.mpr (by simpa [Tk, a] using hstrict)
      · have hjgt:N < j:=not_le.mp hjle
        have hcoeff:A.coeff j=0:=by
          dsimp [A]
          rw [coeff_Qpoly_sub_one D hD0 N j, if_neg hj0v, if_neg hjle]
        rw [hcoeff, val_zero]
        exact WithTop.coe_lt_top _
  have hH_val_j0:val ((Hpoly N u β D).coeff j0)=↑Tk:=by
    rw [hH_eq, Polynomial.coeff_add]
    have hErr_ge:(↑s:WithTop ℝ) ≤ val (Err.coeff j0):=hErrO j0
    have hlt:val (A.coeff j0) < val (Err.coeff j0):=by
      rw [hA_j0]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hTlt) hErr_ge
    rw [val_add_eq_of_lt_left hlt]
    exact hA_j0
  have hH_gt:∀ j, j ≠ j0 →
      (↑Tk:WithTop ℝ) < val ((Hpoly N u β D).coeff j):=by
    intro j hjne
    rw [hH_eq, Polynomial.coeff_add]
    have hErr_ge:(↑s:WithTop ℝ) ≤ val (Err.coeff j):=hErrO j
    have hErr_gt:(↑Tk:WithTop ℝ) < val (Err.coeff j) :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hTlt) hErr_ge
    have hminlt:(↑Tk:WithTop ℝ) <
        min (val (A.coeff j)) (val (Err.coeff j)) :=
      lt_min (hA_gt j hjne) hErr_gt
    exact lt_of_lt_of_le hminlt (val_add_ge_min _ _)
  let P:K3[X]:=Polynomial.C b⁻¹*Hpoly N u β D
  have hP_coeff:∀ j, P.coeff j=b⁻¹*(Hpoly N u β D).coeff j:=by
    intro j
    dsimp [P]
    rw [Polynomial.coeff_C_mul]
  have hP_j0_val:val (P.coeff j0)=0:=by
    rw [hP_coeff j0, val_mul_gen, hb_inv_val, hH_val_j0, ← WithTop.coe_add]
    have hzero:-Tk+Tk=0:=by ring
    rw [hzero]
    simp
  have hP_Ocoef:Ocoef 0 P:=by
    intro j
    rw [hP_coeff j, val_mul_gen, hb_inv_val]
    by_cases hj:j=j0
    · subst j
      rw [hH_val_j0, ← WithTop.coe_add]
      have hzero:-Tk+Tk=0:=by ring
      rw [hzero]
      simp
    · exact le_of_lt (add_neg_pos_of_lt (hH_gt j hj))
  have hP_pos:∀ j, j ≠ j0 → 0 < val (P.coeff j):=by
    intro j hj
    rw [hP_coeff j, val_mul_gen, hb_inv_val]
    exact add_neg_pos_of_lt (hH_gt j hj)
  have hP_ne:P ≠ 0:=by
    intro h0
    rw [h0, Polynomial.coeff_zero, val_zero] at hP_j0_val
    exact absurd hP_j0_val (by simp)
  obtain ⟨m, hm0, hmpos, hmcard⟩:=LC4_count hP_Ocoef ⟨j0, hP_j0_val⟩
  have hm_eq:m=j0:=by
    by_contra hne
    have hpos:=hP_pos m hne
    rw [hm0] at hpos
    exact lt_irrefl _ hpos
  subst hm_eq
  have hProot:∀ x, P.eval x=0 ↔ (Hpoly N u β D).eval x=0:=by
    intro x
    have hev:P.eval x=b⁻¹*(Hpoly N u β D).eval x:=by
      dsimp [P]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hev, mul_eq_zero]
    constructor
    · intro h
      exact h.resolve_left (inv_ne_zero hb0)
    · intro h
      exact Or.inr h
  let Xfin:Finset K3:=(P.roots.filter (fun x=>0 ≤ val x)).toFinset
  have hXcard:Xfin.card ≤ j0:=by
    dsimp [Xfin]
    exact le_trans (Multiset.toFinset_card_le
      (P.roots.filter (fun x=>0 ≤ val x))) (le_of_eq hmcard)
  let S:Finset K3:=Xfin.image (fun x=>β*(1+D*x))
  have hScard:S.card ≤ 3 ^ k:=by
    have h1:S.card ≤ Xfin.card:=Finset.card_image_le
    have h2:Xfin.card ≤ 3 ^ k:=by simpa [j0] using hXcard
    exact le_trans h1 h2
  have hroot_props:∀ x, x ∈ Xfin →
      RowEq N u c (β*(1+D*x)) ∧
        ↑rho ≤ val (β*(1+D*x)/β-1):=by
    intro x hx
    have hx':x ∈ P.roots.filter (fun x=>0 ≤ val x):=by
      dsimp [Xfin] at hx
      exact Multiset.mem_toFinset.mp hx
    have hxroot:P.eval x=0:=by
      have hmem:=(Multiset.mem_filter.mp hx').1
      exact (Polynomial.mem_roots hP_ne).mp hmem
    have hvalx:0 ≤ val x:=(Multiset.mem_filter.mp hx').2
    have hH0:(Hpoly N u β D).eval x=0:=(hProot x).mp hxroot
    let y:K3:=β*(1+D*x)
    have hval1Dx:val (1+D*x)=0:=by
      have hvalDx:0 < val (D*x):=by
        rw [val_mul_gen]
        exact add_pos_of_pos_of_nonneg hDpos hvalx
      have hlt:val (1:K3) < val (D*x):=by
        rw [val_one]
        exact lt_of_lt_of_le hDpos (by
          rw [val_mul_gen]
          simpa using add_le_add (le_refl (val D)) hvalx)
      have h:=val_add_eq_of_lt_left (x:=(1:K3)) (y:=D*x) hlt
      rw [val_one] at h
      exact h
    let y:K3:=β*(1+D*x)
    have hyval:val y=↑s:=by
      dsimp [y]
      rw [val_mul_gen, hβval, hval1Dx, add_zero]
    have hy_ne_one:y ≠ 1:=by
      intro hy1
      rw [hy1, val_one] at hyval
      have hs0:s=0:=by
        have h0:(↑s:WithTop ℝ)=↑(0:ℝ):=by simpa using hyval.symm
        exact WithTop.coe_inj.mp h0
      linarith
    have h1y:1-y ≠ 0:=sub_ne_zero.mpr (Ne.symm hy_ne_one)
    have hyRow:RowEq N u c y :=
      rowEq_of_Hpoly_eval_zero (D:=D) (c:=c) (x:=x) (y:=y)
        hβ0 hD0 hβN rfl hH0 h1y
    have hdisc:↑rho ≤ val (y/β-1):=by
      have heq:y/β-1=D*x:=by
        dsimp [y]
        field_simp [hβ0]
        ring
      rw [heq, val_mul_gen, hDval]
      have hle:(↑rho:WithTop ℝ) ≤ ↑rho+val x:=by
        simpa using add_le_add (le_refl (↑rho:WithTop ℝ)) hvalx
      exact hle
    exact ⟨hyRow, hdisc⟩
  have hS_row:∀ y ∈ S, RowEq N u c y ∧ ↑rho ≤ val (y/β-1):=by
    intro y hy
    dsimp [S] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hroot_props x hx
  have hmem_of_row:∀ y, RowEq N u c y → ↑rho ≤ val (y/β-1) → y ∈ S:=by
    intro y hyroot hdisc
    have hrhoT:(0:WithTop ℝ) < ↑rho:=by
      rw [← WithTop.coe_zero]
      exact WithTop.coe_lt_coe.mpr hrho
    have hdelta_pos:0 < val (y/β-1):=lt_of_lt_of_le hrhoT hdisc
    have hval_over:val (y/β)=0:=by
      have hlin:y/β=1+(y/β-1):=by ring
      rw [hlin, val_add_eq_of_lt_left (by rw [val_one]; exact hdelta_pos), val_one]
    have hyval:val y=↑s:=by
      have hyb:y=β*(y/β):=by field_simp [hβ0]
      rw [hyb, val_mul_gen, hval_over, add_zero, hβval]
    have hy_ne_one:y ≠ 1:=by
      intro hy1
      rw [hy1, val_one] at hyval
      have hs0:s=0:=by
        have h0:(↑s:WithTop ℝ)=↑(0:ℝ):=by simpa using hyval.symm
        exact WithTop.coe_inj.mp h0
      linarith
    have h1y:1-y ≠ 0:=sub_ne_zero.mpr (Ne.symm hy_ne_one)
    let x:K3:=(y/β-1)/D
    have hxmap:y=β*(1+D*x):=by
      dsimp [x]
      field_simp [hβ0, hD0]
      ring
    have hDx:D*x=y/β-1:=by
      dsimp [x]
      field_simp [hD0]
    have hvalx:0 ≤ val x:=by
      have hval_eq:val (y/β-1)=↑rho+val x:=by
        rw [← hDx, val_mul_gen, hDval]
      exact nonneg_of_add_coe_le (by rw [← hval_eq]; exact hdisc)
    have hH0:(Hpoly N u β D).eval x=0 :=
      Hpoly_eval_rowEq hβ0 hD0 hβN hyroot h1y
    have hxroot:P.eval x=0:=(hProot x).mpr hH0
    have hxmem:x ∈ Xfin:=by
      dsimp [Xfin]
      rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot.def]
      exact ⟨hxroot, hvalx⟩
    dsimp [S]
    refine Finset.mem_image.mpr ⟨x, hxmem, ?_⟩
    exact hxmap.symm
  exact ⟨S, hScard, hS_row, hmem_of_row⟩
private lemma LC8_cover {N k:ℕ} (hN:1 ≤ N) (hk:k ≤ padicValNat 3 N)
    {u:ℤ} {c y D:K3} {s rho:ℝ}
    (hc:c ≠ 0) (hyroot:RowEq N u c y) (hyval:val y=↑s) (hs:0 < s)
    (hDval:val D=↑rho) (hrho:0 < rho)
    (hmin:∀ i, i ≤ padicValNat 3 N →
      T (padicValNat 3 N) k rho ≤ T (padicValNat 3 N) i rho)
    (huniq:∀ i, i ≤ padicValNat 3 N → i ≠ k →
      T (padicValNat 3 N) k rho < T (padicValNat 3 N) i rho)
    (hTlt:T (padicValNat 3 N) k rho < s) :
    ∃ β:K3, β ^ N=c ∧ ↑rho ≤ val (y/β-1):=by
  have hNpos:0 < N:=by omega
  dsimp [RowEq] at hyroot
  have hD0:D ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hDval
    exact WithTop.coe_ne_top hDval.symm
  have hDpos:0 < val D:=by
    rw [hDval, ← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr hrho
  have hD_nonneg:0 ≤ val D:=le_of_lt hDpos
  have hy0:y ≠ 0:=by
    intro h0
    rw [h0, zero_pow (ne_of_gt hNpos)] at hyroot
    simp at hyroot
    exact hc hyroot.symm
  have hy1:y ≠ 1:=by
    intro h1
    rw [h1, val_one] at hyval
    have hs0:s=0:=by
      have h0:(↑s:WithTop ℝ)=↑(0:ℝ):=by simpa using hyval.symm
      exact WithTop.coe_inj.mp h0
    linarith
  have h1y:1-y ≠ 0:=sub_ne_zero.mpr (Ne.symm hy1)
  let κ:K3:=(1-y) ^ u
  have hκ0:κ ≠ 0:=zpow_ne_zero u h1y
  have hypos:0 < val y:=by
    rw [hyval, ← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr hs
  have hκdiff:(↑s:WithTop ℝ) ≤ val (1-κ):=by
    have h1:=val_one_sub_zpow_sub_one_ge hypos u
    rw [hyval] at h1
    have hneg:1-κ=-((1-y) ^ u-1):=by dsimp [κ]; ring
    rw [hneg, val_neg]
    exact h1
  have hD_ne_top:val D ≠ ⊤:=by
    rw [hDval]
    exact WithTop.coe_ne_top
  let a:=padicValNat 3 N
  let Tk:ℝ:=T a k rho
  let j0:ℕ:=3 ^ k
  have hj0_le_N:j0 ≤ N:=pow_three_le_of_le_padicValNat hN hk
  have hj0_ne:j0 ≠ 0:=pow_ne_zero k (by norm_num)
  have hj0_pos:0 < j0:=pow_pos (by norm_num) k
  let b:K3:=(Nat.choose N j0:K3)*D ^ j0
  have hchoose_pos:0 < Nat.choose N j0:=Nat.choose_pos hj0_le_N
  have hchooseK:(Nat.choose N j0:K3) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hchoose_pos)
  have hDpow0:D ^ j0 ≠ 0:=pow_ne_zero _ hD0
  have hb0:b ≠ 0:=mul_ne_zero hchooseK hDpow0
  have hbval:val b=↑Tk:=by
    have hcast:((j0:ℕ):ℝ)=(3:ℝ) ^ k:=by
      dsimp [j0]
      rw [Nat.cast_pow]
      norm_num
    have h1:val (Nat.choose N j0:K3) =
        ↑((padicValNat 3 (Nat.choose N j0):ℝ)) :=
      val_natCast (ne_of_gt hchoose_pos)
    have h2:val (D ^ j0)=↑(((j0:ℕ):ℝ)*rho):=by
      rw [val_pow_gen, hDval, ← WithTop.coe_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    rw [val_mul hchooseK hDpow0, h1, h2, padicValNat_choose_pow hN hk,
      ← WithTop.coe_add]
    congr 1
    rw [Nat.cast_sub hk, hcast]
    dsimp [Tk, T, a]
  have hb_inv_val:val b⁻¹=↑(-Tk) :=
    val_inv_eq_of_val_eq hb0 hbval
  let A2:K3[X]:=Qpoly D ^ N-Polynomial.C κ
  have hA2_0:A2.coeff 0=1-κ:=by
    dsimp [A2]
    rw [Polynomial.coeff_sub, coeff_Qpoly_pow D hD0 N 0]
    simp
  have hA2_j0_val:val (A2.coeff j0)=↑Tk:=by
    have hcoeff:A2.coeff j0=b:=by
      dsimp [A2]
      rw [Polynomial.coeff_sub, coeff_Qpoly_pow D hD0 N j0]
      have hC:(Polynomial.C κ).coeff j0=0:=by
        rw [Polynomial.coeff_C]
        simp [hj0_ne]
      rw [hC, sub_zero]
    rw [hcoeff, hbval]
  have hTltT:(↑Tk:WithTop ℝ) < ↑s:=by
    dsimp [Tk, a]
    exact WithTop.coe_lt_coe.mpr hTlt
  have hA2_gt:∀ j, j ≠ j0 → (↑Tk:WithTop ℝ) < val (A2.coeff j):=by
    intro j hjne
    by_cases hj0v:j=0
    · subst j
      rw [hA2_0]
      exact lt_of_lt_of_le hTltT hκdiff
    · have hCj:(Polynomial.C κ).coeff j=0:=by
        rw [Polynomial.coeff_C]
        simp [hj0v]
      by_cases hjle:j ≤ N
      · have hj1:1 ≤ j:=Nat.pos_of_ne_zero hj0v
        have hcoeff:A2.coeff j=(Nat.choose N j:K3)*D ^ j:=by
          dsimp [A2]
          rw [Polynomial.coeff_sub, coeff_Qpoly_pow D hD0 N j, hCj, sub_zero]
        rw [hcoeff, val_choose_mul_pow hjle hD0 hDval]
        have hle:=T_le_choose_add (k:=k) hN hj1 hjle hrho hk
          (hmin (min (padicValNat 3 j) (padicValNat 3 N)) (min_le_right _ _))
        have hne:T (padicValNat 3 N) k rho ≠
            (padicValNat 3 (Nat.choose N j):ℝ)+(j:ℝ)*rho:=by
          intro heq
          have:=term_val_eq_T_imp_eq_pow hN hj1 hjle hrho hk hmin huniq heq
          exact hjne this
        have hstrict:=lt_of_le_of_ne hle hne
        exact WithTop.coe_lt_coe.mpr (by simpa [Tk, a] using hstrict)
      · have hcoeff:A2.coeff j=0:=by
          dsimp [A2]
          rw [Polynomial.coeff_sub, coeff_Qpoly_pow D hD0 N j,
            Nat.choose_eq_zero_of_lt (not_le.mp hjle), Nat.cast_zero, zero_mul,
            hCj, sub_zero]
        rw [hcoeff, val_zero]
        exact WithTop.coe_lt_top _
  let P2:K3[X]:=Polynomial.C b⁻¹*A2
  have hP2_coeff:∀ j, P2.coeff j=b⁻¹*A2.coeff j:=by
    intro j
    dsimp [P2]
    rw [Polynomial.coeff_C_mul]
  have hP2_j0_val:val (P2.coeff j0)=0:=by
    rw [hP2_coeff j0, val_mul_gen, hb_inv_val, hA2_j0_val, ← WithTop.coe_add]
    have hzero:-Tk+Tk=0:=by ring
    rw [hzero]
    simp
  have hP2_Ocoef:Ocoef 0 P2:=by
    intro j
    rw [hP2_coeff j, val_mul_gen, hb_inv_val]
    by_cases hj:j=j0
    · subst j
      rw [hA2_j0_val, ← WithTop.coe_add]
      have hzero:-Tk+Tk=0:=by ring
      rw [hzero]
      simp
    · exact le_of_lt (add_neg_pos_of_lt (hA2_gt j hj))
  obtain ⟨m, hm0, hmpos, hmcard⟩:=LC4_count hP2_Ocoef ⟨j0, hP2_j0_val⟩
  have hm_eq:m=j0:=by
    by_contra hne
    have hpos:0 < val (P2.coeff m):=by
      rw [hP2_coeff m, val_mul_gen, hb_inv_val]
      exact add_neg_pos_of_lt (hA2_gt m hne)
    rw [hm0] at hpos
    exact lt_irrefl _ hpos
  subst hm_eq
  have hP2_ne:P2 ≠ 0:=by
    intro h0
    rw [h0, Polynomial.coeff_zero, val_zero] at hP2_j0_val
    exact absurd hP2_j0_val (by simp)
  have hcardpos:0 < (P2.roots.filter (fun x=>0 ≤ val x)).card:=by
    rw [hmcard]
    exact hj0_pos
  obtain ⟨x0, hx0mem⟩:=Multiset.card_pos_iff_exists_mem.mp hcardpos
  have hx0root:P2.eval x0=0:=by
    have hmem:=(Multiset.mem_filter.mp hx0mem).1
    exact (Polynomial.mem_roots hP2_ne).mp hmem
  have hx0nn:0 ≤ val x0:=(Multiset.mem_filter.mp hx0mem).2
  have hA2eval:A2.eval x0=0:=by
    have hev:P2.eval x0=b⁻¹*A2.eval x0:=by
      dsimp [P2]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hev, mul_eq_zero] at hx0root
    exact hx0root.resolve_left (inv_ne_zero hb0)
  have hx1pow:(1+D*x0) ^ N=κ:=by
    have hA:A2.eval x0=(1+D*x0) ^ N-κ:=by
      dsimp [A2]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Qpoly_eval]
    rw [hA] at hA2eval
    exact sub_eq_zero.mp hA2eval
  have hx1_ne:1+D*x0 ≠ 0:=by
    intro h0
    rw [h0, zero_pow (ne_of_gt hNpos)] at hx1pow
    exact hκ0 hx1pow.symm
  have hx1disc:↑rho ≤ val ((1+D*x0)-1):=by
    have heq:(1+D*x0)-1=D*x0:=by ring
    rw [heq, val_mul_gen, hDval]
    have hle:(↑rho:WithTop ℝ) ≤ ↑rho+val x0:=by
      simpa using add_le_add (le_refl (↑rho:WithTop ℝ)) hx0nn
    exact hle
  obtain ⟨β0, hβ0pow⟩:=IsAlgClosed.exists_pow_nat_eq c hNpos
  have hβ0_ne:β0 ≠ 0:=by
    intro h0
    rw [h0, zero_pow (ne_of_gt hNpos)] at hβ0pow
    exact hc hβ0pow.symm
  let x:K3:=y/β0
  have hxpow:x ^ N=κ:=by
    dsimp [x]
    rw [div_pow, hβ0pow]
    have hyroot':y ^ N=c*κ:=by simpa [κ] using hyroot
    rw [hyroot']
    field_simp [hc]
  have hx_ne:x ≠ 0:=by
    intro h0
    rw [h0, zero_pow (ne_of_gt hNpos)] at hxpow
    exact hκ0 hxpow.symm
  let ζ:K3:=x/(1+D*x0)
  have hζpow:ζ ^ N=1:=by
    dsimp [ζ]
    rw [div_pow, hxpow, hx1pow, div_self hκ0]
  let β:K3:=β0*ζ
  have hβN:β ^ N=c:=by
    dsimp [β]
    rw [mul_pow, hζpow, mul_one, hβ0pow]
  have hyβ:y/β=1+D*x0:=by
    dsimp [β, ζ, x]
    field_simp [hβ0_ne, hx_ne, hx1_ne]
  refine ⟨β, hβN, ?_⟩
  rw [hyβ]
  exact hx1disc
private lemma val_ne_top {x:K3} (hx:x ≠ 0):val x ≠ ⊤:=by
  by_cases h0:x=0
  · exact absurd h0 hx
  · rw [val_coe h0]
    exact WithTop.coe_ne_top
private lemma lt_add_of_pos_right' {a b:WithTop ℝ} (ha:a ≠ ⊤) (hb:0 < b) :
    a < a+b:=by
  by_cases hbt:b=⊤
  · rw [hbt]
    simp only [add_top]
    exact lt_top_iff_ne_top.mpr ha
  · obtain ⟨r, hr⟩:=WithTop.ne_top_iff_exists.mp hbt
    rw [← hr] at hb ⊢
    by_cases hat:a=⊤
    · exact absurd hat ha
    · obtain ⟨s, hs⟩:=WithTop.ne_top_iff_exists.mp ha
      rw [← hs] at ⊢
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      have hr0:0 < r:=by simpa using hb
      linarith
private lemma LC10_small {σ:Gal3} (hσ:σ ∈ Rsub) {S:Finset K3}
    (hS:∀ y ∈ S, σ y ∈ S) (hcard:S.card ≤ 3) {y:K3} (hy:y ∈ S) :
    (σ ^ 3) y=y:=by
  by_contra hneq
  change σ (σ (σ y)) ≠ y at hneq
  have hwild:=hσ.1.1
  have hy1:σ y ∈ S:=hS y hy
  have hy2:σ (σ y) ∈ S:=hS (σ y) hy1
  have hy3:σ (σ (σ y)) ∈ S:=hS (σ (σ y)) hy2
  by_cases hσy:σ y=y
  · apply hneq
    simp [hσy]
  · by_cases hσ2:σ (σ y)=y
    · have hδ0:σ y-y ≠ 0:=sub_ne_zero.mpr hσy
      have hσδ:σ (σ y-y)=-(σ y-y):=by
        rw [map_sub, hσ2]
        ring
      have hrat:σ (σ y-y)/(σ y-y)-1=(-2:K3):=by
        rw [hσδ]
        field_simp [hδ0]
        ring
      have:=val_wild_pos hwild hδ0
      rw [hrat, val_neg, val_two] at this
      exact lt_irrefl _ this
    · have hy_ne_σy:y ≠ σ y:=fun h=>hσy h.symm
      have hy_ne_σ2y:y ≠ σ (σ y):=fun h=>hσ2 h.symm
      have hσy_ne_σ2y:σ y ≠ σ (σ y):=by
        intro heq
        have h1:y=σ y:=σ.injective heq
        exact hσy h1.symm
      let T:Finset K3:={y, σ y, σ (σ y)}
      have hTcard:T.card=3:=by
        dsimp [T]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hσy_ne_σ2y]
        · simp [hy_ne_σy, hy_ne_σ2y]
      have hTS:T ⊆ S:=by
        intro z hz
        dsimp [T] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hy
        · exact hy1
        · exact hy2
      have hmemT:σ (σ (σ y)) ∈ T:=by
        by_contra hnot
        have hUsub:insert (σ (σ (σ y))) T ⊆ S:=by
          intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact hy3
          · exact hTS hz
        have hUcard:(insert (σ (σ (σ y))) T).card=4:=by
          rw [Finset.card_insert_of_notMem hnot, hTcard]
        have hle:=Finset.card_le_card hUsub
        omega
      dsimp [T] at hmemT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
      rcases hmemT with h0 | h1 | h2
      · exact hneq h0
      · have:σ (σ y)=y:=σ.injective h1
        exact hσ2 this
      · have h21:σ (σ y)=σ y:=σ.injective h2
        have:σ y=y:=σ.injective h21
        exact hσy this
private lemma LC11_equidistant {σ:Gal3} (hσ:σ ∈ Rsub) {S:Finset K3}
    (hS:∀ y ∈ S, σ y ∈ S) {Λ:WithTop ℝ}
    (heq:∀ a ∈ S, ∀ b ∈ S, a ≠ b → val (a-b)=Λ)
    {y:K3} (hy:y ∈ S):(σ ^ 3) y=y:=by
  by_contra hneq
  change σ (σ (σ y)) ≠ y at hneq
  have hσy_mem:σ y ∈ S:=hS y hy
  have hσ2y_mem:σ (σ y) ∈ S:=hS (σ y) hσy_mem
  have hσ3y_mem:σ (σ (σ y)) ∈ S:=hS (σ (σ y)) hσ2y_mem
  by_cases hfix:σ y=y
  · apply hneq
    simp [hfix]
  let δ:K3:=σ y-y
  have hδ0:δ ≠ 0:=by
    intro h0
    apply hfix
    dsimp [δ] at h0
    exact sub_eq_zero.mp h0
  have hvalδ_ne:val δ ≠ ⊤:=val_ne_top hδ0
  have hvalδ_eq:val δ=Λ:=by
    have hne:y ≠ σ y:=fun h=>hfix h.symm
    have:=heq y hy (σ y) hσy_mem hne
    have hneg:y-σ y=-δ:=by dsimp [δ]; ring
    rw [hneg, val_neg] at this
    exact this
  have hδσ0:σ δ ≠ 0:=by
    intro h0
    exact hδ0 (σ.injective (by rw [h0, map_zero]))
  let a:K3:=σ δ-δ
  have ha_eq:σ δ-δ=δ*(σ δ/δ-1):=by
    field_simp [hδ0]
  have hval_e1:0 < val (σ δ/δ-1):=val_wild_pos hσ.1.1 hδ0
  have hvala_gt:val δ < val a:=by
    dsimp [a]
    rw [ha_eq, val_mul_gen]
    exact lt_add_of_pos_right' hvalδ_ne hval_e1
  have hwild2:=val_wild_pos hσ.1.1 hδσ0
  have hval_σδ:val (σ δ)=val δ:=val_sigma σ δ
  have hvalb_gt:val δ < val (σ (σ δ)-σ δ):=by
    have heq2:σ (σ δ)-σ δ=σ δ*(σ (σ δ)/(σ δ)-1):=by
      field_simp [hδσ0]
    rw [heq2, val_mul_gen]
    have hσδ_ne_top:val (σ δ) ≠ ⊤:=val_ne_top hδσ0
    rw [hval_σδ]
    exact lt_add_of_pos_right' hvalδ_ne (by simpa [hval_σδ] using hwild2)
  have hpos_one:(0:WithTop ℝ) < 1:=by
    rw [← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr zero_lt_one
  have h3d_gt:val δ < val ((3:K3)*δ):=by
    rw [val_mul_gen, val_three, add_comm]
    exact lt_add_of_pos_right' hvalδ_ne hpos_one
  have h2a_gt:val δ < val ((2:K3)*a):=by
    rw [val_mul_gen, val_two, zero_add]
    exact hvala_gt
  have h2ab_gt:val δ < val ((2:K3)*a+(σ (σ δ)-σ δ)):=by
    refine lt_of_lt_of_le (lt_min h2a_gt hvalb_gt) (val_add_ge_min _ _)
  have hsum_eq:σ (σ (σ y))-y=(3:K3)*δ+((2:K3)*a+(σ (σ δ)-σ δ)):=by
    dsimp [a, δ]
    simp only [map_sub]
    ring
  have hsum_gt:val δ < val (σ (σ (σ y))-y):=by
    rw [hsum_eq]
    refine lt_of_lt_of_le (lt_min h3d_gt h2ab_gt) (val_add_ge_min _ _)
  have hne3:y ≠ σ (σ (σ y)):=fun h=>hneq h.symm
  have heq3:=heq y hy (σ (σ (σ y))) hσ3y_mem hne3
  have hneg3:y-σ (σ (σ y))=-(σ (σ (σ y))-y):=by ring
  rw [hneg3, val_neg] at heq3
  rw [hvalδ_eq] at hsum_gt
  rw [heq3] at hsum_gt
  exact lt_irrefl _ hsum_gt
private lemma exists_T_min (a:ℕ) (h:ℝ) :
    ∃ i ≤ a, ∀ j ≤ a, T a i h ≤ T a j h:=by
  obtain ⟨i, hi, hmin⟩:=Finset.exists_min_image (Finset.range (a+1))
    (fun i=>T a i h) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero a))
  refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), ?_⟩
  intro j hj
  exact hmin j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
private lemma hk_mul_pow {i:ℕ} (hi:1 ≤ i):(3:ℝ) ^ i*hk i=3/2:=by
  dsimp [hk]
  have hpow:(3:ℝ) ^ i=(3:ℝ) ^ (i-1)*3:=by
    conv_lhs=>rw [show i=(i-1)+1 by omega]
    rw [pow_succ]
  have hne:(3:ℝ) ^ (i-1) ≠ 0:=pow_ne_zero _ (by norm_num)
  rw [hpow]
  field_simp [hne]
private lemma T_hk_eq (a i:ℕ) (hi:1 ≤ i) :
    T a i (hk i)=(a:ℝ) - (i:ℝ)+3/2:=by
  dsimp [T]
  rw [hk_mul_pow hi]
private lemma hk_eq_three_mul {i:ℕ} (hi:1 ≤ i) :
    hk i=3*hk (i+1):=by
  dsimp [hk]
  have hpow:(3:ℝ) ^ i=(3:ℝ) ^ (i-1)*3:=by
    conv_lhs=>rw [show i=(i-1)+1 by omega]
    rw [pow_succ]
  have hne:(3:ℝ) ^ (i-1) ≠ 0:=pow_ne_zero _ (by norm_num)
  rw [hpow]
  field_simp [hne]
private lemma val_intCast_eq_zero_of_not_dvd_abs {u:ℤ}
    (h:¬ 3 ∣ u.natAbs):val (u:K3)=0:=by
  apply le_antisymm _ (val_intCast_nonneg u)
  by_contra hnot
  have hpos:0 < val (u:K3):=lt_of_not_ge hnot
  obtain ⟨n, rfl | rfl⟩:=u.eq_nat_or_neg
  · have hnnd:¬ 3 ∣ n:=by simpa using h
    have hn:n ≠ 0:=by
      intro h0
      subst n
      exact hnnd (by simp)
    have hcast:((n:ℤ):K3)=(n:K3):=by push_cast; ring
    rw [hcast, val_natCast hn] at hpos
    have hr:(0:ℝ) < padicValNat 3 n:=by simpa using hpos
    have hnat:0 < padicValNat 3 n:=by exact_mod_cast hr
    exact hnnd (dvd_of_one_le_padicValNat hnat)
  · have hnnd:¬ 3 ∣ n:=by simpa using h
    have hn:n ≠ 0:=by
      intro h0
      subst n
      exact hnnd (by simp)
    have hcast:((-(n:ℤ):ℤ):K3)=-(n:K3):=by push_cast; ring
    rw [hcast, val_neg, val_natCast hn] at hpos
    have hr:(0:ℝ) < padicValNat 3 n:=by simpa using hpos
    have hnat:0 < padicValNat 3 n:=by exact_mod_cast hr
    exact hnnd (dvd_of_one_le_padicValNat hnat)
private lemma val_intCast_eq_zero_of_coprime {N:ℕ} (hN:1 ≤ N) {u:ℤ}
    (hk2:2 ≤ padicValNat 3 N) (hcop:Nat.Coprime N u.natAbs) :
    val (u:K3)=0:=by
  have hNne:N ≠ 0:=by omega
  have h9:3 ^ 2 ∣ N :=
    (padicValNat_dvd_iff_le (p:=3) (a:=N) hNne).mpr hk2
  have h3N:3 ∣ N:=dvd_trans (by norm_num:(3:ℕ) ∣ 3 ^ 2) h9
  have hnd:¬ 3 ∣ u.natAbs:=by
    intro hd
    have hg:3 ∣ Nat.gcd N u.natAbs:=Nat.dvd_gcd h3N hd
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
    norm_num at hg
  exact val_intCast_eq_zero_of_not_dvd_abs hnd
private lemma LC12_single {N k:ℕ} (hN:1 ≤ N) (hk_le:k ≤ padicValNat 3 N)
    (hk2:2 ≤ k) {u:ℤ} (hcop:Nat.Coprime N u.natAbs)
    {c β y y':K3} {s rho h:ℝ}
    (hsup:s ≤ (padicValNat 3 N:ℝ) - (k:ℝ)+3/2)
    (hβval:val β=↑s) (hs:0 < s)
    (hyroot:RowEq N u c y) (hyroot':RowEq N u c y')
    (hyval:val y=↑s) (hyval':val y'=↑s)
    (hdisc:↑rho ≤ val (y/β-1))
    (hdisc':↑rho ≤ val (y'/β-1))
    (hrho:0 < rho)
    (hlow_lt:(if k=padicValNat 3 N then (0:ℝ) else hk (k+1)) < rho)
    (hne:y ≠ y') (hw:val (y'/y-1)=↑h) :
    let low:ℝ:=if k=padicValNat 3 N then 0 else hk (k+1)
    let d:ℝ:=hk k
    let e:ℝ:=hk (k-1)
    low < h ∧ h < e ∧
      (h=d ∨ (h ≠ d ∧
        ((h < d ∧ s=(padicValNat 3 N:ℝ) - (k:ℝ)+((3:ℝ) ^ k-1)*h) ∨
         (d < h ∧ s=(padicValNat 3 N:ℝ) - (k:ℝ)+1 +
            ((3:ℝ) ^ (k-1)-1)*h)))) ∧
      (h=d → (padicValNat 3 N:ℝ) - (k:ℝ)+3/2-d ≤ s):=by
  have hNpos:0 < N:=by omega
  have hkpos:0 < k:=by omega
  have hk1:1 ≤ k:=by omega
  have hkm1:1 ≤ k-1:=by omega
  have hkm1_le:k-1 ≤ padicValNat 3 N:=by omega
  have hsT:(0:WithTop ℝ) < ↑s:=by
    rw [← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr hs
  have hrhoT:(0:WithTop ℝ) < ↑rho:=by
    rw [← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr hrho
  have hβ0:β ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hβval
    exact WithTop.coe_ne_top hβval.symm
  have hy0:y ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hyval
    exact WithTop.coe_ne_top hyval.symm
  have hy'0:y' ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hyval'
    exact WithTop.coe_ne_top hyval'.symm
  have hyr:y ^ N=c*(1-y) ^ u:=by simpa [RowEq] using hyroot
  have hyr':y' ^ N=c*(1-y') ^ u:=by simpa [RowEq] using hyroot'
  have hc0:c ≠ 0:=by
    intro hc
    rw [hc, zero_mul] at hyr
    exact hy0 ((pow_eq_zero_iff (ne_of_gt hNpos)).mp hyr)
  have h1y_val:val (1-y)=0:=by
    have hlin:1-y=1+(-y):=by ring
    have hlt:val (1:K3) < val (-y):=by
      rw [val_one, val_neg, hyval, ← WithTop.coe_zero]
      exact WithTop.coe_lt_coe.mpr hs
    have hh:=val_add_eq_of_lt_left (x:=(1:K3)) (y:=-y) hlt
    rw [val_one] at hh
    rw [hlin]
    exact hh
  have h1y'_val:val (1-y')=0:=by
    have hlin:1-y'=1+(-y'):=by ring
    have hlt:val (1:K3) < val (-y'):=by
      rw [val_one, val_neg, hyval', ← WithTop.coe_zero]
      exact WithTop.coe_lt_coe.mpr hs
    have hh:=val_add_eq_of_lt_left (x:=(1:K3)) (y:=-y') hlt
    rw [val_one] at hh
    rw [hlin]
    exact hh
  have h1y_ne:1-y ≠ 0:=by
    intro h0
    rw [h0, val_zero] at h1y_val
    exact absurd h1y_val (by simp)
  have h1y'_ne:1-y' ≠ 0:=by
    intro h0
    rw [h0, val_zero] at h1y'_val
    exact absurd h1y'_val (by simp)
  let low:ℝ:=if k=padicValNat 3 N then 0 else hk (k+1)
  let d:ℝ:=hk k
  let e:ℝ:=hk (k-1)
  have hlow_nonneg:0 ≤ low:=by
    dsimp [low]
    split_ifs with h
    · norm_num
    · exact le_of_lt (hk_pos (i:=k+1) (by omega))
  have hd_pos:0 < d:=by
    dsimp [d]
    exact hk_pos hk1
  have he_eq_three:e=3*d:=by
    dsimp [e, d]
    have h:=hk_eq_three_mul hkm1
    rw [show k-1+1=k by omega] at h
    exact h
  have hde:d < e:=by
    rw [he_eq_three]
    linarith
  have he_le_half:e ≤ 1/2:=by
    dsimp [e]
    have h:=hk_anti (i:=1) (j:=k-1) (by norm_num) (by omega)
    simpa [hk_one] using h
  have hyβ_val:val (y/β)=0:=by
    have hdpos:0 < val (y/β-1):=lt_of_lt_of_le hrhoT hdisc
    have hlin:y/β=1+(y/β-1):=by ring
    have hlt:val (1:K3) < val (y/β-1):=by
      rw [val_one]
      exact hdpos
    have hh:=val_add_eq_of_lt_left (x:=(1:K3)) (y:=y/β-1) hlt
    rw [val_one] at hh
    rw [hlin]
    exact hh
  have hy'β_val:val (y'/β)=0:=by
    have hdpos:0 < val (y'/β-1):=lt_of_lt_of_le hrhoT hdisc'
    have hlin:y'/β=1+(y'/β-1):=by ring
    have hlt:val (1:K3) < val (y'/β-1):=by
      rw [val_one]
      exact hdpos
    have hh:=val_add_eq_of_lt_left (x:=(1:K3)) (y:=y'/β-1) hlt
    rw [val_one] at hh
    rw [hlin]
    exact hh
  have hyβ_ne:y/β ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hyβ_val
    exact absurd hyβ_val (by simp)
  have hr_eq:y'/y-1=((y'/β-1) - (y/β-1))/(y/β):=by
    field_simp [hβ0, hy0]
    ring
  have hval_div:val (y'/y-1) =
      val ((y'/β-1) - (y/β-1)):=by
    rw [hr_eq, div_eq_mul_inv, val_mul_gen]
    have hinv0:val ((y/β)⁻¹)=0:=by
      have hm:=val_mul_gen (y/β) (y/β)⁻¹
      rw [mul_inv_cancel₀ hyβ_ne, val_one, hyβ_val] at hm
      simpa using hm.symm
    rw [hinv0, add_zero]
  have hnum_ge:(↑rho:WithTop ℝ) ≤ val ((y'/β-1) - (y/β-1)) :=
    le_trans (le_min hdisc' hdisc)
      (val_sub_ge_min (y'/β-1) (y/β-1))
  have hle_h_rho:rho ≤ h:=by
    have hv:(↑rho:WithTop ℝ) ≤ ↑h:=by
      rw [← hw, hval_div]
      exact hnum_ge
    exact WithTop.coe_le_coe.mp hv
  have hlow_h:low < h:=lt_of_lt_of_le hlow_lt hle_h_rho
  have hpos:0 < h:=lt_of_le_of_lt hlow_nonneg hlow_h
  let w:K3:=y'/y-1
  have hw0:w ≠ 0:=by
    intro h0
    apply hne
    have hq:y'/y=1:=by
      dsimp [w] at h0
      exact sub_eq_zero.mp h0
    have hm:=congrArg (fun z:K3=>z*y) hq
    field_simp [hy0] at hm
    exact hm.symm
  have hqpow:(y'/y) ^ N=((1-y')/(1-y)) ^ u:=by
    rw [div_pow, hyr', hyr, div_zpow]
    exact mul_div_mul_left _ _ hc0
  let eps:K3:=(y'-y)/(1-y)
  have heps_eq:1-eps=(1-y')/(1-y):=by
    dsimp [eps]
    field_simp [h1y_ne]
    ring
  have hy'my:y'-y=y*w:=by
    dsimp [w]
    field_simp [hy0]
  have hval_num:val (y'-y)=↑(s+h):=by
    rw [hy'my, val_mul_gen, hyval, hw]
    exact (WithTop.coe_add s h).symm
  have h1y_inv_val:val ((1-y)⁻¹)=0:=by
    have h1y0:(1-y) ≠ 0:=h1y_ne
    have hinv0:(1-y)⁻¹ ≠ 0:=inv_ne_zero h1y0
    have hm:=val_mul h1y0 hinv0
    rw [mul_inv_cancel₀ h1y0, val_one, h1y_val, zero_add] at hm
    exact hm.symm
  have hval_eps:val eps=↑(s+h):=by
    dsimp [eps]
    rw [div_eq_mul_inv, val_mul_gen, h1y_inv_val, add_zero]
    exact hval_num
  have heps_pos:0 < val eps:=by
    rw [hval_eps, ← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr (by linarith)
  have hvalu0:val (u:K3)=0 :=
    val_intCast_eq_zero_of_coprime hN (le_trans hk2 hk_le) hcop
  have hD2:val ((y'/y) ^ N-1)=↑(s+h):=by
    have hEqpow:(y'/y) ^ N=(1-eps) ^ u:=by
      rw [hqpow, ← heps_eq]
    rw [hEqpow, val_one_sub_zpow_sub_one_eq_of_val_eq_zero heps_pos hvalu0,
      hval_eps]
  obtain ⟨i0, hi0, hmin0⟩:=exists_T_min (padicValNat 3 N) h
  have hwq:(1+w) ^ N-1=(y'/y) ^ N-1:=by
    congr 1
    dsimp [w]
    ring
  have hvalTge:=val_one_add_pow_sub_one_ge (N:=N) (k:=i0) hN hw0 hw hpos
    hi0 hmin0
  have hTle_s:T (padicValNat 3 N) i0 h-h ≤ s:=by
    have hvalT':(↑(T (padicValNat 3 N) i0 h):WithTop ℝ) ≤ ↑(s+h):=by
      rw [← hD2, ← hwq]
      exact hvalTge
    have hreal:=WithTop.coe_le_coe.mp hvalT'
    linarith
  have hphie_eq:T (padicValNat 3 N) (k-1) e-e =
      (padicValNat 3 N:ℝ) - (k:ℝ)+5/2-e:=by
    have hTeq:=T_hk_eq (padicValNat 3 N) (k-1) hkm1
    dsimp [e] at hTeq ⊢
    rw [hTeq, Nat.cast_sub hk1]
    norm_num
    ring
  have he_min:∀ i, i ≤ padicValNat 3 N →
      T (padicValNat 3 N) (k-1) e ≤ T (padicValNat 3 N) i e:=by
    apply T_min_of_interval (a:=padicValNat 3 N) (k:=k-1) (h:=e)
    · omega
    · intro j hkj hja
      have hk_le_d:hk j ≤ d:=by
        have h:=hk_anti (i:=k) (j:=j) hk1 (by omega)
        simpa [d] using h
      exact lt_of_le_of_lt hk_le_d hde
    · intro j hj1 hjk
      have h:=hk_anti (i:=j) (j:=k-1) hj1 hjk
      simpa [e] using h
  have h_lt_e:h < e:=by
    by_contra hnot
    have hhe:e ≤ h:=le_of_not_gt hnot
    have hpoint:T (padicValNat 3 N) (k-1) e-e ≤
        T (padicValNat 3 N) i0 h-h:=by
      have h1:=he_min i0 hi0
      have h2:T (padicValNat 3 N) i0 e-e ≤
          T (padicValNat 3 N) i0 h-h:=by
        have hpow:(1:ℝ) ≤ (3:ℝ) ^ i0 :=
          one_le_pow₀ (by norm_num:(1:ℝ) ≤ 3)
        have hdiff:(T (padicValNat 3 N) i0 h-h) -
            (T (padicValNat 3 N) i0 e-e) =
            ((3:ℝ) ^ i0-1)*(h-e):=by
          dsimp [T]
          ring
        have hprod:0 ≤ ((3:ℝ) ^ i0-1)*(h-e) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr hhe)
        linarith
      linarith
    have hphie_le:T (padicValNat 3 N) (k-1) e-e ≤ s:=by
      linarith
    have hphie_gt:s < T (padicValNat 3 N) (k-1) e-e:=by
      rw [hphie_eq]
      linarith
    linarith
  have hphi_d:h=d → (padicValNat 3 N:ℝ) - (k:ℝ)+3/2-d ≤ s:=by
    intro hhd
    have hmin_d:∀ i, i ≤ padicValNat 3 N →
        T (padicValNat 3 N) k d ≤ T (padicValNat 3 N) i d:=by
      apply T_min_of_interval (a:=padicValNat 3 N) (k:=k) (h:=d)
      · exact hk_le
      · intro j hkj hja
        have hknext_lt:hk (k+1) < d:=by
          have h3:=hk_eq_three_mul hk1
          have hpos_next:0 < hk (k+1):=hk_pos (i:=k+1) (by omega)
          dsimp [d]
          rw [h3]
          linarith
        exact lt_of_le_of_lt
          (hk_anti (i:=k+1) (j:=j) (by omega) (by omega)) hknext_lt
      · intro j hj1 hjk
        have h:=hk_anti (i:=j) (j:=k) hj1 hjk
        simpa [d] using h
    have hmin_d':∀ i, i ≤ padicValNat 3 N →
        T (padicValNat 3 N) k h ≤ T (padicValNat 3 N) i h:=by
      intro i hi
      rw [hhd]
      exact hmin_d i hi
    have hleT:=val_one_add_pow_sub_one_ge (N:=N) (k:=k) hN hw0 hw hpos
      hk_le hmin_d'
    rw [hhd] at hleT
    have hvalD2:val ((1+w) ^ N-1)=↑(s+d):=by
      rw [hwq, ← hhd]
      exact hD2
    have hreal:T (padicValNat 3 N) k d ≤ s+d:=by
      have hco:(↑(T (padicValNat 3 N) k d):WithTop ℝ) ≤ ↑(s+d):=by
        rw [← hvalD2]
        exact hleT
      exact WithTop.coe_le_coe.mp hco
    have hTeq:=T_hk_eq (padicValNat 3 N) k hk1
    rw [hTeq] at hreal
    linarith
  refine ⟨hlow_h, h_lt_e, ?_, hphi_d⟩
  rcases lt_trichotomy h d with hlt | heq | hgt
  · right
    refine ⟨ne_of_lt hlt, Or.inl ⟨hlt, ?_⟩⟩
    have huniq_k:∀ i, i ≤ padicValNat 3 N → i ≠ k →
        T (padicValNat 3 N) k h < T (padicValNat 3 N) i h:=by
      apply T_min_strict_of_interval (a:=padicValNat 3 N) (k:=k) (h:=h)
      · exact hk_le
      · intro j hkj hja
        have hka:k ≠ padicValNat 3 N:=by
          intro hka
          omega
        have hlow_eq:low=hk (k+1):=by
          dsimp [low]
          rw [if_neg hka]
        have hk_le:hk j ≤ hk (k+1) :=
          hk_anti (i:=k+1) (j:=j) (by omega) (by omega)
        have hltlow:hk (k+1) < h:=by
          rw [← hlow_eq]
          exact hlow_h
        exact lt_of_le_of_lt hk_le hltlow
      · intro j hj1 hjk
        have h:=hk_anti (i:=j) (j:=k) hj1 hjk
        exact lt_of_lt_of_le hlt (by simpa [d] using h)
    have hmin_k:∀ i, i ≤ padicValNat 3 N →
        T (padicValNat 3 N) k h ≤ T (padicValNat 3 N) i h:=by
      intro i hi
      by_cases hik:i=k
      · subst hik
        exact le_rfl
      · exact le_of_lt (huniq_k i hi hik)
    have heqT:=val_one_add_pow_sub_one_eq (N:=N) (k:=k) hN hw0 hw hpos
      hk_le hmin_k huniq_k
    have hD2':val ((1+w) ^ N-1)=↑(s+h):=by
      rw [hwq]
      exact hD2
    have hTeq:T (padicValNat 3 N) k h=s+h :=
      WithTop.coe_inj.mp (heqT.symm.trans hD2')
    dsimp [T] at hTeq
    nlinarith [hTeq]
  · exact Or.inl heq
  · right
    refine ⟨ne_of_gt hgt, Or.inr ⟨hgt, ?_⟩⟩
    have huniq_prev:∀ i, i ≤ padicValNat 3 N → i ≠ k-1 →
        T (padicValNat 3 N) (k-1) h < T (padicValNat 3 N) i h:=by
      apply T_min_strict_of_interval (a:=padicValNat 3 N) (k:=k-1) (h:=h)
      · omega
      · intro j hkj hja
        have hk_le:hk j ≤ d:=by
          have h:=hk_anti (i:=k) (j:=j) hk1 (by omega)
          simpa [d] using h
        exact lt_of_le_of_lt hk_le hgt
      · intro j hj1 hjk
        have h:=hk_anti (i:=j) (j:=k-1) hj1 hjk
        have hle:e ≤ hk j:=by simpa [e] using h
        exact lt_of_lt_of_le h_lt_e hle
    have hmin_prev:∀ i, i ≤ padicValNat 3 N →
        T (padicValNat 3 N) (k-1) h ≤ T (padicValNat 3 N) i h:=by
      intro i hi
      by_cases hik:i=k-1
      · subst hik
        exact le_rfl
      · exact le_of_lt (huniq_prev i hi hik)
    have heqT:=val_one_add_pow_sub_one_eq (N:=N) (k:=k-1) hN hw0 hw hpos
      hkm1_le hmin_prev huniq_prev
    have hD2':val ((1+w) ^ N-1)=↑(s+h):=by
      rw [hwq]
      exact hD2
    have hTeq:T (padicValNat 3 N) (k-1) h=s+h :=
      WithTop.coe_inj.mp (heqT.symm.trans hD2')
    dsimp [T] at hTeq
    rw [Nat.cast_sub hk1] at hTeq
    linear_combination -hTeq
private lemma val_lt_add_of_both {Λ:WithTop ℝ} {x y:K3}
    (hx:Λ < val x) (hy:Λ < val y):Λ < val (x+y) :=
  lt_of_lt_of_le (lt_min hx hy) (val_add_ge_min x y)
private lemma val_mul_sub_one_gt {Λ:WithTop ℝ} (hΛ:0 < Λ) {a b:K3}
    (ha:Λ < val (a-1)) (hb:Λ < val (b-1)):Λ < val (a*b-1):=by
  have hva:val a=0:=by
    have hpos:0 < val (a-1):=lt_of_lt_of_le hΛ (le_of_lt ha)
    have hlin:a=1+(a-1):=by ring
    rw [hlin, val_add_eq_of_lt_left (by rw [val_one]; exact hpos), val_one]
  have hvb:val b=0:=by
    have hpos:0 < val (b-1):=lt_of_lt_of_le hΛ (le_of_lt hb)
    have hlin:b=1+(b-1):=by ring
    rw [hlin, val_add_eq_of_lt_left (by rw [val_one]; exact hpos), val_one]
  have hmain:Λ < val ((a-1)*b):=by
    rw [val_mul_gen, hvb, add_zero]
    exact ha
  have heq:a*b-1=(a-1)*b+(b-1):=by ring
  rw [heq]
  exact val_lt_add_of_both hmain hb
private lemma row_div_pow {N:ℕ} {u:ℤ} {c y y':K3} (hc:c ≠ 0)
    (hyr:RowEq N u c y) (hyr':RowEq N u c y') :
    (y'/y) ^ N=((1-y')/(1-y)) ^ u:=by
  dsimp [RowEq] at hyr hyr'
  rw [div_pow, hyr', hyr, div_zpow]
  exact mul_div_mul_left _ _ hc
private lemma LC13_c2 {N:ℕ} {u:ℤ} {c y y':K3} {s h:ℝ}
    (hc:c ≠ 0) (hy0:y ≠ 0) (h1y:1-y ≠ 0)
    (hyr:RowEq N u c y) (hyr':RowEq N u c y')
    (hs:0 < s) (hh:0 < h)
    (hyval:val y=↑s) (h1y_val:val (1-y)=0)
    (hvalu0:val (u:K3)=0)
    (hw:val (y'/y-1)=↑h) :
    ↑(2*(s+h)) ≤ val ((y'/y) ^ N-1 +
      ((u:K3)*y/(1-y))*(y'/y-1)):=by
  let x:K3:=y'/y
  let eps:K3:=(y'-y)/(1-y)
  let lam:K3:=(u:K3)*y/(1-y)
  have h1y_inv_val:val ((1-y)⁻¹)=0:=by
    have hm:=val_mul h1y (inv_ne_zero h1y)
    rw [mul_inv_cancel₀ h1y, val_one, h1y_val, zero_add] at hm
    exact hm.symm
  have hval_eps:val eps=↑(s+h):=by
    have heq:eps=y*(1-y)⁻¹*(y'/y-1):=by
      dsimp [eps]
      field_simp [hy0]
    rw [heq, val_mul_gen, val_mul_gen, hyval, h1y_inv_val, add_zero, hw]
    exact (WithTop.coe_add s h).symm
  have heps_pos:0 < val eps:=by
    rw [hval_eps, ← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr (by linarith)
  have hxpow:x ^ N=(1-eps) ^ u:=by
    have hdiv:=row_div_pow hc hyr hyr'
    have heps_eq:1-eps=(1-y')/(1-y):=by
      dsimp [eps]
      field_simp [h1y]
      ring
    rw [heps_eq]
    exact hdiv
  have hlam_eps:lam*(x-1)=(u:K3)*eps:=by
    dsimp [lam, eps, x]
    field_simp [hy0, h1y]
  have hC2:=val_one_sub_zpow_add_ge heps_pos u
  have htarget:(1-eps) ^ u-1+(u:K3)*eps =
      x ^ N-1+lam*(x-1):=by
    rw [hxpow, hlam_eps]
  rw [htarget, hval_eps] at hC2
  rw [← WithTop.coe_add] at hC2
  have htwo:s+h+(s+h)=2*(s+h):=by ring
  rw [htwo] at hC2
  simpa [x, lam] using hC2
private lemma val_mul_ge_sum {x y:K3} {a b:WithTop ℝ}
    (hx:a ≤ val x) (hy:b ≤ val y):a+b ≤ val (x*y):=by
  rw [val_mul_gen]
  exact add_le_add hx hy
private lemma LC13_core {N:ℕ} (hN:1 ≤ N) {q q2 lam E E2:K3}
    {s d b h:ℝ} (hs:0 < s) (hd:0 < d) (hdb:d < b)
    (hble:b ≤ 3*d/2) (hhge:d ≤ h) (hhle:h ≤ b)
    (hqval:val (q-1)=↑h) (hlam:val lam=↑s)
    (hq2ge:(↑d:WithTop ℝ) ≤ val (q2-1))
    (hE_def:q ^ N=1-lam*(q-1)+E)
    (hE2_def:q2 ^ N=1-lam*(q2-1)+E2)
    (hE_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val E)
    (hE2_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val E2) :
    (↑(s+b):WithTop ℝ) <
      val ((q2/q ^ 2) ^ N-1+lam*q ^ 2*((q2/q ^ 2)-1)):=by
  have hhpos:0 < h:=lt_of_lt_of_le hd hhge
  have hb_lt_two_d:b < 2*d:=by linarith [hble, hd]
  have hq_val0:val q=0:=by
    have hposw:0 < val (q-1):=by rw [hqval]; exact WithTop.coe_lt_coe.mpr hhpos
    have hlin:q=1+(q-1):=by ring
    rw [hlin, val_add_eq_of_lt_left (by rw [val_one]; exact hposw), val_one]
  have hq_ne:q ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hq_val0
    exact absurd hq_val0 (by simp)
  have hq2_val0:val q2=0:=by
    have hdpos:(0:WithTop ℝ) < ↑d:=by
      rw [← WithTop.coe_zero]
      exact WithTop.coe_lt_coe.mpr hd
    have hpos2:0 < val (q2-1):=lt_of_lt_of_le hdpos hq2ge
    have hlin:q2=1+(q2-1):=by ring
    rw [hlin, val_add_eq_of_lt_left (by rw [val_one]; exact hpos2), val_one]
  have hq2_ne:q2 ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hq2_val0
    exact absurd hq2_val0 (by simp)
  let w:K3:=q-1
  let qm1:K3:=q2-1
  let QN:K3:=q ^ N
  let ν:K3:=lam*w-E
  have hQN_eq:QN=1-ν:=by
    dsimp [QN, ν, w]
    rw [hE_def]
    ring
  have hlamw_val:val (lam*w)=↑(s+h):=by
    rw [val_mul_gen, hlam, hqval]
    exact (WithTop.coe_add s h).symm
  have hE_gt_lamw:val (lam*w) < val E:=by
    rw [hlamw_val]
    have hlt:s+h < 2*(s+d):=by linarith [hhle, hb_lt_two_d, hs]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hE_ge
  have hν_val:val ν=↑(s+h):=by
    dsimp [ν]
    rw [val_sub_eq_of_lt hE_gt_lamw, hlamw_val]
    rw [← WithTop.coe_add]
  have hν_ge_d:(↑(s+d):WithTop ℝ) ≤ val ν:=by
    rw [hν_val, WithTop.coe_le_coe]
    linarith [hhge]
  have hQN_val0:val QN=0:=by
    dsimp [QN]
    rw [val_pow_gen, hq_val0]
    simp
  have hQN_ne:QN ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hQN_val0
    exact absurd hQN_val0 (by simp)
  let x1ν:K3:=1-ν
  have hx1ν_val0:val x1ν=0:=by
    have hνpos:0 < val ν:=lt_of_lt_of_le (by
      rw [← WithTop.coe_zero]
      exact WithTop.coe_lt_coe.mpr (by linarith [hs, hd])) hν_ge_d
    have hlin:x1ν=1+(-ν):=by dsimp [x1ν]; ring
    rw [hlin, val_add_eq_of_lt_left (by rw [val_one, val_neg]; exact hνpos), val_one]
  have hx1ν_ne:x1ν ≠ 0:=by
    intro h0
    rw [h0, val_zero] at hx1ν_val0
    exact absurd hx1ν_val0 (by simp)
  have hx1ν_inv_val:val (x1ν ^ 2)⁻¹=0:=by
    have hp2_val:val (x1ν ^ 2)=0:=by
      rw [val_pow_gen, hx1ν_val0]
      simp
    have hp2_ne:x1ν ^ 2 ≠ 0:=pow_ne_zero 2 hx1ν_ne
    have hm:=val_mul hp2_ne (inv_ne_zero hp2_ne)
    rw [mul_inv_cancel₀ hp2_ne, val_one, hp2_val, zero_add] at hm
    exact hm.symm
  let δ:K3:=(x1ν ^ 2)⁻¹ - (1+2*ν)
  have h1ν_ne:(1:K3)-ν ≠ 0:=by simpa [x1ν] using hx1ν_ne
  have hδ_val_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val δ:=by
    have hδ_eq:δ=ν ^ 2*(3-2*ν)*(x1ν ^ 2)⁻¹:=by
      dsimp [δ, x1ν]
      field_simp [h1ν_ne]
      ring
    rw [hδ_eq]
    have hν2_val:val (ν ^ 2)=↑(2*(s+h)):=by
      rw [val_pow_gen, hν_val, ← WithTop.coe_nsmul]
      congr 1
      simp [nsmul_eq_mul]
      ring
    have h32_val_nonneg:(0:WithTop ℝ) ≤ val (3-2*ν):=by
      have h3_val:val (3:K3)=1:=val_three
      have h2ν_pos:0 < val (2*ν):=by
        rw [val_mul_gen, val_two, zero_add]
        exact lt_of_lt_of_le (by
          rw [← WithTop.coe_zero]
          exact WithTop.coe_lt_coe.mpr (by linarith [hs, hd])) hν_ge_d
      have hlin:3-2*ν=3+(-(2*ν)):=by ring
      have hsum:=val_add_ge_min (3:K3) (-(2*ν))
      rw [val_neg] at hsum
      have hmin:(0:WithTop ℝ) < min (val (3:K3)) (val (2*ν)):=by
        rw [h3_val]
        exact lt_min (by norm_num) h2ν_pos
      rw [hlin]
      exact le_trans (le_of_lt hmin) hsum
    have h12_val:val (ν ^ 2*(3-2*ν)) ≥ ↑(2*(s+d)):=by
      have hν2_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val (ν ^ 2):=by
        rw [hν2_val, WithTop.coe_le_coe]
        linarith [hhge]
      calc (↑(2*(s+d)):WithTop ℝ) ≤ val (ν ^ 2):=hν2_ge
        _=val (ν ^ 2)+0:=(add_zero _).symm
        _ ≤ val (ν ^ 2)+val (3-2*ν):=by
            exact add_le_add_right h32_val_nonneg _
        _=val (ν ^ 2*(3-2*ν)):=(val_mul_gen _ _).symm
    calc (↑(2*(s+d)):WithTop ℝ) ≤ val (ν ^ 2*(3-2*ν)):=h12_val
      _=val (ν ^ 2*(3-2*ν))+0:=(add_zero _).symm
      _ ≤ val (ν ^ 2*(3-2*ν))+val (x1ν ^ 2)⁻¹:=by
          exact add_le_add_right (le_of_eq hx1ν_inv_val.symm) _
      _=val (ν ^ 2*(3-2*ν)*(x1ν ^ 2)⁻¹):=(val_mul_gen _ _).symm
  have hQinv1:(QN ^ 2)⁻¹=1+2*ν+δ:=by
    rw [hQN_eq]
    dsimp [δ, x1ν]
    ring
  let Eps:K3:=δ-2*E
  have hQinv2:(QN ^ 2)⁻¹=1+2*lam*w+Eps:=by
    rw [hQinv1]
    dsimp [Eps, ν]
    ring
  have h2E_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val (2*E):=by
    rw [val_mul_gen, val_two, zero_add]
    exact hE_ge
  have hEps_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val Eps:=by
    dsimp [Eps]
    exact le_trans (le_min hδ_val_ge h2E_ge) (val_sub_ge_min _ _)
  have hepow:(q2/q ^ 2) ^ N=q2 ^ N*(QN ^ 2)⁻¹:=by
    dsimp [QN]
    rw [div_pow, div_eq_mul_inv, show (q ^ 2) ^ N=(q ^ N) ^ 2 by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
  let E3:K3:=Eps+(-(2*lam ^ 2*qm1*w))+(-(lam*qm1*Eps)) +
    E2*(1+2*lam*w+Eps)
  have hlam2_val:val (lam ^ 2)=↑(2*s):=by
    rw [val_pow_gen, hlam, ← WithTop.coe_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  have hval_w:val w=↑h:=by dsimp [w]; exact hqval
  have hval_qm1:(↑d:WithTop ℝ) ≤ val qm1:=by dsimp [qm1]; exact hq2ge
  have hT2_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val (2*lam ^ 2*qm1*w):=by
    have hprod1:((↑(2*s):WithTop ℝ)+↑d) ≤ val (lam ^ 2*qm1) :=
      val_mul_ge_sum (le_of_eq hlam2_val.symm) hval_qm1
    have hprod2:(((↑(2*s):WithTop ℝ)+↑d)+↑h) ≤
        val (lam ^ 2*qm1*w) :=
      val_mul_ge_sum hprod1 (le_of_eq hval_w.symm)
    have hcoele:(↑(2*(s+d)):WithTop ℝ) ≤
        ((↑(2*s):WithTop ℝ)+↑d)+↑h:=by
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith [hhge]
    have ht2rewrite:(2:K3)*lam ^ 2*qm1*w =
        (2:K3)*(lam ^ 2*qm1*w):=by ring
    rw [ht2rewrite, val_mul_gen, val_two, zero_add]
    exact le_trans hcoele hprod2
  have hT3_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val (lam*qm1*Eps):=by
    have hprod1:((↑s:WithTop ℝ)+↑d) ≤ val (lam*qm1) :=
      val_mul_ge_sum (le_of_eq hlam.symm) hval_qm1
    have hprod2:(((↑s:WithTop ℝ)+↑d)+↑(2*(s+d))) ≤
        val (lam*qm1*Eps) :=
      val_mul_ge_sum hprod1 hEps_ge
    have hcoele:(↑(2*(s+d)):WithTop ℝ) ≤
        ((↑s:WithTop ℝ)+↑d)+↑(2*(s+d)):=by
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith [hs, hd]
    exact le_trans hcoele hprod2
  have hT4_ge:(↑(2*(s+d)):WithTop ℝ) ≤
      val (E2*(1+2*lam*w+Eps)):=by
    have h2lamw_val:val ((2:K3)*lam*w)=↑(s+h):=by
      rw [show (2:K3)*lam*w=(2:K3)*(lam*w) by ring,
        val_mul_gen, val_two, zero_add, hlamw_val]
    have h2lamw_pos:0 < val ((2:K3)*lam*w):=by
      rw [h2lamw_val]
      exact WithTop.coe_lt_coe.mpr (by linarith [hs, hhpos])
    have hEps_pos:0 < val Eps :=
      lt_of_lt_of_le (by
        rw [← WithTop.coe_zero]
        exact WithTop.coe_lt_coe.mpr (by linarith [hs, hd])) hEps_ge
    have hsum_pos:0 < val ((2:K3)*lam*w+Eps) :=
      lt_of_lt_of_le (lt_min h2lamw_pos hEps_pos)
        (val_add_ge_min _ _)
    have hst0:val (1+((2:K3)*lam*w+Eps))=0:=by
      have hlt:val (1:K3) < val ((2:K3)*lam*w+Eps):=by
        rw [val_one]
        exact hsum_pos
      rw [val_add_eq_of_lt_left hlt, val_one]
    have hst_eq:(1+2*lam*w+Eps) =
        1+((2:K3)*lam*w+Eps):=by ring
    rw [hst_eq, val_mul_gen, hst0, add_zero]
    exact hE2_ge
  have hE3_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val E3:=by
    dsimp [E3]
    have hpart1:(↑(2*(s+d)):WithTop ℝ) ≤
        val (Eps+(-(2*lam ^ 2*qm1*w))):=by
      refine le_trans (le_min hEps_ge ?_) (val_add_ge_min _ _)
      rw [val_neg]
      exact hT2_ge
    have hpart2:(↑(2*(s+d)):WithTop ℝ) ≤
        val (Eps+(-(2*lam ^ 2*qm1*w))+(-(lam*qm1*Eps))):=by
      refine le_trans (le_min hpart1 ?_) (val_add_ge_min _ _)
      rw [val_neg]
      exact hT3_ge
    refine le_trans (le_min hpart2 hT4_ge) (val_add_ge_min _ _)
  have heN_expr:(q2/q ^ 2) ^ N=1-lam*qm1+2*lam*w+E3:=by
    rw [hepow, hE2_def, hQinv2]
    dsimp only [E3, qm1]
    ring
  have hq2e:q ^ 2*((q2/q ^ 2)-1)=qm1-2*w-w ^ 2:=by
    dsimp [qm1, w]
    field_simp [hq_ne]
    ring
  have hq2e':lam*q ^ 2*((q2/q ^ 2)-1) =
      lam*qm1-2*lam*w-lam*w ^ 2:=by
    rw [show lam*q ^ 2*((q2/q ^ 2)-1) =
        lam*(q ^ 2*((q2/q ^ 2)-1)) by ring, hq2e]
    ring
  have hE4_eq:(q2/q ^ 2) ^ N-1+lam*q ^ 2*((q2/q ^ 2)-1) =
      E3-lam*w ^ 2:=by
    rw [heN_expr, hq2e']
    ring
  have hE3_gt:(↑(s+b):WithTop ℝ) < val E3:=by
    have hltco:(↑(s+b):WithTop ℝ) < ↑(2*(s+d)):=by
      rw [WithTop.coe_lt_coe]
      linarith [hs, hb_lt_two_d]
    exact lt_of_lt_of_le hltco hE3_ge
  have hw2_val:val (w ^ 2)=↑(2*h):=by
    rw [val_pow_gen, hval_w, ← WithTop.coe_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  have hlamw2_val:val (lam*w ^ 2)=↑(s+2*h):=by
    rw [val_mul_gen, hlam, hw2_val]
    exact (WithTop.coe_add s (2*h)).symm
  have hlamw2_gt:(↑(s+b):WithTop ℝ) < val (lam*w ^ 2):=by
    rw [hlamw2_val, WithTop.coe_lt_coe]
    nlinarith [hs, hhge, hb_lt_two_d]
  rw [hE4_eq, sub_eq_add_neg]
  refine lt_of_lt_of_le (lt_min hE3_gt ?_) (val_add_ge_min _ _)
  rw [val_neg]
  exact hlamw2_gt
private lemma val_alg_Q3 (q:ℚ_[3]) (hq:q ≠ 0) :
    val (algebraMap ℚ_[3] K3 q)=↑((Padic.valuation q:ℤ):ℝ):=by
  rw [val_of_Q3 q hq]
  congr 1
  rw [Padic.norm_eq_zpow_neg_valuation hq, Real.log_zpow, Int.cast_neg]
  have hL:Real.log 3 ≠ 0:=ne_of_gt log_three_pos
  field_simp [hL]
  ring
private lemma val_eq_of_pow {x:K3} (hx:x ≠ 0) {n:ℕ} (hn:0 < n) {r:ℝ}
    (h:val (x ^ n)=↑((n:ℝ)*r)):val x=↑r:=by
  obtain ⟨v, hv⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hx)
  rw [val_pow_gen] at h
  rw [← hv] at h ⊢
  rw [← WithTop.coe_nsmul] at h
  have h':(n:ℝ)*v=(n:ℝ)*r:=by
    simpa [nsmul_eq_mul] using WithTop.coe_inj.mp h
  have hnR:(n:ℝ) ≠ 0:=by exact_mod_cast ne_of_gt hn
  rw [WithTop.coe_inj, mul_left_cancel₀ hnR h']
private lemma sigma_cube_eq_of_eq {σ:Gal3} {x:K3} (h:σ x=x) :
    (σ ^ 3) x=x:=by
  rw [pow_succ, pow_succ, pow_one]
  change σ (σ (σ x))=x
  rw [h, h, h]
private lemma cube_sub_one_gt {x:K3} {d b:ℝ} (hd:0 < d) (hd6:d ≤ 1/6)
    (hble:b ≤ 3*d/2) (hval:(↑d:WithTop ℝ) ≤ val (x-1)) :
    (↑b:WithTop ℝ) < val (x ^ 3-1):=by
  by_cases hw0:x-1=0
  · have hx:x=1:=sub_eq_zero.mp hw0
    rw [hx, one_pow, sub_self, val_zero]
    exact WithTop.coe_lt_top b
  · obtain ⟨v, hv⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hw0)
    have hv':(↑v:WithTop ℝ)=val (x-1):=hv
    have hvg:d ≤ v:=by
      rw [← hv'] at hval
      exact WithTop.coe_le_coe.mp hval
    have hb1:b < 1+v:=by linarith
    have hb3:b < 3*v:=by nlinarith
    have h1:(↑b:WithTop ℝ) < val ((3:K3)*(x-1)):=by
      rw [val_mul_gen, val_three, ← hv', ← WithTop.coe_one, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr hb1
    have h2:(↑b:WithTop ℝ) < val ((3:K3)*(x-1) ^ 2):=by
      rw [val_mul_gen, val_three, val_pow_gen, ← hv', ← WithTop.coe_nsmul,
        ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_lt_coe]
      simp [nsmul_eq_mul]
      nlinarith
    have h3:(↑b:WithTop ℝ) < val ((x-1) ^ 3):=by
      rw [val_pow_gen, ← hv', ← WithTop.coe_nsmul, WithTop.coe_lt_coe]
      simp [nsmul_eq_mul]
      exact hb3
    have hce:x ^ 3-1=(3:K3)*(x-1)+(3:K3)*(x-1) ^ 2 +
        (x-1) ^ 3:=by ring
    rw [hce]
    exact val_lt_add_of_both (val_lt_add_of_both h1 h2) h3
private lemma val_one_sub_eq_zero' {x:K3} {s:ℝ} (h:val x=↑s) (hs:0 < s) :
    val (1-x)=0:=by
  have hlt:val (1:K3) < val (-x):=by
    rw [val_one, val_neg, h, ← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr hs
  have hlin:1-x=1+(-x):=by ring
  rw [hlin, val_add_eq_of_lt_left hlt, val_one]
private lemma LC13_case {σ:Gal3} (hσ:σ ∈ Rsub) {N k:ℕ} (hN:1 ≤ N)
    (hk_le:k ≤ padicValNat 3 N) (hk2:2 ≤ k) {u:ℤ}
    (hcop:Nat.Coprime N u.natAbs) {c:K3} (hc:c ≠ 0) {S:Finset K3}
    {s d b:ℝ} (hs:0 < s) (hd:d=hk k) (hdpos:0 < d)
    (hdb:d < b) (hble:b ≤ 3*d/2)
    (hbphi:s=(padicValNat 3 N:ℝ) - (k:ℝ)+1 +
      ((3:ℝ) ^ (k-1)-1)*b)
    (hdist:∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      val (y/x-1)=↑d ∨ val (y/x-1)=↑b)
    (hrowS:∀ x ∈ S, RowEq N u c x)
    (hvalS:∀ x ∈ S, val x=↑s)
    (hclosed:∀ x ∈ S, σ x ∈ S) {y:K3} (hy:y ∈ S) :
    (σ ^ 3) y=y:=by
  have ha2:2 ≤ padicValNat 3 N:=le_trans hk2 hk_le
  have hvalu0:val (u:K3)=0:=val_intCast_eq_zero_of_coprime hN ha2 hcop
  have hx0_of:∀ x ∈ S, x ≠ 0:=by
    intro x hx h0
    have hv:=hvalS x hx
    rw [h0, val_zero] at hv
    exact WithTop.coe_ne_top hv.symm
  have h1x_val:∀ x ∈ S, val (1-x)=0:=fun x hx =>
    val_one_sub_eq_zero' (hvalS x hx) hs
  have h1x0:∀ x ∈ S, 1-x ≠ 0:=by
    intro x hx h0
    have hv:=h1x_val x hx
    rw [h0, val_zero] at hv
    exact absurd hv (by simp)
  let y1:K3:=σ y
  let y2:K3:=σ y1
  have hy1:y1 ∈ S:=hclosed y hy
  have hy2:y2 ∈ S:=hclosed y1 hy1
  by_cases hfix:σ y=y
  · exact sigma_cube_eq_of_eq hfix
  have hne1:y1 ≠ y:=by simpa [y1] using hfix
  have hy0:=hx0_of y hy
  have hy10:=hx0_of y1 hy1
  have hy20:=hx0_of y2 hy2
  let q:K3:=y1/y
  let q2:K3:=y2/y
  have hq0:q ≠ 0:=by dsimp [q]; exact div_ne_zero hy10 hy0
  have hq1:q ≠ 1:=by
    intro h
    apply hne1
    dsimp [q] at h
    have:=congrArg (fun z:K3=>z*y) h
    field_simp [hy0] at this
    exact this
  have hq2_0:q2 ≠ 0:=by dsimp [q2]; exact div_ne_zero hy20 hy0
  have hq_val0:val q=0:=by
    rw [show q=y1*y⁻¹ by dsimp [q]; rw [div_eq_mul_inv],
      val_mul_gen, hvalS y1 hy1, val_inv_eq_of_val_eq hy0 (hvalS y hy)]
    simp
  have hq2_val0:val q2=0:=by
    rw [show q2=y2*y⁻¹ by dsimp [q2]; rw [div_eq_mul_inv],
      val_mul_gen, hvalS y2 hy2, val_inv_eq_of_val_eq hy0 (hvalS y hy)]
    simp
  have hq2_ge:(↑d:WithTop ℝ) ≤ val (q2-1):=by
    by_cases hy2eq:y2=y
    · have hq2eq:q2=1:=by dsimp [q2]; rw [hy2eq, div_self hy0]
      rw [hq2eq, sub_self, val_zero]
      exact le_top
    · have hd2:=hdist y hy y2 hy2 (fun h=>hy2eq h.symm)
      change (↑d:WithTop ℝ) ≤ val (y2/y-1)
      rcases hd2 with h | h
      · rw [h]
      · rw [h]
        exact WithTop.coe_le_coe.mpr (le_of_lt hdb)
  obtain ⟨h, hh_eq⟩:=WithTop.ne_top_iff_exists.mp
    (val_ne_top (sub_ne_zero.mpr hq1))
  have hhval:val (q-1)=↑h:=hh_eq.symm
  have hq_d:=hdist y hy y1 hy1 (fun h0=>hne1 h0.symm)
  have hh_or:h=d ∨ h=b:=by
    rcases hq_d with hv | hv
    · left; exact WithTop.coe_inj.mp (hhval.symm.trans hv)
    · right; exact WithTop.coe_inj.mp (hhval.symm.trans hv)
  have hge:d ≤ h:=by rcases hh_or with rfl | rfl <;> linarith
  have hle:h ≤ b:=by rcases hh_or with rfl | rfl <;> linarith
  let lam:K3:=(u:K3)*y/(1-y)
  have hlam:val lam=↑s:=by
    dsimp [lam]
    rw [div_eq_mul_inv, val_mul_gen, val_mul_gen, hvalu0, hvalS y hy,
      val_inv_eq_of_val_eq (h1x0 y hy) (h1x_val y hy)]
    simp
  let E:K3:=q ^ N-1+lam*(q-1)
  have hE_def:q ^ N=1-lam*(q-1)+E:=by dsimp [E]; ring
  have hE_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val E:=by
    have hc2:=LC13_c2 hc hy0 (h1x0 y hy) (hrowS y hy) (hrowS y1 hy1) hs
      (by linarith) (hvalS y hy) (h1x_val y hy) hvalu0
      (by simpa [q] using hhval)
    have hEq:(y1/y) ^ N-1+((u:K3)*y/(1-y))*(y1/y-1) =
        E:=by dsimp [E, q, lam]
    rw [hEq] at hc2
    exact le_trans (WithTop.coe_le_coe.mpr (by nlinarith)) hc2
  let E2:K3:=q2 ^ N-1+lam*(q2-1)
  have hE2_def:q2 ^ N=1-lam*(q2-1)+E2:=by dsimp [E2]; ring
  have hE2_ge:(↑(2*(s+d)):WithTop ℝ) ≤ val E2:=by
    by_cases hy2eq:y2=y
    · have hq2eq:q2=1:=by dsimp [q2]; rw [hy2eq, div_self hy0]
      have hE20:E2=0:=by dsimp [E2]; rw [hq2eq]; simp
      rw [hE20, val_zero]
      exact le_top
    · have hq2ne:q2 ≠ 1:=by
        intro h
        apply hy2eq
        dsimp [q2] at h
        have:=congrArg (fun z:K3=>z*y) h
        field_simp [hy0] at this
        exact this
      obtain ⟨h2, hh2_eq⟩:=WithTop.ne_top_iff_exists.mp
        (val_ne_top (sub_ne_zero.mpr hq2ne))
      have hh2val:val (q2-1)=↑h2:=hh2_eq.symm
      have hq2d:=hdist y hy y2 hy2 (fun h=>hy2eq h.symm)
      have hh2_or:h2=d ∨ h2=b:=by
        change val (y2/y-1)=↑d ∨ val (y2/y-1)=↑b at hq2d
        rcases hq2d with hv | hv
        · left; exact WithTop.coe_inj.mp (hh2val.symm.trans hv)
        · right; exact WithTop.coe_inj.mp (hh2val.symm.trans hv)
      have h2ge:d ≤ h2:=by rcases hh2_or with rfl | rfl <;> linarith
      have hc2:=LC13_c2 hc hy0 (h1x0 y hy) (hrowS y hy) (hrowS y2 hy2) hs
        (by linarith) (hvalS y hy) (h1x_val y hy) hvalu0
        (by simpa [q2] using hh2val)
      have hEq:(y2/y) ^ N-1+((u:K3)*y/(1-y))*(y2/y-1) =
          E2:=by dsimp [E2, q2, lam]
      rw [hEq] at hc2
      exact le_trans (WithTop.coe_le_coe.mpr (by nlinarith)) hc2
  have hcore:=LC13_core hN hs hdpos hdb hble hge hle hhval hlam hq2_ge
    hE_def hE2_def hE_ge hE2_ge
  let e:K3:=σ q/q
  have hσq:σ q=y2/y1:=by
    dsimp [q, y1, y2]
    rw [map_div₀]
  have hq2e:q2=e*q ^ 2:=by
    dsimp [e, q2]
    rw [hσq]
    dsimp [q]
    field_simp [hy0, hy10]
  have he_eq:e=q2/q ^ 2:=by
    rw [hq2e]; field_simp [hq0]
  rw [← he_eq] at hcore
  have he0:e ≠ 0:=by
    intro h0
    apply hq2_0
    rw [hq2e, h0]
    simp
  have he_val0:val e=0:=by
    have hval_σq:val (σ q)=0:=by rw [val_sigma, hq_val0]
    rw [show e=σ q*q⁻¹ by dsimp [e]; rw [div_eq_mul_inv],
      val_mul_gen, hval_σq, val_inv_eq_of_val_eq hq0 hq_val0]
    simp
  have hσq_eq:σ q=q*e:=by dsimp [e]; field_simp [hq0]
  have hd6:d ≤ 1/6:=by rw [hd]; exact hk_le_sixth hk2
  have hb_le:(↑b:WithTop ℝ) ≤ val (e-1):=by
    by_contra hnot
    have hlt_b:val (e-1) < ↑b:=lt_of_not_ge hnot
    obtain ⟨he, hhe_eq⟩:=WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt_b)
    have hhe:val (e-1)=↑he:=hhe_eq.symm
    have hhe_lt_b:he < b:=WithTop.coe_lt_coe.mp (by rwa [hhe] at hlt_b)
    let δ:K3:=q-1
    have hδ0:δ ≠ 0:=sub_ne_zero.mpr hq1
    have he1_eq:e-1=(σ δ-δ)/q:=by
      have h1:σ δ-δ=σ q-q:=by dsimp [δ]; rw [map_sub, map_one]; ring
      rw [h1]; dsimp [e]; field_simp [hq0]
    have hδval:val δ=↑h:=by dsimp [δ]; exact hhval
    have hδwild:val δ < val (σ δ-δ):=by
      have hweq:σ δ-δ=δ*(σ δ/δ-1):=by field_simp [hδ0]
      rw [hweq, val_mul_gen]
      exact lt_add_of_pos_right' (val_ne_top hδ0) (val_wild_pos hσ.1.1 hδ0)
    have hve1:val (e-1)=val (σ δ-δ):=by
      rw [he1_eq, div_eq_mul_inv, val_mul_gen,
        val_inv_eq_of_val_eq hq0 hq_val0]
      simp
    have hlt_he:h < he:=by
      have:(↑h:WithTop ℝ) < ↑he:=by
        rw [← hδval, ← hhe, hve1]
        exact hδwild
      exact WithTop.coe_lt_coe.mp this
    have hd_he:d < he:=lt_of_le_of_lt hge hlt_he
    have hq2sq_val:val (q ^ 2)=0:=by rw [val_pow_gen, hq_val0]; simp
    have hA_val:val (lam*q ^ 2*(e-1))=↑(s+he):=by
      rw [val_mul_gen, val_mul_gen, hlam, hq2sq_val, hhe, add_zero,
        ← WithTop.coe_add]
    have hXval:val (e ^ N-1)=↑(s+he):=by
      have hltA:val (lam*q ^ 2*(e-1)) <
          val (e ^ N-1+lam*q ^ 2*(e-1)):=by
        rw [hA_val]
        exact lt_trans (WithTop.coe_lt_coe.mpr (by linarith)) hcore
      have hsum:e ^ N-1=(-(lam*q ^ 2*(e-1))) +
          (e ^ N-1+lam*q ^ 2*(e-1)):=by ring
      rw [hsum, val_add_eq_of_lt_left (by simpa [val_neg] using hltA),
        val_neg, hA_val]
    have hW0:e-1 ≠ 0:=by
      intro h0; rw [h0, val_zero] at hhe
      exact WithTop.coe_ne_top hhe.symm
    have hkm1:1 ≤ k-1:=by omega
    have hhkm1:hk (k-1)=3*d:=by
      have h3:=hk_eq_three_mul (i:=k-1) hkm1
      have hkk:(k-1)+1=k:=by omega
      rw [hkk] at h3
      rwa [← hd] at h3
    have huniq_prev:∀ i, i ≤ padicValNat 3 N → i ≠ k-1 →
        T (padicValNat 3 N) (k-1) he < T (padicValNat 3 N) i he:=by
      apply T_min_strict_of_interval (a:=padicValNat 3 N) (k:=k-1) (h:=he)
      · omega
      · intro j hkj hja
        have hle':hk j ≤ hk k:=hk_anti (i:=k) (j:=j) (by omega) (by omega)
        have hled:hk j ≤ d:=by rwa [← hd] at hle'
        exact lt_of_le_of_lt hled hd_he
      · intro j hj1 hjk
        have hle':=hk_anti (i:=j) (j:=k-1) hj1 hjk
        have hge3:3*d ≤ hk j:=by rwa [hhkm1] at hle'
        have:he < 3*d:=by linarith
        exact lt_of_lt_of_le this hge3
    have hmin_prev:∀ i, i ≤ padicValNat 3 N →
        T (padicValNat 3 N) (k-1) he ≤ T (padicValNat 3 N) i he:=by
      intro i hi
      by_cases hik:i=k-1
      · subst hik; exact le_rfl
      · exact le_of_lt (huniq_prev i hi hik)
    have hTeq_val:=val_one_add_pow_sub_one_eq (N:=N) (k:=k-1) hN
      hW0 hhe (by linarith) (by omega) hmin_prev huniq_prev
    have hTeq_val':val (e ^ N-1)=↑(T (padicValNat 3 N) (k-1) he):=by
      simpa [show 1+(e-1)=e by ring] using hTeq_val
    have hTeq_real:T (padicValNat 3 N) (k-1) he=s+he :=
      WithTop.coe_inj.mp (hTeq_val'.symm.trans hXval)
    have hs_he:s=(padicValNat 3 N:ℝ) - (k:ℝ)+1 +
        ((3:ℝ) ^ (k-1)-1)*he:=by
      dsimp [T] at hTeq_real
      have hk1:1 ≤ k:=by omega
      rw [Nat.cast_sub hk1] at hTeq_real
      ring_nf at hTeq_real ⊢
      linarith
    have hpowpos:0 < (3:ℝ) ^ (k-1)-1:=by
      have hge3:(3:ℝ) ≤ (3:ℝ) ^ (k-1):=by
        calc (3:ℝ)=(3:ℝ) ^ 1:=by norm_num
          _ ≤ (3:ℝ) ^ (k-1):=pow_le_pow_right₀ (by norm_num) hkm1
      linarith
    nlinarith [hs_he, hbphi, hpowpos, hhe_lt_b]
  have hdq:(↑d:WithTop ℝ) ≤ val (q-1):=by
    rw [hhval]; exact WithTop.coe_le_coe.mpr hge
  have hde:(↑d:WithTop ℝ) ≤ val (e-1) :=
    le_trans (WithTop.coe_le_coe.mpr (le_of_lt hdb)) hb_le
  have hcubeq:=cube_sub_one_gt hdpos hd6 hble hdq
  have hcubee:=cube_sub_one_gt hdpos hd6 hble hde
  have htheta:(↑b:WithTop ℝ) < val (σ e/e-1):=by
    by_cases he1:e=1
    · rw [he1]
      simp only [div_one, map_one, sub_self, val_zero]
      exact WithTop.coe_lt_top b
    · let w:K3:=e-1
      have hw0:w ≠ 0:=sub_ne_zero.mpr he1
      have hbw:(↑b:WithTop ℝ) ≤ val w:=by dsimp [w]; exact hb_le
      have hwild:=val_wild_pos hσ.1.1 hw0
      have hweq:σ w-w=w*(σ w/w-1):=by field_simp [hw0]
      have hwlt:val w < val (σ w-w):=by
        rw [hweq, val_mul_gen]
        exact lt_add_of_pos_right' (val_ne_top hw0) hwild
      have hmain:(↑b:WithTop ℝ) < val (σ w-w):=lt_of_le_of_lt hbw hwlt
      have heq:σ e/e-1=(σ w-w)/e:=by
        dsimp [w]
        have h1:σ (e-1)=σ e-1:=by rw [map_sub, map_one]
        rw [h1]; field_simp [he0]; ring
      rw [heq, div_eq_mul_inv, val_mul_gen,
        val_inv_eq_of_val_eq he0 he_val0]
      simpa using hmain
  have hΛ:(0:WithTop ℝ) < ↑b:=by
    rw [← WithTop.coe_zero]
    exact WithTop.coe_lt_coe.mpr (lt_trans hdpos hdb)
  have hqeprod:=val_mul_sub_one_gt hΛ hcubeq hcubee
  have hprod:=val_mul_sub_one_gt hΛ hqeprod htheta
  have hy1_eq:y1=q*y:=by dsimp [q]; field_simp [hy0]
  have hy2_eq:y2=q2*y:=by dsimp [q2]; field_simp [hy0]
  have hy3_eq:σ (σ (σ y))/y=q ^ 3*e ^ 3*(σ e/e):=by
    have hy3:σ (σ (σ y))=q ^ 3*e ^ 2*σ e*y:=by
      change σ y2=_
      calc σ y2=σ (q2*y):=by rw [hy2_eq]
        _=σ q2*σ y:=by rw [map_mul]
        _=σ (e*q ^ 2)*(q*y):=by
              rw [hq2e, show σ y=q*y by simpa [y1] using hy1_eq]
        _=(σ e*(q*e) ^ 2)*(q*y):=by rw [map_mul, map_pow, hσq_eq]
        _=q ^ 3*e ^ 2*σ e*y:=by ring
    change σ y2/y=_
    rw [hy3]
    field_simp [hy0, he0]
  by_contra hneq
  change σ (σ (σ y)) ≠ y at hneq
  have hrat:(↑b:WithTop ℝ) < val (σ (σ (σ y))/y-1):=by
    have heq:σ (σ (σ y))/y-1=q ^ 3*e ^ 3*(σ e/e)-1:=by
      rw [hy3_eq]
    rw [heq]
    exact hprod
  have hy3_mem:σ (σ (σ y)) ∈ S:=hclosed y2 hy2
  have hxy:y ≠ σ (σ (σ y)):=fun h0=>hneq h0.symm
  rcases hdist y hy (σ (σ (σ y))) hy3_mem hxy with hdv | hdv
  · rw [hdv] at hrat
    have hlt:(↑d:WithTop ℝ) < ↑b:=by exact_mod_cast hdb
    exact lt_asymm hrat hlt
  · rw [hdv] at hrat
    exact lt_irrefl _ hrat
private lemma LC11_of_const {σ:Gal3} (hσ:σ ∈ Rsub) {S:Finset K3}
    (hclosed:∀ x ∈ S, σ x ∈ S) {s h:ℝ}
    (hvalS:∀ x ∈ S, val x=↑s)
    (hconst:∀ x ∈ S, ∀ z ∈ S, x ≠ z → val (z/x-1)=↑h) {y:K3}
    (hy:y ∈ S):(σ ^ 3) y=y:=by
  refine LC11_equidistant hσ hclosed (Λ:=(↑(s+h):WithTop ℝ)) ?_ hy
  intro a ha b hb hab
  have hb0:b ≠ 0:=by
    intro h0
    have hv:=hvalS b hb
    rw [h0, val_zero] at hv
    exact WithTop.coe_ne_top hv.symm
  have h1:val (a/b-1)=↑h:=hconst b hb a ha hab.symm
  have heq:a-b=(a/b-1)*b:=by field_simp [hb0]
  rw [heq, val_mul_gen, h1, hvalS b hb, ← WithTop.coe_add]
  congr 1
  ring
private lemma LC14_row {σ:Gal3} (hσ:σ ∈ Rsub) {N:ℕ} (hN:1 ≤ N)
    {u:ℤ} (hcop:Nat.Coprime N u.natAbs) {c0:ℚ_[3]} (hc0:c0 ≠ 0)
    {y:K3} (hypos:0 < val y)
    (hy:y ^ N=algebraMap ℚ_[3] K3 c0*(1-y) ^ u) :
    (σ ^ 3) y=y:=by
  let c:K3:=algebraMap ℚ_[3] K3 c0
  have hc:c ≠ 0:=by
    intro h0
    apply hc0
    exact (algebraMap ℚ_[3] K3).injective (by simpa [c] using h0)
  have hcval:val c=↑((Padic.valuation c0:ℤ):ℝ):=val_alg_Q3 c0 hc0
  have hy0:y ≠ 0:=by
    intro h0
    have hz:(0:K3)=c:=by
      have h:=hy
      rw [h0, sub_zero, zero_pow (Nat.ne_of_gt (show 0 < N by omega))] at h
      simpa [c] using h
    exact hc hz.symm
  obtain ⟨s, hs_eq⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hy0)
  have hvaly:val y=↑s:=hs_eq.symm
  have hs:0 < s:=WithTop.coe_lt_coe.mp (by rwa [hvaly] at hypos)
  have h1y_val:val (1-y)=0:=val_one_sub_eq_zero' hvaly hs
  have h1y0:1-y ≠ 0:=by
    intro h0
    rw [h0, val_zero] at h1y_val
    exact absurd h1y_val (by simp)
  have hval_pow_y:val (y ^ N)=↑((N:ℝ)*s):=by
    rw [val_pow_gen, hvaly, ← WithTop.coe_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  have h1y_val':val (1-y)=↑(0:ℝ):=by
    rw [h1y_val]; exact WithTop.coe_zero.symm
  have hval_c:val c=↑((N:ℝ)*s):=by
    have h:=congrArg val hy
    rw [hval_pow_y] at h
    rw [val_mul_gen, val_zpow_eq h1y0 h1y_val'] at h
    simpa using h.symm
  have hval_int:((Padic.valuation c0:ℤ):ℝ)=(N:ℝ)*s :=
    WithTop.coe_inj.mp (hcval.symm.trans hval_c)
  have hvposR:(0:ℝ) < ((Padic.valuation c0:ℤ):ℝ):=by
    rw [hval_int]
    have hN0:(0:ℝ) < N:=by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    positivity
  have hvposZ:0 < Padic.valuation c0:=by exact_mod_cast hvposR
  let M:ℕ:=(Padic.valuation c0).toNat
  have hM_int:(M:ℤ)=Padic.valuation c0:=Int.toNat_of_nonneg (le_of_lt hvposZ)
  have hMpos:0 < M:=by
    have:(0:ℤ) < M:=by rw [hM_int]; exact hvposZ
    exact_mod_cast this
  have hNs:(N:ℝ)*s=(M:ℝ):=by
    rw [← hval_int]
    have hcast:(M:ℝ)=((Padic.valuation c0:ℤ):ℝ):=by
      exact_mod_cast hM_int
    rw [hcast]
  obtain ⟨k, hstar, rho, D, hkdef, hstardef, hrhodef, hk_le, hrho, hDval,
    hminstrict, hminweak, hTlt, hTstar, hrho_lt_hstar, hklt, hkle_s⟩ :=
    LC7_main hN hMpos hs hNs
  obtain ⟨β, hβN, hβdist⟩:=LC8_cover hN hk_le hc (by simpa [RowEq, c] using hy)
    hvaly hs hDval hrho hminweak hminstrict hTlt
  have hβ0:β ≠ 0:=by
    intro h0
    have hzero:(0:K3)=c:=by rw [← hβN, h0, zero_pow (by omega)]
    exact hc hzero.symm
  have hβval:val β=↑s:=by
    apply val_eq_of_pow (n:=N) hβ0 (by omega)
    rw [hβN, hval_c]
  obtain ⟨S, hcard, hSmem, hScomp⟩:=LC8_count hN hk_le hc hβN hβval hs
    hDval hrho hminweak hminstrict hTlt
  have hyS:y ∈ S:=hScomp y (by simpa [RowEq, c] using hy) hβdist
  have hβfix:σ β=β:=hσ.2 c0 hc0 N (by omega) β hβN
  have hcfix:σ c=c:=by rw [← hβN, map_pow, hβfix, hβN]
  have hrowS:∀ x ∈ S, RowEq N u c x:=fun x hx=>(hSmem x hx).1
  have hvalS:∀ x ∈ S, val x=↑s:=by
    intro x hx
    have hxd:(↑rho:WithTop ℝ) ≤ val (x/β-1):=(hSmem x hx).2
    have hlt:val (1:K3) < val (x/β-1):=by
      rw [val_one]
      exact lt_of_lt_of_le (by
        rw [← WithTop.coe_zero]
        exact WithTop.coe_lt_coe.mpr hrho) hxd
    have hxz:val (x/β)=0:=by
      have hlin:x/β=1+(x/β-1):=by ring
      rw [hlin, val_add_eq_of_lt_left hlt, val_one]
    have hxeq:x=(x/β)*β:=by field_simp [hβ0]
    rw [hxeq, val_mul_gen, hxz, hβval, zero_add]
  have hclosed:∀ x ∈ S, σ x ∈ S:=by
    intro x hx
    have hrowx:=(hSmem x hx).1
    have hdiscx:=(hSmem x hx).2
    apply hScomp
    · dsimp [RowEq] at hrowx ⊢
      rw [← map_pow, hrowx, map_mul, hcfix, map_zpow₀, map_sub, map_one]
    · have heq:σ x/β-1=σ (x/β-1):=by
        rw [map_sub, map_div₀, map_one, hβfix]
      rw [heq, val_sigma]
      exact hdiscx
  by_cases hk_le1:k ≤ 1
  · have hpowle:(3:ℕ) ^ k ≤ 3:=by
      have:k=0 ∨ k=1:=by omega
      rcases this with rfl | rfl <;> norm_num
    exact LC10_small hσ hclosed (le_trans hcard hpowle) hyS
  have hk2:2 ≤ k:=by omega
  have hk1:1 ≤ k:=by omega
  have hkm1:1 ≤ k-1:=by omega
  have hsup:s ≤ (padicValNat 3 N:ℝ) - (k:ℝ)+3/2:=hkle_s (by omega)
  have hlow_rho:(if k=padicValNat 3 N then (0:ℝ) else hk (k+1)) < rho:=by
    by_cases hka:k=padicValNat 3 N
    · rw [if_pos hka]; exact hrho
    · rw [if_neg hka]
      have hknext:hk (k+1)=1/(2*(3:ℝ) ^ k):=by
        dsimp [hk]
      rw [hknext]
      have hr:=hrhodef
      rw [if_neg hka] at hr
      linarith
  let d:ℝ:=hk k
  have hdpos:0 < d:=by dsimp [d]; exact hk_pos hk1
  let lowPhi:ℝ → ℝ:=fun x =>
    (padicValNat 3 N:ℝ) - (k:ℝ)+((3:ℝ) ^ k-1)*x
  let upPhi:ℝ → ℝ:=fun x =>
    (padicValNat 3 N:ℝ) - (k:ℝ)+1+((3:ℝ) ^ (k-1)-1)*x
  have h3g:(3:ℝ) ≤ (3:ℝ) ^ k:=by
    calc (3:ℝ)=(3:ℝ) ^ 1:=by norm_num
      _ ≤ (3:ℝ) ^ k:=pow_le_pow_right₀ (by norm_num) hk1
  have h3pg:(3:ℝ) ≤ (3:ℝ) ^ (k-1):=by
    calc (3:ℝ)=(3:ℝ) ^ 1:=by norm_num
      _ ≤ (3:ℝ) ^ (k-1):=pow_le_pow_right₀ (by norm_num) hkm1
  have hlowpos:0 < (3:ℝ) ^ k-1:=by linarith
  have huppos:0 < (3:ℝ) ^ (k-1)-1:=by linarith
  have hkprev3:hk (k-1)=3*hk k:=by
    have h3:=hk_eq_three_mul (i:=k-1) hkm1
    have hkk:(k-1)+1=k:=by omega
    rwa [hkk] at h3
  have hphi_d:lowPhi d=upPhi d:=by
    have h1:=hk_mul_pow (i:=k) hk1
    have h2:=hk_mul_pow (i:=k-1) hkm1
    rw [hkprev3] at h2
    dsimp [lowPhi, upPhi, d]
    nlinarith [h1, h2]
  have hlow_lt_d:∀ {x:ℝ}, x < d → lowPhi x < lowPhi d:=by
    intro x hx
    have hm:=mul_pos hlowpos (sub_pos.mpr hx)
    dsimp [lowPhi]
    nlinarith
  have hup_gt_d:∀ {x:ℝ}, d < x → upPhi d < upPhi x:=by
    intro x hx
    have hm:=mul_pos huppos (sub_pos.mpr hx)
    dsimp [upPhi]
    nlinarith
  have hlow_inj:∀ {x z:ℝ}, x < d → z < d → lowPhi x=lowPhi z → x=z:=by
    intro x z _ _ heq
    have hdiff:lowPhi x-lowPhi z=((3:ℝ) ^ k-1)*(x-z):=by
      dsimp [lowPhi]; ring
    have hprod:((3:ℝ) ^ k-1)*(x-z)=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hlowpos))
  have hup_inj:∀ {x z:ℝ}, d < x → d < z → upPhi x=upPhi z → x=z:=by
    intro x z _ _ heq
    have hdiff:upPhi x-upPhi z=((3:ℝ) ^ (k-1)-1)*(x-z):=by
      dsimp [upPhi]; ring
    have hprod:((3:ℝ) ^ (k-1)-1)*(x-z)=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt huppos))
  by_cases hnotd:∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ val (z/x-1) ≠ ↑d
  · obtain ⟨a, ha, z, hz, haz, hazd⟩:=hnotd
    have ha0:a ≠ 0:=by
      intro h0
      have hv:=hvalS a ha
      rw [h0, val_zero] at hv
      exact WithTop.coe_ne_top hv.symm
    have hratio0:z/a-1 ≠ 0:=by
      intro h0
      have hza:z/a=1:=sub_eq_zero.mp h0
      have hm:=congrArg (fun w:K3=>w*a) hza
      field_simp [ha0] at hm
      exact haz hm.symm
    obtain ⟨bval, hbv_eq⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hratio0)
    have hbval:val (z/a-1)=↑bval:=hbv_eq.symm
    have hbne_d:bval ≠ d:=by
      intro h; apply hazd; rw [hbval, h]
    have hsingle_b:=LC12_single hN hk_le hk2 hcop hsup hβval hs
      (hrowS a ha) (hrowS z hz) (hvalS a ha) (hvalS z hz)
      (hSmem a ha).2 (hSmem z hz).2 hrho hlow_rho haz hbval
    have hb_cases0:=hsingle_b.2.2.1
    have hb_side:(bval < d ∧ s=lowPhi bval) ∨ (d < bval ∧ s=upPhi bval):=by
      rcases hb_cases0 with hbeq | ⟨_, hbc⟩
      · exact absurd hbeq hbne_d
      rcases hbc with ⟨hlt, hs⟩ | ⟨hgt, hs⟩
      · left; refine ⟨hlt, ?_⟩; simpa [lowPhi] using hs
      · right; refine ⟨hgt, ?_⟩; simpa [upPhi] using hs
    have hdist_all:∀ x ∈ S, ∀ z ∈ S, x ≠ z →
        val (z/x-1)=↑d ∨ val (z/x-1)=↑bval:=by
      intro x hx z hz hxz
      have hx0:x ≠ 0:=by
        intro h0
        have hv:=hvalS x hx
        rw [h0, val_zero] at hv
        exact WithTop.coe_ne_top hv.symm
      have hrat0:z/x-1 ≠ 0:=by
        intro h0
        have hzx:z/x=1:=sub_eq_zero.mp h0
        have hm:=congrArg (fun w:K3=>w*x) hzx
        field_simp [hx0] at hm
        exact hxz hm.symm
      obtain ⟨h, hh_eq⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hrat0)
      have hv:val (z/x-1)=↑h:=hh_eq.symm
      have hres:=LC12_single hN hk_le hk2 hcop hsup hβval hs
        (hrowS x hx) (hrowS z hz) (hvalS x hx) (hvalS z hz)
        (hSmem x hx).2 (hSmem z hz).2 hrho hlow_rho hxz hv
      rcases hres.2.2.1 with hhd | ⟨_, hbc⟩
      · left; rw [hv]; exact congrArg (fun q:ℝ=>(↑q:WithTop ℝ)) hhd
      rcases hbc with ⟨hlt, hs_raw⟩ | ⟨hgt, hs_raw⟩
      · rcases hb_side with ⟨hblt, hslowb⟩ | ⟨hbgt, hsupb⟩
        · right
          have hslowh:s=lowPhi h:=by simpa [lowPhi] using hs_raw
          have heq:lowPhi h=lowPhi bval:=by rw [← hslowh, hslowb]
          have hhb:h=bval:=hlow_inj hlt hblt heq
          rw [hv, hhb]
        · have h1:lowPhi h < lowPhi d:=hlow_lt_d hlt
          have h2:upPhi d < upPhi bval:=hup_gt_d hbgt
          have hltc:lowPhi h < upPhi bval:=by
            calc lowPhi h < lowPhi d:=h1
              _=upPhi d:=hphi_d
              _ < upPhi bval:=h2
          have hslowh:s=lowPhi h:=by simpa [lowPhi] using hs_raw
          linarith
      · rcases hb_side with ⟨hblt, hslowb⟩ | ⟨hbgt, hsupb⟩
        · have h1:lowPhi bval < lowPhi d:=hlow_lt_d hblt
          have h2:upPhi d < upPhi h:=hup_gt_d hgt
          have hltc:lowPhi bval < upPhi h:=by
            calc lowPhi bval < lowPhi d:=h1
              _=upPhi d:=hphi_d
              _ < upPhi h:=h2
          have hsuph:s=upPhi h:=by simpa [upPhi] using hs_raw
          linarith
        · right
          have hsuph:s=upPhi h:=by simpa [upPhi] using hs_raw
          have heq:upPhi h=upPhi bval:=by rw [← hsuph, hsupb]
          have hhb:h=bval:=hup_inj hgt hbgt heq
          rw [hv, hhb]
    by_cases hdo:∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ val (z/x-1)=↑d
    · rcases hb_side with ⟨hblt, hslowb⟩ | ⟨hbgt, hsupb⟩
      · obtain ⟨xd, hxd, zd, hzd, hxzd, hdx⟩:=hdo
        have hdres:=LC12_single hN hk_le hk2 hcop hsup hβval hs
          (hrowS xd hxd) (hrowS zd hzd) (hvalS xd hxd) (hvalS zd hzd)
          (hSmem xd hxd).2 (hSmem zd hzd).2 hrho hlow_rho hxzd hdx
        have hd_low:=hdres.2.2.2 rfl
        have hlowd:lowPhi d=(padicValNat 3 N:ℝ) - (k:ℝ)+3/2-d:=by
          have hm:=hk_mul_pow (i:=k) hk1
          dsimp [lowPhi, d]
          nlinarith [hm]
        have hlt_phi:lowPhi bval <
            (padicValNat 3 N:ℝ) - (k:ℝ)+3/2-d:=by
          rw [← hlowd]; exact hlow_lt_d hblt
        linarith
      · have hbphi:s=(padicValNat 3 N:ℝ) - (k:ℝ)+1 +
            ((3:ℝ) ^ (k-1)-1)*bval:=by simpa [upPhi] using hsupb
        have hle1:((3:ℝ) ^ (k-1)-1)*bval ≤ 1/2:=by
          have h:=hsup
          rw [hsupb] at h
          dsimp [upPhi] at h
          linarith
        let p:ℝ:=(3:ℝ) ^ (k-1)
        have hp3:3 ≤ p:=by dsimp [p]; exact h3pg
        have hpd:p*d=1/2:=by
          have hm:=hk_mul_pow (i:=k-1) hkm1
          have hkd:hk (k-1)=3*d:=by dsimp [d]; exact hkprev3
          rw [hkd] at hm
          have hm':3*((3:ℝ) ^ (k-1)*d)=3/2:=by
            calc 3*((3:ℝ) ^ (k-1)*d)=(3:ℝ) ^ (k-1)*(3*d):=by ring
              _=3/2:=hm
          dsimp [p]
          linarith
        have hbpos:0 < bval:=lt_trans hdpos hbgt
        have hcoef:((2:ℝ)/3)*p ≤ p-1:=by linarith [hp3]
        have hmul:=mul_le_mul_of_nonneg_right hcoef (le_of_lt hbpos)
        have hp_pos:0 < p:=by linarith
        have hmul':p*(((2:ℝ)/3)*bval) ≤ p*d:=by
          calc p*(((2:ℝ)/3)*bval)=(((2:ℝ)/3)*p)*bval:=by ring
            _ ≤ (p-1)*bval:=hmul
            _ ≤ 1/2:=hle1
            _=p*d:=hpd.symm
        have h2b:((2:ℝ)/3)*bval ≤ d :=
          (mul_le_mul_iff_of_pos_left hp_pos).mp hmul'
        have hble:bval ≤ 3*d/2:=by linarith
        exact LC13_case hσ hN hk_le hk2 hcop hc hs rfl hdpos hbgt hble
          hbphi hdist_all hrowS hvalS hclosed hyS
    · have hconstb:∀ x ∈ S, ∀ z ∈ S, x ≠ z → val (z/x-1)=↑bval:=by
        intro x hx z hz hxz
        rcases hdist_all x hx z hz hxz with hd' | hb'
        · exact absurd ⟨x, hx, z, hz, hxz, hd'⟩ hdo
        · exact hb'
      exact LC11_of_const hσ hclosed hvalS hconstb hyS
  · have hconstd:∀ x ∈ S, ∀ z ∈ S, x ≠ z → val (z/x-1)=↑d:=by
      intro x hx z hz hxz
      by_contra hne
      exact hnotd ⟨x, hx, z, hz, hxz, hne⟩
    exact LC11_of_const hσ hclosed hvalS hconstd hyS
theorem local_claim {σ:Gal3} (hσ:σ ∈ Rsub) {n r:ℕ} (hr:0 < r) (hrn:r < n)
  (hcop:Nat.Coprime n r) {t:ℚ_[3]} (ht:t ≠ 0) {z:K3}
  (hz:z ^ n=algebraMap ℚ_[3] K3 t*(z-1) ^ r):(σ ^ 3) z=z:=by
  let τ:K3:=algebraMap ℚ_[3] K3 t
  have hτ0:τ ≠ 0:=by
    intro h0; apply ht; exact (algebraMap ℚ_[3] K3).injective (by simpa [τ] using h0)
  have hτfix:σ τ=τ:=by simpa [τ] using σ.commutes t
  have hnpos:0 < n:=lt_trans hr hrn
  have hz0:z ≠ 0:=by
    intro h0
    have hcol:(0:K3)=τ*((-1:K3) ^ r):=by
      simpa [h0, zero_pow (ne_of_gt hnpos), τ] using hz
    exact (mul_ne_zero hτ0 (pow_ne_zero r (by norm_num))) hcol.symm
  have hz1:z ≠ 1:=by
    intro h1
    have h:=hz
    rw [h1, one_pow, sub_self, zero_pow (ne_of_gt hr), mul_zero] at h
    norm_num at h
  obtain ⟨vz, hvz_eq⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hz0)
  have hvz:val z=↑vz:=hvz_eq.symm
  obtain ⟨vw, hvw_eq⟩:=WithTop.ne_top_iff_exists.mp
    (val_ne_top (sub_ne_zero.mpr hz1))
  have hvw:val (z-1)=↑vw:=hvw_eq.symm
  obtain ⟨vt, hvt_eq⟩:=WithTop.ne_top_iff_exists.mp (val_ne_top hτ0)
  have hτval:val τ=↑vt:=hvt_eq.symm
  have hvaleq:(n:ℝ)*vz=vt+(r:ℝ)*vw:=by
    have h:=congrArg val hz
    rw [val_pow_gen, val_mul_gen, val_pow_gen, hvz, hτval, hvw,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul] at h
    rw [← WithTop.coe_add] at h
    simpa [nsmul_eq_mul] using WithTop.coe_inj.mp h
  have hnrR:(0:ℝ) < (n:ℝ)-r:=by
    have:(r:ℝ) < n:=by exact_mod_cast hrn
    linarith
  have hrR:(0:ℝ) < r:=by exact_mod_cast hr
  rcases lt_trichotomy vt 0 with hvtneg | hvtzero | hvtpos
  · rcases lt_trichotomy vz 0 with hvzneg | hvzzero | hvzpos
    · let y:K3:=z⁻¹
      let c3:ℚ_[3]:=(1:ℚ_[3])/t
      have hypos:0 < val y:=by
        dsimp [y]
        rw [val_inv_eq_of_val_eq hz0 hvz]
        exact WithTop.coe_lt_coe.mpr (by linarith)
      have hbase:z ^ (n-r)=τ*(1-y) ^ r:=by
        have hsub:z-1=z*(1-y):=by dsimp [y]; field_simp [hz0]
        have h:=hz
        rw [show n=(n-r)+r by omega, pow_add, hsub, mul_pow] at h
        have hzr0:z ^ r ≠ 0:=pow_ne_zero r hz0
        have h2:z ^ (n-r)*z ^ r=(τ*(1-y) ^ r)*z ^ r:=by
          calc z ^ (n-r)*z ^ r=τ*(z ^ r*(1-y) ^ r):=h
            _=(τ*(1-y) ^ r)*z ^ r:=by ring
        exact mul_right_cancel₀ hzr0 h2
      have hrow3:y ^ (n-r) =
          algebraMap ℚ_[3] K3 c3*(1-y) ^ (-(r:ℤ)):=by
        calc y ^ (n-r)=(z ^ (n-r))⁻¹:=by dsimp [y]; rw [inv_pow]
          _=(τ*(1-y) ^ r)⁻¹:=by rw [hbase]
          _=τ⁻¹*((1-y) ^ r)⁻¹:=by rw [mul_inv]
          _=τ⁻¹*(1-y) ^ (-(r:ℤ)):=by rw [zpow_neg, zpow_natCast]
          _=algebraMap ℚ_[3] K3 c3*(1-y) ^ (-(r:ℤ)):=by
                dsimp [c3, τ]; rw [map_div₀, map_one, one_div]
      have hcop3:Nat.Coprime (n-r) ((-(r:ℤ)).natAbs):=by
        have h:=(Nat.coprime_sub_self_left (m:=r) (n:=n) (le_of_lt hrn)).mpr hcop
        simpa using h
      have hfix:=LC14_row hσ (by omega:1 ≤ n-r) hcop3
        (div_ne_zero one_ne_zero ht) hypos hrow3
      have hmapinv:(σ ^ 3) (z⁻¹)=((σ ^ 3) z)⁻¹:=by rw [map_inv₀]
      have h:=congrArg (fun w:K3=>w⁻¹) hfix
      simpa [y, hmapinv] using h
    · have hvwpos:0 < vw:=by nlinarith [hvaleq, hvzzero, hrR, hvtneg]
      have hypos:0 < val (1-z):=by
        have h1z:val (1-z)=↑vw:=by
          rw [show 1-z=-(z-1) by ring, val_neg, hvw]
        rw [h1z]
        exact WithTop.coe_lt_coe.mpr hvwpos
      let c2:ℚ_[3]:=((-1:ℚ_[3]) ^ r)/t
      have hc2:c2 ≠ 0:=div_ne_zero (pow_ne_zero r (by norm_num)) ht
      have hsign:(z-1) ^ r=(-1:K3) ^ r*(1-z) ^ r:=by
        rw [show z-1=(-1:K3)*(1-z) by ring, mul_pow]
      have h:=hz
      rw [hsign] at h
      have hneg2:((-1:K3) ^ r)*((-1:K3) ^ r)=1:=by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hrow2:(1-z) ^ r =
          algebraMap ℚ_[3] K3 c2*(1 - (1-z)) ^ (n:ℤ):=by
        rw [show 1 - (1-z)=z by ring, zpow_natCast]
        dsimp [c2, τ]
        rw [map_div₀, map_pow, map_neg, map_one]
        calc (1-z) ^ r=((-1:K3) ^ r*(-1:K3) ^ r)*(1-z) ^ r:=by
              rw [hneg2, one_mul]
          _=((-1:K3) ^ r/algebraMap ℚ_[3] K3 t) *
                (algebraMap ℚ_[3] K3 t*((-1:K3) ^ r*(1-z) ^ r)):=by
              have hτmap0:algebraMap ℚ_[3] K3 t ≠ 0:=by simpa [τ] using hτ0
              field_simp [hτmap0]
          _=((-1:K3) ^ r/algebraMap ℚ_[3] K3 t)*z ^ n:=by rw [h]
      have hcop2:Nat.Coprime r ((n:ℤ).natAbs):=by simpa using hcop.symm
      have hfix:=LC14_row hσ (by omega:1 ≤ r) hcop2 hc2 hypos hrow2
      have hmap:(σ ^ 3) (1-z)=(1:K3) - (σ ^ 3) z:=by
        rw [map_sub, map_one]
      have heq:(1:K3) - (σ ^ 3) z=1-z:=by rw [← hmap]; exact hfix
      have h:=congrArg (fun w:K3=>(1:K3)-w) heq
      simpa using h
    · exfalso
      have hvalzpos:0 < val z:=by
        rw [hvz]; exact WithTop.coe_lt_coe.mpr hvzpos
      have hvm0:val (z-1)=0:=val_sub_one_eq_zero_of_pos hz0 hvalzpos
      have hvww:vw=0:=by
        rw [hvw] at hvm0
        have h0:(↑vw:WithTop ℝ)=↑(0:ℝ):=by simpa using hvm0
        exact WithTop.coe_inj.mp h0
      nlinarith [hvaleq, hvzpos, hvww, hvtneg]
  · have ht0:val τ=0:=by rw [hτval, hvtzero]; simp
    exact sigma_cube_eq_of_eq (LC5_fix hσ hr hrn hcop hτ0 ht0 hτfix hz)
  · have hzpos:0 < val z:=by
      have hvzpos:0 < vz:=by
        rcases lt_trichotomy vz 0 with hvzneg | hvzzero | hvzpos
        · have hsubval:vw=vz:=by
            have hlt:val z < val (-1:K3):=by
              rw [hvz, val_neg, val_one, ← WithTop.coe_zero]
              exact WithTop.coe_lt_coe.mpr hvzneg
            have hsv:val (z-1)=val z:=by
              have:=val_add_eq_of_lt_left (x:=z) (y:=(-1:K3)) hlt
              simpa [sub_eq_add_neg] using this
            rw [hvw, hvz] at hsv
            exact WithTop.coe_inj.mp hsv
          nlinarith [hvaleq, hsubval, hvzneg, hnrR, hvtpos]
        · have hvw_nonneg:0 ≤ vw:=by
            by_contra hnegw
            have hnegw':vw < 0:=lt_of_not_ge hnegw
            have hlt:val (z-1) < val (1:K3):=by
              rw [hvw, val_one, ← WithTop.coe_zero]
              exact WithTop.coe_lt_coe.mpr hnegw'
            have hvalz:val z=val (z-1):=by
              have:=val_add_eq_of_lt_left (x:=z-1) (y:=(1:K3)) hlt
              have hzeq:z-1+1=z:=by ring
              rwa [hzeq] at this
            rw [hvz, hvw] at hvalz
            rw [hvzzero] at hvalz
            have h0w:(0:ℝ)=vw:=WithTop.coe_inj.mp hvalz
            linarith
          nlinarith [hvaleq, hvzzero, hvtpos, hrR, hvw_nonneg]
        · exact hvzpos
      rw [hvz]; exact WithTop.coe_lt_coe.mpr hvzpos
    let c1:ℚ_[3]:=((-1:ℚ_[3]) ^ r)*t
    have hc1:c1 ≠ 0:=mul_ne_zero (pow_ne_zero r (by norm_num)) ht
    have hrow1:z ^ n=algebraMap ℚ_[3] K3 c1*(1-z) ^ (r:ℤ):=by
      rw [zpow_natCast]
      have hc1map:algebraMap ℚ_[3] K3 c1=(-1:K3) ^ r*τ:=by
        dsimp [c1, τ]; rw [map_mul, map_pow, map_neg, map_one]
      have hsign:(z-1) ^ r=(-1:K3) ^ r*(1-z) ^ r:=by
        rw [show z-1=(-1:K3)*(1-z) by ring, mul_pow]
      rw [hc1map, hz, hsign]; ring
    have hcop1:Nat.Coprime n ((r:ℤ).natAbs):=by simpa using hcop
    exact LC14_row hσ (by omega:1 ≤ n) hcop1 hc1 hzpos hrow1
lemma Rsub_fix_of_binomial {σ:Gal3} (hσ:σ ∈ Rsub) {x:K3} {k:ℕ} (hk:0 < k)
    {q:ℚ} (hq:q ≠ 0) (hx:x ^ k=algebraMap ℚ K3 q):σ x=x:=by
  let t:ℚ_[3]:=algebraMap ℚ ℚ_[3] q
  have ht:t ≠ 0:=by
    intro h
    apply hq
    exact (algebraMap ℚ ℚ_[3]).injective (by simpa [t] using h)
  have hx':x ^ k=algebraMap ℚ_[3] K3 t:=by
    rw [hx]
    exact IsScalarTower.algebraMap_apply ℚ ℚ_[3] K3 q
  exact hσ.2 t ht k hk x hx'
lemma pow_eq_rat_of_eq {x:K3} {n:ℕ} {a b:ℚ} (ha:a ≠ 0)
    (h:algebraMap ℚ K3 a*x ^ n+algebraMap ℚ K3 b=0) :
    x ^ n=algebraMap ℚ K3 (-b/a):=by
  have ha':algebraMap ℚ K3 a ≠ 0:=by
    intro hz
    exact ha ((algebraMap ℚ K3).injective (by simpa using hz))
  rw [map_div₀, map_neg]
  have hxa:algebraMap ℚ K3 a*x ^ n=- algebraMap ℚ K3 b:=by
    linear_combination h
  field_simp [ha']
  simpa [mul_comm] using hxa
theorem R_cube_acts_by_root_of_unity {σ:Gal3} (hσ:σ ∈ Rsub) {x:K3}
  (hx:x ∈ TrinomialRoots K3):∃ ζ:K3, (∃ k:ℕ, 0 < k ∧ ζ ^ k=1) ∧ (σ ^ 3) x=ζ*x:=by
  rcases hx with ⟨A, B, C, n, m, hmn, hpol, hroot⟩
  have hroot':algebraMap ℚ K3 A*x ^ n+algebraMap ℚ K3 B*x ^ m +
      algebraMap ℚ K3 C=0:=by
    simpa [Polynomial.aeval_def] using hroot
  have done_fix:(σ:Gal3) x=x → ∃ ζ:K3,
      (∃ k:ℕ, 0 < k ∧ ζ ^ k=1) ∧ (σ ^ 3) x=ζ*x:=by
    intro hσx
    refine ⟨1, ⟨1, by norm_num, by norm_num⟩, ?_⟩
    have h3:((σ:Gal3) ^ 3) x=x:=by
      rw [pow_succ, pow_succ, pow_one]
      change (σ:Gal3) ((σ:Gal3) ((σ:Gal3) x))=x
      rw [hσx, hσx, hσx]
    simp [h3]
  by_cases hx0:x=0
  · refine ⟨1, ⟨1, by norm_num, by norm_num⟩, ?_⟩
    simp [hx0]
  by_cases hA:A=0
  · subst A
    rw [map_zero, zero_mul, zero_add] at hroot'
    by_cases hB:B=0
    · subst B
      rw [map_zero, zero_mul, zero_add] at hroot'
      have hC0:C=0:=(algebraMap ℚ K3).injective (by simpa using hroot')
      exfalso
      apply hpol
      simp [hC0]
    · by_cases hm0:m=0
      · subst m
        simp only [pow_zero, mul_one] at hroot'
        have hBC:B+C=0:=by
          have hthis:algebraMap ℚ K3 (B+C)=0:=by simpa [map_add] using hroot'
          exact (algebraMap ℚ K3).injective (by simpa using hthis)
        exfalso
        apply hpol
        have hCp:Polynomial.C B+Polynomial.C C=0:=by
          have:=congrArg Polynomial.C hBC
          simpa [Polynomial.C_add] using this
        simpa using hCp
      · have hmpos:0 < m:=Nat.pos_of_ne_zero hm0
        have hxeq:=pow_eq_rat_of_eq (x:=x) (n:=m) (a:=B) (b:=C) hB hroot'
        have hq:(-C/B) ≠ 0:=by
          intro hq0
          have hC0:C=0:=by
            have hneg:-C=0:=(div_eq_zero_iff.mp hq0).resolve_right hB
            exact neg_eq_zero.mp hneg
          rw [hq0, map_zero] at hxeq
          exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hmpos)).mp hxeq)
        exact done_fix (Rsub_fix_of_binomial hσ hmpos hq hxeq)
  · by_cases hB:B=0
    · simp only [hB, map_zero, zero_mul, add_zero] at hroot'
      by_cases hn0:n=0
      · subst n
        simp only [pow_zero, mul_one] at hroot'
        have hAC:A+C=0:=by
          have hthis:algebraMap ℚ K3 (A+C)=0:=by simpa [map_add] using hroot'
          exact (algebraMap ℚ K3).injective (by simpa using hthis)
        exfalso
        apply hpol
        have hCp:Polynomial.C A+Polynomial.C C=0:=by
          have:=congrArg Polynomial.C hAC
          simpa [Polynomial.C_add] using this
        simpa [hB] using hCp
      · have hnpos:0 < n:=Nat.pos_of_ne_zero hn0
        have hxeq:=pow_eq_rat_of_eq (x:=x) (n:=n) (a:=A) (b:=C) hA hroot'
        have hq:(-C/A) ≠ 0:=by
          intro hq0
          have hC0:C=0:=by
            have hneg:-C=0:=(div_eq_zero_iff.mp hq0).resolve_right hA
            exact neg_eq_zero.mp hneg
          rw [hq0, map_zero] at hxeq
          exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hnpos)).mp hxeq)
        exact done_fix (Rsub_fix_of_binomial hσ hnpos hq hxeq)
    · by_cases hm0:m=0
      · subst m
        simp only [pow_zero, mul_one] at hroot'
        let D:ℚ:=B+C
        have hDroot:algebraMap ℚ K3 A*x ^ n+algebraMap ℚ K3 D=0:=by
          dsimp [D]
          rw [map_add]
          linear_combination hroot'
        by_cases hD:D=0
        · have hxn0:x ^ n=0:=by
            have hA':algebraMap ℚ K3 A ≠ 0:=by
              intro hz; exact hA ((algebraMap ℚ K3).injective (by simpa using hz))
            have:algebraMap ℚ K3 A*x ^ n=0:=by
              rw [hD, map_zero, add_zero] at hDroot
              exact hDroot
            exact (mul_eq_zero.mp this).resolve_left hA'
          have hnpos:0 < n:=by
            by_contra hpos
            have hn0:n=0:=Nat.eq_zero_of_not_pos hpos
            subst n
            simp at hxn0
          exfalso
          exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hnpos)).mp hxn0)
        · by_cases hn0:n=0
          · subst n
            simp only [pow_zero, mul_one] at hDroot
            have hAD:A+D=0:=by
              have hthis:algebraMap ℚ K3 (A+D)=0:=by simpa [map_add] using hDroot
              exact (algebraMap ℚ K3).injective (by simpa using hthis)
            exfalso
            apply hpol
            have hAB:A+B+C=0:=by
              have hAD':A+(B+C)=0:=by simpa [D] using hAD
              linear_combination hAD'
            have hCp:Polynomial.C A+Polynomial.C B+Polynomial.C C=0:=by
              have:=congrArg Polynomial.C hAB
              simpa [Polynomial.C_add, add_assoc] using this
            simpa using hCp
          · have hnpos:0 < n:=Nat.pos_of_ne_zero hn0
            have hxeq:=pow_eq_rat_of_eq (x:=x) (n:=n) (a:=A) (b:=D) hA hDroot
            have hq:(-D/A) ≠ 0:=by
              intro hq0
              have hD0:D=0:=by
                have hneg:-D=0:=(div_eq_zero_iff.mp hq0).resolve_right hA
                exact neg_eq_zero.mp hneg
              exact hD hD0
            exact done_fix (Rsub_fix_of_binomial hσ hnpos hq hxeq)
      · have hmpos:0 < m:=Nat.pos_of_ne_zero hm0
        by_cases hmn_eq:m=n
        · subst n
          let E:ℚ:=A+B
          have hEroot:algebraMap ℚ K3 E*x ^ m+algebraMap ℚ K3 C=0:=by
            dsimp [E]
            rw [map_add, add_mul]
            linear_combination hroot'
          by_cases hE:E=0
          · have hC0:C=0:=by
              have hthis:algebraMap ℚ K3 C=0:=by
                simpa only [hE, map_zero, zero_mul, zero_add] using hEroot
              exact (algebraMap ℚ K3).injective (by simpa using hthis)
            exfalso
            apply hpol
            have hAB:A+B=0:=by simpa [E] using hE
            have hCp:Polynomial.C A+Polynomial.C B=0:=by
              have:=congrArg Polynomial.C hAB
              simpa [Polynomial.C_add] using this
            have hzero:(Polynomial.C A+Polynomial.C B)*Polynomial.X ^ m=0:=by
              rw [hCp, zero_mul]
            simpa [add_mul, hC0] using hzero
          · have hxeq:=pow_eq_rat_of_eq (x:=x) (n:=m) (a:=E) (b:=C) hE hEroot
            have hq:(-C/E) ≠ 0:=by
              intro hq0
              have hC0:C=0:=by
                have hneg:-C=0:=(div_eq_zero_iff.mp hq0).resolve_right hE
                exact neg_eq_zero.mp hneg
              rw [hq0, map_zero] at hxeq
              exact hx0 ((pow_eq_zero_iff (Nat.ne_of_gt hmpos)).mp hxeq)
            exact done_fix (Rsub_fix_of_binomial hσ hmpos hq hxeq)
        · have hmltn:m < n:=lt_of_le_of_ne hmn hmn_eq
          by_cases hC:C=0
          · rw [hC, map_zero, add_zero] at hroot'
            have hfac:x ^ m*(algebraMap ℚ K3 A*x ^ (n-m)+algebraMap ℚ K3 B)=0:=by
              have hpow:x ^ m*x ^ (n-m)=x ^ n:=by
                rw [← pow_add, Nat.add_sub_of_le hmn]
              rw [mul_add]
              calc
                x ^ m*(algebraMap ℚ K3 A*x ^ (n-m)) +
                    x ^ m*algebraMap ℚ K3 B =
                    algebraMap ℚ K3 A*(x ^ m*x ^ (n-m)) +
                      algebraMap ℚ K3 B*x ^ m:=by ring
                _=algebraMap ℚ K3 A*x ^ n+algebraMap ℚ K3 B*x ^ m:=by
                      rw [hpow]
                _=0:=hroot'
            have hxm0:x ^ m ≠ 0:=pow_ne_zero m hx0
            have hbin:algebraMap ℚ K3 A*x ^ (n-m)+algebraMap ℚ K3 B=0 :=
              (mul_eq_zero.mp hfac).resolve_left hxm0
            have hkmpos:0 < n-m:=Nat.sub_pos_of_lt hmltn
            have hxeq:=pow_eq_rat_of_eq (x:=x) (n:=n-m) (a:=A) (b:=B) hA hbin
            have hq:(-B/A) ≠ 0:=by
              intro hq0
              have hB0:B=0:=by
                have hneg:-B=0:=(div_eq_zero_iff.mp hq0).resolve_right hA
                exact neg_eq_zero.mp hneg
              exact hB hB0
            exact done_fix (Rsub_fix_of_binomial hσ hkmpos hq hxeq)
          · let g:=Nat.gcd n m
            have hgpos:0 < g:=Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right n m) hmpos
            have hgn:n=g*(n/g):=by
              rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left n m)).symm
            have hgm:m=g*(m/g):=by
              rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right n m)).symm
            let N:=n/g
            let R:=m/g
            have hcop:Nat.Coprime N R:=Nat.coprime_div_gcd_div_gcd hgpos
            have hRN:R < N:=by
              have hmul:g*R < g*N:=by rw [← hgm, ← hgn]; exact hmltn
              exact (Nat.mul_lt_mul_left hgpos).mp hmul
            have hRpos:0 < R:=by
              by_contra hnot
              have hR0:R=0:=Nat.eq_zero_of_not_pos hnot
              dsimp [R] at hR0
              have hzero:m=0:=by rw [hgm, hR0, mul_zero]
              omega
            let y:K3:=x ^ g
            have hy0:y ≠ 0:=pow_ne_zero g hx0
            have hmap_ne:∀ q:ℚ, q ≠ 0 → algebraMap ℚ K3 q ≠ 0:=by
              intro q hq hz
              exact hq ((algebraMap ℚ K3).injective (by simpa using hz))
            have hxn:x ^ n=y ^ N:=by
              dsimp [y, N]
              conv_lhs=>rw [hgn]
              rw [pow_mul]
            have hxm:x ^ m=y ^ R:=by
              dsimp [y, R]
              conv_lhs=>rw [hgm]
              rw [pow_mul]
            have hsub:algebraMap ℚ K3 A*y ^ N+algebraMap ℚ K3 B*y ^ R +
                algebraMap ℚ K3 C=0:=by
              rw [← hxn, ← hxm]
              exact hroot'
            let qa:ℚ:=B/A
            let qb:ℚ:=C/A
            have hqa:qa ≠ 0:=div_ne_zero hB hA
            have hqb:qb ≠ 0:=div_ne_zero hC hA
            have hnorm:y ^ N+algebraMap ℚ K3 qa*y ^ R+algebraMap ℚ K3 qb=0:=by
              have hqa_eq:algebraMap ℚ K3 qa =
                  algebraMap ℚ K3 B/algebraMap ℚ K3 A:=by
                dsimp [qa]
                rw [map_div₀]
              have hqb_eq:algebraMap ℚ K3 qb =
                  algebraMap ℚ K3 C/algebraMap ℚ K3 A:=by
                dsimp [qb]
                rw [map_div₀]
              rw [hqa_eq, hqb_eq]
              have hA':algebraMap ℚ K3 A ≠ 0:=hmap_ne A hA
              have hBm:algebraMap ℚ K3 A *
                  (algebraMap ℚ K3 B/algebraMap ℚ K3 A)=algebraMap ℚ K3 B:=by
                field_simp [hA']
              have hCm:algebraMap ℚ K3 A *
                  (algebraMap ℚ K3 C/algebraMap ℚ K3 A)=algebraMap ℚ K3 C:=by
                field_simp [hA']
              have hmul:algebraMap ℚ K3 A *
                  (y ^ N+algebraMap ℚ K3 B/algebraMap ℚ K3 A*y ^ R +
                    algebraMap ℚ K3 C/algebraMap ℚ K3 A)=0:=by
                calc
                  algebraMap ℚ K3 A *
                      (y ^ N+algebraMap ℚ K3 B/algebraMap ℚ K3 A*y ^ R +
                        algebraMap ℚ K3 C/algebraMap ℚ K3 A)
                     =algebraMap ℚ K3 A*y ^ N +
                          (algebraMap ℚ K3 A *
                            (algebraMap ℚ K3 B/algebraMap ℚ K3 A))*y ^ R +
                          algebraMap ℚ K3 A *
                            (algebraMap ℚ K3 C/algebraMap ℚ K3 A):=by ring
                  _=algebraMap ℚ K3 A*y ^ N+algebraMap ℚ K3 B*y ^ R +
                        algebraMap ℚ K3 C:=by rw [hBm, hCm]
                  _=0:=hsub
              exact (mul_eq_zero.mp hmul).resolve_left hA'
            let qz:ℚ:=-qa/qb
            let z:K3:=algebraMap ℚ K3 qz*y ^ R
            let t:ℚ:=qz ^ N*qb ^ R
            have hqz:qz ≠ 0:=div_ne_zero (neg_ne_zero.mpr hqa) hqb
            have htQ:t ≠ 0:=mul_ne_zero (pow_ne_zero N hqz) (pow_ne_zero R hqb)
            let tp:ℚ_[3]:=algebraMap ℚ ℚ_[3] t
            have htp:tp ≠ 0:=by
              intro h
              apply htQ
              exact (algebraMap ℚ ℚ_[3]).injective (by simpa [tp] using h)
            have hz_sub:z-1=algebraMap ℚ K3 qb⁻¹*y ^ N:=by
              have hqbK:algebraMap ℚ K3 qb ≠ 0:=hmap_ne qb hqb
              have hqz_map:algebraMap ℚ K3 qz =
                 -algebraMap ℚ K3 qa/algebraMap ℚ K3 qb:=by
                dsimp [qz]
                rw [map_div₀, map_neg]
              have hyN:y ^ N=-(algebraMap ℚ K3 qa)*y ^ R-algebraMap ℚ K3 qb:=by
                linear_combination hnorm
              rw [hyN]
              dsimp [z]
              rw [hqz_map, map_inv₀]
              field_simp [hqbK]
            have hz_eq:z ^ N=algebraMap ℚ_[3] K3 tp*(z-1) ^ R:=by
              have hyN_eq:y ^ N=algebraMap ℚ K3 qb*(z-1):=by
                rw [hz_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hqb, map_one, one_mul]
              calc
                z ^ N=(algebraMap ℚ K3 qz) ^ N*(y ^ R) ^ N:=by
                  dsimp [z]
                  rw [mul_pow]
                _=(algebraMap ℚ K3 qz) ^ N*(y ^ N) ^ R:=by
                  rw [← pow_mul, mul_comm R N, pow_mul]
                _=(algebraMap ℚ K3 qz) ^ N *
                      (algebraMap ℚ K3 qb*(z-1)) ^ R:=by rw [hyN_eq]
                _=(algebraMap ℚ K3 qz) ^ N*(algebraMap ℚ K3 qb) ^ R *
                      (z-1) ^ R:=by
                  rw [mul_pow]
                  ring
                _=algebraMap ℚ K3 t*(z-1) ^ R:=by
                  dsimp [t]
                  rw [map_mul, map_pow, map_pow]
                _=algebraMap ℚ_[3] K3 tp*(z-1) ^ R:=by
                  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[3] K3 t]
            have hzfix:(σ ^ 3) z=z :=
              local_claim hσ hRpos hRN hcop htp hz_eq
            have hrat:∀ q:ℚ, (σ ^ 3) (algebraMap ℚ K3 q)=algebraMap ℚ K3 q:=by
              intro q
              rw [IsScalarTower.algebraMap_apply ℚ ℚ_[3] K3 q]
              exact (σ ^ 3).commutes (algebraMap ℚ ℚ_[3] q)
            have hyRfix:(σ ^ 3) (y ^ R)=y ^ R:=by
              have hqzK:algebraMap ℚ K3 qz ≠ 0:=hmap_ne qz hqz
              have h:=hzfix
              dsimp [z] at h
              rw [map_mul, hrat qz] at h
              exact mul_left_cancel₀ hqzK h
            have hyN_eq:y ^ N=- algebraMap ℚ K3 qa*y ^ R-algebraMap ℚ K3 qb:=by
              linear_combination hnorm
            have hyNfix:(σ ^ 3) (y ^ N)=y ^ N:=by
              calc
                (σ ^ 3) (y ^ N)
                   =(σ ^ 3) ((- algebraMap ℚ K3 qa)*y ^ R-algebraMap ℚ K3 qb):=by
                        rw [hyN_eq]
                _=(- algebraMap ℚ K3 qa)*((σ ^ 3) (y ^ R))-algebraMap ℚ K3 qb:=by
                        rw [map_sub, map_mul, map_neg, hrat qa, hrat qb]
                _=y ^ N:=by
                        rw [hyRfix, hyN_eq]
            have hbez:(1:ℤ)=(N:ℤ)*Nat.gcdA N R+(R:ℤ)*Nat.gcdB N R:=by
              have h:=Nat.gcd_eq_gcd_ab N R
              rw [hcop.gcd_eq_one] at h
              exact h
            have hy_eq:y=(y ^ N) ^ (Nat.gcdA N R)*(y ^ R) ^ (Nat.gcdB N R):=by
              calc
                y=y ^ (1:ℤ):=(zpow_one y).symm
                _=y ^ ((N:ℤ)*Nat.gcdA N R+(R:ℤ)*Nat.gcdB N R):=by rw [← hbez]
                _=(y ^ ((N:ℤ)*Nat.gcdA N R)) *
                      (y ^ ((R:ℤ)*Nat.gcdB N R)):=by
                      rw [zpow_add₀ hy0]
                _=(y ^ N) ^ (Nat.gcdA N R)*(y ^ R) ^ (Nat.gcdB N R):=by
                      rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            have hyfix:(σ ^ 3) y=y:=by
              calc
                (σ ^ 3) y=(σ ^ 3) ((y ^ N) ^ (Nat.gcdA N R) *
                      (y ^ R) ^ (Nat.gcdB N R)):=by
                        conv_lhs=>rw [hy_eq]
                _=((σ ^ 3) (y ^ N)) ^ (Nat.gcdA N R) *
                      ((σ ^ 3) (y ^ R)) ^ (Nat.gcdB N R):=by
                        rw [map_mul, map_zpow₀, map_zpow₀]
                _=(y ^ N) ^ (Nat.gcdA N R)*(y ^ R) ^ (Nat.gcdB N R):=by
                        rw [hyNfix, hyRfix]
                _=y:=hy_eq.symm
            have hyfix_x:(σ ^ 3) (x ^ g)=x ^ g:=by simpa [y] using hyfix
            let ζ:K3:=(σ ^ 3) x/x
            have hζpow:ζ ^ g=1:=by
              have hpow:((σ ^ 3) x) ^ g=x ^ g:=by
                rw [← map_pow, hyfix_x]
              dsimp [ζ]
              rw [div_pow, hpow, div_self (pow_ne_zero g hx0)]
            refine ⟨ζ, ⟨g, hgpos, hζpow⟩, ?_⟩
            dsimp [ζ]
            field_simp [hx0]
theorem pow_fixes_rootsOfUnity {σ:Gal3} (hσ:σ ∈ Rsub) (m:ℕ) {ζ:K3} {k:ℕ}
    (hk:0 < k) (hζ:ζ ^ k=1):(σ ^ m) ζ=ζ:=by
  induction m with
  | zero=>rfl
  | succ m ih =>
    rw [pow_succ]
    show (σ ^ m) (σ ζ)=ζ
    rw [hσ.1.2 ζ k hk hζ, ih]
theorem cubes_commute_on_roots {σ τ:Gal3} (hσ:σ ∈ Rsub) (hτ:τ ∈ Rsub) {x:K3}
    (hx:x ∈ TrinomialRoots K3):(σ ^ 3) ((τ ^ 3) x)=(τ ^ 3) ((σ ^ 3) x):=by
  obtain ⟨ζσ, ⟨kσ, hkσ, hζσ⟩, hσx⟩:=R_cube_acts_by_root_of_unity hσ hx
  obtain ⟨ζτ, ⟨kτ, hkτ, hζτ⟩, hτx⟩:=R_cube_acts_by_root_of_unity hτ hx
  rw [hτx, hσx, map_mul, map_mul, pow_fixes_rootsOfUnity hσ 3 hkτ hζτ, hσx,
    pow_fixes_rootsOfUnity hτ 3 hkσ hζσ, hτx]
  ring
theorem cubes_commute_on_Tloc {σ τ:Gal3} (hσ:σ ∈ Rsub) (hτ:τ ∈ Rsub) {x:K3}
    (hx:x ∈ Tloc):(σ ^ 3) ((τ ^ 3) x)=(τ ^ 3) ((σ ^ 3) x):=by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy=>exact cubes_commute_on_roots hσ hτ hy
  | algebraMap q =>
    have h1:∀ (ρ:Gal3) (q:ℚ), ρ (algebraMap ℚ K3 q)=algebraMap ℚ K3 q:=fun ρ q=>by
      simp
    simp only [h1]
  | add a b _ _ iha ihb=>simp only [map_add, iha, ihb]
  | inv a _ iha=>simp only [map_inv₀, iha]
  | mul a b _ _ iha ihb=>simp only [map_mul, iha, ihb]
end Mo214693Skel
