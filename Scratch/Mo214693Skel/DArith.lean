import Mo214693Skel.WGroup
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
noncomputable def Qur:IntermediateField ℚ_[3] K3 :=
  IntermediateField.adjoin ℚ_[3] {z:K3|∃ n:ℕ,0<n ∧ ¬ 3 ∣ n ∧ z^n=1}
noncomputable def Wit.D (W:Wit):IntermediateField ℚ_[3] K3 :=
  IntermediateField.adjoin ℚ_[3] {W.θ}
lemma Wit.exists_sqrt_neg_59_D (W:Wit) :
    ∃ s ∈ W.D,s^2=-59:=by
  obtain ⟨sQ,hsQ⟩:=exists_sqrt_neg_59_Q3
  refine ⟨algebraMap ℚ_[3] K3 sQ,W.D.algebraMap_mem sQ,?_⟩
  have h59:algebraMap ℚ_[3] K3 (59:ℚ_[3])=(59:K3) :=
    (map_ofNat (algebraMap ℚ_[3] K3) 59).symm
  calc
    (algebraMap ℚ_[3] K3 sQ)^2=algebraMap ℚ_[3] K3 (sQ^2):=by rw[map_pow]
    _=algebraMap ℚ_[3] K3 (-59:ℚ_[3]):=by rw[hsQ]
    _=-59:=by rw[map_neg,h59]
noncomputable def Wit.thetaD (W:Wit):W.D :=
  ⟨W.θ,IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)⟩
lemma Wit.thetaD_cubic (W:Wit) :
    W.thetaD^3+2*W.thetaD-1=0:=by
  apply Subtype.ext
  change (W.θ:K3)^3+2*W.θ-1=0
  exact W.hθ
noncomputable def Wit.DInt (W:Wit):Subring W.D where
  carrier:={x|nrm (x:K3) ≤ 1}
  zero_mem':=by
    change nrm ((0:W.D):K3) ≤ 1
    rw[nrm_eq_norm]
    simp
  one_mem':=by
    change nrm ((1:W.D):K3) ≤ 1
    rw[nrm_eq_norm]
    norm_num
  add_mem':=by
    intro a b ha hb
    change nrm ((a:K3)+(b:K3)) ≤ 1
    change nrm (a:K3) ≤ 1 at ha
    change nrm (b:K3) ≤ 1 at hb
    rw[nrm_eq_norm] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  mul_mem':=by
    intro a b ha hb
    change nrm ((a:K3)*(b:K3)) ≤ 1
    change nrm (a:K3) ≤ 1 at ha
    change nrm (b:K3) ≤ 1 at hb
    rw[nrm_eq_norm] at ha hb ⊢
    rw[norm_mul]
    have ha0:0 ≤ ‖(b:K3)‖:=norm_nonneg _
    exact mul_le_one₀ ha ha0 hb
  neg_mem':=by
    intro a ha
    change nrm (-(a:K3)) ≤ 1
    change nrm (a:K3) ≤ 1 at ha
    rw[nrm_eq_norm] at ha ⊢
    rw[norm_neg]
    exact ha
noncomputable def Wit.DMax (W:Wit):Ideal W.DInt where
  carrier:={x|nrm ((x:W.DInt):K3)<1}
  zero_mem':=by
    change nrm ((0:W.DInt):K3)<1
    rw[nrm_eq_norm]
    norm_num
  add_mem':=by
    intro a b ha hb
    change nrm ((a:K3)+(b:K3))<1
    change nrm (a:K3)<1 at ha
    change nrm (b:K3)<1 at hb
    rw[nrm_eq_norm] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem':=by
    intro a x hx
    change nrm ((a:K3)*(x:K3))<1
    have ha:nrm (a:K3) ≤ 1:=a.2
    change nrm (x:K3)<1 at hx
    rw[nrm_eq_norm] at hx ha ⊢
    rw[norm_mul]
    have hx0:0 ≤ ‖(x:K3)‖:=norm_nonneg _
    calc
      ‖(a:K3)‖*‖(x:K3)‖ ≤ 1*‖(x:K3)‖ :=
        mul_le_mul_of_nonneg_right ha hx0
      _=‖(x:K3)‖:=one_mul _
      _<1:=hx
lemma Wit.mem_DMax_iff {W:Wit} {x:W.DInt} :
    x ∈ W.DMax ↔ nrm ((x:W.DInt):K3)<1:=Iff.rfl
lemma Wit.mem_DInt_iff {W:Wit} {x:W.DInt} :
    nrm ((x:W.DInt):K3) ≤ 1:=x.2
noncomputable def Wit.DIntToK3 (W:Wit):W.DInt →+* K3 :=
  (W.D.val).toRingHom.comp W.DInt.subtype
lemma Wit.DInt_coe_nat (W:Wit) (n:ℕ) :
    (((n:W.DInt):W.D):K3)=(n:K3):=by
  change Wit.DIntToK3 W (n:W.DInt)=(n:K3)
  exact map_natCast (Wit.DIntToK3 W) n
lemma Wit.nrm_algebraMap_Q3_le_one (W:Wit) (q:ℚ_[3]) (hq:‖q‖ ≤ 1) :
    nrm (algebraMap ℚ_[3] K3 q) ≤ 1:=by
  change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 q) ≤ 1
  rw[spectralNorm_extends]
  exact hq
noncomputable def Wit.z3DInt (W:Wit) (a:ℤ_[3]):W.DInt :=
  ⟨algebraMap ℚ_[3] W.D (a:ℚ_[3]),by
    change spectralNorm ℚ_[3] K3
      (algebraMap ℚ_[3] K3 (a:ℚ_[3])) ≤ 1
    rw[spectralNorm_extends]
    exact a.2
  ⟩
lemma Wit.z3DInt_coe_WD (W:Wit) (a:ℤ_[3]) :
    ((W.z3DInt a:W.DInt):W.D)=algebraMap ℤ_[3] W.D a:=by
  change algebraMap ℚ_[3] W.D (a:ℚ_[3])=algebraMap ℤ_[3] W.D a
  rw[IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] W.D a]
  rfl
lemma Wit.z3DInt_coe_K3 (W:Wit) (a:ℤ_[3]) :
    ((W.z3DInt a:W.DInt):K3)=algebraMap ℚ_[3] K3 (a:ℚ_[3]):=rfl
lemma Wit.z3DInt_add (W:Wit) (a b:ℤ_[3]) :
    W.z3DInt (a+b)=W.z3DInt a+W.z3DInt b:=by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (a+b) =
    ((W.z3DInt a:W.DInt):W.D)+((W.z3DInt b:W.DInt):W.D)
  rw[W.z3DInt_coe_WD,W.z3DInt_coe_WD,map_add]
lemma Wit.z3DInt_mul (W:Wit) (a b:ℤ_[3]) :
    W.z3DInt (a*b)=W.z3DInt a*W.z3DInt b:=by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (a*b) =
    ((W.z3DInt a:W.DInt):W.D)*((W.z3DInt b:W.DInt):W.D)
  rw[W.z3DInt_coe_WD,W.z3DInt_coe_WD,map_mul]
lemma Wit.z3DInt_one (W:Wit) :
    W.z3DInt 1=(1:W.DInt):=by
  apply Subtype.ext
  rw[W.z3DInt_coe_WD]
  exact map_one (algebraMap ℤ_[3] W.D)
lemma Wit.z3DInt_zero (W:Wit) :
    W.z3DInt 0=(0:W.DInt):=by
  apply Subtype.ext
  rw[W.z3DInt_coe_WD]
  exact map_zero (algebraMap ℤ_[3] W.D)
lemma Wit.z3DInt_neg (W:Wit) (a:ℤ_[3]) :
    W.z3DInt (-a)=-W.z3DInt a:=by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (-a)=-((W.z3DInt a:W.DInt):W.D)
  rw[W.z3DInt_coe_WD,map_neg]
lemma Wit.z3DInt_sub (W:Wit) (a b:ℤ_[3]) :
    W.z3DInt (a-b)=W.z3DInt a-W.z3DInt b:=by
  rw[sub_eq_add_neg,W.z3DInt_add,W.z3DInt_neg,sub_eq_add_neg]
lemma Wit.z3DInt_natCast (W:Wit) (n:ℕ) :
    W.z3DInt (n:ℤ_[3])=(n:W.DInt):=by
  apply Subtype.ext
  change algebraMap ℤ_[3] W.D (n:ℤ_[3])=((n:W.DInt):W.D)
  rw[map_natCast]
  rfl
lemma Wit.DMax_isMaximal (W:Wit):(W.DMax).IsMaximal:=by
  rw[Ideal.isMaximal_iff]
  constructor
  · intro h1
    have h1':nrm (((1:W.DInt):W.D):K3)<1:=h1
    change nrm (1:K3)<1 at h1'
    rw[nrm_eq_norm,norm_one] at h1'
    norm_num at h1'
  · intro J x hle hx_not hxJ
    have hxle:nrm ((x:W.DInt):K3) ≤ 1:=x.2
    have hxge:¬ nrm ((x:W.DInt):K3)<1:=hx_not
    have hxnorm:nrm ((x:W.DInt):K3)=1:=by
      have:1 ≤ nrm ((x:W.DInt):K3):=le_of_not_gt hxge
      exact le_antisymm hxle this
    have hxne:((x:W.DInt):W.D) ≠ 0:=by
      intro hx0
      have hx0K:((x:W.DInt):K3)=0:=congrArg (fun z:W.D=>(z:K3)) hx0
      have hzero:nrm ((x:W.DInt):K3)=0:=by
        rw[hx0K,nrm_eq_norm]
        simp
      rw[hzero] at hxnorm
      norm_num at hxnorm
    have hxneK:((x:W.DInt):K3) ≠ 0:=by
      simpa using hxne
    let yD:W.D:=((x:W.DInt):W.D)⁻¹
    have hyDnorm:nrm (yD:K3) ≤ 1:=by
      change nrm ((((x:W.DInt):W.D):K3)⁻¹) ≤ 1
      rw[nrm_eq_norm,norm_inv]
      have hxnormR:‖(((x:W.DInt):W.D):K3)‖=1:=by
        rw[← nrm_eq_norm]
        exact hxnorm
      rw[hxnormR]
      norm_num
    let y:W.DInt:=⟨yD,hyDnorm⟩
    have hxy:x*y=1:=by
      apply Subtype.ext
      apply Subtype.ext
      change (((x:W.DInt):W.D):K3)*((((x:W.DInt):W.D)⁻¹):K3)=1
      exact mul_inv_cancel₀ hxneK
    rw[← hxy]
    exact J.mul_mem_right y hxJ
instance (W:Wit):(W.DMax).IsMaximal:=Wit.DMax_isMaximal W
noncomputable abbrev Wit.resField (W:Wit):Type:=W.DInt ⧸ W.DMax
noncomputable instance (W:Wit):Field (Wit.resField W) :=
  Ideal.Quotient.field W.DMax
lemma Wit.three_mem_DMax (W:Wit):(3:W.DInt) ∈ W.DMax:=by
  change nrm (((3:W.DInt):W.D):K3)<1
  have h3eq:(((3:W.DInt):W.D):K3) =
      algebraMap ℚ_[3] K3 (3:ℚ_[3]):=by
    change (3:K3)=(3:K3)
    rfl
  rw[h3eq]
  rw[nrm_eq_norm]
  exact (show spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 (3:ℚ_[3]))<1 by
    rw[spectralNorm_extends]
    have h:‖((3:ℕ):ℚ_[3])‖<1:=by
      rw[Padic.norm_natCast_lt_one_iff]
    simpa using h)
lemma Wit.resField_charP_three (W:Wit):CharP (Wit.resField W) 3:=by
  have hzero:(3:Wit.resField W)=0:=by
    change (3:W.DInt ⧸ W.DMax)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr W.three_mem_DMax
  exact (CharP.charP_iff_prime_eq_zero (by norm_num:Nat.Prime 3)).mpr hzero
instance (W:Wit):CharP (Wit.resField W) 3:=W.resField_charP_three
noncomputable instance (W:Wit):Algebra (ZMod 3) (Wit.resField W) :=
  ZMod.algebra (Wit.resField W) 3
lemma Wit.nrm_theta_le_one (W:Wit):nrm W.θ ≤ 1:=by
  rw[nrm_eq_norm]
  have h2:‖(2:K3)‖=1:=by
    have h2q:‖((2:ℕ):ℚ_[3])‖=1:=by
      rw[Padic.norm_natCast_eq_one_iff]
      norm_num
    have hmap:(2:K3)=algebraMap ℚ_[3] K3 (2:ℚ_[3]):=by
      exact (map_ofNat (algebraMap ℚ_[3] K3) 2).symm
    calc
      ‖(2:K3)‖=‖algebraMap ℚ_[3] K3 (2:ℚ_[3])‖:=by rw[hmap]
      _=‖(2:ℚ_[3])‖:=by
        change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 (2:ℚ_[3]))=_
        rw[spectralNorm_extends]
      _=1:=by simpa using h2q
  by_contra hnot
  have hr:1<‖W.θ‖:=lt_of_not_ge hnot
  have hθ3:W.θ^3=1-2*W.θ:=by linear_combination W.hθ
  have hmax:max (1:ℝ) ‖W.θ‖=‖W.θ‖:=max_eq_right (le_of_lt hr)
  have hle:‖W.θ‖^3 ≤ max (1:ℝ) ‖W.θ‖:=by
    calc
      ‖W.θ‖^3=‖((W.θ^3:K3))‖:=by rw[norm_pow]
      _=‖(1:K3)-2*W.θ‖:=by rw[hθ3]
      _=‖(1:K3)+(-(2*W.θ))‖:=by rw[sub_eq_add_neg]
      _ ≤ max ‖(1:K3)‖ ‖(-(2*W.θ))‖:=IsUltrametricDist.norm_add_le_max _ _
      _=max 1 ‖(2:K3)*W.θ‖:=by rw[norm_one,norm_neg]
      _=max 1 (‖(2:K3)‖*‖W.θ‖):=by rw[norm_mul]
      _=max 1 ‖W.θ‖:=by rw[h2,one_mul]
  rw[hmax] at hle
  have hsq:1<‖W.θ‖^2:=by nlinarith[hr]
  have hcube:‖W.θ‖<‖W.θ‖^3:=by
    have hpos:0<‖W.θ‖:=by linarith
    have hmul:=mul_lt_mul_of_pos_left hsq hpos
    nlinarith[hmul,show ‖W.θ‖^3=‖W.θ‖*‖W.θ‖^2 by ring]
  linarith
lemma Wit.nrm_theta_eq_one (W:Wit):nrm W.θ=1:=by
  have hle:=W.nrm_theta_le_one
  rw[nrm_eq_norm] at hle ⊢
  apply le_antisymm hle
  by_contra hnot
  have hrlt:‖W.θ‖<1:=lt_of_not_ge hnot
  have hθsum:W.θ^3+2*W.θ=1:=by linear_combination W.hθ
  have h2:‖(2:K3)‖=1:=by
    rw[← nrm_eq_norm]
    exact nrm_two
  have hle1:(1:ℝ) ≤ max (‖W.θ‖^3) ‖W.θ‖:=by
    calc
      (1:ℝ)=‖(1:K3)‖:=by rw[norm_one]
      _=‖W.θ^3+2*W.θ‖:=by rw[← hθsum]
      _ ≤ max ‖W.θ^3‖ ‖(2:K3)*W.θ‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _=max (‖W.θ‖^3) ‖W.θ‖:=by rw[norm_pow,norm_mul,h2,one_mul]
  have hcube:‖W.θ‖^3<1 :=
    pow_lt_one₀ (norm_nonneg _) hrlt (by norm_num:(3:ℕ) ≠ 0)
  have hmax:max (‖W.θ‖^3) ‖W.θ‖<1:=max_lt hcube hrlt
  linarith
lemma Wit.nrm_one_add_theta_eq_one (W:Wit):nrm (1+W.θ)=1:=by
  rw[nrm_eq_norm]
  have hθnorm:‖W.θ‖=1:=by
    rw[← nrm_eq_norm]
    exact W.nrm_theta_eq_one
  apply le_antisymm
  · calc
      ‖(1:K3)+W.θ‖ ≤ max ‖(1:K3)‖ ‖W.θ‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _=1:=by rw[norm_one,hθnorm,max_self]
  · by_contra hnot
    have hu_lt:‖(1:K3)+W.θ‖<1:=lt_of_not_ge hnot
    let u:K3:=1+W.θ
    have hu_eq:u=1+W.θ:=rfl
    have h4eq:(4:K3)=u^3-3*u^2+5*u:=by
      dsimp[u]
      linear_combination -W.hθ
    have h4norm:‖(4:K3)‖=1:=by
      rw[← nrm_eq_norm]
      exact nrm_four
    have h3norm:‖(3:K3)‖<1:=by
      rw[← nrm_eq_norm]
      exact nrm_three_lt_one
    have h5norm:‖(5:K3)‖=1:=by
      rw[← nrm_eq_norm]
      exact nrm_five
    have hu3:‖u^3‖<1:=by
      rw[norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hu_lt (by norm_num:(3:ℕ) ≠ 0)
    have hu2le:‖u^2‖ ≤ 1:=by
      rw[norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (le_of_lt hu_lt)
    have hterm2:‖-(3*u^2)‖<1:=by
      rw[norm_neg,norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h3norm hu2le
    have hterm3:‖5*u‖<1:=by
      rw[norm_mul]
      have hu:=hu_eq
      rw[hu_eq]
      change ‖(5:K3)‖*‖u‖<1
      rw[h5norm,one_mul]
      exact hu_lt
    have hsum1:‖u^3+(-(3*u^2))‖<1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu3 hterm2)
    have hsum2:‖(u^3+(-(3*u^2)))+5*u‖<1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsum1 hterm3)
    have h4lt:‖(4:K3)‖<1:=by
      rw[h4eq]
      simpa[sub_eq_add_neg,add_assoc] using hsum2
    linarith
noncomputable def Wit.thetaInt (W:Wit):W.DInt :=
  ⟨⟨W.θ,IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)⟩,W.nrm_theta_le_one⟩
noncomputable def Wit.thetaRes (W:Wit):Wit.resField W :=
  Ideal.Quotient.mk W.DMax W.thetaInt
noncomputable def Wit.aInt (W:Wit) (i j:ℕ):W.DInt :=
  W.thetaInt^i*(1+W.thetaInt)^j
lemma Wit.aInt_val (W:Wit) (i j:ℕ) :
    ((W.aInt i j:W.DInt):K3)=W.θ^i*(1+W.θ)^j:=by
  simp[Wit.aInt,Wit.thetaInt,map_mul,map_pow,map_add,map_one]
lemma Wit.aRes_eq (W:Wit) (i j:ℕ) :
    Ideal.Quotient.mk W.DMax (W.aInt i j) =
      W.thetaRes^i*(1+W.thetaRes)^j:=by
  change Ideal.Quotient.mk W.DMax
    (W.thetaInt^i*(1+W.thetaInt)^j)=_
  simp[Wit.thetaRes,map_mul,map_pow,map_add,map_one]
lemma Wit.nrm_a_eq_one (W:Wit) (i j:ℕ) :
    nrm (W.θ^i*(1+W.θ)^j)=1:=by
  rw[nrm_eq_norm,norm_mul,norm_pow,norm_pow]
  have hθ:‖W.θ‖=1:=by
    rw[← nrm_eq_norm]
    exact W.nrm_theta_eq_one
  have h1θ:‖1+W.θ‖=1:=by
    rw[← nrm_eq_norm]
    exact W.nrm_one_add_theta_eq_one
  rw[hθ,h1θ]
  norm_num
lemma fixes_Qur {σ:Gal3} (hσ:σ ∈ Rsub) {z:K3} (hz:z ∈ Qur):σ z=z:=by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n,hn,hndvd,hy1⟩
      exact hσ.1.2 y n hn hy1
  | algebraMap q=>exact σ.commutes q
  | add a b ha hb iha ihb=>rw[map_add,iha,ihb]
  | inv a ha iha=>rw[map_inv₀,iha]
  | mul a b ha hb iha ihb=>rw[map_mul,iha,ihb]
lemma fixes_Qur_of_Vsub {σ:Gal3} (hσ:σ ∈ Vsub) {z:K3} (hz:z ∈ Qur):σ z=z:=by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n,hn,hndvd,hy1⟩
      exact (mem_Vsub.mp hσ).2 y n hn hy1
  | algebraMap q=>exact σ.commutes q
  | add a b ha hb iha ihb=>rw[map_add,iha,ihb]
  | inv a ha iha=>rw[map_inv₀,iha]
  | mul a b ha hb iha ihb=>rw[map_mul,iha,ihb]
lemma conj_mem_Vsub {g σ:Gal3} (hσ:σ ∈ Vsub):g*σ*g⁻¹ ∈ Vsub:=by
  rw[mem_Vsub] at hσ ⊢
  constructor
  · intro x hx
    have hy:g⁻¹ x ≠ 0:=by
      intro h0
      apply hx
      have h:=congrArg (fun z=>g z) h0
      simpa using h
    have hwild:nrm (σ (g⁻¹ x)/(g⁻¹ x)-1)<1:=hσ.1 (g⁻¹ x) hy
    have heq:(g*σ*g⁻¹) x/x-1 =
        g (σ (g⁻¹ x)/(g⁻¹ x)-1):=by
      change g (σ (g⁻¹ x))/x-1 =
        g (σ (g⁻¹ x)/(g⁻¹ x)-1)
      have hx':x=g (g⁻¹ x):=by simp
      rw[hx']
      simp[map_sub,map_div₀]
    rw[heq,nrm_sigma]
    exact hwild
  · intro z n hn hz
    have hz':(g⁻¹ z)^n=1:=by
      calc
        (g⁻¹ z)^n=g⁻¹ (z^n):=by rw[map_pow]
        _=g⁻¹ 1:=by rw[hz]
        _=1:=map_one _
    have hfix:=hσ.2 (g⁻¹ z) n hn hz'
    change g (σ (g⁻¹ z))=z
    rw[hfix]
    simp
noncomputable def Wit.cθ (W:Wit):K3:=W.α^3
noncomputable def Wit.c1 (W:Wit):K3:=∏ i:ZMod 9,W.β i
lemma Wit.theta_ne_zero (W:Wit):W.θ ≠ 0:=by
  intro h
  have hh:=W.hθ
  rw[h] at hh
  norm_num at hh
lemma Wit.theta_ne_neg_one (W:Wit):W.θ ≠ -1:=by
  intro h
  have hh:=W.hθ
  rw[h] at hh
  norm_num at hh
lemma Wit.alpha_ne_zero (W:Wit):W.α ≠ 0:=by
  intro h
  apply W.theta_ne_zero
  rw[← W.hα,h]
  simp
lemma Wit.cθ_ne_zero (W:Wit):W.cθ ≠ 0:=by
  intro h
  apply W.alpha_ne_zero
  have h3:W.α^3=0:=by simpa[Wit.cθ] using h
  exact (pow_eq_zero_iff (by norm_num:3 ≠ 0)).mp h3
lemma Wit.beta_ne_zero (W:Wit) (i:ZMod 9):W.β i ≠ 0:=by
  intro hβ0
  have h1:W.ζ^i.val*W.α=-1:=by
    have h:=W.hβ i
    rw[hβ0] at h
    have h0:(0:K3)=1+W.ζ^i.val*W.α:=by simpa using h
    linear_combination -h0
  have hpow:(W.ζ^i.val*W.α)^9=W.θ:=by
    rw[mul_pow,W.hα]
    have hζ9:(W.ζ^i.val)^9=1:=by
      rw[← pow_mul]
      have h:i.val*9=9*i.val:=by ring
      rw[h,pow_mul,W.hζ.pow_eq_one,one_pow]
    rw[hζ9,one_mul]
  have hneg:(W.ζ^i.val*W.α)^9=(-1:K3)^9:=by rw[h1]
  rw[hpow] at hneg
  norm_num at hneg
  exact W.theta_ne_neg_one hneg
lemma Wit.c1_ne_zero (W:Wit):W.c1 ≠ 0:=by
  change (∏ i:ZMod 9,W.β i) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>W.beta_ne_zero i)
lemma Wit.omega_pow_add (W:Wit) (x y:ZMod 3) :
    W.ω^(x+y).val=W.ω^x.val*W.ω^y.val:=by
  rw[← pow_add]
  have hmod:(x+y).val ≡ x.val+y.val[MOD 3]:=by
    rw[← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp[ZMod.natCast_zmod_val]
  exact pow_eq_pow_of_modEq hmod W.hω.pow_eq_one
lemma Wit.zeta_pow_add (W:Wit) (x y:ZMod 9) :
    W.ζ^(x+y).val=W.ζ^x.val*W.ζ^y.val:=by
  rw[← pow_add]
  have hmod:(x+y).val ≡ x.val+y.val[MOD 9]:=by
    rw[← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp[ZMod.natCast_zmod_val]
  exact pow_eq_pow_of_modEq hmod W.hζ.pow_eq_one
lemma Wit.omega_prod_val (W:Wit) {ι:Type*} (t:Finset ι) (f:ι → ZMod 3) :
    (∏ i ∈ t,W.ω^(f i).val)=W.ω^(∑ i ∈ t,f i).val:=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp
  | insert a t ha ih =>
      rw[Finset.prod_insert ha,Finset.sum_insert ha,ih]
      rw[← W.omega_pow_add (f a) (∑ i ∈ t,f i)]
lemma Wit.zeta_pow_eq_zmod (W:Wit) {a b:ℕ} (h:W.ζ^a=W.ζ^b) :
    (a:ZMod 9)=(b:ZMod 9):=by
  have ha:W.ζ^a=W.ζ^(a % 9) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq a 9).symm W.hζ.pow_eq_one
  have hb:W.ζ^b=W.ζ^(b % 9) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq b 9).symm W.hζ.pow_eq_one
  have hres:W.ζ^(a % 9)=W.ζ^(b % 9):=by
    rw[← ha,h,hb]
  have hmodval:a % 9=b % 9 :=
    W.hζ.pow_inj (Nat.mod_lt a (by norm_num)) (Nat.mod_lt b (by norm_num)) hres
  exact (ZMod.natCast_eq_natCast_iff a b 9).mpr hmodval
lemma Wit.prod_one_add_zeta (W:Wit) :
    (∏ i:ZMod 9,(1+W.ζ^i.val*W.α))=1+W.α^9:=by
  have hpoly:=X_pow_sub_C_eq_prod (R:=K3) W.hζ (α:=W.α) (a:=W.α^9)
    (by norm_num:0<9) rfl
  have heval:=congrArg (Polynomial.eval (-1:K3)) hpoly
  simp only[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_mul] at heval
  have hrange:(∏ i ∈ Finset.range 9,(-1-W.ζ^i*W.α))=-1-W.α^9:=by
    have h:=heval.symm
    norm_num at h
    exact h
  have hZtoRange:(∏ i:ZMod 9,(1+W.ζ^i.val*W.α)) =
      ∏ i ∈ Finset.range 9,(1+W.ζ^i*W.α):=by
    refine Finset.prod_bij (s:=Finset.univ) (t:=Finset.range 9)
      (f:=fun i:ZMod 9=>1+W.ζ^i.val*W.α)
      (g:=fun i:ℕ=>1+W.ζ^i*W.α)
      (fun i _=>i.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a _ b _ h
      exact ZMod.val_injective 9 h
    · intro b hb
      refine ⟨(b:ZMod 9),Finset.mem_univ _,?_⟩
      exact ZMod.val_cast_of_lt (Finset.mem_range.mp hb)
    · intro a _
      rfl
  have hneg:(∏ i ∈ Finset.range 9,(1+W.ζ^i*W.α)) =
      -∏ i ∈ Finset.range 9,(-1-W.ζ^i*W.α):=by
    have hfac:∀ i ∈ Finset.range 9,
        (1+W.ζ^i*W.α)=-( -1-W.ζ^i*W.α):=by
      intro i hi; ring
    rw[Finset.prod_congr rfl hfac,Finset.prod_neg,Finset.card_range]
    norm_num
  rw[hZtoRange,hneg,hrange]
  ring
lemma Wit.c1_pow_three (W:Wit):W.c1^3=1+W.θ:=by
  have hc1:W.c1^3=∏ i:ZMod 9,W.β i^3:=by
    change (∏ i:ZMod 9,W.β i)^3=∏ i:ZMod 9,W.β i^3
    rw[Finset.prod_pow]
  have hprod:(∏ i:ZMod 9,W.β i^3) =
      ∏ i:ZMod 9,(1+W.ζ^i.val*W.α):=by
    apply Finset.prod_congr rfl
    intro i _
    exact W.hβ i
  rw[hc1,hprod,W.prod_one_add_zeta,← W.hα]
theorem R_char_formulas (W:Wit) (ρ:Rsub →* Equiv.Perm (ZMod 9 × ZMod 3))
    (hρ:∀ (σ:Rsub) p,(σ:Gal3) (W.root p)=W.root (ρ σ p)) (σ:Rsub) :
    (σ:Gal3) W.cθ=W.ω^(chi1 (ρ σ)).val*W.cθ ∧
    (σ:Gal3) W.c1=W.ω^(chi2 (ρ σ)).val*W.c1:=by
  let p:Equiv.Perm (ZMod 9 × ZMod 3):=ρ σ
  let s:ZMod 9:=(p (0,0)).1
  let e:ZMod 9 → ZMod 3:=fun j=>(p (j,0)).2
  have hσζ:(σ:Gal3) W.ζ=W.ζ :=
    σ.2.1.2 W.ζ 9 (by norm_num) W.hζ.pow_eq_one
  have hβ0:(σ:Gal3) (W.β 0) =
      W.ω^(p (0,0)).2.val*W.β (p (0,0)).1:=by
    simpa[p,Wit.root] using hρ σ (0,0)
  have hαeq:(σ:Gal3) W.α=W.ζ^s.val*W.α:=by
    have hL:((σ:Gal3) (W.β 0))^3=1+(σ:Gal3) W.α:=by
      rw[← map_pow,W.hβ 0]
      simp[hσζ]
    have hR:(W.ω^(p (0,0)).2.val*W.β (p (0,0)).1)^3 =
        1+W.ζ^s.val*W.α:=by
      rw[mul_pow,← pow_mul,Nat.mul_comm,pow_mul,W.hω.pow_eq_one,one_pow,one_mul,
        W.hβ (p (0,0)).1]
    have hE:1+(σ:Gal3) W.α=1+W.ζ^s.val*W.α:=by
      rw[← hL,hβ0,hR]
    exact add_left_cancel hE
  have hβj:∀ j:ZMod 9,(σ:Gal3) (W.β j) =
      W.ω^(p (j,0)).2.val*W.β (p (j,0)).1:=by
    intro j
    simpa[p,Wit.root] using hρ σ (j,0)
  have hcoord1:∀ j:ZMod 9,(p (j,0)).1=j+s:=by
    intro j
    have hL:((σ:Gal3) (W.β j))^3 =
        1+W.ζ^j.val*(σ:Gal3) W.α:=by
      rw[← map_pow,W.hβ j,map_add,map_one,map_mul,map_pow,hσζ]
    have hR:(W.ω^(p (j,0)).2.val*W.β (p (j,0)).1)^3 =
        1+W.ζ^(p (j,0)).1.val*W.α:=by
      rw[mul_pow,← pow_mul,Nat.mul_comm,pow_mul,W.hω.pow_eq_one,one_pow,one_mul,
        W.hβ (p (j,0)).1]
    have hE:1+W.ζ^j.val*(σ:Gal3) W.α =
        1+W.ζ^(p (j,0)).1.val*W.α:=by
      rw[← hL,hβj j,hR]
    have hE':W.ζ^j.val*(σ:Gal3) W.α =
        W.ζ^(p (j,0)).1.val*W.α:=add_left_cancel hE
    rw[hαeq] at hE'
    have hz:W.ζ^j.val*W.ζ^s.val=W.ζ^(p (j,0)).1.val:=by
      apply mul_right_cancel₀ W.alpha_ne_zero
      calc
        (W.ζ^j.val*W.ζ^s.val)*W.α =
            W.ζ^j.val*(W.ζ^s.val*W.α):=by ring
        _=W.ζ^(p (j,0)).1.val*W.α:=hE'
    rw[← pow_add] at hz
    have hcast:=W.zeta_pow_eq_zmod hz
    rw[Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  have hp_act:∀ (j:ZMod 9) (k:ZMod 3),p (j,k)=(j+s,k+e j):=by
    intro j k
    have hroot_jk:=hρ σ (j,k)
    have hL:(σ:Gal3) (W.root (j,k))=W.root (j+s,k+e j):=by
      simp only[Wit.root]
      rw[map_mul]
      have hfix:(σ:Gal3) (W.ω^k.val)=W.ω^k.val:=by
        apply σ.2.1.2 (W.ω^k.val) 3 (by norm_num)
        rw[← pow_mul,mul_comm,pow_mul,W.hω.pow_eq_one,one_pow]
      rw[hfix,hβj j,hcoord1 j]
      dsimp only[e]
      rw[W.omega_pow_add k (p (j,0)).2]
      ring
    have hinj:=W.root_injective (hL.symm.trans hroot_jk)
    exact hinj.symm
  have hp:p=Wact s e:=by
    apply Equiv.ext
    rintro ⟨j,k⟩
    exact hp_act j k
  have hchi1:chi1 p=ZMod.castHom (by norm_num:3 ∣ 9) (ZMod 3) s:=by
    rw[hp]
    simp[chi1,Wact,s]
  have hchi2:chi2 p=∑ j:ZMod 9,e j:=by
    rw[hp]
    simp[chi2,Wact]
  have hα_cθ:(σ:Gal3) W.cθ=W.ω^s.val*W.cθ:=by
    change (σ:Gal3) (W.α^3)=_
    rw[map_pow,hαeq,mul_pow]
    congr 1
    rw[← pow_mul,show s.val*3=3*s.val by ring,pow_mul,W.hωζ.symm]
  have hβj':∀ j:ZMod 9,(σ:Gal3) (W.β j) =
      W.ω^(e j).val*W.β (j+s):=by
    intro j
    have h:=hβj j
    rw[hcoord1 j] at h
    exact h
  have hωs:W.ω^s.val=W.ω^(chi1 p).val:=by
    apply pow_eq_pow_of_modEq _ W.hω.pow_eq_one
    rw[← ZMod.natCast_eq_natCast_iff]
    rw[ZMod.natCast_zmod_val]
    rw[hchi1]
    exact (ZMod.natCast_val s).symm
  have hσc1:(σ:Gal3) W.c1=W.ω^(chi2 p).val*W.c1:=by
    change (σ:Gal3) (∏ j:ZMod 9,W.β j)=_
    rw[map_prod]
    have hprod:(∏ j:ZMod 9,(σ:Gal3) (W.β j)) =
        ∏ j:ZMod 9,(W.ω^(e j).val*W.β (j+s)):=by
      apply Finset.prod_congr rfl
      intro j _
      exact hβj' j
    rw[hprod,Finset.prod_mul_distrib]
    have hωprod:(∏ j:ZMod 9,W.ω^(e j).val)=W.ω^(∑ j:ZMod 9,e j).val:=by
      simpa using W.omega_prod_val Finset.univ e
    have hshift:(∏ j:ZMod 9,W.β (j+s))=∏ j:ZMod 9,W.β j:=by
      simpa[add_comm] using (Equiv.prod_comp (Equiv.addRight s) W.β)
    rw[hωprod,hshift,← hchi2]
    change W.ω^(chi2 p).val*(∏ j:ZMod 9,W.β j)=_
    rfl
  exact ⟨by rw[hα_cθ,hωs],by simpa[Wit.c1] using hσc1⟩
end Mo214693Skel
