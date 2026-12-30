import Mo214693Skel.RadicalCriterion
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
theorem mod9_not_cube (W:Wit) {F:Gal3} (hF:IsFrobLift F) (i j:ℕ)
    (hij:¬ (3 ∣ i ∧ 3 ∣ j)) :
    ¬ ∃ d ∈ W.D,d^3=F (W.θ^i*(1+W.θ)^j)/(W.θ^i*(1+W.θ)^j):=by
  rintro ⟨d,hdD,hd3⟩
  let aK:K3:=W.θ^i*(1+W.θ)^j
  have hd3':d^3=F aK/aK:=hd3
  have ha_norm:‖aK‖=1:=by
    rw[← nrm_eq_norm]
    exact W.nrm_a_eq_one i j
  have hFa_norm:‖F aK‖=1:=by
    rw[← nrm_eq_norm,nrm_sigma]
    exact W.nrm_a_eq_one i j
  have hdnorm_pow:‖d‖^3=1:=by
    rw[← norm_pow,hd3',norm_div,hFa_norm,ha_norm]
    norm_num
  have hdnorm:‖d‖=1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg d) (by norm_num:(3:ℕ) ≠ 0)).mp hdnorm_pow
  have ha_ne:aK ≠ 0:=by
    intro h
    rw[h,norm_zero] at ha_norm
    norm_num at ha_norm
  let dD:W.D:=⟨d,hdD⟩
  have hdnorm_le:nrm (dD:K3) ≤ 1:=by
    change nrm d ≤ 1
    rw[nrm_eq_norm,hdnorm]
  let dInt:W.DInt:=⟨dD,hdnorm_le⟩
  have hdInt_notMax:dInt ∉ W.DMax:=by
    intro hmem
    change nrm d < 1 at hmem
    rw[nrm_eq_norm,hdnorm] at hmem
    norm_num at hmem
  let uInt:W.DInt:=dInt^26
  have hres_d:(Ideal.Quotient.mk W.DMax dInt)^26=1 :=
    W.residue_pow_26_of_not_mem_DMax hdInt_notMax
  have hzero_u:Ideal.Quotient.mk W.DMax (uInt-1)=0:=by
    dsimp[uInt]
    rw[map_sub,map_pow,map_one,hres_d,sub_self]
  have hmax_u:uInt-1 ∈ W.DMax :=
    Ideal.Quotient.eq_zero_iff_mem.mp hzero_u
  obtain ⟨vD,hvD⟩:=W.exists_three_mul_of_adjoin_DMax
    (W.DInt_mem_adjoin_thetaD (uInt-1)) hmax_u
  have hu_eq:uInt=1+(3:W.DInt)*vD:=by
    linear_combination hvD
  let wInt:W.DInt:=(3:W.DInt)*(vD+3*vD^2+3*vD^3)
  have hwInt_max:wInt ∈ W.DMax:=by
    dsimp[wInt]
    exact W.DMax.mul_mem_right _ W.three_mem_DMax
  have hwrelD:uInt^3-1=(3:W.DInt)*wInt:=by
    rw[hu_eq]
    dsimp[wInt]
    ring
  obtain ⟨zTheta,hzTheta⟩:=W.F_maps_DInt F W.thetaInt
  obtain ⟨lTheta,hlTheta⟩:=W.F_maps_DInt F W.lThetaInt
  obtain ⟨lOne,hlOne⟩:=W.F_maps_DInt F W.lOnePlusThetaInt
  obtain ⟨lAEle,hlAEle⟩:=W.F_maps_DInt F (W.lAInt i j)
  have hF_lA_res:=W.res_of_F_lAInt hF i j hzTheta hlTheta hlOne hlAEle
  obtain ⟨aF,haF⟩:=W.F_maps_DInt F (W.aInt i j)
  have h3coe:(((3:W.DInt):W.D):K3)=(3:K3):=W.DInt_coe_nat 3
  have hthreeL_K:(3:K3)*((W.lAInt i j:W.DInt):K3) =
      (((W.aInt i j:W.DInt):K3))^26-1:=by
    have h:=congrArg (fun z:W.DInt=>((z:W.DInt):K3))
      (W.three_mul_lAInt i j)
    simpa[map_mul,map_pow,map_sub,map_one,map_ofNat,h3coe,
      Wit.aInt,Wit.thetaInt] using h
  have hFK:(3:K3)*F ((W.lAInt i j:W.DInt):K3) =
      (F ((W.aInt i j:W.DInt):K3))^26-1:=by
    have h:=congrArg F hthreeL_K
    simpa[map_mul,map_pow,map_sub,map_one,map_ofNat,h3coe] using h
  have hthreeF_K:(3:K3)*((lAEle:W.DInt):K3) =
      (((aF:W.DInt):K3))^26-1:=by
    rw[hlAEle,haF]
    exact hFK
  have hFaeq:F aK=aK*d^3:=by
    rw[hd3']
    field_simp[ha_ne]
  have haIntK_val:((W.aInt i j:W.DInt):K3)=aK:=W.aInt_val i j
  have haF_eq:((aF:W.DInt):K3) =
      ((W.aInt i j:W.DInt):K3)*d^3:=by
    calc
      ((aF:W.DInt):K3)=F ((W.aInt i j:W.DInt):K3):=haF
      _=F aK:=by rw[haIntK_val]
      _=aK*d^3:=hFaeq
      _=((W.aInt i j:W.DInt):K3)*d^3:=by rw[haIntK_val]
  have hpow_deq:(d^3)^26=(((uInt:W.DInt):K3))^3:=by
    dsimp[uInt]
    change (d^3)^26 =
      Wit.DIntToK3 W (dInt^26)^3
    rw[map_pow]
    change (d^3)^26=((((dInt:W.DInt):K3))^26)^3
    change (d^3)^26=(d^26)^3
    rw[show (d^3)^26=d^(3*26) by rw[pow_mul],
      show (d^26)^3=d^(26*3) by rw[pow_mul],
      show 3*26=26*3 by norm_num]
  have haInt26:(((W.aInt i j:W.DInt):K3))^26 =
      1+(3:K3)*((W.lAInt i j:W.DInt):K3):=by
    linear_combination -hthreeL_K
  have hwrelK:(((uInt:W.DInt):K3))^3-1 =
      (3:K3)*((wInt:W.DInt):K3):=by
    have h:=congrArg (fun z:W.DInt=>((z:W.DInt):K3)) hwrelD
    simpa[map_sub,map_pow,map_one,map_mul,map_ofNat,h3coe] using h
  have hmain3:(3:K3)*((lAEle:W.DInt):K3) =
      (3:K3)*(((W.lAInt i j:W.DInt):K3) *
          (((uInt:W.DInt):K3))^3+((wInt:W.DInt):K3)):=by
    calc
      (3:K3)*((lAEle:W.DInt):K3) =
          (((aF:W.DInt):K3))^26-1:=hthreeF_K
      _=((((W.aInt i j:W.DInt):K3))*d^3)^26-1:=by rw[haF_eq]
      _=((((W.aInt i j:W.DInt):K3))^26)*(d^3)^26-1:=by
          rw[mul_pow]
      _=(1+(3:K3)*((W.lAInt i j:W.DInt):K3)) *
            (((uInt:W.DInt):K3))^3-1:=by rw[haInt26,hpow_deq]
      _=(3:K3)*((W.lAInt i j:W.DInt):K3) *
            (((uInt:W.DInt):K3))^3 +
            ((((uInt:W.DInt):K3))^3-1):=by ring
      _=(3:K3)*((W.lAInt i j:W.DInt):K3) *
            (((uInt:W.DInt):K3))^3 +
            (3:K3)*((wInt:W.DInt):K3):=by rw[hwrelK]
      _=(3:K3)*(((W.lAInt i j:W.DInt):K3) *
            (((uInt:W.DInt):K3))^3+((wInt:W.DInt):K3)):=by ring
  have hmain:((lAEle:W.DInt):K3) =
      ((W.lAInt i j:W.DInt):K3)*(((uInt:W.DInt):K3))^3 +
        ((wInt:W.DInt):K3):=by
    exact mul_left_cancel₀ (show (3:K3) ≠ 0 by norm_num) hmain3
  have hu3K:(((uInt:W.DInt):K3))^3 =
      1+(3:K3)*((wInt:W.DInt):K3):=by
    linear_combination hwrelK
  have hdiffK:((lAEle:W.DInt):K3) -
      ((W.lAInt i j:W.DInt):K3) =
      ((wInt:W.DInt):K3) *
        (1+(3:K3)*((W.lAInt i j:W.DInt):K3)):=by
    rw[hmain,hu3K]
    ring
  let diffInt:W.DInt:=lAEle-W.lAInt i j
  have hdiffInt_eq:diffInt =
      wInt*(1+(3:W.DInt)*W.lAInt i j):=by
    apply Subtype.ext
    apply Subtype.ext
    change ((lAEle:W.DInt):K3) -
        ((W.lAInt i j:W.DInt):K3) =
      (((wInt*(1+(3:W.DInt)*W.lAInt i j):W.DInt)):K3)
    have hprod_val:(((wInt*(1+(3:W.DInt)*W.lAInt i j):W.DInt)):K3) =
        ((wInt:W.DInt):K3) *
          (1+(3:K3)*((W.lAInt i j:W.DInt):K3)):=by
      change Wit.DIntToK3 W (wInt*(1+(3:W.DInt)*W.lAInt i j)) =
        Wit.DIntToK3 W wInt *
          (1+(3:K3)*Wit.DIntToK3 W (W.lAInt i j))
      simp only[map_mul,map_add,map_one,map_ofNat,h3coe]
    rw[hprod_val]
    exact hdiffK
  have hdiffMax:diffInt ∈ W.DMax:=by
    rw[hdiffInt_eq]
    exact W.DMax.mul_mem_right _ hwInt_max
  have hquot:Ideal.Quotient.mk W.DMax lAEle =
      Ideal.Quotient.mk W.DMax (W.lAInt i j):=by
    have hzero:Ideal.Quotient.mk W.DMax diffInt=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hdiffMax
    have hsub:Ideal.Quotient.mk W.DMax diffInt =
        Ideal.Quotient.mk W.DMax lAEle -
          Ideal.Quotient.mk W.DMax (W.lAInt i j):=by
      dsimp[diffInt]
      rw[map_sub]
    rw[hsub] at hzero
    exact sub_eq_zero.mp hzero
  have hfixed:(Ideal.Quotient.mk W.DMax (W.lAInt i j))^3 =
      Ideal.Quotient.mk W.DMax (W.lAInt i j):=by
    rw[← hF_lA_res,hquot]
  exact (W.lA_res_not_fixed_by_cube i j hij) hfixed
end Mo214693Skel
