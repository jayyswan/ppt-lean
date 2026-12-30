import Mo214693Skel.VMoves
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
def IsFrobLift (F:Gal3):Prop :=
  (∀ x:K3,nrm x ≤ 1 → nrm (F x-x^3) < 1) ∧
  (∀ (z:K3) (n:ℕ),z^(3^n)=1 → F z=z)
lemma IsFrobLift.map_rootOfUnity_prime_to_three {F:Gal3} (hF:IsFrobLift F)
    {z:K3} {n:ℕ} (hn:0 < n) (hnd:¬ 3 ∣ n) (hz:z^n=1) :
    F z=z^3:=by
  have hznorm:‖z‖=1:=by
    have h:‖z‖^n=1:=by
      rw[← norm_pow,hz,norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h
  have hz0:z ≠ 0:=by
    intro h
    rw[h,zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  have hFzpow:(F z)^n=1:=by
    rw[← map_pow,hz,map_one]
  have hz3pow:(z^3)^n=1:=by
    rw[← pow_mul,mul_comm 3 n,pow_mul,hz,one_pow]
  have hz3ne:z^3 ≠ 0:=pow_ne_zero 3 hz0
  let w:K3:=F z/z^3
  have hwpow:w^n=1:=by
    dsimp[w]
    rw[div_pow,hFzpow,hz3pow,div_self one_ne_zero]
  have hz3norm:‖z^3‖=1:=by
    rw[norm_pow,hznorm,one_pow]
  have hclose:‖w-1‖ < 1:=by
    have hweq:w-1=(F z-z^3)/z^3:=by
      dsimp[w]
      field_simp[hz3ne]
    rw[hweq,norm_div,hz3norm]
    have hle:nrm z ≤ 1:=by
      rw[nrm_eq_norm,hznorm]
    have hlt:nrm (F z-z^3) < 1:=hF.1 z hle
    rw[div_one]
    simpa[nrm_eq_norm] using hlt
  have hw1:w=1:=rootOfUnity_eq_one_of_norm_sub_one_lt_one hn hnd hwpow hclose
  dsimp[w] at hw1
  rw[div_eq_iff hz3ne] at hw1
  simpa using hw1
lemma IsFrobLift.maps_Qur {F:Gal3} (hF:IsFrobLift F) {z:K3} (hz:z ∈ Qur) :
    F z ∈ Qur:=by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n,hn,hnd,hy1⟩
      have hFy:F y=y^3:=hF.map_rootOfUnity_prime_to_three hn hnd hy1
      rw[hFy]
      exact IntermediateField.subset_adjoin ℚ_[3]
        {z:K3|∃ n:ℕ,0 < n ∧ ¬ 3 ∣ n ∧ z^n=1}
        ⟨n,hn,hnd,by
          rw[← pow_mul,mul_comm 3 n,pow_mul,hy1,one_pow]⟩
  | algebraMap q =>
      rw[F.commutes q]
      exact Qur.algebraMap_mem q
  | add a b ha hb iha ihb =>
      rw[map_add]
      exact Qur.add_mem iha ihb
  | inv a ha iha =>
      rw[map_inv₀]
      exact Qur.inv_mem iha
  | mul a b ha hb iha ihb =>
      rw[map_mul]
      exact Qur.mul_mem iha ihb
lemma Wit.F_theta_cubic (W:Wit) (F:Gal3) :
    (F W.θ)^3+2*F W.θ-1=0:=by
  have h:=congrArg F W.hθ
  have h2:F (2:K3)=2:=map_ofNat F 2
  have h1:F (1:K3)=1:=map_one F
  simpa[map_add,map_sub,map_mul,map_pow,h2,h1] using h
lemma Wit.theta_discriminant_identity (W:Wit) :
    (3*W.θ^2+2)^2*(-3*W.θ^2-8)=-59:=by
  linear_combination (-27*W.θ^3-54*W.θ-27)*W.hθ
lemma Wit.gp_ne_zero (W:Wit):3*W.θ^2+2 ≠ 0:=by
  intro h
  have hdisc:=W.theta_discriminant_identity
  rw[h] at hdisc
  norm_num at hdisc
lemma Wit.root_cubic_eq_three (W:Wit) {s x:K3} (hs:s^2=-59)
    (hx:x^3+2*x-1=0) :
    x=W.θ ∨ x=(-W.θ+s/(3*W.θ^2+2))/2 ∨
      x=(-W.θ-s/(3*W.θ^2+2))/2:=by
  let gp:K3:=3*W.θ^2+2
  have hdisc:=W.theta_discriminant_identity
  have hgp0:gp ≠ 0:=by simpa[gp] using W.gp_ne_zero
  have hfactor:(x-W.θ)*(x^2+W.θ*x+(W.θ^2+2))=0:=by
    linear_combination hx-W.hθ
  rcases mul_eq_zero.mp hfactor with hxθ|hquad
  · left
    exact sub_eq_zero.mp hxθ
  · let rp:K3:=(-W.θ+s/gp)/2
    let rm:K3:=(-W.θ-s/gp)/2
    have hsum:rp+rm=-W.θ:=by
      dsimp[rp,rm]
      field_simp[hgp0]
      ring
    have hprod:rp*rm=W.θ^2+2:=by
      dsimp[rp,rm,gp]
      have hdisc_pos:(3*W.θ^2+2)^2*(3*W.θ^2+8)=59:=by
        linear_combination -hdisc
      have hgpsq:(3*W.θ^2+2)^2 ≠ 0 :=
        pow_ne_zero 2 W.gp_ne_zero
      have hratio:s^2/(3*W.θ^2+2)^2=-3*W.θ^2-8:=by
        rw[div_eq_iff hgpsq,hs]
        linear_combination hdisc_pos
      rw[show (-W.θ+s/(3*W.θ^2+2))/2 *
          ((-W.θ-s/(3*W.θ^2+2))/2) =
          ((-W.θ)^2 - (s/(3*W.θ^2+2))^2)/4 by ring]
      rw[div_pow,hratio]
      ring
    have hquadfact:(x-rp)*(x-rm)=0:=by
      have heq:(x-rp)*(x-rm) =
          x^2+W.θ*x+(W.θ^2+2):=by
        calc
          (x-rp)*(x-rm)=x^2 - (rp+rm)*x+rp*rm:=by ring
          _=x^2+W.θ*x+(W.θ^2+2):=by rw[hsum,hprod]; ring
      rw[heq,hquad]
    rcases mul_eq_zero.mp hquadfact with hxp|hxm
    · right; left
      have hxrp:=sub_eq_zero.mp hxp
      simpa[rp,gp] using hxrp
    · right; right
      have hxrm:=sub_eq_zero.mp hxm
      simpa[rm,gp] using hxrm
lemma Wit.F_theta_mem_D (W:Wit) (F:Gal3):F W.θ ∈ W.D:=by
  obtain ⟨s,hsD,hs⟩:=W.exists_sqrt_neg_59_D
  have hθD:W.θ ∈ W.D :=
    IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
  let θD:W.D:=⟨W.θ,hθD⟩
  let sD:W.D:=⟨s,hsD⟩
  let gpD:W.D:=3*θD^2+2
  have hgpD0:gpD ≠ 0:=by
    intro h
    apply W.gp_ne_zero
    have hv:=congrArg (fun z:W.D=>(z:K3)) h
    have h3:W.D.val (3:W.D)=(3:K3):=map_ofNat W.D.val 3
    have h2:W.D.val (2:W.D)=(2:K3):=map_ofNat W.D.val 2
    change (W.D.val gpD)=0 at hv
    simpa[gpD,θD,h3,h2,map_add,map_mul,map_pow] using hv
  let rpD:W.D:=(-θD+sD/gpD)/2
  let rmD:W.D:=(-θD-sD/gpD)/2
  have hcubic:(F W.θ)^3+2*F W.θ-1=0:=W.F_theta_cubic F
  rcases W.root_cubic_eq_three hs hcubic with h|h|h
  · rwa[h] at *
  · rw[h]
    have hval:((rpD:W.D):K3) =
        (-W.θ+s/(3*W.θ^2+2))/2:=by
      change W.D.val rpD=_
      simp[rpD,θD,sD,gpD,map_add,map_sub,map_mul,map_pow,map_div₀,
        map_inv₀,map_ofNat,map_neg,map_one]
    rw[← hval]
    exact rpD.2
  · rw[h]
    have hval:((rmD:W.D):K3) =
        (-W.θ-s/(3*W.θ^2+2))/2:=by
      change W.D.val rmD=_
      simp[rmD,θD,sD,gpD,map_add,map_sub,map_mul,map_pow,map_div₀,
        map_inv₀,map_ofNat,map_neg,map_one]
    rw[← hval]
    exact rmD.2
lemma Wit.F_maps_D (W:Wit) (F:Gal3) {z:K3} (hz:z ∈ W.D):F z ∈ W.D:=by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
      have hyθ:y=W.θ:=by simpa using hy
      rw[hyθ]
      exact W.F_theta_mem_D F
  | algebraMap q =>
      rw[F.commutes q]
      exact W.D.algebraMap_mem q
  | add a b ha hb iha ihb =>
      rw[map_add]
      exact W.D.add_mem iha ihb
  | inv a ha iha =>
      rw[map_inv₀]
      exact W.D.inv_mem iha
  | mul a b ha hb iha ihb =>
      rw[map_mul]
      exact W.D.mul_mem iha ihb
lemma Wit.F_maps_DInt (W:Wit) (F:Gal3) (x:W.DInt) :
    ∃ y:W.DInt,((y:W.DInt):K3)=F ((x:W.DInt):K3):=by
  have hmem:F ((x:W.DInt):K3) ∈ W.D:=by
    apply W.F_maps_D F
    exact x.1.2
  let yD:W.D:=⟨F ((x:W.DInt):K3),hmem⟩
  have hynorm:nrm (yD:K3) ≤ 1:=by
    change nrm (F ((x:W.DInt):K3)) ≤ 1
    rw[nrm_sigma]
    exact x.2
  refine ⟨⟨yD,hynorm⟩,?_⟩
  rfl
lemma Wit.F_preserves_quotient_eq (W:Wit) (F:Gal3) {a b:W.DInt}
    (hab:Ideal.Quotient.mk W.DMax a=Ideal.Quotient.mk W.DMax b)
    {ya yb:W.DInt}
    (hya:((ya:W.DInt):K3)=F ((a:W.DInt):K3))
    (hyb:((yb:W.DInt):K3)=F ((b:W.DInt):K3)) :
    Ideal.Quotient.mk W.DMax ya=Ideal.Quotient.mk W.DMax yb:=by
  have hmem:a-b ∈ W.DMax:=by
    have h0:Ideal.Quotient.mk W.DMax (a-b)=0:=by
      rw[map_sub,hab,sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hmemK:nrm (((a-b:W.DInt):W.D):K3) < 1:=hmem
  have hmemF:ya-yb ∈ W.DMax:=by
    change nrm (((ya-yb:W.DInt):W.D):K3) < 1
    have hdiff:(((ya-yb:W.DInt):W.D):K3) =
        F (((a-b:W.DInt):W.D):K3):=by
      have hsub1:(((ya-yb:W.DInt):W.D):K3) =
          ((ya:W.DInt):K3) - ((yb:W.DInt):K3):=by
        change Wit.DIntToK3 W (ya-yb)=Wit.DIntToK3 W ya-Wit.DIntToK3 W yb
        rw[map_sub]
      have hsub2:(((a-b:W.DInt):W.D):K3) =
          ((a:W.DInt):K3) - ((b:W.DInt):K3):=by
        change Wit.DIntToK3 W (a-b)=Wit.DIntToK3 W a-Wit.DIntToK3 W b
        rw[map_sub]
      calc
        (((ya-yb:W.DInt):W.D):K3) =
            ((ya:W.DInt):K3) - ((yb:W.DInt):K3):=hsub1
        _=F ((a:W.DInt):K3)-F ((b:W.DInt):K3):=by rw[hya,hyb]
        _=F (((a:W.DInt):K3) - ((b:W.DInt):K3)):=by rw[map_sub]
        _=F (((a-b:W.DInt):W.D):K3):=by rw[hsub2]
    rw[hdiff,nrm_sigma]
    exact hmemK
  have h0:Ideal.Quotient.mk W.DMax (ya-yb)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmemF
  rwa[map_sub,sub_eq_zero] at h0
lemma Wit.natCast_mk_eq_algebraMap (W:Wit) (n:ℕ) :
    Ideal.Quotient.mk W.DMax (n:W.DInt) =
      algebraMap (ZMod 3) (Wit.resField W) (n:ZMod 3):=by
  rw[map_natCast,← map_natCast (algebraMap (ZMod 3) (Wit.resField W)) n]
lemma Wit.z3DInt_mem_DMax_iff (W:Wit) (a:ℤ_[3]) :
    W.z3DInt a ∈ W.DMax ↔ ‖(a:ℚ_[3])‖ < 1:=by
  change nrm ((W.z3DInt a:W.DInt):K3) < 1 ↔ ‖(a:ℚ_[3])‖ < 1
  rw[Wit.z3DInt_coe_K3]
  change spectralNorm ℚ_[3] K3 (algebraMap ℚ_[3] K3 (a:ℚ_[3])) < 1 ↔ _
  rw[spectralNorm_extends]
lemma Wit.mk_z3DInt_eq (W:Wit) (a:ℤ_[3]) :
    Ideal.Quotient.mk W.DMax (W.z3DInt a) =
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod a):=by
  let n:ℕ:=a.zmodRepr
  have hdiffZ:‖a - (n:ℤ_[3])‖ < 1:=by
    simpa[n] using PadicInt.norm_sub_zmodRepr_lt_one a
  have hdiffQ:‖((a - (n:ℤ_[3]):ℤ_[3]):ℚ_[3])‖ < 1:=by
    rw[← PadicInt.norm_def]
    exact hdiffZ
  have hmem:W.z3DInt (a - (n:ℤ_[3])) ∈ W.DMax :=
    (W.z3DInt_mem_DMax_iff _).mpr hdiffQ
  have hzero:Ideal.Quotient.mk W.DMax
      (W.z3DInt (a - (n:ℤ_[3])))=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw[W.z3DInt_sub,map_sub] at hzero
  have heq_mk:Ideal.Quotient.mk W.DMax (W.z3DInt a) =
      Ideal.Quotient.mk W.DMax (W.z3DInt (n:ℤ_[3])) :=
    sub_eq_zero.mp hzero
  rw[heq_mk,W.z3DInt_natCast,W.natCast_mk_eq_algebraMap n]
  congr 1
lemma Wit.F_mem_DMax (W:Wit) {F:Gal3}
    (hFD:∀ x:W.DInt,∃ y:W.DInt,((y:W.DInt):K3)=F ((x:W.DInt):K3))
    {x:W.DInt} (hx:x ∈ W.DMax) :
    ∃ y:W.DInt,((y:W.DInt):K3)=F ((x:W.DInt):K3) ∧ y ∈ W.DMax:=by
  obtain ⟨y,hy⟩:=hFD x
  refine ⟨y,hy,?_⟩
  change nrm ((x:W.DInt):K3) < 1 at hx
  change nrm ((y:W.DInt):K3) < 1
  rw[hy,nrm_sigma]
  exact hx
lemma Wit.res_of_F_theta (W:Wit) {F:Gal3} (hF:IsFrobLift F)
    {z:W.DInt} (hz:((z:W.DInt):K3)=F ((W.thetaInt:W.DInt):K3)) :
    Ideal.Quotient.mk W.DMax z=W.thetaRes^3:=by
  have hdiff:(((z-W.thetaInt^3:W.DInt):W.D):K3) =
      F W.θ-W.θ^3:=by
    have hz':((z:W.DInt):K3)=F W.θ:=by
      simpa[Wit.thetaInt] using hz
    have hsub:(((z-W.thetaInt^3:W.DInt):W.D):K3) =
        ((z:W.DInt):K3)-W.θ^3:=by
      simp[Wit.thetaInt,map_sub,map_pow]
    rw[hsub,hz']
  have hθle:nrm W.θ ≤ 1:=le_of_eq W.nrm_theta_eq_one
  have hlt:=hF.1 W.θ hθle
  have hmem:z-W.thetaInt^3 ∈ W.DMax:=by
    change nrm (((z-W.thetaInt^3:W.DInt):W.D):K3) < 1
    rw[hdiff]
    exact hlt
  have h0:Ideal.Quotient.mk W.DMax (z-W.thetaInt^3)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw[map_sub,map_pow] at h0
  change Ideal.Quotient.mk W.DMax z - (Ideal.Quotient.mk W.DMax W.thetaInt)^3=0 at h0
  change Ideal.Quotient.mk W.DMax z-W.thetaRes^3=0 at h0
  exact sub_eq_zero.mp h0
private noncomputable abbrev PadicBaseRing:=ℤ_[3]
private noncomputable abbrev PadicIntegersClosure:=integralClosure PadicBaseRing K3
-- Source: lefttosolve2/open-math-agents proofs/mo-336218.lean (via LTS Wiki),
-- theorem Mo336218.padic_cyclotomic_frobenius,adapted from p=2 to p=3.
private theorem frob_norm_three:‖(3:K3)‖=1/3:=by
  simpa using congrArg (fun a:NNReal=>(a:ℝ))
    (PadicAlgCl.valuation_p 3)
private theorem padic_norm_max {x y:K3} (h:‖x‖ ≠ ‖y‖) :
    ‖x+y‖=max ‖x‖ ‖y‖ :=
  IsNonarchimedean.add_eq_max_of_ne' _ (PadicAlgCl.isNonarchimedean 3)
    (fun a=>(norm_neg a).symm) h
private lemma norm_add_eq_right_of_lt {x y:K3} (h:‖x‖ < ‖y‖) :
    ‖x+y‖=‖y‖:=by
  rw[padic_norm_max h.ne,max_eq_right h.le]
private lemma norm_add_eq_left_of_lt {x y:K3} (h:‖y‖ < ‖x‖) :
    ‖x+y‖=‖x‖:=by
  rw[padic_norm_max h.ne',max_eq_left h.le]
private lemma norm_sum3_eq_of_max_left {x y z:K3}
    (hy:‖y‖ < ‖x‖) (hz:‖z‖ < ‖x‖):‖x+y+z‖=‖x‖:=by
  have hyz:‖y+z‖ < ‖x‖ :=
    (IsUltrametricDist.norm_add_le_max y z).trans_lt (max_lt hy hz)
  rw[show x+y+z=x+(y+z) by ring,norm_add_eq_left_of_lt hyz]
private lemma norm_sum3_eq_of_max_right {x y z:K3}
    (hx:‖x‖ < ‖z‖) (hy:‖y‖ < ‖z‖):‖x+y+z‖=‖z‖:=by
  have hxy:‖x+y‖ < ‖z‖ :=
    (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  rw[show x+y+z=(x+y)+z by ring,norm_add_eq_right_of_lt hxy]
private lemma zpow_nonneg_of_le_one {r:ℝ} (hr0:0 < r) (hr1:r < 1)
    {m:ℤ} (h:r^m ≤ 1):0 ≤ m:=by
  have hs:=zpow_right_strictAnti₀ hr0 hr1
  exact hs.le_iff_ge.mp (by simpa using h)
private lemma zpow_lt_one_of_pos {r:ℝ} (hr0:0 < r) (hr1:r < 1)
    {m:ℤ} (hm:0 < m):r^m < 1:=by
  have hs:=zpow_right_strictAnti₀ hr0 hr1
  simpa using hs hm
private lemma combine_two {r:ℝ} (hr0:0 < r) (hr1:r < 1)
    {a b:K3} {ea eb:ℤ}
    (ha:a=0 ∨ ‖a‖=r^ea) (hb:b=0 ∨ ‖b‖=r^eb) (hab:ea ≠ eb) :
    (a+b=0 ∨ ∃ j:ℤ,‖a+b‖=r^j ∧ (j=ea ∨ j=eb)) ∧
    (‖a+b‖=max ‖a‖ ‖b‖) ∧
    (‖a+b‖ ≤ 1 → ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1):=by
  have hmax:‖a+b‖=max ‖a‖ ‖b‖:=by
    rcases ha with rfl|ha
    · simp
    rcases hb with rfl|hb
    · simp
    have hne:‖a‖ ≠ ‖b‖:=by
      intro he
      rw[ha,hb] at he
      exact hab ((zpow_right_inj₀ hr0 hr1.ne).mp he)
    exact padic_norm_max hne
  refine ⟨?_,hmax,?_⟩
  · rcases ha with rfl|ha
    · rcases hb with rfl|hb
      · left; simp
      · right
        refine ⟨eb,?_,Or.inr rfl⟩
        rw[zero_add,hb]
    · rcases hb with rfl|hb
      · right
        refine ⟨ea,?_,Or.inl rfl⟩
        rw[add_zero,ha]
      · by_cases hle:‖a‖ ≤ ‖b‖
        · right
          refine ⟨eb,?_,Or.inr rfl⟩
          rw[hmax,max_eq_right hle,hb]
        · push_neg at hle
          right
          refine ⟨ea,?_,Or.inl rfl⟩
          rw[hmax,max_eq_left hle.le,ha]
  · intro hle
    rw[hmax,max_le_iff] at hle
    exact hle
private theorem integral_iff_norm (x:K3):IsIntegral PadicBaseRing x ↔ ‖x‖ ≤ 1:=by
  have hK (a:ℚ_[3]) :
      ‖a‖ ≤ 1 ↔ ∃ b:PadicBaseRing,algebraMap PadicBaseRing ℚ_[3] b=a :=
    ⟨fun h=>⟨⟨a,h⟩,rfl⟩,by rintro ⟨b,rfl⟩; exact b.property⟩
  constructor
  · rintro ⟨f,hf,hx⟩
    let g:=f.map (algebraMap PadicBaseRing ℚ_[3])
    have hg:g.Monic:=hf.map _
    have hx':aeval x g=0:=by
      change aeval x (f.map (algebraMap PadicBaseRing ℚ_[3]))=0
      rw[aeval_map_algebraMap ℚ_[3]]
      exact hx
    have hcoeff (n:ℕ):‖g.coeff n‖ ≤ 1:=by
      change ‖(f.map (algebraMap PadicBaseRing ℚ_[3])).coeff n‖ ≤ 1
      rw[coeff_map]
      exact (hK _).2 ⟨_,rfl⟩
    exact (norm_root_le_spectralValue
      (f:=spectralAlgNorm ℚ_[3] K3) (spectralAlgNorm_isPowMul)
      (PadicAlgCl.isNonarchimedean 3) hg hx').trans
      ((spectralValue_le_one_iff hg).2 hcoeff)
  · intro hx
    let g:=minpoly ℚ_[3] x
    have hg:g.Monic:=minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hxg:spectralValue g ≤ 1:=hx
    choose c hc using fun n=>(hK _).1 ((spectralValue_le_one_iff hg).1 hxg n)
    let f:PadicBaseRing[X]:=∑ n ∈ g.support,C (c n)*X^n
    have hf:f.map (algebraMap PadicBaseRing ℚ_[3])=g:=by
      simp only[f,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
        map_X,hc]
      simpa only[Polynomial.sum] using g.sum_C_mul_X_pow_eq
    refine ⟨f,?_,?_⟩
    · exact Polynomial.monic_of_injective (IsFractionRing.injective PadicBaseRing ℚ_[3])
        (hf.symm ▸ hg)
    · change aeval x f=0
      rw[← aeval_map_algebraMap ℚ_[3],hf]
      exact minpoly.aeval ℚ_[3] x
private theorem frob_norm_eq_zpow (x:ℚ_[3]) (hx:x ≠ 0) :
    ∃ z:ℤ,‖x‖=(3:ℝ)^z:=by
  exact ⟨-Padic.valuation x,by simpa using (Padic.norm_eq_zpow_neg_valuation hx)⟩
private lemma q3_norm_zpow {r:ℝ} (hr0:0 < r) (hr2:r^2=1/3)
    {q:ℚ_[3]} (hq:q ≠ 0) :
    ∃ z:ℤ,‖algebraMap ℚ_[3] K3 q‖=r^(-2*z):=by
  obtain ⟨z,hz⟩:=frob_norm_eq_zpow q hq
  have h3eq:(3:ℝ)=r^(-2:ℤ):=by
    rw[show (-2:ℤ)=-((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast,hr2]
    norm_num
  refine ⟨z,?_⟩
  rw[PadicAlgCl.norm_extends 3 q,hz,h3eq,zpow_mul]
private lemma base_decomp (ζ:K3) (hζ:IsPrimitiveRoot ζ 3) {x:K3}
    (hx:x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)) :
    ∃ a b:ℚ_[3],x=algebraMap ℚ_[3] K3 a+algebraMap ℚ_[3] K3 b*(ζ-1):=by
  have hζ3:ζ^3=1:=hζ.pow_eq_one
  have hζne:ζ ≠ 1:=hζ.ne_one (by norm_num)
  have hcyc:ζ^2+ζ+1=0:=by
    have hfac:(ζ-1)*(ζ^2+ζ+1)=0:=by
      have:(ζ-1)*(ζ^2+ζ+1)=ζ^3-1:=by ring
      rw[this,hζ3]; ring
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne)
  have hδquad:(ζ-1)^2+3*(ζ-1)+3=0:=by
    linear_combination hcyc
  change x ∈ (IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)).toSubalgebra at hx
  rw[IntermediateField.adjoin_toSubalgebra] at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw[Set.mem_singleton_iff.mp hz]
    refine ⟨1,1,?_⟩
    simp
  | algebraMap q =>
    refine ⟨q,0,?_⟩
    simp
  | add x y hx hy ihx ihy =>
    obtain ⟨a,b,rfl⟩:=ihx
    obtain ⟨c,e,rfl⟩:=ihy
    refine ⟨a+c,b+e,?_⟩
    rw[map_add,map_add]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨a,b,rfl⟩:=ihx
    obtain ⟨c,e,rfl⟩:=ihy
    refine ⟨a*c-3*b*e,a*e+b*c-3*b*e,?_⟩
    simp only[map_sub,map_mul,map_add,map_ofNat]
    linear_combination (algebraMap ℚ_[3] K3 b*algebraMap ℚ_[3] K3 e)*hδquad
private lemma base_invariant (ζ:K3) (hζ:IsPrimitiveRoot ζ 3) :
    0 < ‖ζ-1‖ ∧ ‖ζ-1‖ < 1 ∧ (‖ζ-1‖)^2=1/3 ∧
    (∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),x ≠ 0 →
      ∃ m:ℤ,‖x‖=‖ζ-1‖^m) ∧
    (∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),‖x‖ ≤ 1 →
      ∃ a:ℤ_[3],‖x-algebraMap ℤ_[3] K3 a‖ < 1):=by
  have hζ3:ζ^3=1:=hζ.pow_eq_one
  have hζne:ζ ≠ 1:=hζ.ne_one (by norm_num)
  have hζnorm:‖ζ‖=1:=by
    have hpow:‖ζ‖^3=1:=by rw[← norm_pow,hζ3,norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hpow
  have hcyc:ζ^2+ζ+1=0:=by
    have hfac:(ζ-1)*(ζ^2+ζ+1)=0:=by
      have:(ζ-1)*(ζ^2+ζ+1)=ζ^3-1:=by ring
      rw[this,hζ3]; ring
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne)
  have hδrel:(ζ-1)^2=-(3:K3)*ζ:=by
    linear_combination hcyc
  have hr2:‖ζ-1‖^2=1/3:=by
    calc
      ‖ζ-1‖^2=‖(ζ-1)^2‖:=by rw[norm_pow]
      _=‖-(3:K3)*ζ‖:=by rw[hδrel]
      _=‖(3:K3)‖*‖ζ‖:=by rw[norm_mul,norm_neg]
      _=1/3:=by rw[frob_norm_three,hζnorm,mul_one]
  have hr0:0 < ‖ζ-1‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hζne)
  have hr1:‖ζ-1‖ < 1:=by
    nlinarith[norm_nonneg (ζ-1)]
  have normBd:∀ (b:ℚ_[3]) (zb:ℤ),
      ‖algebraMap ℚ_[3] K3 b‖=‖ζ-1‖^(-2*zb) →
      ‖algebraMap ℚ_[3] K3 b*(ζ-1)‖=‖ζ-1‖^(-2*zb+1):=by
    intro b zb hb
    calc
      ‖algebraMap ℚ_[3] K3 b*(ζ-1)‖ =
          ‖algebraMap ℚ_[3] K3 b‖*‖ζ-1‖:=norm_mul _ _
      _=‖ζ-1‖^(-2*zb)*‖ζ-1‖:=by rw[hb]
      _=‖ζ-1‖^(-2*zb)*‖ζ-1‖^(1:ℤ):=by rw[zpow_one]
      _=‖ζ-1‖^(-2*zb+1):=by rw[zpow_add₀ hr0.ne']
  refine ⟨hr0,hr1,hr2,?_,?_⟩
  · intro x hx hx0
    obtain ⟨a,b,rfl⟩:=base_decomp ζ hζ hx
    let A:K3:=algebraMap ℚ_[3] K3 a
    let B:K3:=algebraMap ℚ_[3] K3 b
    change A+B*(ζ-1) ≠ 0 at hx0
    change ∃ m:ℤ,‖A+B*(ζ-1)‖=‖ζ-1‖^m
    by_cases ha:a=0
    · have hb:b ≠ 0:=by
        intro hb0
        apply hx0
        simp[A,B,ha,hb0]
      obtain ⟨zb,hzb⟩:=q3_norm_zpow hr0 hr2 hb
      refine ⟨-2*zb+1,?_⟩
      have hx':A+B*(ζ-1)=B*(ζ-1):=by simp[A,ha]
      rw[hx']
      exact normBd b zb hzb
    · by_cases hb:b=0
      · obtain ⟨za,hza⟩:=q3_norm_zpow hr0 hr2 ha
        refine ⟨-2*za,?_⟩
        have hx':A+B*(ζ-1)=A:=by simp[B,hb]
        rw[hx']
        exact hza
      · obtain ⟨za,hza⟩:=q3_norm_zpow hr0 hr2 ha
        obtain ⟨zb,hzb⟩:=q3_norm_zpow hr0 hr2 hb
        have hBd:=normBd b zb hzb
        have hne:(-2*za:ℤ) ≠ -2*zb+1:=by omega
        have hcomb:=combine_two hr0 hr1 (Or.inr hza) (Or.inr hBd) hne
        rcases hcomb.1 with hzero|⟨j,hj,-⟩
        · exfalso; exact hx0 hzero
        · exact ⟨j,hj⟩
  · intro x hx hxle
    obtain ⟨a,b,rfl⟩:=base_decomp ζ hζ hx
    let A:K3:=algebraMap ℚ_[3] K3 a
    let B:K3:=algebraMap ℚ_[3] K3 b
    change ‖A+B*(ζ-1)‖ ≤ 1 at hxle
    by_cases ha:a=0
    · refine ⟨0,?_⟩
      have hxeq:A+B*(ζ-1)=B*(ζ-1):=by simp[A,ha]
      rw[hxeq,map_zero,sub_zero]
      by_cases hb:b=0
      · simp[B,hb]
      · obtain ⟨zb,hzb⟩:=q3_norm_zpow hr0 hr2 hb
        have hBd:=normBd b zb hzb
        have hle:‖ζ-1‖^(-2*zb+1) ≤ 1:=by
          rw[hxeq] at hxle
          have hxle':‖(algebraMap ℚ_[3] K3) b*(ζ-1)‖ ≤ 1:=by
            simpa[B] using hxle
          rwa[← hBd]
        have hnon:=zpow_nonneg_of_le_one hr0 hr1 hle
        rw[hBd]
        exact zpow_lt_one_of_pos hr0 hr1 (by omega)
    · by_cases hb:b=0
      · have hAle:‖A‖ ≤ 1:=by
          have hxeq:A+B*(ζ-1)=A:=by simp[B,hb]
          rwa[hxeq] at hxle
        have ha_norm:‖a‖ ≤ 1:=by
          have hAnorm:‖A‖=‖a‖:=by
            simpa[A] using PadicAlgCl.norm_extends 3 a
          rwa[hAnorm] at hAle
        let c:ℤ_[3]:=⟨a,ha_norm⟩
        refine ⟨c,?_⟩
        have hcA:algebraMap ℤ_[3] K3 c=A:=by
          rw[IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] K3 c]
          have hcval:(algebraMap ℤ_[3] ℚ_[3] c)=a:=rfl
          rw[hcval]
        have hxeq:A+B*(ζ-1)=A:=by simp[B,hb]
        rw[hxeq,hcA,sub_self,norm_zero]
        norm_num
      · obtain ⟨za,hza⟩:=q3_norm_zpow hr0 hr2 ha
        obtain ⟨zb,hzb⟩:=q3_norm_zpow hr0 hr2 hb
        have hBd:=normBd b zb hzb
        have hne:(-2*za:ℤ) ≠ -2*zb+1:=by omega
        have hcomb:=combine_two hr0 hr1 (Or.inr hza) (Or.inr hBd) hne
        have hAlB:=hcomb.2.2 hxle
        have ha_norm:‖a‖ ≤ 1:=by
          have hAnorm:‖A‖=‖a‖:=by
            simpa[A] using PadicAlgCl.norm_extends 3 a
          have hAle:‖A‖ ≤ 1:=hAlB.1
          rwa[hAnorm] at hAle
        let c:ℤ_[3]:=⟨a,ha_norm⟩
        refine ⟨c,?_⟩
        have hcA:algebraMap ℤ_[3] K3 c=A:=by
          rw[IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] K3 c]
          have hcval:(algebraMap ℤ_[3] ℚ_[3] c)=a:=rfl
          rw[hcval]
        have hdiff:A+B*(ζ-1)-algebraMap ℤ_[3] K3 c=B*(ζ-1):=by
          rw[hcA]
          ring
        rw[hdiff,hBd]
        have hle:‖ζ-1‖^(-2*zb+1) ≤ 1:=by
          rw[← hBd]
          exact hAlB.2
        have hnon:=zpow_nonneg_of_le_one hr0 hr1 hle
        exact zpow_lt_one_of_pos hr0 hr1 (by omega)
private lemma cubic_decomposition (ζ x:K3)
    (hx:x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)) :
    ∃ a0 ∈ IntermediateField.adjoin ℚ_[3] ({ζ^3}:Set K3),
      ∃ a1 ∈ IntermediateField.adjoin ℚ_[3] ({ζ^3}:Set K3),
        ∃ a2 ∈ IntermediateField.adjoin ℚ_[3] ({ζ^3}:Set K3),
          x=a0+a1*(ζ-1)+a2*(ζ-1)^2:=by
  let F:IntermediateField ℚ_[3] K3 :=
    IntermediateField.adjoin ℚ_[3] ({ζ^3}:Set K3)
  let d:K3:=ζ-1
  let η:K3:=ζ^3-1
  have hζ3:ζ^3 ∈ F:=IntermediateField.subset_adjoin ℚ_[3] _ (by simp)
  have hη:η ∈ F:=F.sub_mem hζ3 F.one_mem
  have hd3:d^3=η-3*d-3*d^2:=by
    dsimp[d,η]; ring
  have hd4:d^4=-3*η+(η+9)*d+6*d^2:=by
    calc
      d^4=d*d^3:=by ring
      _=d*(η-3*d-3*d^2):=by rw[hd3]
      _=-3*η+(η+9)*d+6*d^2:=by ring
  change x ∈ (IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)).toSubalgebra at hx
  rw[IntermediateField.adjoin_toSubalgebra] at hx
  change ∃ a0 ∈ F,∃ a1 ∈ F,∃ a2 ∈ F,
    x=a0+a1*d+a2*d^2
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw[Set.mem_singleton_iff.mp hz]
    refine ⟨1,F.one_mem,1,F.one_mem,0,F.zero_mem,?_⟩
    dsimp[d]
    ring
  | algebraMap c =>
    refine ⟨algebraMap ℚ_[3] K3 c,F.algebraMap_mem c,0,F.zero_mem,0,F.zero_mem,?_⟩
    ring
  | add x y hx hy ihx ihy =>
    obtain ⟨a0,ha0,a1,ha1,a2,ha2,rfl⟩:=ihx
    obtain ⟨b0,hb0,b1,hb1,b2,hb2,rfl⟩:=ihy
    refine ⟨a0+b0,F.add_mem ha0 hb0,a1+b1,F.add_mem ha1 hb1,
      a2+b2,F.add_mem ha2 hb2,?_⟩
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨a0,ha0,a1,ha1,a2,ha2,rfl⟩:=ihx
    obtain ⟨b0,hb0,b1,hb1,b2,hb2,rfl⟩:=ihy
    let c3:K3:=a1*b2+a2*b1
    let c4:K3:=a2*b2
    let o0:K3:=a0*b0+c3*η-3*c4*η
    let o1:K3:=a0*b1+a1*b0-3*c3+(η+9)*c4
    let o2:K3:=a0*b2+a1*b1+a2*b0-3*c3+6*c4
    have hc3:c3 ∈ F:=F.add_mem (F.mul_mem ha1 hb2) (F.mul_mem ha2 hb1)
    have hc4:c4 ∈ F:=F.mul_mem ha2 hb2
    have h9:(9:K3) ∈ F:=F.natCast_mem 9
    have h6:(6:K3) ∈ F:=F.natCast_mem 6
    have h3:(3:K3) ∈ F:=F.natCast_mem 3
    have ho0:o0 ∈ F:=by
      dsimp only[o0]
      exact F.sub_mem
        (F.add_mem (F.mul_mem ha0 hb0) (F.mul_mem hc3 hη))
        (F.mul_mem (F.mul_mem h3 hc4) hη)
    have ho1:o1 ∈ F:=by
      dsimp only[o1]
      exact F.add_mem
        (F.sub_mem (F.add_mem (F.mul_mem ha0 hb1) (F.mul_mem ha1 hb0))
          (F.mul_mem h3 hc3))
        (F.mul_mem (F.add_mem hη h9) hc4)
    have ho2:o2 ∈ F:=by
      dsimp only[o2]
      exact F.add_mem
        (F.sub_mem (F.add_mem (F.add_mem (F.mul_mem ha0 hb2) (F.mul_mem ha1 hb1))
          (F.mul_mem ha2 hb0)) (F.mul_mem h3 hc3))
        (F.mul_mem h6 hc4)
    refine ⟨o0,ho0,o1,ho1,o2,ho2,?_⟩
    dsimp only[o0,o1,o2,c3,c4]
    have hcalc:(a0+a1*d+a2*d^2)*(b0+b1*d+b2*d^2)
       =a0*b0+(a0*b1+a1*b0)*d
         +(a0*b2+a1*b1+a2*b0)*d^2
         +(a1*b2+a2*b1)*d^3+a2*b2*d^4:=by ring
    rw[hcalc,hd3,hd4]
    ring
private lemma step_norm_relation {n:ℕ} {ζ:K3} {rp:ℝ}
    (hζne:ζ ≠ 1) (hrp_eq:‖ζ^3-1‖=rp)
    (hrp0:0 < rp) (hrp1:rp < 1) (hrp2:rp^(2*3^n)=1/3) :
    0 < ‖ζ-1‖ ∧ ‖ζ-1‖ < 1 ∧ ‖ζ-1‖^3=rp:=by
  let d:K3:=ζ-1
  let η:K3:=ζ^3-1
  have hs0:0 < ‖d‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hζne)
  have ht:‖η‖=rp:=by simpa[η] using hrp_eq
  have hηeq:η=(3:K3)*d+(3:K3)*d^2+d^3:=by
    dsimp[η,d]; ring
  have hA:‖(3:K3)*d‖=‖d‖/3:=by
    rw[norm_mul,frob_norm_three]; ring
  have hB:‖(3:K3)*d^2‖=‖d‖^2/3:=by
    rw[norm_mul,frob_norm_three,norm_pow]; ring
  have hC:‖d^3‖=‖d‖^3:=by rw[norm_pow]
  have hm2:2 ≤ 2*3^n:=by
    have hpos:0 < 3^n:=pow_pos (by norm_num) n
    omega
  have hcontra:rp ≤ 1/3 → False:=by
    intro hle
    have hpow_le:rp^(2*3^n) ≤ rp^2 :=
      pow_le_pow_of_le_one hrp0.le hrp1.le hm2
    have hsq_le:rp^2 ≤ (1/3:ℝ)^2 :=
      pow_le_pow_left₀ hrp0.le hle 2
    norm_num at hsq_le
    linarith[hrp2,hpow_le,hsq_le]
  by_cases hsle:‖d‖ ≤ 1
  · rcases lt_trichotomy (‖d‖^2) (1/3) with hlt|heq|hgt
    ·
      have hdB:‖(3:K3)*d^2‖ < ‖(3:K3)*d‖:=by
        rw[hA,hB]
        have hslt:‖d‖ < 1:=by nlinarith[hs0,hsle]
        have hsq_lt:‖d‖^2 < ‖d‖:=by nlinarith[hs0,hslt]
        nlinarith
      have hdC:‖d^3‖ < ‖(3:K3)*d‖:=by
        rw[hA,hC]
        have:‖d‖^3 < ‖d‖/3:=by
          have:=mul_lt_mul_of_pos_left hlt hs0
          nlinarith
        exact this
      have htA:rp=‖d‖/3:=by
        calc
          rp=‖η‖:=ht.symm
          _=‖(3:K3)*d+(3:K3)*d^2+d^3‖:=by rw[hηeq]
          _=‖(3:K3)*d‖ :=
            norm_sum3_eq_of_max_left hdB hdC
          _=‖d‖/3:=hA
      exact (hcontra (by rw[htA]; nlinarith[hsle])).elim
    ·
      have ht_le:rp ≤ 1/3:=by
        have hA_le:‖(3:K3)*d‖ ≤ 1/3:=by
          rw[hA]; nlinarith[hsle]
        have hB_le:‖(3:K3)*d^2‖ ≤ 1/3:=by
          rw[hB,heq]; norm_num
        have hC_le:‖d^3‖ ≤ 1/3:=by
          rw[hC]
          have:‖d‖^3=‖d‖/3:=by
            calc
              ‖d‖^3=‖d‖*‖d‖^2:=by ring
              _=‖d‖/3:=by rw[heq]; ring
          rw[this]
          nlinarith[hsle]
        have hsum_le:‖(3:K3)*d+(3:K3)*d^2+d^3‖ ≤ 1/3:=by
          have h1:‖(3:K3)*d+(3:K3)*d^2‖ ≤ 1/3 :=
            (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA_le hB_le)
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hC_le)
        calc
          rp=‖η‖:=ht.symm
          _=‖(3:K3)*d+(3:K3)*d^2+d^3‖:=by rw[hηeq]
          _ ≤ 1/3:=hsum_le
      exact (hcontra ht_le).elim
    · rcases lt_or_eq_of_le hsle with hslt|hseq
      ·
        have hCA:‖(3:K3)*d‖ < ‖d^3‖:=by
          rw[hA,hC]
          have:‖d‖/3 < ‖d‖^3:=by nlinarith[hs0,hgt]
          exact this
        have hCB:‖(3:K3)*d^2‖ < ‖d^3‖:=by
          rw[hB,hC]
          have:‖d‖^2/3 < ‖d‖^3:=by nlinarith[hs0,hgt]
          exact this
        have htC:rp=‖d‖^3:=by
          calc
            rp=‖η‖:=ht.symm
            _=‖(3:K3)*d+(3:K3)*d^2+d^3‖:=by rw[hηeq]
            _=‖d^3‖:=norm_sum3_eq_of_max_right hCA hCB
            _=‖d‖^3:=hC
        exact ⟨hs0,hslt,htC.symm⟩
      ·
        have hCA:‖(3:K3)*d‖ < ‖d^3‖:=by
          rw[hA,hC,hseq]; norm_num
        have hCB:‖(3:K3)*d^2‖ < ‖d^3‖:=by
          rw[hB,hC,hseq]; norm_num
        have htC:rp=1:=by
          calc
            rp=‖η‖:=ht.symm
            _=‖(3:K3)*d+(3:K3)*d^2+d^3‖:=by rw[hηeq]
            _=‖d^3‖:=norm_sum3_eq_of_max_right hCA hCB
            _=1:=by rw[hC,hseq]; norm_num
        linarith[hrp1,htC]
  · push_neg at hsle
    have hCA:‖(3:K3)*d‖ < ‖d^3‖:=by
      rw[hA,hC]; nlinarith[hsle]
    have hCB:‖(3:K3)*d^2‖ < ‖d^3‖:=by
      rw[hB,hC]; nlinarith[hsle]
    have htC:rp=‖d‖^3:=by
      calc
        rp=‖η‖:=ht.symm
        _=‖(3:K3)*d+(3:K3)*d^2+d^3‖:=by rw[hηeq]
        _=‖d^3‖:=norm_sum3_eq_of_max_right hCA hCB
        _=‖d‖^3:=hC
    have:1 < rp:=by rw[htC]; nlinarith[hsle]
    linarith[hrp1,this]
private lemma three_term_sum_eq_max {r:ℝ} (hr0:0 < r) (hr1:r < 1)
    {t0 t1 t2:K3} {e0 e1 e2:ℤ}
    (h0:t0=0 ∨ ‖t0‖=r^e0)
    (h1:t1=0 ∨ ‖t1‖=r^e1)
    (h2:t2=0 ∨ ‖t2‖=r^e2)
    (h01:e0 ≠ e1) (h02:e0 ≠ e2) (h12:e1 ≠ e2) :
    ‖t0+t1+t2‖=max (max ‖t0‖ ‖t1‖) ‖t2‖:=by
  have h12c:=combine_two hr0 hr1 h1 h2 h12
  have hu_max:‖t1+t2‖=max ‖t1‖ ‖t2‖:=h12c.2.1
  rcases h12c.1 with huzero|⟨j,hjnorm,hjcases⟩
  · have hmax12:max ‖t1‖ ‖t2‖=0:=by
      have:=hu_max
      rw[huzero,norm_zero] at this
      exact this.symm
    have ht1z:‖t1‖=0 :=
      le_antisymm (by rw[← hmax12]; exact le_max_left _ _) (norm_nonneg _)
    have ht2z:‖t2‖=0 :=
      le_antisymm (by rw[← hmax12]; exact le_max_right _ _) (norm_nonneg _)
    have hs:t0+t1+t2=t0:=by
      rw[show t0+t1+t2=t0+(t1+t2) by ring,huzero,add_zero]
    rw[hs,ht1z,ht2z]
    simp[norm_nonneg]
  · have h0j:e0 ≠ j:=by
      rcases hjcases with rfl|rfl <;> omega
    have h0u:=combine_two hr0 hr1 h0 (Or.inr hjnorm) h0j
    have hs:t0+(t1+t2)=t0+t1+t2:=by ring
    rw[← hs,h0u.2.1,hu_max,max_assoc]
private lemma three_term_bounds {r:ℝ} (hr0:0 < r) (hr1:r < 1)
    {t0 t1 t2:K3} {k0 k1 k2:ℤ}
    (h0:t0=0 ∨ ‖t0‖=r^(3*k0))
    (h1:t1=0 ∨ ‖t1‖=r^(3*k1+1))
    (h2:t2=0 ∨ ‖t2‖=r^(3*k2+2))
    (hle:‖t0+t1+t2‖ ≤ 1) :
    ‖t0‖ ≤ 1 ∧ ‖t1‖ < 1 ∧ ‖t2‖ < 1:=by
  have hmax:=three_term_sum_eq_max hr0 hr1 h0 h1 h2
    (by omega) (by omega) (by omega)
  rw[hmax,max_le_iff,max_le_iff] at hle
  refine ⟨hle.1.1,?_,?_⟩
  · rcases h1 with rfl|h1
    · simp
    · rw[h1]
      have hle1:r^(3*k1+1) ≤ 1:=by
        have h:=hle.1.2
        rwa[h1] at h
      have hnon:=zpow_nonneg_of_le_one hr0 hr1 hle1
      exact zpow_lt_one_of_pos hr0 hr1 (by omega)
  · rcases h2 with rfl|h2
    · simp
    · rw[h2]
      have hle2:r^(3*k2+2) ≤ 1:=by
        have h:=hle.2
        rwa[h2] at h
      have hnon:=zpow_nonneg_of_le_one hr0 hr1 hle2
      exact zpow_lt_one_of_pos hr0 hr1 (by omega)
private lemma cubic_term_data {r rp:ℝ} {F:IntermediateField ℚ_[3] K3}
    (hr0:0 < r) (hr3:r^3=rp) {d:K3} (hd:‖d‖=r)
    (hF:∀ x ∈ F,x ≠ 0 → ∃ k:ℤ,‖x‖=rp^k)
    {a0 a1 a2:K3} (ha0:a0 ∈ F) (ha1:a1 ∈ F) (ha2:a2 ∈ F) :
    (a0=0 ∨ ∃ k:ℤ,‖a0‖=r^(3*k)) ∧
    (a1*d=0 ∨ ∃ k:ℤ,‖a1*d‖=r^(3*k+1)) ∧
    (a2*d^2=0 ∨ ∃ k:ℤ,‖a2*d^2‖=r^(3*k+2)):=by
  have hr3z:r^(3:ℤ)=rp:=by simpa using hr3
  have h0:a0=0 ∨ ∃ k:ℤ,‖a0‖=r^(3*k):=by
    by_cases h:a0=0
    · exact Or.inl h
    · right
      obtain ⟨k,hk⟩:=hF a0 ha0 h
      refine ⟨k,?_⟩
      rw[hk,← hr3z,zpow_mul]
  have h1:a1*d=0 ∨ ∃ k:ℤ,‖a1*d‖=r^(3*k+1):=by
    by_cases h:a1=0
    · left; simp[h]
    · right
      obtain ⟨k,hk⟩:=hF a1 ha1 h
      refine ⟨k,?_⟩
      calc
        ‖a1*d‖=‖a1‖*‖d‖:=norm_mul _ _
        _=rp^k*r:=by rw[hk,hd]
        _=(r^(3:ℤ))^k*r:=by rw[← hr3z]
        _=r^(3*k)*r:=by rw[zpow_mul]
        _=r^(3*k)*r^(1:ℤ):=by rw[zpow_one]
        _=r^(3*k+1):=by rw[zpow_add₀ hr0.ne']
  have h2:a2*d^2=0 ∨ ∃ k:ℤ,‖a2*d^2‖=r^(3*k+2):=by
    by_cases h:a2=0
    · left; simp[h]
    · right
      obtain ⟨k,hk⟩:=hF a2 ha2 h
      refine ⟨k,?_⟩
      calc
        ‖a2*d^2‖=‖a2‖*‖d^2‖:=norm_mul _ _
        _=rp^k*r^2:=by rw[hk,norm_pow,hd]
        _=(r^(3:ℤ))^k*r^(2:ℤ):=by
          rw[← hr3z]
          have h2z:r^2=r^(2:ℤ):=(zpow_natCast r 2).symm
          rw[h2z]
        _=r^(3*k)*r^(2:ℤ):=by rw[zpow_mul]
        _=r^(3*k+2):=by rw[zpow_add₀ hr0.ne']
  exact ⟨h0,h1,h2⟩
private theorem cyclotomic_level_invariant :
    ∀ (n:ℕ) (ζ:K3),IsPrimitiveRoot ζ (3^(n+1)) →
    0 < ‖ζ-1‖ ∧ ‖ζ-1‖ < 1 ∧ ‖ζ-1‖^(2*3^n)=1/3 ∧
    (∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),x ≠ 0 →
      ∃ m:ℤ,‖x‖=‖ζ-1‖^m) ∧
    (∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),‖x‖ ≤ 1 →
      ∃ a:ℤ_[3],‖x-algebraMap ℤ_[3] K3 a‖ < 1):=by
  intro n
  induction n with
  | zero =>
    intro ζ hζ
    exact base_invariant ζ (by simpa using hζ)
  | succ n ih =>
    intro ζ hζ
    have hζ':IsPrimitiveRoot (ζ^3) (3^(n+1)):=by
      refine hζ.pow (by positivity) ?_
      rw[show n+1+1=(n+1)+1 by omega,pow_succ']
    obtain ⟨hrp0,hrp1,hrp2,hprevnorm,hprevinteg⟩:=ih (ζ^3) hζ'
    let r:ℝ:=‖ζ-1‖
    let rp:ℝ:=‖ζ^3-1‖
    let F:IntermediateField ℚ_[3] K3 :=
      IntermediateField.adjoin ℚ_[3] ({ζ^3}:Set K3)
    have hprevnorm':∀ x ∈ F,x ≠ 0 → ∃ k:ℤ,‖x‖=rp^k:=by
      intro x hx hx0
      have h:=hprevnorm x hx hx0
      simpa[rp] using h
    have hrp_eq:‖ζ^3-1‖=rp:=rfl
    have hrp0':0 < rp:=by simpa[rp] using hrp0
    have hrp1':rp < 1:=by simpa[rp] using hrp1
    have hrp2':rp^(2*3^n)=1/3:=by simpa[rp] using hrp2
    have hζne:ζ ≠ 1:=hζ.ne_one (by
      have hpos:0 < 3^(n+1+1):=pow_pos (by norm_num) _
      omega)
    have hstep:=step_norm_relation (n:=n) hζne hrp_eq hrp0' hrp1' hrp2'
    have hr0:0 < r:=hstep.1
    have hr1:r < 1:=hstep.2.1
    have hr3:r^3=rp:=by simpa[r] using hstep.2.2
    have hrpow:r^(2*3^(n+1))=1/3:=by
      have hexp:2*3^(n+1)=3*(2*3^n):=by ring
      rw[hexp,pow_mul,hr3]
      simpa[rp] using hrp2
    change 0 < r ∧ r < 1 ∧ r^(2*3^(n+1))=1/3 ∧
      (∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),x ≠ 0 →
        ∃ m:ℤ,‖x‖=r^m) ∧
      (∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),‖x‖ ≤ 1 →
        ∃ a:ℤ_[3],‖x-algebraMap ℤ_[3] K3 a‖ < 1)
    have hnorm:∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),x ≠ 0 →
        ∃ m:ℤ,‖x‖=r^m:=by
      intro x hx hx0
      obtain ⟨a0,ha0,a1,ha1,a2,ha2,hxeq⟩:=cubic_decomposition ζ x hx
      let d:K3:=ζ-1
      have hd:‖d‖=r:=rfl
      have hxeq':x=a0+a1*d+a2*d^2:=by simpa[d] using hxeq
      have hdne:d ≠ 0:=by
        intro hd0
        rw[hd0,norm_zero] at hd
        linarith
      have hdat:=cubic_term_data hr0 hr3 hd hprevnorm' ha0 ha1 ha2
      rcases hdat with ⟨h0data,h1data,h2data⟩
      rw[hxeq']
      by_cases ha1z:a1=0
      · by_cases ha2z:a2=0
        · have hcomb:a0+a1*d+a2*d^2=a0:=by simp[ha1z,ha2z]
          rw[hcomb]
          rcases h0data with ha0z|⟨k0,hk0⟩
          · exfalso; apply hx0; rw[hxeq',hcomb,ha0z]
          · exact ⟨3*k0,hk0⟩
        · rcases h2data with ht2z|⟨k2,hk2⟩
          · exfalso
            exact ha2z ((mul_eq_zero.mp ht2z).resolve_right (pow_ne_zero 2 hdne))
          · by_cases ha0z:a0=0
            · have hx':a0+a1*d+a2*d^2=a2*d^2:=by
                simp[ha0z,ha1z]
              rw[hx']; exact ⟨3*k2+2,hk2⟩
            · rcases h0data with ha0zero|⟨k0,hk0⟩
              · exact absurd ha0zero ha0z
              · have hne:(3*k0:ℤ) ≠ 3*k2+2:=by omega
                have hcomb:=combine_two hr0 hr1 (Or.inr hk0) (Or.inr hk2) hne
                have hx':a0+a1*d+a2*d^2=a0+a2*d^2:=by
                  simp[ha1z]
                rw[hx']
                rcases hcomb.1 with hzero|⟨j,hjnorm,-⟩
                · exfalso
                  apply hx0
                  rw[hxeq',hx',hzero]
                · exact ⟨j,hjnorm⟩
      · rcases h1data with ht1z|⟨k1,hk1⟩
        · exfalso; exact ha1z ((mul_eq_zero.mp ht1z).resolve_right hdne)
        · by_cases ha2z:a2=0
          · have hx':a0+a1*d+a2*d^2=a0+a1*d:=by simp[ha2z]
            rw[hx']
            by_cases ha0z:a0=0
            · have hx'':a0+a1*d=a1*d:=by simp[ha0z]
              rw[hx'']; exact ⟨3*k1+1,hk1⟩
            · rcases h0data with ha0zero|⟨k0,hk0⟩
              · exact absurd ha0zero ha0z
              · have hne:(3*k0:ℤ) ≠ 3*k1+1:=by omega
                have hcomb:=combine_two hr0 hr1 (Or.inr hk0) (Or.inr hk1) hne
                rcases hcomb.1 with hzero|⟨j,hjnorm,-⟩
                · exfalso; apply hx0; rw[hxeq',hx',hzero]
                · exact ⟨j,hjnorm⟩
          · rcases h2data with ht2z|⟨k2,hk2⟩
            · exfalso
              exact ha2z ((mul_eq_zero.mp ht2z).resolve_right (pow_ne_zero 2 hdne))
            · have hne12:(3*k1+1:ℤ) ≠ 3*k2+2:=by omega
              have hcomb12:=combine_two (a:=a1*d) (b:=a2*d^2)
                hr0 hr1 (Or.inr hk1) (Or.inr hk2) hne12
              have hexpr:a0+a1*d+a2*d^2=a0+(a1*d+a2*d^2):=by
                ring
              rw[hexpr]
              rcases hcomb12.1 with hu0|⟨j,hjnorm,hjcases⟩
              · have hx':a0+(a1*d+a2*d^2)=a0:=by rw[hu0,add_zero]
                rw[hx']
                rcases h0data with ha0zero|⟨k0,hk0⟩
                · exfalso; apply hx0; rw[hxeq',hexpr,hx',ha0zero]
                · exact ⟨3*k0,hk0⟩
              · by_cases ha0z:a0=0
                · have hx':a0+(a1*d+a2*d^2)=a1*d+a2*d^2:=by
                    simp[ha0z]
                  rw[hx']; exact ⟨j,hjnorm⟩
                · rcases h0data with ha0zero|⟨k0,hk0⟩
                  · exact absurd ha0zero ha0z
                  · have h0j:(3*k0:ℤ) ≠ j:=by
                      rcases hjcases with h|h <;> omega
                    have hcomb:=combine_two hr0 hr1 (Or.inr hk0) (Or.inr hjnorm) h0j
                    rcases hcomb.1 with hzero|⟨m,hmnorm,-⟩
                    · exfalso; apply hx0; rw[hxeq',hexpr]; exact hzero
                    · exact ⟨m,hmnorm⟩
    have hinteg:∀ x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3),‖x‖ ≤ 1 →
        ∃ a:ℤ_[3],‖x-algebraMap ℤ_[3] K3 a‖ < 1:=by
      intro x hx hxle
      obtain ⟨a0,ha0,a1,ha1,a2,ha2,hxeq⟩:=cubic_decomposition ζ x hx
      let d:K3:=ζ-1
      have hd:‖d‖=r:=rfl
      have hxeq':x=a0+a1*d+a2*d^2:=by simpa[d] using hxeq
      have hdat:=cubic_term_data hr0 hr3 hd hprevnorm' ha0 ha1 ha2
      rcases hdat with ⟨h0data,h1data,h2data⟩
      have get0:∃ k0:ℤ,a0=0 ∨ ‖a0‖=r^(3*k0):=by
        rcases h0data with hzero|⟨k,hk⟩
        · exact ⟨0,Or.inl hzero⟩
        · exact ⟨k,Or.inr hk⟩
      have get1:∃ k1:ℤ,a1*d=0 ∨ ‖a1*d‖=r^(3*k1+1):=by
        rcases h1data with hzero|⟨k,hk⟩
        · exact ⟨0,Or.inl hzero⟩
        · exact ⟨k,Or.inr hk⟩
      have get2:∃ k2:ℤ,a2*d^2=0 ∨ ‖a2*d^2‖=r^(3*k2+2):=by
        rcases h2data with hzero|⟨k,hk⟩
        · exact ⟨0,Or.inl hzero⟩
        · exact ⟨k,Or.inr hk⟩
      obtain ⟨k0,h0f⟩:=get0
      obtain ⟨k1,h1f⟩:=get1
      obtain ⟨k2,h2f⟩:=get2
      have hxle':‖a0+a1*d+a2*d^2‖ ≤ 1:=by
        rw[hxeq'] at hxle
        exact hxle
      have hbnd:=three_term_bounds hr0 hr1 h0f h1f h2f hxle'
      obtain ⟨c,hc⟩:=hprevinteg a0 ha0 hbnd.1
      refine ⟨c,?_⟩
      have hdiff:x-algebraMap ℤ_[3] K3 c =
          (a0-algebraMap ℤ_[3] K3 c)+a1*d+a2*d^2:=by
        rw[hxeq']; ring
      rw[hdiff]
      have h1:‖(a0-algebraMap ℤ_[3] K3 c)+a1*d‖ < 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc hbnd.2.1)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hbnd.2.2)
    exact ⟨hr0,hr1,hrpow,hnorm,hinteg⟩
private noncomputable def cyclotomicLevel (n:ℕ):IntermediateField ℚ_[3] K3 :=
  IntermediateField.adjoin ℚ_[3] {z:K3|z^(3^(n+1))=1}
private theorem cyclotomicLevel_mono:Monotone cyclotomicLevel:=by
  apply monotone_nat_of_le_succ
  intro n
  refine IntermediateField.adjoin_le_iff.mpr fun z hz =>
    IntermediateField.subset_adjoin _ _ ?_
  change z^(3^(n+1)*3)=1
  rw[pow_mul,show z^(3^(n+1))=1 from hz,one_pow]
private noncomputable def cyclotomicField:IntermediateField ℚ_[3] K3 :=
  ⨆ n,cyclotomicLevel n
private theorem root_mem_cyclotomicField (n:ℕ) (z:K3) (hz:z^(3^n)=1) :
    z ∈ cyclotomicField:=by
  cases n with
  | zero =>
    have hz':z=1:=by simpa using hz
    exact hz' ▸ one_mem _
  | succ n=>exact (le_iSup cyclotomicLevel n) (IntermediateField.subset_adjoin _ _ hz)
private theorem cyclotomic_residue (x:K3) (hx:x ∈ cyclotomicField)
    (hn:‖x‖ ≤ 1) :
    ∃ a:PadicBaseRing,‖x-algebraMap PadicBaseRing K3 a‖ < 1:=by
  change x ∈ ((⨆ n,cyclotomicLevel n:IntermediateField ℚ_[3] K3):Set K3) at hx
  rw[IntermediateField.coe_iSup_of_directed cyclotomicLevel_mono.directed_le,
    Set.mem_iUnion] at hx
  obtain ⟨n,hx⟩:=hx
  haveI:NeZero (3^(n+1):ℕ):=⟨by positivity⟩
  haveI:NeZero ((3^(n+1):ℕ):K3):=⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K3 (3^(n+1))
  have hle:cyclotomicLevel n ≤ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3):=by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    obtain ⟨m,_,rfl⟩:=hζ.eq_pow_of_pow_eq_one hy
    exact pow_mem (IntermediateField.subset_adjoin ℚ_[3] ({ζ}:Set K3)
      (Set.mem_singleton ζ)) m
  exact (cyclotomic_level_invariant n ζ hζ).2.2.2.2 x (hle hx) hn
private noncomputable def residueIdeal:Ideal PadicIntegersClosure where
  carrier:={x|‖(x:K3)‖ < 1}
  zero_mem':=by change ‖(0:K3)‖ < 1; simp
  add_mem' {a b} ha hb:=((PadicAlgCl.isNonarchimedean 3) (a:K3) b).trans_lt
    (max_lt ha hb)
  smul_mem' a b hb:=by
    change ‖(a:K3)*(b:K3)‖ < 1
    rw[norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((integral_iff_norm _).mp a.property)).trans_lt hb
local instance:residueIdeal.IsPrime:=by
  rw[Ideal.isPrime_iff]
  refine ⟨?_,?_⟩
  · intro h
    have h1:(1:PadicIntegersClosure) ∈ residueIdeal:=h ▸ Submodule.mem_top
    change ‖(1:K3)‖ < 1 at h1
    simpa using h1
  · intro a b hab
    contrapose! hab
    change ¬ ‖(a:K3)*(b:K3)‖ < 1
    rw[norm_mul]
    exact not_lt_of_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hab.1) (not_lt.mp hab.2))
local instance:CharP (PadicIntegersClosure ⧸ residueIdeal) 3:=by
  apply (CharP.charP_iff_prime_eq_zero (by norm_num:Nat.Prime 3)).mpr
  rw[← map_natCast (Ideal.Quotient.mk residueIdeal),Ideal.Quotient.eq_zero_iff_mem]
  change ‖(3:K3)‖ < 1
  rw[frob_norm_three]
  norm_num
private theorem padic_norm_of_int (a:PadicBaseRing) :
    ‖algebraMap PadicBaseRing K3 a‖=‖(a:ℚ_[3])‖:=by
  rw[IsScalarTower.algebraMap_apply PadicBaseRing ℚ_[3] K3]
  exact PadicAlgCl.norm_extends 3 _
private theorem residue_cube_base (a:PadicBaseRing) :
    (Ideal.Quotient.mk residueIdeal (algebraMap PadicBaseRing PadicIntegersClosure a))^3 =
      Ideal.Quotient.mk residueIdeal (algebraMap PadicBaseRing PadicIntegersClosure a):=by
  rw[← map_pow,← sub_eq_zero,← map_sub,← map_pow,← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  change ‖algebraMap PadicBaseRing K3 (a^3-a)‖ < 1
  rw[padic_norm_of_int]
  change ‖a^3-a‖ < 1
  apply (PadicInt.norm_lt_one_iff_dvd _).2
  rw[← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod]
  change PadicInt.toZMod (a^3-a)=0
  rw[map_sub,map_pow]
  generalize PadicInt.toZMod a=b
  fin_cases b <;> decide
local instance:IsAlgClosure cyclotomicField K3:=⟨inferInstance,inferInstance⟩
private noncomputable abbrev CyclotomicGal:=Gal(K3/cyclotomicField)
noncomputable local instance:MulSemiringAction CyclotomicGal PadicIntegersClosure :=
  MulSemiringAction.compHom PadicIntegersClosure
    ((galRestrict PadicBaseRing ℚ_[3] K3 PadicIntegersClosure).toMonoidHom.comp
      (AlgEquiv.restrictScalarsHom ℚ_[3]:CyclotomicGal →* Gal(K3/ℚ_[3])))
private theorem coe_cyclotomic_smul (g:CyclotomicGal) (x:PadicIntegersClosure) :
    ((g • x:PadicIntegersClosure):K3)=g (x:K3):=by
  exact algebraMap_galRestrict_apply PadicBaseRing (g.restrictScalars ℚ_[3]) x
local instance:SMulCommClass CyclotomicGal PadicBaseRing PadicIntegersClosure where
  smul_comm g r x:=by
    apply Subtype.ext
    rw[Algebra.smul_def,Algebra.smul_def,coe_cyclotomic_smul]
    change g (algebraMap PadicBaseRing K3 r*(x:K3)) =
      algebraMap PadicBaseRing K3 r*((g • x:PadicIntegersClosure):K3)
    rw[map_mul,coe_cyclotomic_smul,
      IsScalarTower.algebraMap_apply PadicBaseRing ℚ_[3] K3]
    congr 1
    exact (g.restrictScalars ℚ_[3]).commutes _
private noncomputable abbrev CyclotomicIntegers:=FixedPoints.subalgebra PadicBaseRing
  PadicIntegersClosure CyclotomicGal
local instance:Algebra.IsInvariant CyclotomicIntegers PadicIntegersClosure CyclotomicGal where
  isInvariant x hx:=⟨⟨x,hx⟩,rfl⟩
local instance:TopologicalSpace PadicIntegersClosure:=⊥
local instance:DiscreteTopology PadicIntegersClosure:=⟨rfl⟩
local instance:ContinuousSMul CyclotomicGal PadicIntegersClosure:=by
  rw[continuousSMul_iff_stabilizer_isOpen]
  intro x
  convert stabilizer_isOpen_of_isIntegral (K:=cyclotomicField) (x:K3) using 1
  ext g
  change g • x=x ↔ g (x:K3)=(x:K3)
  rw[← coe_cyclotomic_smul]
  exact ⟨congrArg Subtype.val,Subtype.ext⟩
private theorem residue_cube_fixed (a:CyclotomicIntegers) :
    (Ideal.Quotient.mk residueIdeal (a:PadicIntegersClosure))^3 =
      Ideal.Quotient.mk residueIdeal (a:PadicIntegersClosure):=by
  let x:K3:=((a:PadicIntegersClosure):K3)
  have hx:x ∈ cyclotomicField:=by
    obtain ⟨y,hy⟩ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=cyclotomicField) x).mpr
        (fun g=>by simpa only[coe_cyclotomic_smul] using congrArg Subtype.val (a.property g))
    exact hy ▸ y.property
  obtain ⟨b,hb⟩:=cyclotomic_residue x hx
    ((integral_iff_norm _).mp (a:PadicIntegersClosure).property)
  have he:Ideal.Quotient.mk residueIdeal (a:PadicIntegersClosure) =
      Ideal.Quotient.mk residueIdeal (algebraMap PadicBaseRing PadicIntegersClosure b):=by
    rw[← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact hb
  rw[he]
  exact residue_cube_base b
private noncomputable def residueFrobenius :
    (PadicIntegersClosure ⧸ residueIdeal) ≃ₐ[
      CyclotomicIntegers ⧸ residueIdeal.under CyclotomicIntegers]
      (PadicIntegersClosure ⧸ residueIdeal):=by
  let f:(PadicIntegersClosure ⧸ residueIdeal) →ₐ[CyclotomicIntegers ⧸
      residueIdeal.under CyclotomicIntegers] (PadicIntegersClosure ⧸ residueIdeal) :=
    { __:=frobenius (PadicIntegersClosure ⧸ residueIdeal) 3
      commutes':=by
        intro a
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
        exact residue_cube_fixed a }
  apply AlgEquiv.ofBijective f
  refine ⟨frobenius_inj _ _,?_⟩
  intro y
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq (y:K3) (by norm_num:0 < 3)
  have hz':‖z‖ ≤ 1:=by
    have h:=(integral_iff_norm _).mp y.property
    rw[← hz,norm_pow] at h
    by_contra hgt
    push_neg at hgt
    have hcube_gt:(1:ℝ) < ‖z‖^3 :=
      one_lt_pow₀ hgt (by norm_num:(3:ℕ) ≠ 0)
    linarith
  let s:PadicIntegersClosure:=⟨z,(integral_iff_norm _).2 hz'⟩
  exact ⟨Ideal.Quotient.mk residueIdeal s,by
    change (Ideal.Quotient.mk residueIdeal s)^3=_
    rw[← map_pow]
    exact congrArg (Ideal.Quotient.mk residueIdeal) (Subtype.ext hz)⟩
set_option maxHeartbeats 1000000 in
private theorem exists_frob_cyclotomic :
    ∃ F:K3 ≃ₐ[ℚ_[3]] K3,
      (∀ x:K3,‖x‖ ≤ 1 → ‖F x-x^3‖ < 1) ∧
      (∀ z:K3,∀ n:ℕ,z^(3^n)=1 → F z=z):=by
  obtain ⟨g,hg⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite
      (G:=CyclotomicGal) (residueIdeal.under CyclotomicIntegers) residueIdeal residueFrobenius
  let σ:CyclotomicGal:=g
  refine ⟨σ.restrictScalars ℚ_[3],?_,?_⟩
  · intro x hx
    let a:PadicIntegersClosure:=⟨x,(integral_iff_norm x).2 hx⟩
    have hg':=congrArg (fun e=>e (Ideal.Quotient.mk residueIdeal a)) hg
    have he:Ideal.Quotient.mk residueIdeal (σ • a-a^3)=0:=by
      rw[map_sub,map_pow,sub_eq_zero]
      exact hg'
    have hm:=(Ideal.Quotient.eq_zero_iff_mem).mp he
    change ‖((σ • a:PadicIntegersClosure):K3)-x^3‖ < 1 at hm
    rw[coe_cyclotomic_smul] at hm
    exact hm
  · intro z n hz
    let zz:cyclotomicField:=⟨z,root_mem_cyclotomicField n z hz⟩
    exact σ.commutes zz
theorem exists_frobLift : ∃ F : Gal3, IsFrobLift F :=by
  obtain ⟨F,hFnorm,hFfix⟩:=exists_frob_cyclotomic
  refine ⟨F,?_,?_⟩
  · intro x hx
    have hxnorm:‖x‖ ≤ 1:=by
      rw[← nrm_eq_norm]
      exact hx
    have h:=hFnorm x hxnorm
    simpa[nrm_eq_norm] using h
  · intro z n hz
    exact hFfix z n hz
lemma fixesRootsOfUnity_conj {g σ:Gal3} (hσ:FixesRootsOfUnity σ) :
    FixesRootsOfUnity (g*σ*g⁻¹):=by
  intro z n hn hz
  have hz':(g⁻¹ z)^n=1:=by
    calc
      (g⁻¹ z)^n=g⁻¹ (z^n):=by rw[map_pow]
      _=g⁻¹ 1:=by rw[hz]
      _=1:=map_one _
  have hfix:=hσ (g⁻¹ z) n hn hz'
  change g (σ (g⁻¹ z))=z
  rw[hfix]
  simp
lemma isWild_conj_of_frob {F σ:Gal3} (hF:IsFrobLift F) (hσ:IsWild σ) :
    IsWild (F*σ*F⁻¹):=by
  intro x hx
  let y:K3:=F⁻¹ x
  have hy0:y ≠ 0:=by
    intro h0
    apply hx
    have h:=congrArg (fun z=>F z) h0
    simpa[y] using h
  let e:K3:=σ y/y-1
  have he_lt:‖e‖ < 1:=by
    have h:=hσ y hy0
    rw[nrm_eq_norm] at h
    exact h
  have hσy:σ y=y*(1+e):=by
    dsimp[e]
    field_simp[hy0]
    ring
  have h1e_le:‖(1:K3)+e‖ ≤ 1:=by
    calc
      ‖(1:K3)+e‖ ≤ max ‖(1:K3)‖ ‖e‖:=IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1:=max_le (by simp) (le_of_lt he_lt)
  have h3_lt:‖(3:K3)‖ < 1:=by
    rw[← nrm_eq_norm]
    exact nrm_three_lt_one
  have h3_le:‖(3:K3)‖ ≤ 1:=le_of_lt h3_lt
  have hterm1:‖(3:K3)*e‖ < 1:=by
    rw[norm_mul]
    calc
      ‖(3:K3)‖*‖e‖ ≤ 1*‖e‖ :=
        mul_le_mul_of_nonneg_right h3_le (norm_nonneg e)
      _=‖e‖:=one_mul _
      _ < 1:=he_lt
  have hterm2:‖(3:K3)*e^2‖ < 1:=by
    rw[norm_mul,norm_pow]
    have he2:‖e‖^2 < 1:=pow_lt_one₀ (norm_nonneg e) he_lt (by norm_num)
    calc
      ‖(3:K3)‖*‖e‖^2 ≤ 1*‖e‖^2 :=
        mul_le_mul_of_nonneg_right h3_le (pow_nonneg (norm_nonneg e) _)
      _=‖e‖^2:=one_mul _
      _ < 1:=he2
  have hterm3:‖e^3‖ < 1:=by
    rw[norm_pow]
    exact pow_lt_one₀ (norm_nonneg e) he_lt (by norm_num)
  have hpoly:‖(1+e)^3-1‖ < 1:=by
    have h12:‖(3:K3)*e+(3:K3)*e^2‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm1 hterm2)
    have h123:‖(3:K3)*e+(3:K3)*e^2+e^3‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h12 hterm3)
    have heq:(1+e)^3-1=(3:K3)*e+(3:K3)*e^2+e^3:=by ring
    rwa[heq]
  have hFe_lt:‖F (1+e)-1‖ < 1:=by
    have hF1:=hF.1 (1+e) h1e_le
    rw[nrm_eq_norm] at hF1
    have heq:F (1+e)-1=(F (1+e) - (1+e)^3)+((1+e)^3-1):=by ring
    rw[heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hF1 hpoly)
  have hratio:(F*σ*F⁻¹) x/x=F (1+e):=by
    change F (σ (F⁻¹ x))/x=F (1+e)
    change F (σ y)/x=F (1+e)
    rw[hσy,map_mul]
    have hFy:F y=x:=by
      dsimp[y]
      simp
    rw[hFy]
    field_simp[hx]
  rw[nrm_eq_norm,hratio]
  exact hFe_lt
lemma fixes_prime_to_three_radical {τ:Gal3} (hw:IsWild τ)
    (hro:FixesRootsOfUnity τ) {b:ℚ_[3]} (hb0:b ≠ 0) {m:ℕ} (hm:0 < m)
    (hnd:¬ 3 ∣ m) {x:K3} (hx:x^m=algebraMap ℚ_[3] K3 b):τ x=x:=by
  have hbK0:algebraMap ℚ_[3] K3 b ≠ 0:=by
    intro h0
    apply hb0
    exact (algebraMap ℚ_[3] K3).injective (by simpa using h0)
  have hx0:x ≠ 0:=by
    intro h0
    rw[h0,zero_pow hm.ne'] at hx
    exact hb0 ((algebraMap ℚ_[3] K3).injective (by simpa using hx.symm))
  have hratio_pow:(τ x/x)^m=1:=by
    rw[div_pow,← map_pow,hx,τ.commutes b]
    exact div_self hbK0
  have hclose:‖τ x/x-1‖ < 1:=by
    have h:=hw x hx0
    rw[nrm_eq_norm] at h
    exact h
  have hratio:=rootOfUnity_eq_one_of_norm_sub_one_lt_one hm hnd hratio_pow hclose
  have hxeq:τ x=x:=(div_eq_one_iff_eq hx0).mp hratio
  exact hxeq
lemma fixes_three_power_radical_comm {F σ:Gal3}
    (hF3:∀ (z:K3) (k:ℕ),z^(3^k)=1 → F z=z)
    (hσro:FixesRootsOfUnity σ)
    {b:ℚ_[3]} (hb0:b ≠ 0) {k:ℕ} {x:K3}
    (hx:x^(3^k)=algebraMap ℚ_[3] K3 b) :
    (F*σ*F⁻¹*σ⁻¹) x=x:=by
  let N:ℕ:=3^k
  have hNpos:0 < N:=pow_pos (by norm_num) k
  have hbK0:algebraMap ℚ_[3] K3 b ≠ 0:=by
    intro h0
    apply hb0
    exact (algebraMap ℚ_[3] K3).injective (by simpa using h0)
  have hx0:x ≠ 0:=by
    intro h0
    rw[h0,zero_pow hNpos.ne'] at hx
    exact hb0 ((algebraMap ℚ_[3] K3).injective (by simpa using hx.symm))
  have hF3N:∀ z:K3,z^N=1 → F z=z:=by
    intro z hz
    exact hF3 z k hz
  have hFinv3N:∀ z:K3,z^N=1 → F⁻¹ z=z:=by
    intro z hz
    have h:=congrArg (fun w=>F⁻¹ w) (hF3 z k hz)
    simpa using h.symm
  have hσN:∀ z:K3,z^N=1 → σ z=z:=by
    intro z hz
    exact hσro z N hNpos hz
  let ζ:K3:=σ⁻¹ x/x
  have hσinvxN:(σ⁻¹ x)^N=x^N:=by
    calc
      (σ⁻¹ x)^N=σ⁻¹ (x^N):=by rw[map_pow]
      _=σ⁻¹ (algebraMap ℚ_[3] K3 b):=by rw[hx]
      _=algebraMap ℚ_[3] K3 b:=(σ⁻¹).commutes b
      _=x^N:=hx.symm
  have hζN:ζ^N=1:=by
    dsimp[ζ]
    rw[div_pow]
    change (σ⁻¹ x)^N/x^N=1
    rw[hσinvxN,div_self (pow_ne_zero N hx0)]
  have hζ0:ζ ≠ 0:=by
    intro h0
    rw[h0] at hζN
    rw[zero_pow hNpos.ne'] at hζN
    exact zero_ne_one hζN
  have hζσ:σ ζ=ζ:=hσN ζ hζN
  have hζF:F ζ=ζ:=hF3N ζ hζN
  have hζFinv:F⁻¹ ζ=ζ:=hFinv3N ζ hζN
  have hσinvx:σ⁻¹ x=ζ*x:=by
    dsimp[ζ]
    field_simp[hx0]
  have hσx:σ x=ζ⁻¹*x:=by
    have h:=congrArg (fun w=>σ w) hσinvx
    rw[show σ (σ⁻¹ x)=x by simp,map_mul,hζσ] at h
    have h2:ζ*σ x=x:=h.symm
    calc
      σ x=ζ⁻¹*(ζ*σ x):=by field_simp[hζ0]
      _=ζ⁻¹*x:=by rw[h2]
  let θ:K3:=F x/x
  have hFxN:(F x)^N=x^N:=by
    calc
      (F x)^N=F (x^N):=by rw[map_pow]
      _=F (algebraMap ℚ_[3] K3 b):=by rw[hx]
      _=algebraMap ℚ_[3] K3 b:=F.commutes b
      _=x^N:=hx.symm
  have hθN:θ^N=1:=by
    dsimp[θ]
    rw[div_pow,hFxN,div_self (pow_ne_zero N hx0)]
  have hθF:F θ=θ:=hF3N θ hθN
  have hθσ:σ θ=θ:=hσN θ hθN
  have hθ0:θ ≠ 0:=by
    intro h0
    rw[h0] at hθN
    rw[zero_pow hNpos.ne'] at hθN
    exact zero_ne_one hθN
  have hFxθ:F x=θ*x:=by
    dsimp[θ]
    field_simp[hx0]
  have hFinvx:F⁻¹ x=θ⁻¹*x:=by
    have hFx:F (θ⁻¹*x)=x:=by
      calc
        F (θ⁻¹*x)=F (θ⁻¹)*F x:=by rw[map_mul]
        _=θ⁻¹*(θ*x):=by rw[map_inv₀,hθF,hFxθ]
        _=x:=by field_simp[hθ0]
    apply F.injective
    rw[show F (F⁻¹ x)=x by simp,hFx]
  have hσFinvx:σ (F⁻¹ x)=ζ⁻¹*F⁻¹ x:=by
    rw[hFinvx]
    calc
      σ (θ⁻¹*x)=σ (θ⁻¹)*σ x:=by rw[map_mul]
      _=θ⁻¹*(ζ⁻¹*x):=by rw[map_inv₀,hθσ,hσx]
      _=ζ⁻¹*(θ⁻¹*x):=by ring
  have hfin:(F*σ*F⁻¹*σ⁻¹) x=x:=by
    change F (σ (F⁻¹ (σ⁻¹ x)))=x
    rw[hσinvx,map_mul,hζFinv]
    rw[map_mul,hζσ,hσFinvx]
    have hcancel:ζ*(ζ⁻¹*F⁻¹ x)=F⁻¹ x:=by field_simp[hζ0]
    rw[hcancel]
    simp
  exact hfin
end Mo214693Skel
