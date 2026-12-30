import Mo214693Skel.Commutator
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
theorem frob_ratio_cube (W:Wit) {F:Gal3} (hF:IsFrobLift F) {a c:K3}
    (ha:a ∈ W.D) (ha0:a ≠ 0) (hc:c^3=a) (hR:∀ σ ∈ Rsub,σ c=c) :
    ∃ d ∈ W.D,d^3=F a/a:=by
  let b:K3:=F a/a
  have hFaD:F a ∈ W.D:=W.F_maps_D F ha
  have hbD:b ∈ W.D:=W.D.div_mem hFaD ha
  have hFa0:F a ≠ 0:=by
    intro h0
    exact ha0 (F.injective (by simpa using h0))
  have hb0:b ≠ 0:=div_ne_zero hFa0 ha0
  by_contra hnot
  have hnc:∀ d ∈ W.D,d^3 ≠ b:=by
    intro d hd h3
    exact hnot ⟨d,hd,h3⟩
  have hc0:c ≠ 0:=by
    intro h0
    rw[h0,zero_pow (by norm_num:3 ≠ 0)] at hc
    exact ha0 hc.symm
  let c':K3:=F c/c
  have hc'3:c'^3=b:=by
    dsimp[c',b]
    rw[div_pow,← map_pow,hc]
  obtain ⟨σ,hσV,hσmove⟩:=V_moves_noncube_radical (D:=W.D)
    (Wit.D_le_Qur W) hbD hb0 hnc hc'3
  have hfixc':∀ τ:Gal3,τ ∈ Vsub → τ c'=c':=by
    intro τ hτ
    have hτa:τ a=a:=fixes_Qur_of_Vsub hτ (Wit.D_le_Qur W ha)
    let ζ:K3:=τ c/c
    have hζ3:ζ^3=1:=by
      dsimp[ζ]
      rw[div_pow,← map_pow,hc,hτa,div_self ha0]
    have hζ0:ζ ≠ 0:=by
      intro h0
      rw[h0] at hζ3
      norm_num at hζ3
    have hτc:τ c=ζ*c:=by
      dsimp[ζ]
      field_simp[hc0]
    have hτfixζ:τ ζ=ζ:=(mem_Vsub.mp hτ).2 ζ 3 (by norm_num) hζ3
    let σ0:Gal3:=F⁻¹*τ*F
    have hσ0V:σ0 ∈ Vsub:=by
      have h:=conj_mem_Vsub (g:=F⁻¹) hτ
      simpa[σ0] using h
    have hσ0a:σ0 a=a:=fixes_Qur_of_Vsub hσ0V (Wit.D_le_Qur W ha)
    let u:K3:=σ0 c/c
    have hu3:u^3=1:=by
      dsimp[u]
      rw[div_pow,← map_pow,hc,hσ0a,div_self ha0]
    have hu0:u ≠ 0:=by
      intro h0
      rw[h0] at hu3
      norm_num at hu3
    have hτfixu:τ u=u:=(mem_Vsub.mp hτ).2 u 3 (by norm_num) hu3
    have hσ0c:σ0 c=u*c:=by
      dsimp[u]
      field_simp[hc0]
    have hFu:F u=u:=hF.2 u 1 (by simpa using hu3)
    have hτFc:τ (F c)=u*F c:=by
      have h1:F (σ0 c)=τ (F c):=by
        change F ((F⁻¹*τ*F) c)=τ (F c)
        simp
      have h2:F (σ0 c)=F (u*c):=by rw[hσ0c]
      calc
        τ (F c)=F (σ0 c):=h1.symm
        _=F (u*c):=h2
        _=F u*F c:=by rw[map_mul]
        _=u*F c:=by rw[hFu]
    have hσ0inv_c:σ0⁻¹ c=u⁻¹*c:=by
      have hσ0inv_u:σ0⁻¹ u=u :=
        (mem_Vsub.mp (Vsub.inv_mem hσ0V)).2 u 3 (by norm_num) hu3
      have h2:c=u*σ0⁻¹ c:=by
        calc
          c=σ0⁻¹ (σ0 c):=by simp
          _=σ0⁻¹ (u*c):=by rw[hσ0c]
          _=σ0⁻¹ u*σ0⁻¹ c:=by rw[map_mul]
          _=u*σ0⁻¹ c:=by rw[hσ0inv_u]
      calc
        σ0⁻¹ c=u⁻¹*(u*σ0⁻¹ c):=by field_simp[hu0]
        _=u⁻¹*c:=by rw[← h2]
    let r:Gal3:=F*σ0*F⁻¹*σ0⁻¹
    have hrR:r ∈ Rsub:=comm_mem_R hF hσ0V
    have hrc:r c=c:=hR r hrR
    have hr_eq:r=τ*σ0⁻¹:=by
      dsimp[r,σ0]
      group
    have hrc_expand:r c=u⁻¹*ζ*c:=by
      rw[hr_eq]
      change τ (σ0⁻¹ c)=u⁻¹*ζ*c
      rw[hσ0inv_c,map_mul,map_inv₀,hτfixu,hτc]
      ring
    have hratio:u⁻¹*ζ=1:=by
      apply mul_right_cancel₀ hc0
      calc
        (u⁻¹*ζ)*c=r c:=by rw[hrc_expand]
        _=c:=hrc
        _=1*c:=by rw[one_mul]
    have hζeq:ζ=u:=by
      have h:=congrArg (fun x=>u*x) hratio
      simpa[hu0,mul_assoc] using h
    have hτc':τ c'=c':=by
      dsimp[c']
      rw[map_div₀,hτFc,hτc,hζeq]
      rw[mul_div_mul_left _ _ hu0]
    exact hτc'
  exact hσmove (hfixc' σ hσV)
theorem R_acts_in_Wset (W:Wit):∃ ρ:Rsub →* Equiv.Perm (ZMod 9 × ZMod 3),
    (∀ (σ:Rsub) p,(σ:Gal3) (W.root p)=W.root (ρ σ p)) ∧ ∀ σ,ρ σ ∈ Wset:=by
  classical
  have hθD:W.θ ∈ W.D:=IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
  have hθQur:W.θ ∈ Qur:=Wit.D_le_Qur W hθD
  have hs_ex:∀ σ:Rsub,∃ s:ZMod 9,
      W.ζ^s.val=(σ:Gal3) W.α/W.α:=by
    intro σ
    have hθfix:(σ:Gal3) W.θ=W.θ:=fixes_Qur σ.2 hθQur
    have h9:((σ:Gal3) W.α/W.α)^9=1:=by
      rw[div_pow,← map_pow,W.hα,hθfix]
      exact div_self W.theta_ne_zero
    obtain ⟨i,hi,hieq⟩:=W.hζ.eq_pow_of_pow_eq_one h9
    refine ⟨(i:ZMod 9),?_⟩
    rw[ZMod.val_cast_of_lt hi,hieq]
  let sOf:Rsub → ZMod 9:=fun σ=>Classical.choose (hs_ex σ)
  have hsOf:∀ σ:Rsub,W.ζ^(sOf σ).val=(σ:Gal3) W.α/W.α :=
    fun σ=>Classical.choose_spec (hs_ex σ)
  have hαact:∀ σ:Rsub,(σ:Gal3) W.α=W.ζ^(sOf σ).val*W.α:=by
    intro σ
    have h:=hsOf σ
    rw[h]
    field_simp[W.alpha_ne_zero]
  have hσζ:∀ σ:Rsub,(σ:Gal3) W.ζ=W.ζ:=fun σ =>
    σ.2.1.2 W.ζ 9 (by norm_num) W.hζ.pow_eq_one
  have he_ex:∀ (σ:Rsub) (i:ZMod 9),∃ e:ZMod 3,
      W.ω^e.val=(σ:Gal3) (W.β i)/W.β (i+sOf σ):=by
    intro σ i
    have hβ3:((σ:Gal3) (W.β i))^3 =
        1+W.ζ^(i+sOf σ).val*W.α:=by
      rw[← map_pow,W.hβ i,map_add,map_one,map_mul,map_pow,hσζ σ,hαact σ]
      congr 1
      rw[W.zeta_pow_add i (sOf σ)]
      ring
    have hratio3:((σ:Gal3) (W.β i)/W.β (i+sOf σ))^3=1:=by
      rw[div_pow,hβ3,← W.hβ (i+sOf σ),
        div_self (pow_ne_zero 3 (W.beta_ne_zero _))]
    obtain ⟨e,he,heeq⟩:=W.hω.eq_pow_of_pow_eq_one hratio3
    refine ⟨(e:ZMod 3),?_⟩
    rw[ZMod.val_cast_of_lt he,heeq]
  let eOf:Rsub → ZMod 9 → ZMod 3:=fun σ i=>Classical.choose (he_ex σ i)
  have heOf:∀ (σ:Rsub) (i:ZMod 9),
      W.ω^(eOf σ i).val=(σ:Gal3) (W.β i)/W.β (i+sOf σ) :=
    fun σ i=>Classical.choose_spec (he_ex σ i)
  have hβact:∀ (σ:Rsub) (i:ZMod 9),
      (σ:Gal3) (W.β i)=W.ω^(eOf σ i).val*W.β (i+sOf σ):=by
    intro σ i
    have h:=heOf σ i
    rw[h]
    field_simp[W.beta_ne_zero (i+sOf σ)]
  let pOf:Rsub → Equiv.Perm (ZMod 9 × ZMod 3):=fun σ=>Wact (sOf σ) (eOf σ)
  have hρ:∀ (σ:Rsub) (q:ZMod 9 × ZMod 3),
      (σ:Gal3) (W.root q)=W.root (pOf σ q):=by
    intro σ q
    rcases q with ⟨i,k⟩
    have hfixω:(σ:Gal3) (W.ω^k.val)=W.ω^k.val:=by
      apply σ.2.1.2 (W.ω^k.val) 3 (by norm_num)
      rw[← pow_mul,mul_comm,pow_mul,W.hω.pow_eq_one,one_pow]
    have hωeq:W.ω^(k.val+(eOf σ i).val) =
        W.ω^(k+eOf σ i).val:=by
      rw[pow_add,← W.omega_pow_add k (eOf σ i)]
    change (σ:Gal3) (W.ω^k.val*W.β i) =
      W.ω^(k+eOf σ i).val*W.β (i+sOf σ)
    rw[map_mul,hfixω,hβact σ i,← mul_assoc,← pow_add,hωeq]
  have perm_ext_root:∀ p q:Equiv.Perm (ZMod 9 × ZMod 3),
      (∀ x,W.root (p x)=W.root (q x)) → p=q:=by
    intro p q h
    apply Equiv.ext
    intro x
    exact W.root_injective (h x)
  let ρ:Rsub →* Equiv.Perm (ZMod 9 × ZMod 3):={
    toFun:=pOf
    map_one':=by
      apply perm_ext_root
      intro x
      have h:=hρ 1 x
      simpa using h.symm
    map_mul':=by
      intro σ τ
      apply perm_ext_root
      intro x
      have hσ:=hρ σ (pOf τ x)
      have hτ:=hρ τ x
      have hστ:=hρ (σ*τ) x
      calc
        W.root (pOf (σ*τ) x)=((σ*τ:Rsub):Gal3) (W.root x):=hστ.symm
        _=(σ:Gal3) ((τ:Gal3) (W.root x)):=rfl
        _=(σ:Gal3) (W.root (pOf τ x)):=by rw[hτ]
        _=W.root (pOf σ (pOf τ x)):=hσ
        _=W.root ((pOf σ*pOf τ) x):=rfl
  }
  refine ⟨ρ,?_,?_⟩
  · intro σ q
    exact hρ σ q
  · intro σ
    exact ⟨sOf σ,eOf σ,rfl⟩
lemma Wit.oneAddThetaRes_pow_26 (W:Wit):(1+W.thetaRes)^26=1:=by
  have h3:(3:Wit.resField W)=0:=W.three_eq_zero_res
  have h6:(6:Wit.resField W)=0:=by
    calc
      (6:Wit.resField W)=2*3:=by norm_num
      _=0:=by rw[h3,mul_zero]
  have h9:(9:Wit.resField W)=0:=by
    calc
      (9:Wit.resField W)=3*3:=by norm_num
      _=0:=by rw[h3,mul_zero]
  have h7:(7:Wit.resField W)=1:=by
    calc
      (7:Wit.resField W)=1+6:=by norm_num
      _=1:=by rw[h6,add_zero]
  have h:=one_add_theta_pow_26_eq (R:=Wit.resField W) W.thetaRes_cubic
  rw[h]
  simp[h3,h6,h7,h9]
lemma Wit.thetaRes_pow_mul_26 (W:Wit) (i j:ℕ) :
    (W.thetaRes^i*(1+W.thetaRes)^j)^26=1:=by
  rw[mul_pow]
  have hi:(W.thetaRes^i)^26=1:=by
    rw[← pow_mul,mul_comm i 26,pow_mul,W.thetaRes_pow_26,one_pow]
  have hj:((1+W.thetaRes)^j)^26=1:=by
    rw[← pow_mul,mul_comm j 26,pow_mul,W.oneAddThetaRes_pow_26,one_pow]
  rw[hi,hj,mul_one]
lemma l_mul_cocycle {R:Type*}[CommRing R] {u v lu lv:R}
    (hu:3*lu=u^26-1) (hv:3*lv=v^26-1) :
    3*(u^26*lv+lu)=(u*v)^26-1:=by
  rw[mul_pow]
  calc
    3*(u^26*lv+lu)=u^26*(3*lv)+3*lu:=by ring
    _=u^26*(v^26-1)+(u^26-1):=by rw[hv,hu]
    _=u^26*v^26-1:=by ring
lemma l_cube_mul {R:Type*}[CommRing R] {u lu:R}
    (hu:3*lu=u^26-1) :
    3*(lu*(u^52+u^26+1))=(u^3)^26-1:=by
  have h52:u^52=(u^26)^2:=by
    rw[show 52=26*2 by norm_num,pow_mul]
  have hpow:(u^3)^26=(u^26)^3:=by
    rw[← pow_mul,← pow_mul,show 3*26=26*3 by norm_num]
  rw[hpow]
  calc
    3*(lu*(u^52+u^26+1)) =
        (3*lu)*(u^52+u^26+1):=by ring
    _=(u^26-1)*(u^52+u^26+1):=by rw[hu]
    _=(u^26)^3-1:=by rw[h52]; ring
lemma l_cube_res_zero {R:Type*}[CommRing R] {u lu:R}
    (h3:(3:R)=0) (hu:3*lu=u^26-1) (hu26:u^26=1) :
    lu*(u^52+u^26+1)=0:=by
  have h52:u^52=(u^26)^2:=by
    rw[show 52=26*2 by norm_num,pow_mul]
  rw[h52,hu26]
  have hones:(1:R)+1+1=0:=by
    rw[show (1:R)+1+1=3 by norm_num,h3]
  rw[one_pow,hones,mul_zero]
noncomputable def Wit.lThetaPowInt (W:Wit):ℕ → W.DInt
  | 0=>0
  | n+1=>W.thetaInt^26*W.lThetaPowInt n+W.lThetaInt
lemma Wit.three_mul_lThetaPowInt (W:Wit) (n:ℕ) :
    3*W.lThetaPowInt n=(W.thetaInt^n)^26-1:=by
  induction n with
  | zero =>
      simp[Wit.lThetaPowInt]
  | succ n ih =>
      change 3*(W.thetaInt^26*W.lThetaPowInt n+W.lThetaInt) =
        (W.thetaInt^(n+1))^26-1
      have hc:=l_mul_cocycle (u:=W.thetaInt) (v:=W.thetaInt^n)
        (lu:=W.lThetaInt) (lv:=W.lThetaPowInt n) W.three_mul_lThetaInt ih
      simpa[pow_succ'] using hc
noncomputable def Wit.lOnePlusPowInt (W:Wit):ℕ → W.DInt
  | 0=>0
  | n+1=>(1+W.thetaInt)^26*W.lOnePlusPowInt n+W.lOnePlusThetaInt
lemma Wit.three_mul_lOnePlusPowInt (W:Wit) (n:ℕ) :
    3*W.lOnePlusPowInt n=((1+W.thetaInt)^n)^26-1:=by
  induction n with
  | zero =>
      simp[Wit.lOnePlusPowInt]
  | succ n ih =>
      change 3*((1+W.thetaInt)^26*W.lOnePlusPowInt n +
          W.lOnePlusThetaInt)=((1+W.thetaInt)^(n+1))^26-1
      have hc:=l_mul_cocycle (u:=1+W.thetaInt) (v:=(1+W.thetaInt)^n)
        (lu:=W.lOnePlusThetaInt) (lv:=W.lOnePlusPowInt n)
        W.three_mul_lOnePlusThetaInt ih
      simpa[pow_succ'] using hc
noncomputable def Wit.lAInt (W:Wit) (i j:ℕ):W.DInt :=
  (W.thetaInt^i)^26*W.lOnePlusPowInt j+W.lThetaPowInt i
lemma Wit.three_mul_lAInt (W:Wit) (i j:ℕ) :
    3*W.lAInt i j =
      (W.thetaInt^i*(1+W.thetaInt)^j)^26-1:=by
  dsimp[Wit.lAInt]
  exact l_mul_cocycle (u:=W.thetaInt^i) (v:=(1+W.thetaInt)^j)
    (lu:=W.lThetaPowInt i) (lv:=W.lOnePlusPowInt j)
    (W.three_mul_lThetaPowInt i) (W.three_mul_lOnePlusPowInt j)
lemma Wit.thetaRes_pow_pow_26 (W:Wit) (n:ℕ) :
    (W.thetaRes^n)^26=1:=by
  rw[← pow_mul,mul_comm n 26,pow_mul,W.thetaRes_pow_26,one_pow]
lemma Wit.lThetaPowInt_res (W:Wit) (n:ℕ) :
    Ideal.Quotient.mk W.DMax (W.lThetaPowInt n) =
      algebraMap (ZMod 3) (Wit.resField W) (n:ZMod 3) *
        Ideal.Quotient.mk W.DMax W.lThetaInt:=by
  induction n with
  | zero =>
      simp[Wit.lThetaPowInt]
  | succ n ih =>
      change Ideal.Quotient.mk W.DMax
        (W.thetaInt^26*W.lThetaPowInt n+W.lThetaInt)=_
      rw[map_add,map_mul,map_pow]
      have hθres:Ideal.Quotient.mk W.DMax W.thetaInt=W.thetaRes:=rfl
      rw[hθres,W.thetaRes_pow_26,one_mul,ih]
      have hcast:((n+1:ℕ):ZMod 3)=(n:ZMod 3)+1:=by
        push_cast
        ring
      rw[hcast,map_add,add_mul,map_one,one_mul]
lemma Wit.lOnePlusPowInt_res (W:Wit) (n:ℕ) :
    Ideal.Quotient.mk W.DMax (W.lOnePlusPowInt n) =
      algebraMap (ZMod 3) (Wit.resField W) (n:ZMod 3) *
        Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt:=by
  induction n with
  | zero =>
      simp[Wit.lOnePlusPowInt]
  | succ n ih =>
      change Ideal.Quotient.mk W.DMax
        ((1+W.thetaInt)^26*W.lOnePlusPowInt n+W.lOnePlusThetaInt)=_
      rw[map_add,map_mul,map_pow]
      have hbase:Ideal.Quotient.mk W.DMax (1+W.thetaInt) =
          1+W.thetaRes:=by
        simp[Wit.thetaRes,map_add,map_one]
      rw[hbase,W.oneAddThetaRes_pow_26,one_mul,ih]
      have hcast:((n+1:ℕ):ZMod 3)=(n:ZMod 3)+1:=by
        push_cast
        ring
      rw[hcast,map_add,add_mul,map_one,one_mul]
lemma Wit.lAInt_res (W:Wit) (i j:ℕ) :
    Ideal.Quotient.mk W.DMax (W.lAInt i j) =
      algebraMap (ZMod 3) (Wit.resField W) (i:ZMod 3) *
          Ideal.Quotient.mk W.DMax W.lThetaInt +
        algebraMap (ZMod 3) (Wit.resField W) (j:ZMod 3) *
          Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt:=by
  change Ideal.Quotient.mk W.DMax
    ((W.thetaInt^i)^26*W.lOnePlusPowInt j+W.lThetaPowInt i)=_
  rw[map_add,map_mul,map_pow]
  have hθi:Ideal.Quotient.mk W.DMax (W.thetaInt^i)=W.thetaRes^i:=by
    simp[Wit.thetaRes,map_pow]
  rw[hθi,W.thetaRes_pow_pow_26,one_mul,W.lOnePlusPowInt_res,W.lThetaPowInt_res]
  ring
lemma Wit.res_of_F_lAInt (W:Wit) {F:Gal3} (hF:IsFrobLift F) (i j:ℕ)
    {zTheta lTheta lOne lAEle:W.DInt}
    (hzTheta:((zTheta:W.DInt):K3)=F ((W.thetaInt:W.DInt):K3))
    (hlTheta:((lTheta:W.DInt):K3)=F ((W.lThetaInt:W.DInt):K3))
    (hlOne:((lOne:W.DInt):K3)=F ((W.lOnePlusThetaInt:W.DInt):K3))
    (hlA:((lAEle:W.DInt):K3)=F ((W.lAInt i j:W.DInt):K3)) :
    Ideal.Quotient.mk W.DMax lAEle =
      (Ideal.Quotient.mk W.DMax (W.lAInt i j))^3:=by
  let R:W.DInt:=(i:W.DInt)*W.lThetaInt+(j:W.DInt)*W.lOnePlusThetaInt
  have hquot:Ideal.Quotient.mk W.DMax (W.lAInt i j) =
      Ideal.Quotient.mk W.DMax R:=by
    rw[W.lAInt_res]
    dsimp[R]
    rw[map_add,map_mul,map_mul,W.natCast_mk_eq_algebraMap i,
      W.natCast_mk_eq_algebraMap j]
  obtain ⟨yR,hyR⟩:=W.F_maps_DInt F R
  have hlA_yR:Ideal.Quotient.mk W.DMax lAEle =
      Ideal.Quotient.mk W.DMax yR :=
    W.F_preserves_quotient_eq F hquot hlA hyR
  let R':W.DInt:=(i:W.DInt)*lTheta+(j:W.DInt)*lOne
  have hyR_eq:yR=R':=by
    apply Subtype.ext
    apply Subtype.ext
    have hR_val:Wit.DIntToK3 W R =
        (i:K3)*Wit.DIntToK3 W W.lThetaInt +
          (j:K3)*Wit.DIntToK3 W W.lOnePlusThetaInt:=by
      dsimp[R]
      rw[map_add,map_mul,map_mul,map_natCast,map_natCast]
    have hR'_val:Wit.DIntToK3 W R' =
        (i:K3)*Wit.DIntToK3 W lTheta +
          (j:K3)*Wit.DIntToK3 W lOne:=by
      dsimp[R']
      rw[map_add,map_mul,map_mul,map_natCast,map_natCast]
    change Wit.DIntToK3 W yR=Wit.DIntToK3 W R'
    calc
      Wit.DIntToK3 W yR=F (Wit.DIntToK3 W R):=hyR
      _=F ((i:K3)*Wit.DIntToK3 W W.lThetaInt +
            (j:K3)*Wit.DIntToK3 W W.lOnePlusThetaInt):=by rw[hR_val]
      _=(i:K3)*F (Wit.DIntToK3 W W.lThetaInt) +
            (j:K3)*F (Wit.DIntToK3 W W.lOnePlusThetaInt):=by
              simp[map_add,map_mul,map_natCast]
      _=(i:K3)*Wit.DIntToK3 W lTheta +
            (j:K3)*Wit.DIntToK3 W lOne:=by
              change (i:K3)*F ((W.lThetaInt:W.DInt):K3) +
                  (j:K3)*F ((W.lOnePlusThetaInt:W.DInt):K3) =
                (i:K3)*((lTheta:W.DInt):K3) +
                  (j:K3)*((lOne:W.DInt):K3)
              rw[hlTheta,hlOne]
      _=Wit.DIntToK3 W R':=hR'_val.symm
  have hres_yR:Ideal.Quotient.mk W.DMax yR =
      algebraMap (ZMod 3) (Wit.resField W) (i:ZMod 3) *
          (Ideal.Quotient.mk W.DMax W.lThetaInt)^3 +
        algebraMap (ZMod 3) (Wit.resField W) (j:ZMod 3) *
          (Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt)^3:=by
    rw[hyR_eq]
    dsimp[R']
    rw[map_add,map_mul,map_mul,W.natCast_mk_eq_algebraMap i,
      W.natCast_mk_eq_algebraMap j]
    have hlt:=W.res_of_F_lThetaInt hF (W.F_maps_DInt F) hzTheta hlTheta
    have hlo:=W.res_of_F_lOnePlusThetaInt hF (W.F_maps_DInt F) hzTheta hlOne
    rw[hlt,hlo]
  have hcube_alg:∀ a:ZMod 3,
      (algebraMap (ZMod 3) (Wit.resField W) a)^3 =
        algebraMap (ZMod 3) (Wit.resField W) a:=by
    intro a
    rw[← map_pow,ZMod3_cube a]
  rw[hlA_yR,hres_yR,W.lAInt_res]
  let A:Wit.resField W:=Ideal.Quotient.mk W.DMax W.lThetaInt
  let B:Wit.resField W:=Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt
  let a:Wit.resField W:=algebraMap (ZMod 3) (Wit.resField W) (i:ZMod 3)
  let b:Wit.resField W:=algebraMap (ZMod 3) (Wit.resField W) (j:ZMod 3)
  have hA:(a*A)^3=a*A^3:=by
    rw[mul_pow,hcube_alg i]
  have hB:(b*B)^3=b*B^3:=by
    rw[mul_pow,hcube_alg j]
  calc
    a*A^3+b*B^3=(a*A)^3+(b*B)^3:=by
      rw[hA,hB]
    _=(a*A+b*B)^3:=(char3_add_cube (a*A) (b*B)).symm
lemma Wit.lCubeAPow_res_zero (W:Wit) (i j:ℕ) :
    Ideal.Quotient.mk W.DMax
      (W.lAInt i j*(((W.thetaInt^i*(1+W.thetaInt)^j)^52) +
        ((W.thetaInt^i*(1+W.thetaInt)^j)^26)+1))=0:=by
  let uR:Wit.resField W :=
    W.thetaRes^i*(1+W.thetaRes)^j
  have huR26:uR^26=1:=W.thetaRes_pow_mul_26 i j
  have h3:(3:Wit.resField W)=0:=W.three_eq_zero_res
  have hu:(3:Wit.resField W)*Ideal.Quotient.mk W.DMax (W.lAInt i j) =
      uR^26-1:=by
    have hm:=congrArg (Ideal.Quotient.mk W.DMax) (W.three_mul_lAInt i j)
    simpa[uR,Wit.thetaRes,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat] using hm
  have hkill:=l_cube_res_zero (u:=uR)
    (lu:=Ideal.Quotient.mk W.DMax (W.lAInt i j)) h3 hu huR26
  have hmap:Ideal.Quotient.mk W.DMax
      (W.lAInt i j*(((W.thetaInt^i*(1+W.thetaInt)^j)^52) +
        ((W.thetaInt^i*(1+W.thetaInt)^j)^26)+1)) =
      Ideal.Quotient.mk W.DMax (W.lAInt i j) *
        (uR^52+uR^26+1):=by
    simp only[uR,Wit.thetaRes,map_mul,map_add,map_pow,map_one]
  rw[hmap,hkill]
lemma eq_algebraMap_of_pow_three_eq_self {F:Type*}[Field F][Algebra (ZMod 3) F]
    {x:F} (hx:x^3=x):∃ c:ZMod 3,x=algebraMap (ZMod 3) F c:=by
  have hfac:x*(x-1)*(x+1)=0:=by
    calc
      x*(x-1)*(x+1)=x^3-x:=by ring
      _=0:=by rw[hx]; ring
  rcases mul_eq_zero.mp hfac with h12|hplus
  · rcases mul_eq_zero.mp h12 with hx0|hxm1
    · refine ⟨0,?_⟩
      simpa[hx0]
    · have hx1:x=1:=sub_eq_zero.mp hxm1
      refine ⟨1,?_⟩
      simpa[hx1]
  · have hxm:x=-1:=by linear_combination hplus
    refine ⟨-1,?_⟩
    simpa[hxm]
lemma Wit.lA_res_constant_iff (W:Wit) (i j:ℕ) :
    (∃ c:ZMod 3,Ideal.Quotient.mk W.DMax (W.lAInt i j) =
        algebraMap (ZMod 3) (Wit.resField W) c) ↔
      (3 ∣ i ∧ 3 ∣ j):=by
  constructor
  · rintro ⟨c,hc⟩
    have hres:=W.lAInt_res i j
    have heq:algebraMap (ZMod 3) (Wit.resField W) c =
        algebraMap (ZMod 3) (Wit.resField W) (i:ZMod 3) *
            Ideal.Quotient.mk W.DMax W.lThetaInt +
          algebraMap (ZMod 3) (Wit.resField W) (j:ZMod 3) *
            Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt:=by
      rw[← hc,hres]
    have hz:=W.lTheta_lOneRes_independent (i:ZMod 3) (j:ZMod 3) ⟨c,heq⟩
    constructor
    · exact (ZMod.natCast_eq_zero_iff i 3).mp hz.1
    · exact (ZMod.natCast_eq_zero_iff j 3).mp hz.2
  · rintro ⟨hi,hj⟩
    refine ⟨0,?_⟩
    rw[W.lAInt_res]
    have hi0:(i:ZMod 3)=0:=(ZMod.natCast_eq_zero_iff i 3).mpr hi
    have hj0:(j:ZMod 3)=0:=(ZMod.natCast_eq_zero_iff j 3).mpr hj
    simp[hi0,hj0]
lemma Wit.lA_res_not_fixed_by_cube (W:Wit) (i j:ℕ)
    (hij:¬ (3 ∣ i ∧ 3 ∣ j)) :
    (Ideal.Quotient.mk W.DMax (W.lAInt i j))^3 ≠
      Ideal.Quotient.mk W.DMax (W.lAInt i j):=by
  intro hx
  obtain ⟨c,hc⟩:=eq_algebraMap_of_pow_three_eq_self hx
  exact hij ((W.lA_res_constant_iff i j).mp ⟨c,hc⟩)
end Mo214693Skel
