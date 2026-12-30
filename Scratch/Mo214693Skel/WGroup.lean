import Mo214693Skel.LocalClaim
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
structure Wit where
  θ:K3
  α:K3
  ζ:K3
  ω:K3
  β:ZMod 9→K3
  hθ:θ^3+2*θ-1=0
  hα:α^9=θ
  hζ:IsPrimitiveRoot ζ 9
  hω:IsPrimitiveRoot ω 3
  hωζ:ω=ζ^3
  hβ:∀ i:ZMod 9,β i^3=1+ζ^i.val*α
theorem exists_wit:Nonempty Wit:=by
  classical
  have hdeg:(X^3+2*X-1:K3[X]).degree≠0:=by
    have h:(X^3+2*X-1:K3[X]).degree=3:=by compute_degree!
    rw[h]
    norm_num
  obtain ⟨θ,hθroot⟩:=IsAlgClosed.exists_root (X^3+2*X-1:K3[X]) hdeg
  have hθ:θ^3+2*θ-1=0:=by
    simpa[Polynomial.IsRoot] using hθroot
  obtain ⟨α,hα⟩:=IsAlgClosed.exists_pow_nat_eq θ (by norm_num:0<9)
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K3 9
  let ω:K3:=ζ^3
  have hω:IsPrimitiveRoot ω 3 :=
    hζ.pow (by norm_num:0<9) (by norm_num:9=3*3)
  have hβex:∀ i:ZMod 9,∃ b:K3,b^3=1+ζ^i.val*α:=fun i =>
    IsAlgClosed.exists_pow_nat_eq (1+ζ^i.val*α) (by norm_num:0<3)
  let β:ZMod 9→K3:=fun i=>Classical.choose (hβex i)
  have hβ:∀ i:ZMod 9,β i^3=1+ζ^i.val*α:=fun i =>
    Classical.choose_spec (hβex i)
  exact ⟨{ θ:=θ,α:=α,ζ:=ζ,ω:=ω,β:=β,hθ:=hθ,hα:=hα,hζ:=hζ,hω:=hω,hωζ:=rfl,hβ:=hβ }⟩
noncomputable def Wit.root (W:Wit) (p:ZMod 9×ZMod 3):K3:=W.ω^p.2.val*W.β p.1
theorem Wit.aeval_root (W:Wit) (p:ZMod 9×ZMod 3) :
    Polynomial.aeval (W.root p) fb=0:=by
  have hz3:W.root p^3-1=W.ζ^p.1.val*W.α:=by
    unfold Wit.root
    rw[mul_pow,← pow_mul,mul_comm p.2.val 3,pow_mul,W.hω.pow_eq_one,one_pow,one_mul,
      W.hβ p.1]
    ring
  have hz9:(W.root p^3-1)^9=W.θ:=by
    rw[hz3,mul_pow]
    have hζ9:(W.ζ^p.1.val)^9=1:=by
      rw[← pow_mul,show p.1.val*9=9*p.1.val by ring,pow_mul,
        W.hζ.pow_eq_one,one_pow]
    rw[hζ9,one_mul,W.hα]
  rw[show fb=f.comp (X^3-1:ℚ[X]) from fb_eq_comp,Polynomial.aeval_comp]
  rw[show (Polynomial.aeval (W.root p) (X^3-1:ℚ[X]))=W.root p^3-1 by simp]
  rw[show f=g.comp (X^9:ℚ[X]) from f_eq_comp,Polynomial.aeval_comp]
  rw[show (Polynomial.aeval (W.root p^3-1) (X^9:ℚ[X]))=(W.root p^3-1)^9 by simp]
  rw[hz9]
  unfold g
  simpa[Polynomial.aeval_def] using W.hθ
theorem Wit.root_injective (W:Wit):Function.Injective W.root:=by
  have hroot3:∀ r:ZMod 9×ZMod 3,W.root r^3=1+W.ζ^r.1.val*W.α:=by
    intro r
    unfold Wit.root
    rw[mul_pow,← pow_mul,mul_comm r.2.val 3,pow_mul,W.hω.pow_eq_one,one_pow,
      one_mul,W.hβ r.1]
  have hθne:W.θ≠-1:=by
    intro h
    have hh:=W.hθ
    rw[h] at hh
    norm_num at hh
  have hαne:W.α≠0:=by
    intro h
    have hθ0:W.θ=0:=by
      rw[← W.hα,h,zero_pow (by norm_num)]
    have hh:=W.hθ
    rw[hθ0] at hh
    norm_num at hh
  have hβne:∀ i:ZMod 9,W.β i≠0:=by
    intro i h0
    have hsi:W.ζ^i.val*W.α=-1:=by
      have h:=W.hβ i
      rw[h0,zero_pow (by norm_num)] at h
      rw[eq_neg_iff_add_eq_zero,add_comm]
      exact h.symm
    have hpow:=congrArg (fun x:K3=>x^9) hsi
    rw[mul_pow] at hpow
    have hz9:(W.ζ^i.val)^9=1:=by
      rw[← pow_mul,show i.val*9=9*i.val by ring,pow_mul,W.hζ.pow_eq_one,one_pow]
    rw[hz9,one_mul,W.hα] at hpow
    norm_num at hpow
    exact hθne hpow
  intro p q hpq
  have h3:W.ζ^p.1.val*W.α=W.ζ^q.1.val*W.α:=by
    have hc:=congrArg (fun x:K3=>x^3) hpq
    rw[hroot3 p,hroot3 q] at hc
    exact add_left_cancel hc
  have hζeq:W.ζ^p.1.val=W.ζ^q.1.val:=mul_right_cancel₀ hαne h3
  have hival:p.1.val=q.1.val :=
    W.hζ.pow_inj (ZMod.val_lt p.1) (ZMod.val_lt q.1) hζeq
  have hi:p.1=q.1:=ZMod.val_injective 9 hival
  have hkeq:W.ω^p.2.val=W.ω^q.2.val:=by
    unfold Wit.root at hpq
    rw[hi] at hpq
    exact mul_right_cancel₀ (hβne q.1) hpq
  have hkval:p.2.val=q.2.val :=
    W.hω.pow_inj (ZMod.val_lt p.2) (ZMod.val_lt q.2) hkeq
  have hk:p.2=q.2:=ZMod.val_injective 3 hkval
  exact Prod.ext hi hk
def Wact (s:ZMod 9) (e:ZMod 9→ZMod 3):Equiv.Perm (ZMod 9×ZMod 3) where
  toFun p:=(p.1+s,p.2+e p.1)
  invFun p:=(p.1-s,p.2-e (p.1-s))
  left_inv p:=by ext <;> simp
  right_inv p:=by ext <;> simp
def Wset:Set (Equiv.Perm (ZMod 9×ZMod 3)):={p|∃ s e,p=Wact s e}
lemma Wact_mul (s t:ZMod 9) (e f:ZMod 9→ZMod 3) :
    Wact s e*Wact t f=Wact (s+t) (fun i=>f i+e (i+t)):=by
  ext p
  · simp[Wact,Equiv.Perm.mul_apply]
    abel
  · simp[Wact,Equiv.Perm.mul_apply]
    abel
lemma Wact_inv (s:ZMod 9) (e:ZMod 9→ZMod 3) :
    (Wact s e)⁻¹=Wact (-s) (fun i=>-e (i-s)):=by
  ext p
  · simp[Wact]
    abel
  · simp[Wact]
    abel
lemma Wact_one:(1:Equiv.Perm (ZMod 9×ZMod 3))=Wact 0 0:=by
  ext p <;> simp[Wact]
lemma Wact_eq_iff (s t:ZMod 9) (e f:ZMod 9→ZMod 3) :
    Wact s e=Wact t f↔s=t∧e=f:=by
  constructor
  · intro h
    have h00:=congrArg (fun p=>p (0,0)) h
    simp only[Wact,Equiv.coe_fn_mk,Prod.mk.injEq,zero_add] at h00
    refine ⟨h00.1,?_⟩
    funext i
    have hi:=congrArg (fun p=>p (i,0)) h
    simp only[Wact,Equiv.coe_fn_mk,Prod.mk.injEq,zero_add] at hi
    exact hi.2
  · rintro ⟨rfl,rfl⟩
    rfl
noncomputable def Wsub:Subgroup (Equiv.Perm (ZMod 9×ZMod 3)) where
  carrier:=Wset
  one_mem':=⟨0,0,Wact_one⟩
  mul_mem':=by
    rintro _ _ ⟨s,e,rfl⟩ ⟨t,f,rfl⟩
    exact ⟨s+t,fun i=>f i+e (i+t),Wact_mul s t e f⟩
  inv_mem':=by
    rintro _ ⟨s,e,rfl⟩
    exact ⟨-s,fun i=>-e (i-s),Wact_inv s e⟩
lemma mem_Wsub_iff {p:Equiv.Perm (ZMod 9×ZMod 3)}:p∈Wsub↔p∈Wset:=Iff.rfl
lemma Wsub_card:Nat.card Wsub=3^11:=by
  let F:ZMod 9×(ZMod 9→ZMod 3)→Wsub :=
    fun q=>⟨Wact q.1 q.2,⟨q.1,q.2,rfl⟩⟩
  have hF:Function.Bijective F:=by
    constructor
    · rintro ⟨s,e⟩ ⟨t,f⟩ h
      have h':Wact s e=Wact t f:=congrArg Subtype.val h
      have h'':=(Wact_eq_iff s t e f).mp h'
      exact Prod.ext h''.1 h''.2
    · rintro ⟨p,hp⟩
      rcases hp with ⟨s,e,hpe⟩
      refine ⟨(s,e),?_⟩
      exact Subtype.ext hpe.symm
  have hcard:Nat.card Wsub=Nat.card (ZMod 9×(ZMod 9→ZMod 3)) :=
    (Nat.card_congr (Equiv.ofBijective F hF)).symm
  rw[hcard]
  simp[Nat.card_eq_fintype_card,Fintype.card_fun]
lemma Wsub_isPGroup:IsPGroup 3 Wsub:=by
  have h:Nat.card Wsub∣3^11:=⟨1,by rw[Wsub_card,mul_one]⟩
  exact IsPGroup.of_card_dvd_pow h
theorem Wset_cubes_noncommute :
    ∃ p∈Wset,∃ q∈Wset,p^3*q^3≠q^3*p^3:=by
  refine ⟨Wact 1 (fun i=>if i=0 then 1 else 0),⟨_,_,rfl⟩,Wact 1 0,⟨_,_,rfl⟩,?_⟩
  decide +kernel
def chi1 (p:Equiv.Perm (ZMod 9×ZMod 3)):ZMod 3 :=
  ZMod.castHom (by norm_num:3∣9) (ZMod 3) (p (0,0)).1
def chi2 (p:Equiv.Perm (ZMod 9×ZMod 3)):ZMod 3:=∑ i:ZMod 9,(p (i,0)).2
lemma chi1_Wact (s:ZMod 9) (e:ZMod 9→ZMod 3) :
    chi1 (Wact s e)=ZMod.castHom (by norm_num:3∣9) (ZMod 3) s:=by
  simp[chi1,Wact]
lemma chi2_Wact (s:ZMod 9) (e:ZMod 9→ZMod 3) :
    chi2 (Wact s e)=∑ i:ZMod 9,e i:=by
  simp[chi2,Wact]
lemma chi2_Wact_add (s t:ZMod 9) (e f:ZMod 9→ZMod 3) :
    (∑ i:ZMod 9,(fun i=>f i+e (i+t)) i) =
      (∑ i:ZMod 9,e i)+(∑ i:ZMod 9,f i):=by
  rw[Finset.sum_add_distrib]
  have hs:(∑ i:ZMod 9,e (i+t))=∑ i:ZMod 9,e i :=
    Fintype.sum_equiv (Equiv.addRight t) (fun i=>e (i+t)) e (fun i=>rfl)
  rw[hs,add_comm]
lemma chi1_hom_mul (p q:Wsub) :
    chi1 (p*q:Equiv.Perm (ZMod 9×ZMod 3)) =
      chi1 (p:Equiv.Perm (ZMod 9×ZMod 3))+chi1 (q:Equiv.Perm (ZMod 9×ZMod 3)):=by
  rcases p.2 with ⟨s,e,hpe⟩
  rcases q.2 with ⟨t,f,hqf⟩
  rw[hpe,hqf]
  change chi1 (Wact s e*Wact t f)=chi1 (Wact s e)+chi1 (Wact t f)
  rw[Wact_mul,chi1_Wact,chi1_Wact,chi1_Wact]
  change ZMod.castHom (by norm_num:3∣9) (ZMod 3) _=_
  rw[map_add]
lemma chi2_hom_mul (p q:Wsub) :
    chi2 (p*q:Equiv.Perm (ZMod 9×ZMod 3)) =
      chi2 (p:Equiv.Perm (ZMod 9×ZMod 3))+chi2 (q:Equiv.Perm (ZMod 9×ZMod 3)):=by
  rcases p.2 with ⟨s,e,hpe⟩
  rcases q.2 with ⟨t,f,hqf⟩
  rw[hpe,hqf]
  change chi2 (Wact s e*Wact t f)=chi2 (Wact s e)+chi2 (Wact t f)
  rw[Wact_mul,chi2_Wact,chi2_Wact,chi2_Wact]
  exact chi2_Wact_add s t e f
def baseW (e:ZMod 9→ZMod 3):Wsub:=⟨Wact 0 e,⟨0,e,rfl⟩⟩
def gW:Wsub:=⟨Wact 1 0,⟨1,0,rfl⟩⟩
lemma baseW_mul (e f:ZMod 9→ZMod 3):baseW e*baseW f=baseW (e+f):=by
  apply Subtype.ext
  change Wact 0 e*Wact 0 f=Wact 0 (e+f)
  rw[Wact_mul]
  apply (Wact_eq_iff _ _ _ _).mpr
  constructor
  · simp
  · funext i
    simp[add_comm]
lemma baseW_zero:baseW 0=1:=by
  apply Subtype.ext
  change Wact 0 0=(1:Equiv.Perm (ZMod 9×ZMod 3))
  exact Wact_one.symm
lemma gW_pow (n:ℕ):((gW^n:Wsub):Equiv.Perm (ZMod 9×ZMod 3)) =
    Wact (n:ZMod 9) 0:=by
  induction n with
  | zero=>simpa using Wact_one
  | succ n ih =>
      rw[pow_succ]
      change ((gW^n:Wsub):Equiv.Perm (ZMod 9×ZMod 3)) *
        (gW:Equiv.Perm (ZMod 9×ZMod 3))=_
      rw[ih]
      change Wact (n:ZMod 9) 0*Wact 1 0=_
      rw[Wact_mul]
      apply (Wact_eq_iff _ _ _ _).mpr
      constructor
      · push_cast
        ring
      · funext i
        simp
lemma elem_eq_gW_pow_base (s:ZMod 9) (e:ZMod 9→ZMod 3) :
    (⟨Wact s e,⟨s,e,rfl⟩⟩:Wsub)=gW^s.val*baseW e:=by
  apply Subtype.ext
  change Wact s e=((gW^s.val:Wsub):Equiv.Perm (ZMod 9×ZMod 3))*(baseW e:Equiv.Perm _)
  rw[gW_pow]
  change Wact s e=Wact (s.val:ZMod 9) 0*Wact 0 e
  rw[Wact_mul]
  apply (Wact_eq_iff _ _ _ _).mpr
  constructor
  · simp[ZMod.natCast_zmod_val]
  · funext i
    simp
lemma gW_conj_base (e:ZMod 9→ZMod 3) :
    gW*baseW e*gW⁻¹=baseW (fun i=>e (i-1)):=by
  apply Subtype.ext
  change (Wact 1 0*Wact 0 e)*(Wact 1 0)⁻¹=Wact 0 (fun i=>e (i-1))
  rw[Wact_inv]
  change (Wact 1 0*Wact 0 e)*Wact (-1) (fun i=>-(0:ZMod 9→ZMod 3) (i-1))=_
  rw[Wact_mul]
  change Wact (1+0) (fun i=>e i+(0:ZMod 9→ZMod 3) (i+0)) *
    Wact (-1) (fun i=>-(0:ZMod 9→ZMod 3) (i-1))=_
  rw[Wact_mul]
  apply (Wact_eq_iff _ _ _ _).mpr
  constructor
  · simp
  · funext i
    simp
    ring
lemma hom_Wsub_eq_combo (φ:Wsub →* Multiplicative (ZMod 3)) :
    ∃ a b:ZMod 3,∀ x:Wsub,
      (φ x).toAdd=a*chi1 x.val+b*chi2 x.val:=by
  let ψ:(ZMod 9→ZMod 3) →+ ZMod 3:={
    toFun:=fun e=>(φ (baseW e)).toAdd
    map_zero':=by
      have hb:baseW (0:ZMod 9→ZMod 3)=1:=baseW_zero
      change (φ (baseW 0)).toAdd=0
      rw[hb,map_one]
      simp
    map_add':=by
      intro e f
      have hw:baseW (e+f)=baseW e*baseW f:=(baseW_mul e f).symm
      change (φ (baseW (e+f))).toAdd=(φ (baseW e)).toAdd+(φ (baseW f)).toAdd
      rw[hw,map_mul]
      simp
  }
  let L:(ZMod 9→ZMod 3) →ₗ[ZMod 3] ZMod 3:=ψ.toZModLinearMap 3
  have hLapp:∀ e:ZMod 9→ZMod 3,L e=(φ (baseW e)).toAdd:=fun e=>rfl
  let bvec:ZMod 9→(ZMod 9→ZMod 3):=fun i j=>if j=i then 1 else 0
  have hdecomp:∀ e:ZMod 9→ZMod 3,e=∑ i:ZMod 9,e i • bvec i:=by
    intro e
    funext j
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bvec]
    rw[Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne:(j=i)=False:=by
        simp[Ne.symm hij]
      simp[hne]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hlin:∀ e:ZMod 9→ZMod 3,L e=∑ i:ZMod 9,e i*L (bvec i):=by
    intro e
    conv_lhs=>rw[hdecomp e]
    rw[map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw[map_smul]
    simp[smul_eq_mul]
  have hinv:∀ e:ZMod 9→ZMod 3,L (fun i=>e (i-1))=L e:=by
    intro e
    have hconj:=congrArg φ (gW_conj_base e)
    rw[map_mul,map_mul,map_inv] at hconj
    have h2:φ (baseW (fun i=>e (i-1)))=φ (baseW e):=by
      rw[← hconj]
      simp[mul_assoc,mul_comm,mul_left_comm]
    rw[hLapp,hLapp]
    exact congrArg Multiplicative.toAdd h2
  have hstep:∀ i:ZMod 9,L (bvec (i+1))=L (bvec i):=by
    intro i
    have hvec:bvec (i+1)=(fun j=>bvec i (j-1)):=by
      funext j
      simp only[bvec]
      have hiff:(j=i+1)↔(j-1=i):=by
        rw[sub_eq_iff_eq_add]
      by_cases h:j=i+1
      · have h':j-1=i:=hiff.mp h
        simp[h,h']
      · have h':j-1≠i:=fun hh=>h (hiff.mpr hh)
        simp[h,h']
    rw[hvec]
    exact hinv (bvec i)
  have hconst:∀ i:ZMod 9,L (bvec i)=L (bvec 0):=by
    intro i
    have hnat:∀ n:ℕ,L (bvec (n:ZMod 9))=L (bvec 0):=by
      intro n
      induction n with
      | zero=>simp
      | succ n ih =>
          rw[Nat.cast_succ]
          exact (hstep (n:ZMod 9)).trans ih
    simpa[ZMod.natCast_zmod_val] using hnat i.val
  have hbase:∀ e:ZMod 9→ZMod 3,L e=L (bvec 0)*∑ i:ZMod 9,e i:=by
    intro e
    rw[hlin e]
    calc
      (∑ i:ZMod 9,e i*L (bvec i))=∑ i:ZMod 9,e i*L (bvec 0):=by
        apply Finset.sum_congr rfl
        intro i _
        rw[hconst i]
      _=(∑ i:ZMod 9,e i)*L (bvec 0):=by rw[Finset.sum_mul]
      _=L (bvec 0)*(∑ i:ZMod 9,e i):=by rw[mul_comm]
  let a:ZMod 3:=(φ gW).toAdd
  let b:ZMod 3:=L (bvec 0)
  refine ⟨a,b,?_⟩
  intro x
  rcases x with ⟨p,hp⟩
  rcases hp with ⟨s,e,hpe⟩
  subst p
  change (φ (⟨Wact s e,⟨s,e,rfl⟩⟩:Wsub)).toAdd =
    a*chi1 (Wact s e)+b*chi2 (Wact s e)
  rw[chi1_Wact,chi2_Wact]
  have hx:(⟨Wact s e,⟨s,e,rfl⟩⟩:Wsub)=gW^s.val*baseW e :=
    elem_eq_gW_pow_base s e
  rw[hx,map_mul]
  change (φ (gW^s.val)).toAdd+(φ (baseW e)).toAdd=_
  have hpow:(φ (gW^s.val)).toAdd=(s.val:ZMod 3)*a:=by
    rw[map_pow,toAdd_pow]
    simp[a,nsmul_eq_mul]
  rw[hpow,← hLapp e,hbase e]
  change (s.val:ZMod 3)*a+L (bvec 0)*∑ i,e i =
    a*ZMod.castHom (by norm_num:3∣9) (ZMod 3) s+L (bvec 0)*∑ i,e i
  have hcast:(s.val:ZMod 3)=ZMod.castHom (by norm_num:3∣9) (ZMod 3) s:=by
    simp[ZMod.castHom_apply]
  rw[hcast]
  ring
lemma isPGroup_coatom_normal_index_three {G:Type*}[Group G][Finite G]
    (hG:IsPGroup 3 G) {M:Subgroup G} (hM:IsCoatom M) :
    M.Normal∧M.index=3:=by
  haveI:Fact (Nat.Prime 3):=⟨by norm_num⟩
  haveI:Group.IsNilpotent G:=hG.isNilpotent
  have hnc:NormalizerCondition G:=normalizerCondition_of_isNilpotent
  have hMnorm:M.Normal:=Subgroup.NormalizerCondition.normal_of_coatom M hnc hM
  haveI:M.Normal:=hMnorm
  let Q:=G ⧸ M
  haveI hPQ:IsPGroup 3 Q:=hG.to_quotient M
  haveI:Finite Q:=inferInstance
  have hnt:Nontrivial Q:=by
    obtain ⟨g,hg⟩:∃ g:G,g∉M:=by
      by_contra h
      push_neg at h
      have hall:∀ x:G,x∈M:=h
      exact hM.1 ((Subgroup.eq_top_iff' M).mpr hall)
    refine ⟨1,(g:Q),?_⟩
    intro hEq
    apply hg
    exact (QuotientGroup.eq_one_iff (N:=M) (x:=g)).mp hEq.symm
  haveI hSimple:IsSimpleGroup Q:=by
    refine { exists_pair_ne:=hnt.exists_pair_ne,eq_bot_or_eq_top_of_normal:=?_ }
    intro H hHnorm
    let K:=H.comap (QuotientGroup.mk' M)
    have hMK:M≤K:=QuotientGroup.le_comap_mk' M H
    have hKcases:K=M∨K=⊤:=by
      by_cases htop:K=⊤
      · exact Or.inr htop
      · left
        by_contra hne
        exact htop (hM.2 K (lt_of_le_of_ne hMK (Ne.symm hne)))
    have hsurj:Function.Surjective (QuotientGroup.mk' M):=QuotientGroup.mk'_surjective M
    rcases hKcases with hKM|hKtop
    · left
      have hbot:Subgroup.comap (QuotientGroup.mk' M) (⊥:Subgroup Q)=M:=by
        ext x
        simp[Subgroup.mem_comap]
      apply Subgroup.comap_injective hsurj
      change K=Subgroup.comap (QuotientGroup.mk' M) (⊥:Subgroup Q)
      exact hKM.trans hbot.symm
    · right
      apply Subgroup.comap_injective hsurj
      change K=Subgroup.comap (QuotientGroup.mk' M) (⊤:Subgroup Q)
      rw[hKtop,Subgroup.comap_top]
  haveI:Group.IsNilpotent Q:=hPQ.isNilpotent
  have hcomm:∀ a b:Q,a*b=b*a :=
    IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
  haveI:IsMulCommutative Q:=IsMulCommutative.of_comm hcomm
  have hprime:(Nat.card Q).Prime :=
    (Group.is_simple_iff_prime_card (α:=Q)).mp hSimple
  obtain ⟨n,hn⟩:=hPQ.exists_card_eq
  have hcard:Nat.card Q=3 :=
    Nat.prime_eq_prime_of_dvd_pow hprime Nat.prime_three (by rw[hn])
  exact ⟨hMnorm,by rw[Subgroup.index_eq_card M,hcard]⟩
lemma exists_hom_ker_of_coatom {G:Type*}[Group G][Finite G]
    (hG:IsPGroup 3 G) {M:Subgroup G} (hM:IsCoatom M) :
    ∃ φ:G →* Multiplicative (ZMod 3),∀ x:G,φ x=1↔x∈M:=by
  haveI:Fact (Nat.Prime 3):=⟨by norm_num⟩
  have hMN:=(isPGroup_coatom_normal_index_three hG hM).1
  have hMi:=(isPGroup_coatom_normal_index_three hG hM).2
  haveI:M.Normal:=hMN
  let Q:=G ⧸ M
  have hcard:Nat.card Q=3:=by
    rw[← Subgroup.index_eq_card M,hMi]
  have hcard3:Nat.card (Multiplicative (ZMod 3))=3:=by
    simp
  letI:IsCyclic Q:=isCyclic_of_prime_card hcard
  letI:IsCyclic (Multiplicative (ZMod 3)):=isCyclic_of_prime_card hcard3
  let e:Q ≃* Multiplicative (ZMod 3):=mulEquivOfCyclicCardEq (hcard.trans hcard3.symm)
  let φ:G →* Multiplicative (ZMod 3) :=
    e.toMonoidHom.comp (QuotientGroup.mk' M)
  refine ⟨φ,?_⟩
  intro x
  constructor
  · intro h
    have h1:(QuotientGroup.mk' M x)=1:=by
      apply e.injective
      calc
        e (QuotientGroup.mk' M x)=φ x:=rfl
        _=1:=h
        _=e 1:=by simp
    exact (QuotientGroup.eq_one_iff (N:=M) (x:=x)).mp h1
  · intro hx
    have h1:(QuotientGroup.mk' M x)=1 :=
      (QuotientGroup.eq_one_iff (N:=M) (x:=x)).mpr hx
    simp[φ,h1]
theorem W_generated (H:Subgroup (Equiv.Perm (ZMod 9×ZMod 3)))
    (hH:∀ p∈H,p∈Wset) (hchi:∀ a b:ZMod 3,∃ p∈H,chi1 p=a∧chi2 p=b) :
    ∀ p∈Wset,p∈H:=by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨p0,hp0W,hp0H⟩
  haveI:Finite Wsub:=Nat.finite_of_card_ne_zero (by rw[Wsub_card]; norm_num)
  haveI:Finite (Subgroup Wsub):=by infer_instance
  let K:Subgroup Wsub:=H.comap Wsub.subtype
  have hKne:K≠⊤:=by
    intro htop
    have hp0K:(⟨p0,hp0W⟩:Wsub)∈K:=by
      rw[htop]
      trivial
    exact hp0H (by
      change p0∈H at hp0K
      exact hp0K)
  have hfin:({M:Subgroup Wsub|K≤M∧M≠⊤}).Finite:=Set.toFinite _
  have hmemK:K∈({M:Subgroup Wsub|K≤M∧M≠⊤}:Set _):=⟨le_rfl,hKne⟩
  obtain ⟨M,hKM,hMmax⟩:=Set.Finite.exists_le_maximal hfin hmemK
  have hMcoat:IsCoatom M:=by
    refine ⟨hMmax.1.2,?_⟩
    intro N hMNlt
    by_contra hNtop
    have hMN:M≤N:=le_of_lt hMNlt
    have hNmem:K≤N∧N≠⊤:=⟨hKM.trans hMN,hNtop⟩
    exact (not_lt_of_ge (hMmax.2 hNmem hMN)) hMNlt
  obtain ⟨φ,hφker⟩:=exists_hom_ker_of_coatom Wsub_isPGroup hMcoat
  obtain ⟨a,b,hcombo⟩:=hom_Wsub_eq_combo φ
  have hnotzero:a≠0∨b≠0:=by
    by_contra h
    push_neg at h
    obtain ⟨ha,hb⟩:=h
    obtain ⟨g,hg⟩:∃ g:Wsub,g∉M:=by
      by_contra hnotmem
      push_neg at hnotmem
      exact hMcoat.1 ((Subgroup.eq_top_iff' M).mpr hnotmem)
    have hgφ:φ g≠1:=fun h1=>hg ((hφker g).mp h1)
    have hc:=hcombo g
    rw[ha,hb] at hc
    simp at hc
    apply hgφ
    have hhc:=congrArg Multiplicative.ofAdd hc
    simpa using hhc
  have hφ_H:∀ p (hp:p∈H),φ (⟨p,hH p hp⟩:Wsub)=1:=by
    intro p hp
    apply (hφker _).mpr
    exact hKM (by
      change (⟨p,hH p hp⟩:Wsub).val∈H
      exact hp)
  rcases hnotzero with ha|hb
  · obtain ⟨p,hp,hc1,hc2⟩:=hchi 1 0
    have hphi:=hφ_H p hp
    have hc:=hcombo (⟨p,hH p hp⟩:Wsub)
    rw[hphi,hc1,hc2] at hc
    simp at hc
    exact ha hc.symm
  · obtain ⟨p,hp,hc1,hc2⟩:=hchi 0 1
    have hphi:=hφ_H p hp
    have hc:=hcombo (⟨p,hH p hp⟩:Wsub)
    rw[hphi,hc1,hc2] at hc
    simp at hc
    exact hb hc.symm
end Mo214693Skel
