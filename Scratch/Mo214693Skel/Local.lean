import Mo214693Skel.Witness
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
abbrev K3:Type:=AlgebraicClosure ℚ_[3]
abbrev Gal3:Type:=K3 ≃ₐ[ℚ_[3]] K3
noncomputable def nrm (x:K3):ℝ:=spectralNorm ℚ_[3] K3 x
lemma nrm_eq_norm (x:K3):nrm x=‖x‖:=rfl
lemma nrm_natCast (n:ℕ):nrm (n:K3)=‖(n:ℚ_[3])‖:=by
  rw[nrm_eq_norm]
  change spectralNorm ℚ_[3] K3 (n:K3)=‖(n:ℚ_[3])‖
  have hmap:(n:K3)=algebraMap ℚ_[3] K3 (n:ℚ_[3]):=by
    exact (map_natCast (algebraMap ℚ_[3] K3) n).symm
  rw[hmap]
  exact spectralNorm_extends (K:=ℚ_[3]) (L:=K3) (n:ℚ_[3])
lemma nrm_two:nrm (2:K3)=1:=by
  have h:(2:K3)=((2:ℕ):K3):=by norm_num
  rw[h,nrm_natCast,Padic.norm_natCast_eq_one_iff]
  norm_num
lemma nrm_three_lt_one:nrm (3:K3)<1:=by
  have h:(3:K3)=((3:ℕ):K3):=by norm_num
  rw[h,nrm_natCast,Padic.norm_natCast_lt_one_iff]
lemma nrm_four:nrm (4:K3)=1:=by
  have h:(4:K3)=((4:ℕ):K3):=by norm_num
  rw[h,nrm_natCast,Padic.norm_natCast_eq_one_iff]
  norm_num
lemma nrm_five:nrm (5:K3)=1:=by
  have h:(5:K3)=((5:ℕ):K3):=by norm_num
  rw[h,nrm_natCast,Padic.norm_natCast_eq_one_iff]
  norm_num
lemma exists_sqrt_neg_59_Q3:∃ s:ℚ_[3],s^2=-59:=by
  let Fpoly:(ℤ_[3])[X] :=
    Polynomial.X^2+Polynomial.C (59:ℤ_[3])
  have hnorm:‖Fpoly.aeval (1:ℤ_[3])‖ <
      ‖Fpoly.derivative.aeval (1:ℤ_[3])‖^2:=by
    have hval:Fpoly.aeval (1:ℤ_[3])=(60:ℤ_[3]):=by
      simp[Fpoly,Polynomial.aeval_def]
      norm_num
    have hder:Fpoly.derivative.aeval (1:ℤ_[3])=(2:ℤ_[3]):=by
      simp[Fpoly,Polynomial.aeval_def]
      norm_num
    rw[hval,hder]
    have h60:‖(60:ℤ_[3])‖<1:=by
      have h:‖((60:ℕ):ℤ_[3])‖<1:=by
        rw[PadicInt.norm_natCast_lt_one_iff]
        norm_num
      simpa using h
    have h2:‖(2:ℤ_[3])‖=1:=by
      have h:‖((2:ℕ):ℤ_[3])‖=1:=by
        rw[PadicInt.norm_natCast_eq_one_iff]
        norm_num
      simpa using h
    rw[h2]
    simpa using h60
  obtain ⟨z,hz,-⟩:=hensels_lemma (F:=Fpoly) (a:=(1:ℤ_[3])) hnorm
  have hz2:z^2+59=0:=by
    simpa[Fpoly,Polynomial.aeval_def] using hz
  refine ⟨(z:ℚ_[3]),?_⟩
  have hz2q:((z:ℚ_[3]))^2+59=0:=by
    have h59z:((59:ℤ_[3]):ℚ_[3])=(59:ℚ_[3]) :=
      PadicInt.coe_natCast (p:=3) 59
    have:=congrArg (fun w:ℤ_[3]=>(w:ℚ_[3])) hz2
    simpa[h59z] using this
  linear_combination hz2q
lemma exists_sqrt_neg_59_K3:∃ s:K3,s^2=-59:=by
  obtain ⟨s,hs⟩:=exists_sqrt_neg_59_Q3
  refine ⟨algebraMap ℚ_[3] K3 s,?_⟩
  have h59:algebraMap ℚ_[3] K3 (59:ℚ_[3])=(59:K3) :=
    (map_ofNat (algebraMap ℚ_[3] K3) 59).symm
  calc
    (algebraMap ℚ_[3] K3 s)^2=algebraMap ℚ_[3] K3 (s^2):=by rw[map_pow]
    _=algebraMap ℚ_[3] K3 (-59:ℚ_[3]):=by rw[hs]
    _=-59:=by rw[map_neg,h59]
lemma nrm_natCast_eq_one_of_not_dvd_three {n:ℕ} (h:¬ 3 ∣ n) :
    nrm (n:K3)=1:=by
  rw[nrm_natCast,Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd (by norm_num:Nat.Prime 3)).mpr h
lemma norm_eq_one_of_norm_sub_one_lt_one {a:K3} (ha:‖a-1‖<1):‖a‖=1:=by
  have hle:‖a‖ ≤ 1:=by
    have h:‖(a-1)+1‖ ≤ max ‖a-1‖ ‖(1:K3)‖ :=
      IsUltrametricDist.norm_add_le_max (a-1) 1
    rw[show (a-1)+1=a by ring,norm_one,max_eq_right ha.le] at h
    exact h
  have hge:1 ≤ ‖a‖:=by
    by_contra hlt
    push_neg at hlt
    have h:‖a+(-(a-1))‖ ≤ max ‖a‖ ‖(-(a-1):K3)‖ :=
      IsUltrametricDist.norm_add_le_max a (-(a-1))
    rw[show a+(-(a-1))=1 by ring,norm_one,norm_neg] at h
    have hmax:max ‖a‖ ‖a-1‖<1:=max_lt hlt ha
    linarith
  exact le_antisymm hle hge
lemma rootOfUnity_eq_one_of_norm_sub_one_lt_one {z:K3} {n:ℕ}
    (hn:0<n) (hnd:¬ 3 ∣ n) (hz:z^n=1) (hclose:‖z-1‖<1) :
    z=1:=by
  by_contra hne
  have hgeom:(z-1)*(∑ i ∈ Finset.range n,z^i)=0:=by
    rw[mul_geom_sum,hz,sub_self]
  have hS:(∑ i ∈ Finset.range n,z^i)=0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
  have hznorm:‖z‖=1:=norm_eq_one_of_norm_sub_one_lt_one hclose
  have hsum_le:∀ m:ℕ,‖∑ i ∈ Finset.range m,z^i‖ ≤ 1:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
        rw[Finset.sum_range_succ]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
        rw[norm_pow,hznorm,one_pow]
  have hterm_lt:∀ k:ℕ,‖1-z^k‖<1:=by
    intro k
    by_cases hk:k=0
    · rw[hk,pow_zero,sub_self,norm_zero]
      norm_num
    · have hgeomk:(z-1)*(∑ i ∈ Finset.range k,z^i)=z^k-1:=by
        rw[mul_geom_sum]
      have hbound:‖z^k-1‖ ≤ ‖z-1‖:=by
        rw[← hgeomk,norm_mul]
        have hs0:0 ≤ ‖∑ i ∈ Finset.range k,z^i‖:=norm_nonneg _
        calc
          ‖z-1‖*‖∑ i ∈ Finset.range k,z^i‖ ≤ ‖z-1‖*1 :=
            mul_le_mul_of_nonneg_left (hsum_le k) (norm_nonneg _)
          _=‖z-1‖:=mul_one _
      rw[norm_sub_rev]
      exact hbound.trans_lt hclose
  have hsum_lt:∀ m:ℕ,‖∑ i ∈ Finset.range m,(1-z^i)‖<1:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
        rw[Finset.sum_range_succ]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt ih (hterm_lt m))
  have hn_eq:(n:K3)=∑ i ∈ Finset.range n,(1-z^i):=by
    rw[Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,hS,
      sub_zero]
  have hn_lt:‖(n:K3)‖<1:=by
    rw[hn_eq]
    exact hsum_lt n
  have hn_one:nrm (n:K3)=1:=nrm_natCast_eq_one_of_not_dvd_three hnd
  rw[nrm_eq_norm] at hn_one
  linarith
lemma nrm_sigma (σ:Gal3) (x:K3):nrm (σ x)=nrm x:=by
  rw[nrm_eq_norm,nrm_eq_norm]
  exact (spectralNorm_eq_of_equiv σ x).symm
lemma norm_mul_sub_one_lt_one {a b:K3} (ha:‖a-1‖<1) (hb:‖b-1‖<1) :
    ‖a*b-1‖<1:=by
  have hprod:‖(a-1)*(b-1)‖<1:=by
    have han:=norm_nonneg (a-1)
    have hbn:=norm_nonneg (b-1)
    have hmul:‖(a-1)*(b-1)‖ ≤ ‖a-1‖*‖b-1‖:=norm_mul_le _ _
    have hle:‖a-1‖*‖b-1‖ ≤ ‖a-1‖:=by nlinarith
    exact hmul.trans_lt (hle.trans_lt ha)
  have hsum1:‖(a-1)*(b-1)+(a-1)‖<1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hprod ha)
  have hsum2:‖(a-1)*(b-1)+(a-1)+(b-1)‖<1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsum1 hb)
  have heq:a*b-1=(a-1)*(b-1)+(a-1)+(b-1):=by ring
  rwa[heq]
lemma norm_inv_sub_one_lt_one {a:K3} (ha:‖a-1‖<1):‖a⁻¹-1‖<1:=by
  have ha0:a ≠ 0:=by
    intro h
    rw[h] at ha
    norm_num at ha
  have hanorm:‖a‖=1:=norm_eq_one_of_norm_sub_one_lt_one ha
  have hinvnorm:‖a⁻¹‖=1:=by
    have h:=norm_mul a a⁻¹
    rw[mul_inv_cancel₀ ha0,norm_one,hanorm] at h
    linarith
  have heq:a⁻¹-1=(-(a-1))*a⁻¹:=by
    field_simp[ha0]
    ring
  rw[heq,norm_mul,norm_neg,hinvnorm,mul_one]
  exact ha
def IsWild (σ:Gal3):Prop:=∀ x:K3,x ≠ 0 → nrm (σ x/x-1)<1
def FixesRootsOfUnity (σ:Gal3):Prop :=
  ∀ (z:K3) (n:ℕ),0<n → z^n=1 → σ z=z
def FixesRadicals (σ:Gal3):Prop :=
  ∀ (a:ℚ_[3]),a ≠ 0 → ∀ (n:ℕ),0<n → ∀ x:K3,
    x^n=algebraMap ℚ_[3] K3 a → σ x=x
def InV (σ:Gal3):Prop:=IsWild σ ∧ FixesRootsOfUnity σ
def InR (σ:Gal3):Prop:=InV σ ∧ FixesRadicals σ
theorem isWild_mul {σ τ:Gal3} (hσ:IsWild σ) (hτ:IsWild τ):IsWild (σ*τ):=by
  intro x hx
  have hτx:τ x ≠ 0:=by
    intro h
    exact hx (τ.injective (by simpa using h))
  rw[nrm_eq_norm]
  have h1:‖σ (τ x)/(τ x)-1‖<1:=by
    have:=hσ (τ x) hτx
    rwa[nrm_eq_norm] at this
  have h2:‖τ x/x-1‖<1:=by
    have:=hτ x hx
    rwa[nrm_eq_norm] at this
  have heq:(σ*τ) x/x-1=(σ (τ x)/(τ x))*(τ x/x)-1:=by
    change σ (τ x)/x-1=_
    field_simp[hx,hτx]
  rw[heq]
  exact norm_mul_sub_one_lt_one h1 h2
theorem isWild_inv {σ:Gal3} (hσ:IsWild σ):IsWild σ⁻¹:=by
  intro x hx
  rw[nrm_eq_norm]
  let y:K3:=(σ⁻¹) x
  have hy0:y ≠ 0:=by
    intro hy
    apply hx
    have h:σ y=x:=by simp[y]
    rw[hy,map_zero] at h
    exact h.symm
  have hσy:σ y=x:=by simp[y]
  have hnear:‖σ y/y-1‖<1:=by
    have:=hσ y hy0
    rwa[nrm_eq_norm] at this
  have hinv:‖(σ y/y)⁻¹-1‖<1:=norm_inv_sub_one_lt_one hnear
  have heq:((σ⁻¹) x)/x-1=(σ y/y)⁻¹-1:=by
    change y/x-1=_
    rw[hσy]
    have hcalc:(x/y)⁻¹=y/x:=by
      field_simp[hx,hy0]
    rw[hcalc]
  rwa[heq]
theorem isWild_one:IsWild (1:Gal3):=by
  intro x hx
  rw[nrm_eq_norm]
  have heq:(1:Gal3) x/x-1=0:=by
    change x/x-1=0
    rw[div_self hx,sub_self]
  rw[heq,norm_zero]
  exact zero_lt_one
theorem fixesRootsOfUnity_mul {σ τ:Gal3} (hσ:FixesRootsOfUnity σ)
    (hτ:FixesRootsOfUnity τ):FixesRootsOfUnity (σ*τ):=by
  intro z n hn hz
  show σ (τ z)=z
  rw[hτ z n hn hz,hσ z n hn hz]
theorem fixesRootsOfUnity_inv {σ:Gal3} (hσ:FixesRootsOfUnity σ) :
    FixesRootsOfUnity σ⁻¹:=by
  intro z n hn hz
  have:=hσ z n hn hz
  rw[AlgEquiv.aut_inv,AlgEquiv.symm_apply_eq]
  exact this.symm
theorem fixesRadicals_mul {σ τ:Gal3} (hσ:FixesRadicals σ) (hτ:FixesRadicals τ) :
    FixesRadicals (σ*τ):=by
  intro a ha n hn x hx
  show σ (τ x)=x
  rw[hτ a ha n hn x hx,hσ a ha n hn x hx]
theorem fixesRadicals_inv {σ:Gal3} (hσ:FixesRadicals σ):FixesRadicals σ⁻¹:=by
  intro a ha n hn x hx
  have:=hσ a ha n hn x hx
  rw[AlgEquiv.aut_inv,AlgEquiv.symm_apply_eq]
  exact this.symm
theorem fixesRadicals_one:FixesRadicals (1:Gal3):=fun _ _ _ _ _ _=>rfl
theorem fixesRootsOfUnity_one:FixesRootsOfUnity (1:Gal3):=fun _ _ _ _=>rfl
noncomputable def Vsub:Subgroup Gal3 where
  carrier:={σ|InV σ}
  mul_mem':=fun ha hb=>⟨isWild_mul ha.1 hb.1,fixesRootsOfUnity_mul ha.2 hb.2⟩
  one_mem':=⟨isWild_one,fixesRootsOfUnity_one⟩
  inv_mem':=fun ha=>⟨isWild_inv ha.1,fixesRootsOfUnity_inv ha.2⟩
noncomputable def Rsub:Subgroup Gal3 where
  carrier:={σ|InR σ}
  mul_mem':=fun ha hb =>
    ⟨(Vsub.mul_mem ha.1 hb.1),fixesRadicals_mul ha.2 hb.2⟩
  one_mem':=⟨Vsub.one_mem,fixesRadicals_one⟩
  inv_mem':=fun ha=>⟨Vsub.inv_mem ha.1,fixesRadicals_inv ha.2⟩
theorem mem_Rsub {σ:Gal3}:σ ∈ Rsub ↔ InR σ:=Iff.rfl
theorem mem_Vsub {σ:Gal3}:σ ∈ Vsub ↔ InV σ:=Iff.rfl
theorem Rsub_le_Vsub:Rsub ≤ Vsub:=fun _ h=>h.1
end Mo214693Skel
