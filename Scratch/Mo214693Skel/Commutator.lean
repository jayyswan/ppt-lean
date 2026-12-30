import Mo214693Skel.FrobLift
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
theorem comm_mem_R {F:Gal3} (hF:IsFrobLift F) {σ:Gal3} (hσ:σ ∈ Vsub) :
    F*σ*F⁻¹*σ⁻¹ ∈ Rsub:=by
  rw[mem_Rsub]
  have hσV:InV σ:=mem_Vsub.mp hσ
  let τ:Gal3:=F*σ*F⁻¹*σ⁻¹
  have hτwild:IsWild τ:=by
    have hconj:=isWild_conj_of_frob hF hσV.1
    have hinv:=isWild_inv hσV.1
    dsimp[τ]
    exact isWild_mul hconj hinv
  have hτro:FixesRootsOfUnity τ:=by
    have hconj:=fixesRootsOfUnity_conj (g:=F) hσV.2
    have hinv:=fixesRootsOfUnity_inv hσV.2
    dsimp[τ]
    exact fixesRootsOfUnity_mul hconj hinv
  have hτrad:FixesRadicals τ:=by
    intro b hb0 n hn x hx
    let q:ℕ:=ordProj[3] n
    let m:ℕ:=ordCompl[3] n
    have hqm:q*m=n:=Nat.ordProj_mul_ordCompl_eq_self n 3
    have hm0:0 < m:=Nat.ordCompl_pos 3 hn.ne'
    have hq0:0 < q:=by
      dsimp[q]
      exact Nat.ordProj_pos n 3
    have hnd:¬ 3 ∣ m:=Nat.not_dvd_ordCompl (by norm_num:Nat.Prime 3) hn.ne'
    have hcop:Nat.Coprime q m:=by
      have hbase:Nat.Coprime 3 (ordCompl[3] n) :=
        Nat.coprime_ordCompl (by norm_num:Nat.Prime 3) hn.ne'
      dsimp[q,m]
      by_cases hk:n.factorization 3=0
      · simp[hk]
      · have hkpos:0 < n.factorization 3:=Nat.pos_of_ne_zero hk
        rw[Nat.coprime_pow_left_iff hkpos]
        exact hbase
    have hx0:x ≠ 0:=by
      intro h0
      rw[h0,zero_pow hn.ne'] at hx
      exact hb0 ((algebraMap ℚ_[3] K3).injective (by simpa using hx.symm))
    have hF3:∀ (z:K3) (k:ℕ),z^(3^k)=1 → F z=z :=
      fun z k hz=>hF.2 z k hz
    have hy:(x^m)^(3^n.factorization 3)=algebraMap ℚ_[3] K3 b:=by
      have hqeq:3^n.factorization 3=q:=rfl
      rw[hqeq,← pow_mul,mul_comm m q,hqm,hx]
    have hyfix:τ (x^m)=x^m:=by
      exact fixes_three_power_radical_comm hF3 hσV.2 hb0 hy
    have hz:(x^q)^m=algebraMap ℚ_[3] K3 b:=by
      rw[← pow_mul,hqm,hx]
    have hzfix:τ (x^q)=x^q:=by
      exact fixes_prime_to_three_radical hτwild hτro hb0 hm0 hnd hz
    have hratioq:(τ x/x)^q=1:=by
      rw[div_pow,← map_pow,hzfix,div_self (pow_ne_zero q hx0)]
    have hratiom:(τ x/x)^m=1:=by
      rw[div_pow,← map_pow,hyfix,div_self (pow_ne_zero m hx0)]
    have hratio1:τ x/x=1:=by
      exact (pow_eq_one_iff_of_coprime hcop).mp ⟨hratioq,hratiom⟩
    exact (div_eq_one_iff_eq hx0).mp hratio1
  change InR τ
  exact ⟨⟨hτwild,hτro⟩,hτrad⟩
lemma theta_pow_26_eq {R:Type*}[CommRing R] {θ:R}
    (hθ:θ^3+2*θ-1=0) :
    θ^26=1+6*θ+9*(-233+1082*θ-1255*θ^2):=by
  linear_combination (
    -2096+5552*θ-191*θ^2-2478*θ^3+596*θ^4+1001*θ^5 -
    476*θ^6-356*θ^7+289*θ^8+102*θ^9-152*θ^10-15*θ^11 +
    72*θ^12-8*θ^13-31*θ^14+10*θ^15+12*θ^16-7*θ^17 -
    4*θ^18+4*θ^19+θ^20-2*θ^21+θ^23)*hθ
lemma one_add_theta_pow_26_eq {R:Type*}[CommRing R] {θ:R}
    (hθ:θ^3+2*θ-1=0) :
    (1+θ)^26=7+6*θ+3*θ^2 +
      9*(-8070+11756*θ+22334*θ^2):=by
  linear_combination (
    -72624-39464*θ+121756*θ^2+168288*θ^3+282162*θ^4 +
    620300*θ^5+1178658*θ^6+1981678*θ^7+3021381*θ^8 +
    4096870*θ^9+4863683*θ^10+5022587*θ^11+4484344*θ^12 +
    3431771*θ^13+2228429*θ^14+1215042*θ^15+550120*θ^16 +
    204119*θ^17+61005*θ^18+14330*θ^19+2549*θ^20 +
    323*θ^21+26*θ^22+θ^23)*hθ
lemma Wit.thetaInt_cubic (W:Wit) :
    W.thetaInt^3+2*W.thetaInt-1=0:=by
  apply Subtype.ext
  apply Subtype.ext
  change W.θ^3+2*W.θ-1=0
  exact W.hθ
lemma Wit.thetaRes_cubic (W:Wit) :
    W.thetaRes^3+2*W.thetaRes-1=0:=by
  have h:=congrArg (Ideal.Quotient.mk W.DMax) (Wit.thetaInt_cubic W)
  simpa[Wit.thetaRes,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using h
lemma eval_cubic_mod3 (x:ZMod 3) :
    (Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X -
      Polynomial.C 1:(ZMod 3)[X]).eval x =
      x^3+2*x-1:=by
  simp[Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
lemma cubic_Q3_irreducible :
    Irreducible (Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X -
      Polynomial.C 1:(ℚ_[3])[X]):=by
  let PZ:(ℤ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℤ_[3])*Polynomial.X-Polynomial.C 1
  let P:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1
  have hmap:PZ.map (algebraMap ℤ_[3] ℚ_[3])=P:=by
    simp[PZ,P,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,map_ofNat]
  have hdeg:P.natDegree ∈ Finset.Icc 1 3:=by
    have hpdeg:P.natDegree=3:=by
      dsimp[P]
      compute_degree!
    rw[hpdeg]
    decide
  have hPZmonic:PZ.Monic:=by
    dsimp[PZ]
    rw[show Polynomial.X^3+Polynomial.C (2:ℤ_[3])*Polynomial.X -
        Polynomial.C 1 =
        Polynomial.X^3+(Polynomial.C (2:ℤ_[3])*Polynomial.X -
          Polynomial.C 1) by ring]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg
  intro x hx
  have hxeq:x^3+2*x-1=0:=by
    simpa[P,IsRoot.def,Polynomial.eval_add,Polynomial.eval_sub,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C] using hx
  have hxint:IsIntegral ℤ_[3] x:=by
    refine ⟨PZ,hPZmonic,?_⟩
    change Polynomial.eval₂ (algebraMap ℤ_[3] ℚ_[3]) x PZ=0
    rw[Polynomial.eval₂_eq_eval_map,hmap]
    simpa[P,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] using hx
  obtain ⟨z,hz⟩:=IsIntegrallyClosed.isIntegral_iff.mp hxint
  have hzQ:(z:ℚ_[3])=x:=hz
  have hrelZ:z^3+2*z-1=0:=by
    apply PadicInt.ext
    change ((z:ℚ_[3])^3+2*(z:ℚ_[3])-1)=0
    rw[hzQ]
    exact hxeq
  have hrel3:(PadicInt.toZMod z)^3+2*PadicInt.toZMod z-1=0:=by
    have:=congrArg (PadicInt.toZMod (p:=3)) hrelZ
    simpa[map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using this
  let t:ZMod 3:=PadicInt.toZMod z
  have ht3:t^3=t:=ZMod.pow_card t
  have htrel:t^3+2*t-1=0:=hrel3
  rw[ht3] at htrel
  have h3:(3:ZMod 3)=0:=by decide
  have hone:(1:ZMod 3)=0:=by
    linear_combination -htrel+t*h3
  exact absurd hone one_ne_zero
lemma cubic_Q3_monic :
    (Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X -
      Polynomial.C 1:(ℚ_[3])[X]).Monic:=by
  rw[show Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X -
        Polynomial.C 1 =
        Polynomial.X^3+(Polynomial.C (2:ℚ_[3])*Polynomial.X -
          Polynomial.C 1) by ring]
  apply Polynomial.monic_X_pow_add
  compute_degree!
lemma Wit.minpoly_thetaD (W:Wit) :
    minpoly ℚ_[3] W.thetaD =
      Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1:=by
  let P:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1
  have hroot:Polynomial.aeval W.thetaD P=0:=by
    have h:=W.thetaD_cubic
    simpa[P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using h
  have h:=minpoly.eq_of_irreducible_of_monic cubic_Q3_irreducible hroot cubic_Q3_monic
  simpa[P] using h.symm
lemma Wit.minpoly_theta (W:Wit) :
    minpoly ℚ_[3] W.θ =
      Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1:=by
  have h:=IntermediateField.minpoly_eq W.thetaD
  have h':minpoly ℚ_[3] W.thetaD =
      minpoly ℚ_[3] W.θ:=by
    simpa[Wit.thetaD] using h
  rw[← h']
  exact W.minpoly_thetaD
lemma Wit.finrank_D (W:Wit):Module.finrank ℚ_[3] W.D=3:=by
  let P:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1
  have hθ_int:IsIntegral ℚ_[3] W.θ:=by
    refine ⟨P,cubic_Q3_monic,?_⟩
    simpa[P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using W.hθ
  have hfin:=IntermediateField.adjoin.finrank hθ_int
  have hmin:=W.minpoly_theta
  have hdeg:(minpoly ℚ_[3] W.θ).natDegree=3:=by
    rw[hmin]
    compute_degree!
  calc
    Module.finrank ℚ_[3] W.D=Module.finrank ℚ_[3] (ℚ_[3]⟮W.θ⟯):=rfl
    _=(minpoly ℚ_[3] W.θ).natDegree:=hfin
    _=3:=hdeg
noncomputable def Wit.powerBasis_D (W:Wit):PowerBasis ℚ_[3] W.D :=
  IntermediateField.adjoin.powerBasis (K:=ℚ_[3]) (x:=W.θ) (by
    let P:(ℚ_[3])[X] :=
      Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1
    refine ⟨P,cubic_Q3_monic,?_⟩
    simpa[P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using W.hθ)
lemma Wit.powerBasis_D_gen (W:Wit):W.powerBasis_D.gen=W.thetaD:=by
  apply Subtype.ext
  change ((IntermediateField.AdjoinSimple.gen ℚ_[3] W.θ:W.D):K3)=W.θ
  rfl
lemma Wit.powerBasis_D_dim (W:Wit):W.powerBasis_D.dim=3:=by
  change (minpoly ℚ_[3] W.θ).natDegree=3
  rw[W.minpoly_theta]
  compute_degree!
noncomputable def Wit.basis_D3 (W:Wit):Basis (Fin 3) ℚ_[3] W.D :=
  W.powerBasis_D.basis.reindex (finCongr W.powerBasis_D_dim)
lemma Wit.basis_D3_apply (W:Wit) (i:Fin 3) :
    W.basis_D3 i=W.thetaD^(i:ℕ):=by
  rw[Wit.basis_D3,Basis.reindex_apply,PowerBasis.basis_eq_pow,W.powerBasis_D_gen]
  rfl
noncomputable def Wit.powerBasis_D3 (W:Wit):PowerBasis ℚ_[3] W.D where
  gen:=W.thetaD
  dim:=3
  basis:=W.basis_D3
  basis_eq_pow i:=W.basis_D3_apply i
instance Wit.instFiniteDimensionalD (W:Wit):FiniteDimensional ℚ_[3] W.D:=by
  have hθint:IsIntegral ℚ_[3] W.θ:=by
    have hne:minpoly ℚ_[3] W.θ ≠ 0:=by
      rw[W.minpoly_theta]
      exact cubic_Q3_monic.ne_zero
    exact minpoly.ne_zero_iff.mp hne
  exact IntermediateField.adjoin.finiteDimensional hθint
lemma Wit.thetaD_sq_cubic (W:Wit) :
    (W.thetaD^2)^3+4*(W.thetaD^2)^2+4*(W.thetaD^2)-1=0:=by
  linear_combination (W.thetaD^3+2*W.thetaD+1)*W.thetaD_cubic
lemma Wit.minpoly_thetaD_sq (W:Wit) :
    minpoly ℚ_[3] (W.thetaD^2) =
      Polynomial.X^3+Polynomial.C (4:ℚ_[3])*Polynomial.X^2 +
        Polynomial.C (4:ℚ_[3])*Polynomial.X-Polynomial.C 1:=by
  let Q:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (4:ℚ_[3])*Polynomial.X^2 +
      Polynomial.C (4:ℚ_[3])*Polynomial.X-Polynomial.C 1
  have hEq:(ℚ_[3])⟮W.θ^2⟯=W.D:=by
    apply le_antisymm
    · rw[IntermediateField.adjoin_simple_le_iff]
      have hθD:W.θ ∈ W.D :=
        IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
      simpa[pow_two] using W.D.mul_mem hθD hθD
    · change IntermediateField.adjoin ℚ_[3] {W.θ} ≤ (ℚ_[3])⟮W.θ^2⟯
      rw[IntermediateField.adjoin_le_iff]
      intro x hx
      have hxθ:x=W.θ:=by simpa using hx
      subst x
      let y:K3:=W.θ^2
      have hpoly:W.θ=y^2+2*y:=by
        have hlin:W.θ^3+2*W.θ=1:=by
          linear_combination W.hθ
        dsimp[y]
        calc
          W.θ=W.θ*1:=by ring
          _=W.θ*(W.θ^3+2*W.θ):=by rw[← hlin]
          _=(W.θ^2)^2+2*(W.θ^2):=by ring
      change W.θ ∈ (ℚ_[3])⟮y⟯
      rw[hpoly]
      let K:IntermediateField ℚ_[3] K3:=(ℚ_[3])⟮y⟯
      have hmem:y ∈ K :=
        IntermediateField.mem_adjoin_simple_self ℚ_[3] y
      have hmem2:(2:K3) ∈ K:=by
        have:=IntermediateField.algebraMap_mem K (2:ℚ_[3])
        simpa using this
      have hp:y^2 ∈ K:=by
        simpa[pow_two] using K.mul_mem hmem hmem
      have hm:2*y ∈ K:=K.mul_mem hmem2 hmem
      exact K.add_mem hp hm
  have hy_alg:IsAlgebraic ℚ_[3] (W.θ^2) :=
    Algebra.IsAlgebraic.isAlgebraic (W.θ^2)
  have hy_int:IsIntegral ℚ_[3] (W.θ^2):=isAlgebraic_iff_isIntegral.mp hy_alg
  have hfin:Module.finrank ℚ_[3] (ℚ_[3])⟮W.θ^2⟯=3:=by
    rw[hEq]
    exact W.finrank_D
  have hdeg:(minpoly ℚ_[3] (W.θ^2)).natDegree=3:=by
    have h:=IntermediateField.adjoin.finrank hy_int
    rw[hfin] at h
    exact h.symm
  have hroot:Polynomial.aeval (W.thetaD^2) Q=0:=by
    have h:=W.thetaD_sq_cubic
    simpa[Q,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using h
  have hQmonic:Q.Monic:=by
    dsimp[Q]
    rw[show Polynomial.X^3+Polynomial.C (4:ℚ_[3])*Polynomial.X^2 +
          Polynomial.C (4:ℚ_[3])*Polynomial.X-Polynomial.C 1 =
        Polynomial.X^3+(Polynomial.C (4:ℚ_[3])*Polynomial.X^2 +
          Polynomial.C (4:ℚ_[3])*Polynomial.X-Polynomial.C 1) by ring]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  have hminD:minpoly ℚ_[3] (W.thetaD^2)=Q:=by
    have hminK:minpoly ℚ_[3] (W.θ^2)=Q:=by
      have hdvd:minpoly ℚ_[3] (W.θ^2) ∣ Q :=
        minpoly.dvd ℚ_[3] (W.θ^2) (by
          simpa[Q,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using
            (by
              have hθ2:(W.θ^2)^3+4*(W.θ^2)^2 +
                  4*(W.θ^2)-1=0:=by
                linear_combination (W.θ^3+2*W.θ+1)*W.hθ
              exact hθ2))
      have hQdeg:Q.natDegree=3:=by
        dsimp[Q]
        compute_degree!
      have heq:=Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (p:=minpoly ℚ_[3] (W.θ^2)) (q:=Q)
        (minpoly.monic hy_int) hQmonic hdvd (by rw[hdeg,hQdeg])
      exact heq.symm
    have hminEq:minpoly ℚ_[3] (W.thetaD^2) =
        minpoly ℚ_[3] ((W.thetaD^2:W.D):K3) :=
      IntermediateField.minpoly_eq (W.thetaD^2)
    have hval:((W.thetaD^2:W.D):K3)=W.θ^2:=by
      simp[Wit.thetaD]
    rw[hminEq,hval,hminK]
  simpa[Q] using hminD
lemma Wit.trace_one (W:Wit) :
    Algebra.trace ℚ_[3] W.D (1:W.D)=(3:ℚ_[3]):=by
  simpa[W.finrank_D] using
    (Algebra.trace_algebraMap (R:=ℚ_[3]) (S:=W.D) (1:ℚ_[3]))
lemma Wit.trace_thetaD (W:Wit) :
    Algebra.trace ℚ_[3] W.D W.thetaD=0:=by
  have h:=PowerBasis.trace_gen_eq_nextCoeff_minpoly W.powerBasis_D
  rw[W.powerBasis_D_gen,W.minpoly_thetaD] at h
  let P:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1
  have hdeg:P.natDegree=3:=by
    dsimp[P]
    compute_degree!
  have hnext:P.nextCoeff=0:=by
    rw[Polynomial.nextCoeff,if_neg (by omega:P.natDegree ≠ 0),hdeg]
    change P.coeff 2=0
    dsimp[P]
    simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
    norm_num
  have h':Algebra.trace ℚ_[3] W.D W.thetaD=-P.nextCoeff:=by
    simpa[P] using h
  rw[hnext] at h'
  simpa using h'
lemma Wit.trace_thetaD_sq (W:Wit) :
    Algebra.trace ℚ_[3] W.D (W.thetaD^2)=-4:=by
  let Q:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (4:ℚ_[3])*Polynomial.X^2 +
      Polynomial.C (4:ℚ_[3])*Polynomial.X-Polynomial.C 1
  let P:(ℚ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℚ_[3])*Polynomial.X-Polynomial.C 1
  have hθ_int:IsIntegral ℚ_[3] W.θ:=by
    refine ⟨P,cubic_Q3_monic,?_⟩
    simpa[P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using W.hθ
  haveI:FiniteDimensional ℚ_[3] W.D :=
    IntermediateField.adjoin.finiteDimensional hθ_int
  let x:W.D:=W.thetaD^2
  let Kx:IntermediateField ℚ_[3] W.D:=(ℚ_[3])⟮x⟯
  have hxmin:minpoly ℚ_[3] x=Q:=by
    change minpoly ℚ_[3] (W.thetaD^2)=Q
    rw[W.minpoly_thetaD_sq]
  have hx_int:IsIntegral ℚ_[3] x:=by
    have hroot:Polynomial.aeval x Q=0:=by
      rw[← hxmin]
      exact minpoly.aeval ℚ_[3] x
    have hQmonic:Q.Monic:=by
      rw[← hxmin]
      exact minpoly.monic
        (show IsIntegral ℚ_[3] x from
          isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x))
    exact ⟨Q,hQmonic,hroot⟩
  have hfinKx:Module.finrank ℚ_[3] Kx=3:=by
    have hrank:=IntermediateField.adjoin.finrank hx_int
    have hdeg:(minpoly ℚ_[3] x).natDegree=3:=by
      rw[hxmin]
      dsimp[Q]
      compute_degree!
    calc
      Module.finrank ℚ_[3] Kx=Module.finrank ℚ_[3] (ℚ_[3])⟮x⟯:=rfl
      _=(minpoly ℚ_[3] x).natDegree:=hrank
      _=3:=hdeg
  have hfactor:Module.finrank Kx W.D=1:=by
    have htower:=Module.finrank_mul_finrank (F:=ℚ_[3]) (K:=Kx) (A:=W.D)
    rw[hfinKx,W.finrank_D] at htower
    omega
  have htrace:=trace_eq_finrank_mul_minpoly_nextCoeff (K:=ℚ_[3]) (L:=W.D) x
  rw[hfactor,hxmin] at htrace
  have hnext:Q.nextCoeff=4:=by
    have hQdeg:Q.natDegree=3:=by
      dsimp[Q]
      compute_degree!
    rw[Polynomial.nextCoeff,if_neg (by omega:Q.natDegree ≠ 0),hQdeg]
    change Q.coeff 2=4
    dsimp[Q]
    simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
    norm_num
  rw[hnext] at htrace
  simpa[x] using htrace
lemma Wit.trace_thetaD_cube (W:Wit) :
    Algebra.trace ℚ_[3] W.D (W.thetaD^3)=3:=by
  have hrel:W.thetaD^3=1-2*W.thetaD:=by
    linear_combination W.thetaD_cubic
  calc
    Algebra.trace ℚ_[3] W.D (W.thetaD^3) =
        Algebra.trace ℚ_[3] W.D (1-2*W.thetaD):=by rw[hrel]
    _=Algebra.trace ℚ_[3] W.D (1:W.D) -
        2*Algebra.trace ℚ_[3] W.D W.thetaD:=by
      have hsmul:(2:W.D)*W.thetaD=(2:ℚ_[3]) • W.thetaD:=by
        rw[Algebra.smul_def]
        norm_num[map_ofNat]
      rw[map_sub,hsmul,map_smul,smul_eq_mul]
    _=3:=by
      rw[W.trace_one,W.trace_thetaD]
      norm_num
lemma Wit.trace_thetaD_fourth (W:Wit) :
    Algebra.trace ℚ_[3] W.D (W.thetaD^4)=8:=by
  have hrel:W.thetaD^4=W.thetaD-2*W.thetaD^2:=by
    linear_combination W.thetaD*W.thetaD_cubic
  calc
    Algebra.trace ℚ_[3] W.D (W.thetaD^4) =
        Algebra.trace ℚ_[3] W.D (W.thetaD-2*W.thetaD^2):=by rw[hrel]
    _=Algebra.trace ℚ_[3] W.D W.thetaD -
        2*Algebra.trace ℚ_[3] W.D (W.thetaD^2):=by
      have hsmul:(2:W.D)*W.thetaD^2=(2:ℚ_[3]) • (W.thetaD^2):=by
        rw[Algebra.smul_def]
        norm_num[map_ofNat]
      rw[map_sub,hsmul,map_smul,smul_eq_mul]
    _=8:=by
      rw[W.trace_thetaD,W.trace_thetaD_sq]
      norm_num
lemma Wit.discr_basis_D3 (W:Wit) :
    Algebra.discr ℚ_[3] W.basis_D3=-59:=by
  rw[Algebra.discr_def]
  have hmat:Algebra.traceMatrix ℚ_[3] W.basis_D3 =
      !![(3:ℚ_[3]),0,-4; 0,-4,3; -4,3,8]:=by
    have h11:W.thetaD*W.thetaD=W.thetaD^2:=by ring
    have h12:W.thetaD*W.thetaD^2=W.thetaD^3:=by ring
    have h21:W.thetaD^2*W.thetaD=W.thetaD^3:=by ring
    have h22:W.thetaD^2*W.thetaD^2=W.thetaD^4:=by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp[Algebra.traceMatrix_apply,Wit.basis_D3_apply,h11,h12,h21,h22,
        W.trace_one,W.trace_thetaD,W.trace_thetaD_sq,
        W.trace_thetaD_cube,W.trace_thetaD_fourth]
  rw[hmat]
  simp[Matrix.det_fin_three]
  norm_num
lemma Wit.discr_powerBasis_D3 (W:Wit) :
    Algebra.discr ℚ_[3] W.powerBasis_D3.basis=-59 :=
  W.discr_basis_D3
lemma neg59_padicInt_isUnit:IsUnit (-59:ℤ_[3]):=by
  rw[PadicInt.isUnit_iff]
  change ‖((-59:ℤ):ℤ_[3])‖=1
  rw[PadicInt.norm_intCast_eq_one_iff]
  norm_num
lemma Wit.isIntegral_mem_adjoin_thetaD (W:Wit) {z:W.D}
    (hz:IsIntegral ℤ_[3] z) :
    z ∈ Algebra.adjoin ℤ_[3] ({W.thetaD}:Set W.D):=by
  let PZ:(ℤ_[3])[X] :=
    Polynomial.X^3+Polynomial.C (2:ℤ_[3])*Polynomial.X-Polynomial.C 1
  have hPZmonic:PZ.Monic:=by
    dsimp[PZ]
    rw[show Polynomial.X^3+Polynomial.C (2:ℤ_[3])*Polynomial.X -
          Polynomial.C 1 =
          Polynomial.X^3+(Polynomial.C (2:ℤ_[3])*Polynomial.X -
            Polynomial.C 1) by ring]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  have hgen_int:IsIntegral ℤ_[3] W.powerBasis_D3.gen:=by
    change IsIntegral ℤ_[3] W.thetaD
    refine ⟨PZ,hPZmonic,?_⟩
    change Polynomial.eval₂ (algebraMap ℤ_[3] W.D) W.thetaD PZ=0
    simpa[PZ,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using W.thetaD_cubic
  have hmem:=Algebra.discr_mul_isIntegral_mem_adjoin
    (R:=ℤ_[3]) (K:=ℚ_[3]) (L:=W.D) (B:=W.powerBasis_D3)
    hgen_int hz
  have hgen_eq:W.powerBasis_D3.gen=W.thetaD:=rfl
  rw[W.discr_powerBasis_D3,hgen_eq] at hmem
  obtain ⟨u,hu⟩:=neg59_padicInt_isUnit
  let vZ:ℤ_[3]:=(↑u⁻¹:ℤ_[3])
  have hvZ:vZ*(-59:ℤ_[3])=1:=by
    dsimp[vZ]
    rw[← hu]
    simpa using u.inv_mul
  have hmap59:algebraMap ℚ_[3] W.D (-59:ℚ_[3]) =
      algebraMap ℤ_[3] W.D (-59:ℤ_[3]):=by
    rw[IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] W.D (-59:ℤ_[3])]
    congr 1
  let S:Subalgebra ℤ_[3] W.D:=Algebra.adjoin ℤ_[3] ({W.thetaD}:Set W.D)
  have hvZ_mem:algebraMap ℤ_[3] W.D vZ ∈ S:=S.algebraMap_mem vZ
  have hmul:algebraMap ℤ_[3] W.D vZ*((-59:ℚ_[3]) • z) ∈ S :=
    S.mul_mem hvZ_mem hmem
  have heq:algebraMap ℤ_[3] W.D vZ*((-59:ℚ_[3]) • z)=z:=by
    rw[Algebra.smul_def,hmap59,← mul_assoc,← map_mul,hvZ,map_one,one_mul]
  rwa[heq] at hmul
lemma Wit.isIntegral_z3_of_DInt (W:Wit) (x:W.DInt) :
    IsIntegral ℤ_[3] ((x:W.DInt):W.D):=by
  let xD:W.D:=x
  have hxnorm:nrm (xD:K3) ≤ 1:=x.2
  have hx_intQ:IsIntegral ℚ_[3] xD :=
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic xD)
  let p:(ℚ_[3])[X]:=minpoly ℚ_[3] xD
  have hpmonic:p.Monic:=minpoly.monic hx_intQ
  have hspecNorm:spectralNorm ℚ_[3] W.D xD ≤ 1:=by
    rw[spectralNorm.eq_of_tower (K:=ℚ_[3]) (E:=W.D) (L:=K3) xD]
    change nrm (xD:K3) ≤ 1
    exact hxnorm
  have hspec:spectralValue p ≤ 1:=by
    simpa[p,spectralNorm] using hspecNorm
  have hcoeff:∀ n:ℕ,‖p.coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff hpmonic).mp hspec
  have hlifts:p ∈ Polynomial.lifts (algebraMap ℤ_[3] ℚ_[3]):=by
    rw[Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n,hcoeff n⟩,rfl⟩
  obtain ⟨q,hqmap,hqdeg,hqmonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts hpmonic
  have hcomm:(algebraMap ℚ_[3] W.D).comp (algebraMap ℤ_[3] ℚ_[3]) =
      algebraMap ℤ_[3] W.D:=by
    ext a
    exact congrArg (fun z:W.D=>(z:K3))
      (IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] W.D a).symm
  have hqeval:Polynomial.aeval xD q=0:=by
    rw[Polynomial.aeval_eq_aeval_map hcomm q xD,hqmap]
    exact minpoly.aeval ℚ_[3] xD
  refine ⟨q,hqmonic,?_⟩
  simpa[Polynomial.aeval_def,xD] using hqeval
lemma Wit.DInt_mem_adjoin_thetaD (W:Wit) (x:W.DInt) :
    ((x:W.DInt):W.D) ∈ Algebra.adjoin ℤ_[3] ({W.thetaD}:Set W.D) :=
  W.isIntegral_mem_adjoin_thetaD (W.isIntegral_z3_of_DInt x)
lemma Wit.adjoin_thetaD_repr (W:Wit) {z:W.D}
    (hz:z ∈ Algebra.adjoin ℤ_[3] ({W.thetaD}:Set W.D)) :
    ∃ a b c:ℤ_[3],
      z=algebraMap ℤ_[3] W.D a +
          algebraMap ℤ_[3] W.D b*W.thetaD +
          algebraMap ℤ_[3] W.D c*W.thetaD^2:=by
  let P:W.D → Prop:=fun z =>
    ∃ a b c:ℤ_[3],
      z=algebraMap ℤ_[3] W.D a +
          algebraMap ℤ_[3] W.D b*W.thetaD +
          algebraMap ℤ_[3] W.D c*W.thetaD^2
  change P z
  refine Algebra.adjoin_induction (p:=fun x _=>P x) ?mem ?alg ?add ?mul hz
  · intro x hx
    have hxθ:x=W.thetaD:=by simpa using hx
    subst x
    refine ⟨0,1,0,?_⟩
    simp
  · intro r
    refine ⟨r,0,0,?_⟩
    simp
  · intro x y _ _ hx hy
    rcases hx with ⟨a,b,c,rfl⟩
    rcases hy with ⟨d,e,f,rfl⟩
    refine ⟨a+d,b+e,c+f,?_⟩
    simp only[map_add]
    ring
  · intro x y _ _ hx hy
    rcases hx with ⟨a,b,c,rfl⟩
    rcases hy with ⟨d,e,f,rfl⟩
    refine ⟨a*d+b*f+c*e,
      a*e+b*d-2*(b*f+c*e)+c*f,
      a*f+b*e+c*d-2*c*f,?_⟩
    simp only[map_add,map_mul,map_sub,map_ofNat]
    linear_combination
      (algebraMap ℤ_[3] W.D b*algebraMap ℤ_[3] W.D f +
        algebraMap ℤ_[3] W.D c*algebraMap ℤ_[3] W.D e +
        algebraMap ℤ_[3] W.D c*algebraMap ℤ_[3] W.D f*W.thetaD) *
      W.thetaD_cubic
lemma Wit.adjoin_thetaD_repr_DInt (W:Wit) {x:W.DInt}
    (hx:((x:W.DInt):W.D) ∈ Algebra.adjoin ℤ_[3] ({W.thetaD}:Set W.D)) :
    ∃ a b c:ℤ_[3],
      x=W.z3DInt a+W.z3DInt b*W.thetaInt +
        W.z3DInt c*W.thetaInt^2:=by
  obtain ⟨a,b,c,heq⟩:=W.adjoin_thetaD_repr hx
  refine ⟨a,b,c,?_⟩
  apply Subtype.ext
  change ((x:W.DInt):W.D) =
    ((W.z3DInt a+W.z3DInt b*W.thetaInt +
      W.z3DInt c*W.thetaInt^2:W.DInt):W.D)
  rw[heq]
  simp only[Subring.coe_add,Subring.coe_mul,Subring.coe_pow,
    Wit.z3DInt_coe_WD]
  have hθ:((W.thetaInt:W.DInt):W.D)=W.thetaD:=rfl
  rw[hθ]
lemma cubic_mod3_irreducible :
    Irreducible (Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X -
      Polynomial.C 1:(ZMod 3)[X]):=by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have h:(Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X -
        Polynomial.C 1:(ZMod 3)[X]).natDegree=3:=by
      compute_degree!
    rw[h]
    norm_num
  · intro x hx
    rw[Polynomial.IsRoot.def,eval_cubic_mod3] at hx
    fin_cases x <;> exact absurd hx (by decide)
lemma cubic_mod3_monic :
    (Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X -
      Polynomial.C 1:(ZMod 3)[X]).Monic:=by
  rw[show Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X-Polynomial.C 1 =
      Polynomial.X^3+(Polynomial.C 2*Polynomial.X-Polynomial.C 1) by ring]
  apply Polynomial.monic_X_pow_add
  compute_degree!
lemma theta_linear_independent {F:Type*}[Field F][Algebra (ZMod 3) F]
    {θ:F} (hθ:θ^3+2*θ-1=0) :
    ∀ a b c:ZMod 3,
      algebraMap (ZMod 3) F a+algebraMap (ZMod 3) F b*θ +
        algebraMap (ZMod 3) F c*θ^2=0 →
      a=0 ∧ b=0 ∧ c=0:=by
  intro a b c hrel
  let P:(ZMod 3)[X] :=
    Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X-Polynomial.C 1
  have hProot:Polynomial.aeval θ P=0:=by
    simpa[P,map_ofNat] using hθ
  have hmin:minpoly (ZMod 3) θ=P :=
    (minpoly.eq_of_irreducible_of_monic cubic_mod3_irreducible hProot cubic_mod3_monic).symm
  let q:(ZMod 3)[X] :=
    Polynomial.C a+Polynomial.C b*Polynomial.X+Polynomial.C c*Polynomial.X^2
  have hqroot:Polynomial.aeval θ q=0:=by
    simpa[q,map_add,map_mul,map_pow] using hrel
  have hdvd:minpoly (ZMod 3) θ ∣ q:=minpoly.dvd (ZMod 3) θ hqroot
  have hdegP:P.natDegree=3:=by
    dsimp[P]
    compute_degree!
  have hdegq:q.natDegree < 3:=by
    dsimp[q]
    compute_degree!
  have hq0:q=0 :=
    Polynomial.eq_zero_of_dvd_of_natDegree_lt
      (by simpa[hmin] using hdvd) (by rw[hdegP]; exact hdegq)
  refine ⟨?_,?_,?_⟩
  · have:=congrArg (fun p=>p.coeff 0) hq0
    simpa[q] using this
  · have:=congrArg (fun p=>p.coeff 1) hq0
    simpa[q] using this
  · have:=congrArg (fun p=>p.coeff 2) hq0
    simpa[q] using this
lemma Wit.thetaRes_linear_independent (W:Wit) :
    ∀ a b c:ZMod 3,
      algebraMap (ZMod 3) (Wit.resField W) a +
          algebraMap (ZMod 3) (Wit.resField W) b*W.thetaRes +
          algebraMap (ZMod 3) (Wit.resField W) c*W.thetaRes^2=0 →
      a=0 ∧ b=0 ∧ c=0:=by
  exact theta_linear_independent W.thetaRes_cubic
lemma Wit.thetaRes_minpoly (W:Wit) :
    minpoly (ZMod 3) W.thetaRes =
      Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X-Polynomial.C 1:=by
  let P:(ZMod 3)[X] :=
    Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X-Polynomial.C 1
  have hroot:Polynomial.aeval W.thetaRes P=0:=by
    have h:=W.thetaRes_cubic
    simpa[P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using h
  exact (minpoly.eq_of_irreducible_of_monic cubic_mod3_irreducible hroot cubic_mod3_monic).symm
lemma Wit.residue_pow_26_of_not_mem_DMax (W:Wit) {u:W.DInt}
    (hu:u ∉ W.DMax) :
    (Ideal.Quotient.mk W.DMax u)^26=1:=by
  haveI:Fact (Nat.Prime 3):=⟨by norm_num⟩
  let P:(ZMod 3)[X] :=
    Polynomial.X^3+Polynomial.C (2:ZMod 3)*Polynomial.X-Polynomial.C 1
  have hPdeg:P.natDegree=3:=by
    dsimp[P]
    compute_degree!
  have hPirr:Irreducible P:=by
    simpa[P] using cubic_mod3_irreducible
  haveI:Fact (Irreducible P):=⟨hPirr⟩
  let A:=AdjoinRoot P
  have hPtheta:P.eval₂ (algebraMap (ZMod 3) (Wit.resField W)) W.thetaRes=0:=by
    have hroot:Polynomial.aeval W.thetaRes P=0:=by
      have h:=W.thetaRes_cubic
      simpa[P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] using h
    simpa[Polynomial.aeval_def] using hroot
  let f:A →+* Wit.resField W :=
    AdjoinRoot.lift (algebraMap (ZMod 3) (Wit.resField W)) W.thetaRes hPtheta
  have hf_root:f (AdjoinRoot.root P)=W.thetaRes:=by
    dsimp[f]
    rw[AdjoinRoot.lift_root]
  have hf_alg:∀ r:ZMod 3,
      f (algebraMap (ZMod 3) A r) =
        algebraMap (ZMod 3) (Wit.resField W) r:=by
    intro r
    dsimp[f]
    rw[show algebraMap (ZMod 3) A r=AdjoinRoot.of P r by
      exact congrFun (congrArg DFunLike.coe (AdjoinRoot.algebraMap_eq (f:=P))) r]
    rw[AdjoinRoot.lift_of]
  obtain ⟨a,b,c,hxeq⟩ :=
    W.adjoin_thetaD_repr_DInt (W.DInt_mem_adjoin_thetaD u)
  let y:Wit.resField W :=
    algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod a) +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod b)*W.thetaRes +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod c)*W.thetaRes^2
  have hmk_eq:Ideal.Quotient.mk W.DMax u=y:=by
    rw[hxeq]
    simp[y,map_add,map_mul,map_pow,Wit.thetaRes,W.mk_z3DInt_eq]
  have hyne:y ≠ 0:=by
    intro hy0
    apply hu
    rw[← Ideal.Quotient.eq_zero_iff_mem,hmk_eq,hy0]
  let z:A :=
    algebraMap (ZMod 3) A (PadicInt.toZMod a) +
      algebraMap (ZMod 3) A (PadicInt.toZMod b)*AdjoinRoot.root P +
      algebraMap (ZMod 3) A (PadicInt.toZMod c)*(AdjoinRoot.root P)^2
  have hzmap:f z=y:=by
    dsimp[z,y]
    simp only[map_add,map_mul,map_pow]
    rw[hf_alg,hf_alg,hf_alg,hf_root]
  have hzne:z ≠ 0:=by
    intro hz0
    apply hyne
    rw[← hzmap,hz0,map_zero]
  let pb:=AdjoinRoot.powerBasis' (g:=P) cubic_mod3_monic
  haveI:Module.Finite (ZMod 3) A:=pb.finite
  haveI:Fintype A :=
    Fintype.ofEquiv (Fin P.natDegree → ZMod 3) pb.basis.equivFun.toEquiv.symm
  have hfinA:Module.finrank (ZMod 3) A=3:=by
    have hdim:pb.dim=3:=by
      change P.natDegree=3
      exact hPdeg
    rw[PowerBasis.finrank pb,hdim]
  have hcardA:Fintype.card A=27:=by
    rw[Module.card_eq_pow_finrank (K:=ZMod 3) (V:=A),ZMod.card,hfinA]
    norm_num
  have hpowA:z^26=1:=by
    have h:=FiniteField.pow_card_sub_one_eq_one z hzne
    rw[hcardA] at h
    simpa using h
  have hpowY:y^26=1:=by
    have:=congrArg f hpowA
    simpa[map_pow,hzmap] using this
  rw[hmk_eq]
  exact hpowY
lemma Wit.exists_three_mul_of_adjoin_DMax (W:Wit) {x:W.DInt}
    (hxR:((x:W.DInt):W.D) ∈ Algebra.adjoin ℤ_[3] ({W.thetaD}:Set W.D))
    (hxMax:x ∈ W.DMax) :
    ∃ v:W.DInt,x=(3:W.DInt)*v:=by
  obtain ⟨a,b,c,hxeq⟩:=W.adjoin_thetaD_repr_DInt hxR
  have hxzero:Ideal.Quotient.mk W.DMax x=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hxMax
  have hmk :
      Ideal.Quotient.mk W.DMax (W.z3DInt a) +
          Ideal.Quotient.mk W.DMax (W.z3DInt b) *
            Ideal.Quotient.mk W.DMax W.thetaInt +
          Ideal.Quotient.mk W.DMax (W.z3DInt c) *
            (Ideal.Quotient.mk W.DMax W.thetaInt)^2=0:=by
    rw[hxeq] at hxzero
    simpa[map_add,map_mul,map_pow] using hxzero
  rw[W.mk_z3DInt_eq a,W.mk_z3DInt_eq b,W.mk_z3DInt_eq c] at hmk
  change algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod a) +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod b)*W.thetaRes +
      algebraMap (ZMod 3) (Wit.resField W) (PadicInt.toZMod c) *
        W.thetaRes^2=0 at hmk
  obtain ⟨ha0,hb0,hc0⟩ :=
    W.thetaRes_linear_independent _ _ _ hmk
  have hdiv:∀ u:ℤ_[3],PadicInt.toZMod u=0 →
      ∃ u':ℤ_[3],u=3*u':=by
    intro u hu
    have hmem:u ∈ RingHom.ker (PadicInt.toZMod (p:=3)):=by
      change PadicInt.toZMod u=0
      exact hu
    rw[PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p] at hmem
    have hdvd:(3:ℤ_[3]) ∣ u:=by
      simpa using (Ideal.mem_span_singleton.mp hmem)
    rcases hdvd with ⟨u',hu'⟩
    exact ⟨u',hu'⟩
  obtain ⟨a',ha'⟩:=hdiv a ha0
  obtain ⟨b',hb'⟩:=hdiv b hb0
  obtain ⟨c',hc'⟩:=hdiv c hc0
  let v:W.DInt :=
    W.z3DInt a'+W.z3DInt b'*W.thetaInt+W.z3DInt c'*W.thetaInt^2
  refine ⟨v,?_⟩
  have h3eq:W.z3DInt (3:ℤ_[3])=(3:W.DInt):=by
    simpa using W.z3DInt_natCast 3
  rw[hxeq,ha',hb',hc',
    W.z3DInt_mul,W.z3DInt_mul,W.z3DInt_mul,h3eq]
  dsimp[v]
  ring
lemma mod3_l_independent_of_basis {F:Type*}[Field F][Algebra (ZMod 3) F] {θ:F}
    (hind:∀ a b c:ZMod 3,
      algebraMap (ZMod 3) F a+algebraMap (ZMod 3) F b*θ +
        algebraMap (ZMod 3) F c*θ^2=0 →
      a=0 ∧ b=0 ∧ c=0)
    (i j:ZMod 3)
    (h:∃ c:ZMod 3,
      algebraMap (ZMod 3) F c =
        algebraMap (ZMod 3) F (2*j) +
          algebraMap (ZMod 3) F (2*i+2*j)*θ +
          algebraMap (ZMod 3) F j*θ^2) :
    i=0 ∧ j=0:=by
  obtain ⟨c,hc⟩:=h
  have hzero:algebraMap (ZMod 3) F (2*j-c) +
      algebraMap (ZMod 3) F (2*i+2*j)*θ +
      algebraMap (ZMod 3) F j*θ^2=0:=by
    rw[map_sub,hc]
    ring
  obtain ⟨-,hb,hj⟩:=hind _ _ _ hzero
  have hi:(2:ZMod 3)*i=0:=by
    have:=hb
    rw[hj] at this
    simpa using this
  exact ⟨(mul_eq_zero.mp hi).resolve_left (by decide),hj⟩
lemma Wit.mod3_l_independent_resField (W:Wit) (i j:ZMod 3)
    (h:∃ c:ZMod 3,
      algebraMap (ZMod 3) (Wit.resField W) c =
        algebraMap (ZMod 3) (Wit.resField W) (2*j) +
          algebraMap (ZMod 3) (Wit.resField W) (2*i+2*j)*W.thetaRes +
          algebraMap (ZMod 3) (Wit.resField W) j*W.thetaRes^2) :
    i=0 ∧ j=0:=by
  exact mod3_l_independent_of_basis W.thetaRes_linear_independent i j h
noncomputable def Wit.lThetaInt (W:Wit):W.DInt :=
  2*W.thetaInt+3*(-233+1082*W.thetaInt-1255*W.thetaInt^2)
lemma Wit.three_mul_lThetaInt (W:Wit) :
    3*W.lThetaInt=W.thetaInt^26-1:=by
  rw[show W.thetaInt^26=1+6*W.thetaInt +
      9*(-233+1082*W.thetaInt-1255*W.thetaInt^2) from
      theta_pow_26_eq W.thetaInt_cubic]
  dsimp[Wit.lThetaInt]
  ring
noncomputable def Wit.lOnePlusThetaInt (W:Wit):W.DInt :=
  2+2*W.thetaInt+W.thetaInt^2 +
    3*(-8070+11756*W.thetaInt+22334*W.thetaInt^2)
lemma Wit.three_mul_lOnePlusThetaInt (W:Wit) :
    3*W.lOnePlusThetaInt=(1+W.thetaInt)^26-1:=by
  rw[show (1+W.thetaInt)^26=7+6*W.thetaInt+3*W.thetaInt^2 +
      9*(-8070+11756*W.thetaInt+22334*W.thetaInt^2) from
      one_add_theta_pow_26_eq W.thetaInt_cubic]
  dsimp[Wit.lOnePlusThetaInt]
  ring
lemma Wit.three_eq_zero_res (W:Wit):(3:Wit.resField W)=0:=by
  change (3:W.DInt ⧸ W.DMax)=0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr W.three_mem_DMax
lemma Wit.lThetaRes_eq (W:Wit) :
    Ideal.Quotient.mk W.DMax W.lThetaInt=2*W.thetaRes:=by
  have h3mk:(Ideal.Quotient.mk W.DMax) (3:W.DInt)=0:=by
    rw[map_ofNat]
    exact W.three_eq_zero_res
  have h2mk:(Ideal.Quotient.mk W.DMax) (2:W.DInt)=2:=map_ofNat _ 2
  dsimp[Wit.lThetaInt,Wit.thetaRes]
  simp[h2mk,h3mk]
lemma Wit.lOnePlusThetaRes_eq (W:Wit) :
    Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt =
      2+2*W.thetaRes+W.thetaRes^2:=by
  have h3mk:(Ideal.Quotient.mk W.DMax) (3:W.DInt)=0:=by
    rw[map_ofNat]
    exact W.three_eq_zero_res
  have h2mk:(Ideal.Quotient.mk W.DMax) (2:W.DInt)=2:=map_ofNat _ 2
  dsimp[Wit.lOnePlusThetaInt,Wit.thetaRes]
  simp[h2mk,h3mk]
lemma Wit.lTheta_lOneRes_independent (W:Wit) (a b:ZMod 3)
    (h:∃ c:ZMod 3,
      algebraMap (ZMod 3) (Wit.resField W) c =
        algebraMap (ZMod 3) (Wit.resField W) a *
            Ideal.Quotient.mk W.DMax W.lThetaInt +
          algebraMap (ZMod 3) (Wit.resField W) b *
            Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt) :
    a=0 ∧ b=0:=by
  obtain ⟨c,hc⟩:=h
  apply W.mod3_l_independent_resField a b
  refine ⟨c,?_⟩
  rw[hc,W.lThetaRes_eq,W.lOnePlusThetaRes_eq]
  simp only[map_add,map_mul,map_ofNat,map_one]
  ring
lemma Wit.res_of_F_lThetaInt (W:Wit) {F:Gal3} (hF:IsFrobLift F)
    (hFD:∀ x:W.DInt,∃ y:W.DInt,((y:W.DInt):K3)=F ((x:W.DInt):K3))
    {zTheta:W.DInt} (hzTheta:((zTheta:W.DInt):K3)=F ((W.thetaInt:W.DInt):K3))
    {y:W.DInt} (hy:((y:W.DInt):K3)=F ((W.lThetaInt:W.DInt):K3)) :
    Ideal.Quotient.mk W.DMax y =
      (Ideal.Quotient.mk W.DMax W.lThetaInt)^3:=by
  let S:W.DInt:=-233+1082*W.thetaInt-1255*W.thetaInt^2
  obtain ⟨w,hw⟩:=hFD S
  have hy_eq:y=2*zTheta+3*w:=by
    apply Subtype.ext
    apply Subtype.ext
    have hl:((W.lThetaInt:W.DInt):K3) =
        2*((W.thetaInt:W.DInt):K3)+3*((S:W.DInt):K3):=by
      have hcoe2:(((2:W.DInt):W.D):K3)=(2:K3):=by
        change ((((2:ℕ):W.DInt):W.D):K3)=((2:ℕ):K3)
        exact W.DInt_coe_nat 2
      have hcoe3:(((3:W.DInt):W.D):K3)=(3:K3):=by
        change ((((3:ℕ):W.DInt):W.D):K3)=((3:ℕ):K3)
        exact W.DInt_coe_nat 3
      dsimp[Wit.lThetaInt,S]
      rw[hcoe2,hcoe3]
    have hyK:((y:W.DInt):K3) =
        2*((zTheta:W.DInt):K3)+3*((w:W.DInt):K3):=by
      calc
        ((y:W.DInt):K3)=F ((W.lThetaInt:W.DInt):K3):=hy
        _=F (2*((W.thetaInt:W.DInt):K3) +
            3*((S:W.DInt):K3)):=by rw[hl]
        _=2*F ((W.thetaInt:W.DInt):K3) +
            3*F ((S:W.DInt):K3):=by
              simp[map_add,map_mul,map_ofNat]
        _=2*((zTheta:W.DInt):K3)+3*((w:W.DInt):K3):=by
              rw[hzTheta,hw]
    exact hyK
  have hzres:Ideal.Quotient.mk W.DMax zTheta=W.thetaRes^3 :=
    W.res_of_F_theta hF hzTheta
  have h3:=W.three_eq_zero_res
  have h8:(8:Wit.resField W)=2:=by
    calc
      (8:Wit.resField W)=2+2*3:=by norm_num
      _=2:=by rw[h3]; ring
  have h2cube:(2:Wit.resField W)^3=2:=by
    calc
      (2:Wit.resField W)^3=8:=by norm_num
      _=2:=h8
  rw[hy_eq]
  calc
    Ideal.Quotient.mk W.DMax (2*zTheta+3*w) =
        2*W.thetaRes^3+3*Ideal.Quotient.mk W.DMax w:=by
          simp[map_add,map_mul,map_ofNat,hzres]
    _=2*W.thetaRes^3:=by rw[h3]; ring
    _=(2*W.thetaRes)^3:=by
          rw[mul_pow,h2cube]
    _=(Ideal.Quotient.mk W.DMax W.lThetaInt)^3:=by
          rw[W.lThetaRes_eq]
lemma char3_cube_quad_expansion (R:Type*)[CommRing R][CharP R 3] (x:R) :
    (2+2*x+x^2)^3=2+2*x^3+x^6:=by
  haveI:Fact (Nat.Prime 3):=⟨by norm_num⟩
  have h3:(3:R)=0:=CharP.cast_eq_zero R 3
  have h8:(8:R)=2:=by
    calc
      (8:R)=2+2*3:=by norm_num
      _=2:=by rw[h3]; ring
  have h2cube:(2:R)^3=2:=by
    calc
      (2:R)^3=8:=by norm_num
      _=2:=h8
  calc
    (2+2*x+x^2)^3=(2+(2*x+x^2))^3:=by ring
    _=2^3+(2*x+x^2)^3:=add_pow_char ..
    _=2^3+((2*x)^3+(x^2)^3):=by rw[add_pow_char]
    _=2+2*x^3+x^6:=by
      rw[h2cube,mul_pow,h2cube]
      rw[show (x^2)^3=x^6 by rw[← pow_mul]]
      rw[add_assoc]
lemma ZMod3_cube (x:ZMod 3):x^3=x:=by
  exact ZMod.pow_card (p:=3) x
lemma char3_add_cube {R:Type*}[CommRing R][CharP R 3] (a b:R) :
    (a+b)^3=a^3+b^3:=by
  haveI:Fact (Nat.Prime 3):=⟨by norm_num⟩
  exact add_pow_char ..
lemma Wit.res_of_F_lOnePlusThetaInt (W:Wit) {F:Gal3} (hF:IsFrobLift F)
    (hFD:∀ x:W.DInt,∃ y:W.DInt,((y:W.DInt):K3)=F ((x:W.DInt):K3))
    {zTheta:W.DInt} (hzTheta:((zTheta:W.DInt):K3)=F ((W.thetaInt:W.DInt):K3))
    {y:W.DInt} (hy:((y:W.DInt):K3)=F ((W.lOnePlusThetaInt:W.DInt):K3)) :
    Ideal.Quotient.mk W.DMax y =
      (Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt)^3:=by
  let S:W.DInt:=-8070+11756*W.thetaInt+22334*W.thetaInt^2
  obtain ⟨w,hw⟩:=hFD S
  have hcoe2:(((2:W.DInt):W.D):K3)=(2:K3):=by
    change ((((2:ℕ):W.DInt):W.D):K3)=((2:ℕ):K3)
    exact W.DInt_coe_nat 2
  have hcoe3:(((3:W.DInt):W.D):K3)=(3:K3):=by
    change ((((3:ℕ):W.DInt):W.D):K3)=((3:ℕ):K3)
    exact W.DInt_coe_nat 3
  have hy_eq:y=2+2*zTheta+zTheta^2+3*w:=by
    apply Subtype.ext
    apply Subtype.ext
    have hl:((W.lOnePlusThetaInt:W.DInt):K3) =
        2+2*((W.thetaInt:W.DInt):K3) +
          ((W.thetaInt:W.DInt):K3)^2+3*((S:W.DInt):K3):=by
      dsimp[Wit.lOnePlusThetaInt,S]
      rw[hcoe2,hcoe3]
    have hyK:((y:W.DInt):K3) =
        2+2*((zTheta:W.DInt):K3) +
          ((zTheta:W.DInt):K3)^2+3*((w:W.DInt):K3):=by
      calc
        ((y:W.DInt):K3)=F ((W.lOnePlusThetaInt:W.DInt):K3):=hy
        _=F (2+2*((W.thetaInt:W.DInt):K3) +
              ((W.thetaInt:W.DInt):K3)^2+3*((S:W.DInt):K3)):=by rw[hl]
        _=2+2*F ((W.thetaInt:W.DInt):K3) +
              (F ((W.thetaInt:W.DInt):K3))^2+3*F ((S:W.DInt):K3):=by
                simp[map_add,map_mul,map_pow,map_ofNat]
        _=2+2*((zTheta:W.DInt):K3) +
              ((zTheta:W.DInt):K3)^2+3*((w:W.DInt):K3):=by
                rw[hzTheta,hw]
    exact hyK
  have hzres:Ideal.Quotient.mk W.DMax zTheta=W.thetaRes^3 :=
    W.res_of_F_theta hF hzTheta
  have h3:=W.three_eq_zero_res
  rw[hy_eq]
  calc
    Ideal.Quotient.mk W.DMax (2+2*zTheta+zTheta^2+3*w) =
        2+2*W.thetaRes^3+(W.thetaRes^3)^2 +
          3*Ideal.Quotient.mk W.DMax w:=by
          simp[map_add,map_mul,map_pow,map_ofNat,hzres]
    _=2+2*W.thetaRes^3+(W.thetaRes^3)^2:=by
          have hzero:(3:Wit.resField W)*Ideal.Quotient.mk W.DMax w=0:=by
            rw[h3,zero_mul]
          rw[hzero,add_zero]
    _=2+2*W.thetaRes^3+W.thetaRes^6:=by
          rw[show (W.thetaRes^3)^2=W.thetaRes^6 by
            rw[← pow_mul]]
    _=(2+2*W.thetaRes+W.thetaRes^2)^3:=by
          exact (char3_cube_quad_expansion (Wit.resField W) W.thetaRes).symm
    _=(Ideal.Quotient.mk W.DMax W.lOnePlusThetaInt)^3:=by
          exact congrArg (fun z:Wit.resField W=>z^3) (W.lOnePlusThetaRes_eq).symm
lemma Wit.thetaRes_pow_26 (W:Wit):W.thetaRes^26=1:=by
  have h3:(3:Wit.resField W)=0:=W.three_eq_zero_res
  have h6:(6:Wit.resField W)=0:=by
    calc
      (6:Wit.resField W)=2*3:=by norm_num
      _=0:=by rw[h3,mul_zero]
  have h9:(9:Wit.resField W)=0:=by
    calc
      (9:Wit.resField W)=3*3:=by norm_num
      _=0:=by rw[h3,mul_zero]
  have h:=theta_pow_26_eq (R:=Wit.resField W) W.thetaRes_cubic
  rw[h]
  simp[h6,h9]
lemma nrm_three_eq:nrm (3:K3)=(1/3:ℝ):=by
  calc
    nrm (3:K3)=‖((3:ℕ):ℚ_[3])‖:=by
      change nrm ((3:ℕ):K3)=_
      exact nrm_natCast 3
    _=‖(3:ℚ_[3])‖:=by norm_num
    _=(1/3:ℝ):=by
      simpa using (Padic.norm_p (p:=3))
lemma Wit.DMax_eq_span_three (W:Wit) :
    W.DMax=Ideal.span {(3:W.DInt)}:=by
  apply le_antisymm
  · intro x hx
    rw[Ideal.mem_span_singleton]
    obtain ⟨v,hv⟩:=W.exists_three_mul_of_adjoin_DMax
      (W.DInt_mem_adjoin_thetaD x) hx
    exact ⟨v,hv⟩
  · rw[Ideal.span_le,Set.singleton_subset_iff]
    exact W.three_mem_DMax
lemma Wit.nrm_le_third_of_mem_DMax (W:Wit) {x:W.DInt} (hx:x ∈ W.DMax) :
    nrm ((x:W.DInt):K3) ≤ (1/3:ℝ):=by
  obtain ⟨v,hv⟩:=W.exists_three_mul_of_adjoin_DMax
    (W.DInt_mem_adjoin_thetaD x) hx
  have hxK:((x:W.DInt):K3)=(3:K3)*((v:W.DInt):K3):=by
    have h:=congrArg (fun z:W.DInt=>((z:W.DInt):K3)) hv
    have h3coe:(((3:W.DInt):W.D):K3)=(3:K3):=W.DInt_coe_nat 3
    simpa[map_mul,map_ofNat,h3coe] using h
  have hvnorm:‖((v:W.DInt):K3)‖ ≤ 1:=by
    rw[← nrm_eq_norm]
    exact v.2
  have h3norm:‖(3:K3)‖=(1/3:ℝ):=by
    rw[← nrm_eq_norm,nrm_three_eq]
  rw[hxK,nrm_eq_norm,norm_mul,h3norm]
  calc
    (1/3:ℝ)*‖((v:W.DInt):K3)‖ ≤ (1/3:ℝ)*1 :=
      mul_le_mul_of_nonneg_left hvnorm (by norm_num)
    _=(1/3:ℝ):=by norm_num
lemma Wit.cube_sub_one_mem_norm (W:Wit) {y:W.DInt} (hy:y ∈ W.DMax) :
    ((1+y)^3-1:W.DInt) ∈ W.DMax ∧
      nrm ((((1+y)^3-1:W.DInt):W.DInt):K3) ≤
        (1/3:ℝ)*nrm ((y:W.DInt):K3):=by
  let y1:W.DInt:=(1+y)^3-1
  let f:W.DInt:=3+3*y+y^2
  have hfac:y1=y*f:=by
    dsimp[y1,f]
    ring
  have hf_mem:f ∈ W.DMax:=by
    dsimp[f]
    have h3:(3:W.DInt) ∈ W.DMax:=W.three_mem_DMax
    have h3y:(3:W.DInt)*y ∈ W.DMax :=
      W.DMax.mul_mem_right y h3
    have hy2:y^2 ∈ W.DMax:=by
      rw[pow_two]
      exact W.DMax.mul_mem_right y hy
    exact W.DMax.add_mem (W.DMax.add_mem h3 h3y) hy2
  have hy1_mem:y1 ∈ W.DMax:=by
    rw[hfac]
    exact W.DMax.mul_mem_right f hy
  have hf_norm:nrm ((f:W.DInt):K3) ≤ (1/3:ℝ) :=
    W.nrm_le_third_of_mem_DMax hf_mem
  have hy1K:((y1:W.DInt):K3) =
      ((y:W.DInt):K3)*((f:W.DInt):K3):=by
    have h:=congrArg (fun z:W.DInt=>((z:W.DInt):K3)) hfac
    change Wit.DIntToK3 W y1=Wit.DIntToK3 W (y*f) at h
    rw[map_mul] at h
    exact h
  refine ⟨?_,?_⟩
  · simpa[y1] using hy1_mem
  · change nrm ((y1:W.DInt):K3) ≤
      (1/3:ℝ)*nrm ((y:W.DInt):K3)
    rw[hy1K,nrm_eq_norm,norm_mul]
    have hfnormQ:‖((f:W.DInt):K3)‖ ≤ (1/3:ℝ):=by
      rw[← nrm_eq_norm]
      exact hf_norm
    have hynormQ:‖((y:W.DInt):K3)‖=nrm ((y:W.DInt):K3) :=
      nrm_eq_norm _
    rw[hynormQ]
    calc
      nrm ((y:W.DInt):K3)*‖((f:W.DInt):K3)‖ ≤
          nrm ((y:W.DInt):K3)*(1/3:ℝ) :=
        mul_le_mul_of_nonneg_left hfnormQ (by rw[nrm_eq_norm]; exact norm_nonneg _)
      _=(1/3:ℝ)*nrm ((y:W.DInt):K3):=by ring
lemma Wit.pow27_sub_one_mem_norm (W:Wit) {y:W.DInt} (hy:y ∈ W.DMax) :
    ((1+y)^27-1:W.DInt) ∈ W.DMax ∧
      nrm ((((1+y)^27-1:W.DInt):W.DInt):K3) ≤
        (1/27:ℝ)*nrm ((y:W.DInt):K3):=by
  let y1:W.DInt:=(1+y)^3-1
  have h1mem:y1 ∈ W.DMax:=by
    have:=(W.cube_sub_one_mem_norm hy).1
    simpa[y1] using this
  have h1norm:nrm ((y1:W.DInt):K3) ≤
      (1/3:ℝ)*nrm ((y:W.DInt):K3):=by
    have:=(W.cube_sub_one_mem_norm hy).2
    simpa[y1] using this
  let y2:W.DInt:=(1+y1)^3-1
  have h2mem:y2 ∈ W.DMax:=by
    have:=(W.cube_sub_one_mem_norm h1mem).1
    simpa[y2] using this
  have h2norm:nrm ((y2:W.DInt):K3) ≤
      (1/3:ℝ)*nrm ((y1:W.DInt):K3):=by
    have:=(W.cube_sub_one_mem_norm h1mem).2
    simpa[y2] using this
  let y3:W.DInt:=(1+y2)^3-1
  have h3mem:y3 ∈ W.DMax:=by
    have:=(W.cube_sub_one_mem_norm h2mem).1
    simpa[y3] using this
  have h3norm:nrm ((y3:W.DInt):K3) ≤
      (1/3:ℝ)*nrm ((y2:W.DInt):K3):=by
    have:=(W.cube_sub_one_mem_norm h2mem).2
    simpa[y3] using this
  have e1:1+y1=(1+y)^3:=by
    dsimp[y1]
    ring
  have e2:1+y2=(1+y)^9:=by
    calc
      1+y2=(1+y1)^3:=by dsimp[y2]; ring
      _=((1+y)^3)^3:=by rw[e1]
      _=(1+y)^9:=by rw[← pow_mul]
  have e3:1+y3=(1+y)^27:=by
    calc
      1+y3=(1+y2)^3:=by dsimp[y3]; ring
      _=((1+y)^9)^3:=by rw[e2]
      _=(1+y)^27:=by rw[← pow_mul]
  have hy3eq:((1+y)^27-1:W.DInt)=y3:=by
    linear_combination e3
  refine ⟨?_,?_⟩
  · rw[hy3eq]
    exact h3mem
  · rw[hy3eq]
    calc
      nrm ((y3:W.DInt):K3) ≤
          (1/3:ℝ)*nrm ((y2:W.DInt):K3):=h3norm
      _ ≤ (1/3:ℝ)*((1/3:ℝ)*nrm ((y1:W.DInt):K3)) :=
        mul_le_mul_of_nonneg_left h2norm (by norm_num)
      _ ≤ (1/3:ℝ)*((1/3:ℝ) *
            ((1/3:ℝ)*nrm ((y:W.DInt):K3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1norm (by norm_num))
          (by norm_num)
      _=(1/27:ℝ)*nrm ((y:W.DInt):K3):=by ring
lemma Wit.thetaRes_not_algebraMap (W:Wit) (c:ZMod 3) :
    W.thetaRes ≠ algebraMap (ZMod 3) (Wit.resField W) c:=by
  intro h
  have hrel:algebraMap (ZMod 3) (Wit.resField W) (-c) +
      algebraMap (ZMod 3) (Wit.resField W) (1:ZMod 3)*W.thetaRes +
      algebraMap (ZMod 3) (Wit.resField W) (0:ZMod 3)*W.thetaRes^2=0:=by
    rw[h]
    simp only[map_neg,map_one,map_zero,one_mul,zero_mul,add_zero]
    ring
  have hb:=(W.thetaRes_linear_independent (-c) 1 0 hrel).2.1
  exact one_ne_zero hb
lemma Wit.exists_root_unity_D (W:Wit) :
    ∃ ζ:W.D,ζ^26=1 ∧
      ∃ ζInt:W.DInt,((ζInt:W.DInt):W.D)=ζ ∧
        Ideal.Quotient.mk W.DMax ζInt=W.thetaRes:=by
  let zInt:ℕ → W.DInt:=fun n=>W.thetaInt^(27^n)
  have hzInt_succ:∀ n,zInt (n+1)=zInt n^27:=by
    intro n
    dsimp[zInt]
    rw[show (27:ℕ)^(n+1)=27^n*27 by rw[pow_succ],pow_mul]
  let y:ℕ → W.DInt:=fun n=>zInt n^26-1
  have hy_bounds:∀ n,y n ∈ W.DMax ∧
      nrm ((y n:W.DInt):K3) ≤ (1/3:ℝ)*(1/27:ℝ)^n:=by
    intro n
    induction n with
    | zero =>
        have hzero:Ideal.Quotient.mk W.DMax (y 0)=0:=by
          dsimp[y,zInt]
          change Ideal.Quotient.mk W.DMax ((W.thetaInt^1)^26-1)=0
          rw[pow_one,map_sub,map_pow,map_one]
          change (Ideal.Quotient.mk W.DMax W.thetaInt)^26-1=0
          rw[show Ideal.Quotient.mk W.DMax W.thetaInt=W.thetaRes from rfl,
            W.thetaRes_pow_26,sub_self]
        have hmem0:y 0 ∈ W.DMax:=Ideal.Quotient.eq_zero_iff_mem.mp hzero
        refine ⟨hmem0,?_⟩
        simpa using W.nrm_le_third_of_mem_DMax hmem0
    | succ n ih =>
        have hsucc_eq:y (n+1)=(1+y n)^27-1:=by
          change zInt (n+1)^26-1=(1+y n)^27-1
          rw[hzInt_succ n]
          calc
            (zInt n^27)^26-1=zInt n^(27*26)-1:=by rw[pow_mul]
            _=zInt n^(26*27)-1:=by
              rw[show 27*26=26*27 by norm_num]
            _=(zInt n^26)^27-1:=by rw[pow_mul]
            _=(1+y n)^27-1:=by
              have h2:zInt n^26=1+y n:=by
                dsimp[y]
                ring
              rw[h2]
        have hpow:=W.pow27_sub_one_mem_norm ih.1
        refine ⟨?_,?_⟩
        · rw[hsucc_eq]
          exact hpow.1
        · rw[hsucc_eq]
          calc
            nrm ((((1+y n)^27-1:W.DInt):W.DInt):K3) ≤
                (1/27:ℝ)*nrm ((y n:W.DInt):K3):=hpow.2
            _ ≤ (1/27:ℝ)*((1/3:ℝ)*(1/27:ℝ)^n) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
            _=(1/3:ℝ)*(1/27:ℝ)^(n+1):=by
              rw[pow_succ]
              ring
  let nf:NormedField W.D:=spectralNorm.normedField ℚ_[3] W.D
  letI:NormedField W.D:=nf
  letI:MetricSpace W.D:=nf.toMetricSpace
  letI:PseudoMetricSpace W.D:=nf.toMetricSpace.toPseudoMetricSpace
  letI:UniformSpace W.D:=nf.toMetricSpace.toUniformSpace
  letI:TopologicalSpace W.D:=nf.toMetricSpace.toUniformSpace.toTopologicalSpace
  haveI:CompleteSpace W.D:=spectralNorm.completeSpace (K:=ℚ_[3]) (L:=W.D)
  let z:ℕ → W.D:=fun n=>((zInt n:W.DInt):W.D)
  have hnormD (x:W.D):‖x‖=nrm (x:K3):=by
    change spectralNorm ℚ_[3] W.D x=nrm (x:K3)
    rw[spectralNorm.eq_of_tower (K:=ℚ_[3]) (E:=W.D) (L:=K3) x]
    rfl
  have hzK (n:ℕ):((z n:W.D):K3)=W.θ^(27^n):=by
    dsimp[z,zInt]
    change Wit.DIntToK3 W (W.thetaInt^(27^n))=W.θ^(27^n)
    rw[map_pow]
    change (((W.thetaInt:W.DInt):K3))^(27^n)=W.θ^(27^n)
    have hθIntK:((W.thetaInt:W.DInt):K3)=W.θ:=rfl
    rw[hθIntK]
  have hθnorm:‖W.θ‖=1:=by
    rw[← nrm_eq_norm]
    exact W.nrm_theta_eq_one
  have hznorm (n:ℕ):‖z n‖=1:=by
    rw[hnormD (z n),nrm_eq_norm,hzK n,norm_pow,hθnorm,one_pow]
  have hdiffD (n:ℕ):zInt (n+1)-zInt n=zInt n*y n:=by
    rw[hzInt_succ n]
    dsimp[y]
    ring
  have hdiffW (n:ℕ):z (n+1)-z n =
      z n*((y n:W.DInt):W.D):=by
    apply Subtype.ext
    change (((zInt (n+1):W.DInt):W.D):K3) -
        (((zInt n:W.DInt):W.D):K3) =
      (((zInt n:W.DInt):W.D):K3) *
        (((y n:W.DInt):W.D):K3)
    have h:=congrArg (fun u:W.DInt=>((u:W.DInt):K3)) (hdiffD n)
    change Wit.DIntToK3 W (zInt (n+1)-zInt n) =
      Wit.DIntToK3 W (zInt n*y n) at h
    rw[map_sub,map_mul] at h
    exact h
  have hdist_le (n:ℕ) :
      dist (z n) (z (n+1)) ≤ (1/3:ℝ)*(1/27:ℝ)^n:=by
    rw[NormedField.dist_eq,show -z n+z (n+1)=z (n+1)-z n by ring,
      hdiffW n,norm_mul,hznorm n,one_mul,hnormD]
    exact (hy_bounds n).2
  have hcauchy:CauchySeq z :=
    cauchySeq_of_le_geometric (f:=z) (C:=(1/3:ℝ)) (r:=(1/27:ℝ))
      (by norm_num) hdist_le
  obtain ⟨ζ,hζlim⟩:=cauchySeq_tendsto_of_complete hcauchy
  have hseq_eq:(fun n=>(z n)^27)=fun n=>z (n+1):=by
    funext n
    apply Subtype.ext
    change (((z n:W.D):K3))^27=((z (n+1):W.D):K3)
    rw[hzK n,hzK (n+1),← pow_mul,pow_succ]
  have hpow27:ζ^27=ζ:=by
    have hpowt:Filter.Tendsto (fun n=>(z n)^27) Filter.atTop (nhds (ζ^27)) :=
      hζlim.pow 27
    have hshift:Filter.Tendsto (fun n=>z (n+1)) Filter.atTop (nhds ζ) :=
      hζlim.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hpowt (by rwa[hseq_eq])
  have hdist_bound:dist (z 0) ζ ≤
      (1/3:ℝ)*(1/27:ℝ)^0/(1-1/27) :=
    dist_le_of_le_geometric_of_tendsto (f:=z) (C:=(1/3:ℝ)) (r:=(1/27:ℝ))
      (by norm_num) hdist_le hζlim 0
  have hdist0_lt:dist (z 0) ζ < 1:=by
    refine lt_of_le_of_lt hdist_bound ?_
    norm_num
  have hnorm_neg:nrm (((-z 0+ζ:W.D):K3)) < 1:=by
    have h:=hdist0_lt
    rw[NormedField.dist_eq,hnormD] at h
    exact h
  have hz0K:((z 0:W.D):K3)=W.θ:=by
    rw[hzK 0,show (27:ℕ)^0=1 by norm_num,pow_one]
  have hdiff_theta_norm:‖(ζ:K3)-W.θ‖ < 1:=by
    rw[← nrm_eq_norm]
    have hval:(((-z 0+ζ:W.D):K3))=(ζ:K3)-W.θ:=by
      change -((z 0:K3))+((ζ:W.D):K3)=(ζ:K3)-W.θ
      rw[hz0K]
      ring
    rw[← hval]
    exact hnorm_neg
  have hζ_le:nrm (ζ:K3) ≤ 1:=by
    rw[nrm_eq_norm]
    have hζeq':((ζ:K3)-W.θ)+W.θ=(ζ:K3):=by ring
    calc
      ‖(ζ:K3)‖=‖((ζ:K3)-W.θ)+W.θ‖:=by rw[hζeq']
      _ ≤ max ‖(ζ:K3)-W.θ‖ ‖W.θ‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1:=max_le (le_of_lt hdiff_theta_norm) (le_of_eq hθnorm)
  let ζInt:W.DInt:=⟨ζ,hζ_le⟩
  have hnrm_diff:nrm ((((ζInt-W.thetaInt:W.DInt):W.D):K3)) < 1:=by
    have hval:((((ζInt-W.thetaInt:W.DInt):W.D):K3)) =
        (ζ:K3)-W.θ:=by
      change (((ζInt-W.thetaInt:W.DInt):W.D):K3)=_
      have hsub:(((ζInt-W.thetaInt:W.DInt):W.D):K3) =
          (((ζInt:W.DInt):W.D):K3) -
            (((W.thetaInt:W.DInt):W.D):K3):=by
        change Wit.DIntToK3 W (ζInt-W.thetaInt) =
          Wit.DIntToK3 W ζInt-Wit.DIntToK3 W W.thetaInt
        rw[map_sub]
      rw[hsub]
      rfl
    rw[hval,nrm_eq_norm]
    exact hdiff_theta_norm
  have hζInt_max:ζInt-W.thetaInt ∈ W.DMax:=by
    change nrm ((((ζInt-W.thetaInt:W.DInt):W.D):K3)) < 1
    exact hnrm_diff
  have hquot:Ideal.Quotient.mk W.DMax ζInt=W.thetaRes:=by
    have hzero:Ideal.Quotient.mk W.DMax (ζInt-W.thetaInt)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hζInt_max
    rw[map_sub] at hzero
    have htheta:Ideal.Quotient.mk W.DMax W.thetaInt=W.thetaRes:=rfl
    rw[htheta] at hzero
    exact sub_eq_zero.mp hzero
  have hthetaRes_ne:W.thetaRes ≠ 0:=by
    intro h0
    have h:=W.thetaRes_cubic
    rw[h0] at h
    norm_num at h
  have hζInt_ne:ζInt ≠ 0:=by
    intro h0
    have hmk0:Ideal.Quotient.mk W.DMax ζInt=0:=by rw[h0,map_zero]
    rw[hquot] at hmk0
    exact hthetaRes_ne hmk0
  have hζne:ζ ≠ 0:=by
    intro h0
    apply hζInt_ne
    apply Subtype.ext
    exact h0
  have hpow26:ζ^26=1:=by
    rw[show (27:ℕ)=26+1 by norm_num,pow_succ] at hpow27
    have h':ζ^26*ζ=1*ζ:=by simpa using hpow27
    exact mul_right_cancel₀ hζne h'
  exact ⟨ζ,hpow26,ζInt,rfl,hquot⟩
theorem Wit.D_le_Qur (W:Wit):W.D ≤ Qur:=by
  obtain ⟨ζ,hζpow,ζInt,hζInt_coe,hζInt_quot⟩:=W.exists_root_unity_D
  let ζK:K3:=(ζ:K3)
  have hζK_pow:ζK^26=1:=by
    dsimp[ζK]
    have h:=congrArg (fun x:W.D=>(x:K3)) hζpow
    simpa[map_pow,map_one] using h
  have hζQur:ζK ∈ Qur :=
    IntermediateField.subset_adjoin ℚ_[3]
      {z:K3|∃ n:ℕ,0 < n ∧ ¬ 3 ∣ n ∧ z^n=1}
      ⟨26,by norm_num,by norm_num,hζK_pow⟩
  let E:IntermediateField ℚ_[3] K3:=(ℚ_[3])⟮ζK⟯
  have hE_le_D:E ≤ W.D:=by
    rw[IntermediateField.adjoin_simple_le_iff]
    exact ζ.2
  have hζ_not_Q3:ζK ∉ Set.range (algebraMap ℚ_[3] K3):=by
    rintro ⟨q,hq⟩
    have hqpow:q^26=1:=by
      apply (algebraMap ℚ_[3] K3).injective
      rw[map_pow,map_one,hq,hζK_pow]
    let fZ:(ℤ_[3])[X]:=Polynomial.X^26-Polynomial.C 1
    have hfmonic:fZ.Monic:=by
      dsimp[fZ]
      exact Polynomial.monic_X_pow_sub_C (1:ℤ_[3]) (by norm_num)
    have hq_int:IsIntegral ℤ_[3] q:=by
      refine ⟨fZ,hfmonic,?_⟩
      change Polynomial.eval₂ (algebraMap ℤ_[3] ℚ_[3]) q fZ=0
      dsimp[fZ]
      simp[Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
        Polynomial.eval₂_C,hqpow]
    obtain ⟨a,ha⟩:=IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hζInt_eq_z3:ζInt=W.z3DInt a:=by
      apply Subtype.ext
      apply Subtype.ext
      change (((ζInt:W.DInt):W.D):K3) =
        (((W.z3DInt a:W.DInt):W.D):K3)
      rw[hζInt_coe]
      change ζK=((W.z3DInt a:W.DInt):K3)
      rw[Wit.z3DInt_coe_K3]
      have hha:algebraMap ℚ_[3] K3 (a:ℚ_[3])=ζK:=by
        have h1:(a:ℚ_[3])=algebraMap ℤ_[3] ℚ_[3] a:=rfl
        rw[h1,ha,hq]
      exact hha.symm
    have hquot_a:Ideal.Quotient.mk W.DMax (W.z3DInt a)=W.thetaRes:=by
      rw[← hζInt_eq_z3]
      exact hζInt_quot
    rw[W.mk_z3DInt_eq a] at hquot_a
    exact W.thetaRes_not_algebraMap (PadicInt.toZMod a) hquot_a.symm
  have hζ_int_K:IsIntegral ℚ_[3] ζK :=
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic ζK)
  have hdeg_ge2_K:2 ≤ (minpoly ℚ_[3] ζK).natDegree :=
    (minpoly.two_le_natDegree_iff hζ_int_K).mpr hζ_not_Q3
  have hfin_eq:Module.finrank ℚ_[3] E=(minpoly ℚ_[3] ζK).natDegree:=by
    have h:=IntermediateField.adjoin.finrank hζ_int_K
    calc
      Module.finrank ℚ_[3] E=Module.finrank ℚ_[3] (ℚ_[3])⟮ζK⟯:=rfl
      _=(minpoly ℚ_[3] ζK).natDegree:=h
  have hdvd:(minpoly ℚ_[3] ζK).natDegree ∣ 3:=by
    have h:=IntermediateField.finrank_dvd_of_le_right (K:=ℚ_[3]) hE_le_D
    rw[W.finrank_D] at h
    rwa[hfin_eq] at h
  have hdeg_K:(minpoly ℚ_[3] ζK).natDegree=3 :=
    (Nat.dvd_prime_two_le (by norm_num:Nat.Prime 3) hdeg_ge2_K).mp hdvd
  have hfin_E:Module.finrank ℚ_[3] E=3:=by
    rw[hfin_eq,hdeg_K]
  have hE_eq_D:E=W.D:=by
    apply IntermediateField.eq_of_le_of_finrank_eq (K:=ℚ_[3]) hE_le_D
    rw[hfin_E,W.finrank_D]
  have hE_le_Qur:E ≤ Qur:=by
    rw[show E=(ℚ_[3])⟮ζK⟯ from rfl,IntermediateField.adjoin_simple_le_iff]
    exact hζQur
  rw[← hE_eq_D]
  exact hE_le_Qur
end Mo214693Skel
