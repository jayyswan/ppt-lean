import Mo214693Skel.DArith
import Mathlib.FieldTheory.KummerPolynomial
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
private theorem nrm_eq_three_zpow_of_Q3 {q:ℚ_[3]} (hq:q ≠ 0) :
    ∃ e:ℤ,‖q‖=(3:ℝ)^e:=by
  exact ⟨-Padic.valuation q,by simpa using (Padic.norm_eq_zpow_neg_valuation hq)⟩
theorem exists_pow_nrm_eq_zpow {x:K3} (hx:x ≠ 0) :
    ∃ N:ℕ,0 < N ∧ ∃ e:ℤ,nrm (x^N)=(3:ℝ)^e:=by
  let f:=minpoly ℚ_[3] x
  have hdeg:0 < f.natDegree:=minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have hc:f.coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx
  obtain ⟨e,he⟩:=nrm_eq_three_zpow_of_Q3 hc
  refine ⟨f.natDegree,hdeg,e,?_⟩
  have hspec:nrm x=‖f.coeff 0‖^(1/(f.natDegree:ℝ)):=by
    rw[nrm_eq_norm]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K:=ℚ_[3]) (L:=K3) x
  have hne:(f.natDegree:ℝ) ≠ 0:=by exact_mod_cast hdeg.ne'
  have hpow:nrm x^f.natDegree=‖f.coeff 0‖:=by
    rw[hspec]
    calc
      (‖f.coeff 0‖^(1/(f.natDegree:ℝ)))^f.natDegree
         =(‖f.coeff 0‖^(1/(f.natDegree:ℝ)))^(f.natDegree:ℝ):=by
              rw[Real.rpow_natCast]
      _=‖f.coeff 0‖^((1/(f.natDegree:ℝ))*(f.natDegree:ℝ)):=by
              rw[← Real.rpow_mul (norm_nonneg _)]
      _=‖f.coeff 0‖^(1:ℝ):=by
              congr 1
              field_simp
      _=‖f.coeff 0‖:=Real.rpow_one _
  rw[nrm_eq_norm,norm_pow,← nrm_eq_norm x,hpow,he]
private lemma nrm_add_eq_max_aux {x y:K3} (h:nrm x ≠ nrm y) :
    nrm (x+y)=max (nrm x) (nrm y) :=
  IsNonarchimedean.add_eq_max_of_ne' _ (PadicAlgCl.isNonarchimedean 3)
    (fun a=>(norm_neg a).symm) h
private lemma nrm_mul (x y:K3):nrm (x*y)=nrm x*nrm y:=by
  rw[nrm_eq_norm,nrm_eq_norm,nrm_eq_norm,norm_mul]
private lemma nrm_pow (x:K3) (n:ℕ):nrm (x^n)=nrm x^n:=by
  rw[nrm_eq_norm,nrm_eq_norm,norm_pow]
theorem pow3_step {w:K3} (hw:nrm w ≤ 1) (h3:nrm (w^3-1) < 1) :
    nrm (w-1) < 1:=by
  by_contra hnot
  have hs:1 ≤ nrm (w-1):=le_of_not_gt hnot
  have hs0:nrm (w-1) > 0:=lt_of_lt_of_le zero_lt_one hs
  have h3norm:nrm (3:K3) < 1:=nrm_three_lt_one
  have hfac:w^3-1=(w-1)^3+3*w*(w-1):=by ring
  have hterm2:nrm (3*w*(w-1)) < nrm ((w-1)^3):=by
    rw[nrm_mul,nrm_mul,nrm_pow]
    have h1:nrm (3:K3)*nrm w*nrm (w-1) ≤ nrm (3:K3)*nrm (w-1):=by
      have hw0:0 ≤ nrm w:=by rw[nrm_eq_norm]; exact norm_nonneg _
      have hm:nrm w*nrm (w-1) ≤ nrm (w-1):=by
        calc
          nrm w*nrm (w-1) ≤ 1*nrm (w-1) :=
            mul_le_mul_of_nonneg_right hw (le_of_lt hs0)
          _=nrm (w-1):=one_mul _
      nlinarith[nrm_eq_norm 3,nrm_eq_norm (w-1),h3norm,
        show 0 ≤ nrm (3:K3) by rw[nrm_eq_norm]; exact norm_nonneg _]
    have h2:nrm (3:K3)*nrm (w-1) < nrm (w-1):=by
      nlinarith[h3norm,hs0]
    have h3le:nrm (w-1) ≤ (nrm (w-1))^3:=by
      have hsq:1 ≤ (nrm (w-1))^2:=by nlinarith
      nlinarith[hs0,hsq]
    linarith
  have hne:nrm ((w-1)^3) ≠ nrm (3*w*(w-1)):=hterm2.ne'
  have hmax:nrm (w^3-1)=nrm ((w-1)^3):=by
    rw[hfac,nrm_add_eq_max_aux hne,max_eq_left hterm2.le]
  have hge1:1 ≤ nrm ((w-1)^3):=by
    rw[nrm_pow]
    have hsq:1 ≤ (nrm (w-1))^2:=by nlinarith
    nlinarith[hs0]
  linarith
theorem pow3k_step {w:K3} (k:ℕ) (hw:nrm w ≤ 1)
    (hk:nrm (w^(3^k)-1) < 1):nrm (w-1) < 1:=by
  induction k generalizing w with
  | zero=>simpa using hk
  | succ k ih =>
      have hv_le:nrm (w^(3^k)) ≤ 1:=by
        rw[nrm_pow]
        exact pow_le_one₀ (by rw[nrm_eq_norm]; exact norm_nonneg _) hw
      have hv3:nrm ((w^(3^k))^3-1) < 1:=by
        have hpow:w^(3^(k+1))=(w^(3^k))^3:=by
          rw[pow_succ,pow_mul]
        rwa[hpow] at hk
      have hv:nrm (w^(3^k)-1) < 1:=pow3_step hv_le hv3
      exact ih hw hv
private lemma nrm_add_le_max (x y:K3):nrm (x+y) ≤ max (nrm x) (nrm y):=by
  rw[nrm_eq_norm,nrm_eq_norm,nrm_eq_norm]
  exact IsUltrametricDist.norm_add_le_max x y
private lemma nrm_neg (x:K3):nrm (-x)=nrm x:=by
  rw[nrm_eq_norm,nrm_eq_norm,norm_neg]
private lemma nrm_div (x y:K3):nrm (x/y)=nrm x/nrm y:=by
  rw[nrm_eq_norm,nrm_eq_norm,nrm_eq_norm]
  exact norm_div x y
private lemma nrm_zpow (x:K3) (z:ℤ):nrm (x^z)=nrm x^z:=by
  rw[nrm_eq_norm,nrm_eq_norm]
  exact norm_zpow x z
private lemma nrm_three_eq:nrm (3:K3)=1/3:=by
  rw[nrm_eq_norm]
  simpa using congrArg (fun a:NNReal=>(a:ℝ)) (PadicAlgCl.valuation_p 3)
private lemma nrm_algebraMap_padicInt_le_one (r:ℤ_[3]) :
    nrm (algebraMap ℤ_[3] K3 r) ≤ 1:=by
  rw[IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] K3 r]
  have hmap:algebraMap ℤ_[3] ℚ_[3] r=(r:ℚ_[3]):=rfl
  rw[hmap,nrm_eq_norm]
  have hcoe:algebraMap ℚ_[3] K3 (r:ℚ_[3])=(r:K3):=rfl
  rw[hcoe,PadicAlgCl.norm_extends]
  exact r.2
-- Source: FrobLift.lean `integral_iff_norm`,adapted to `nrm`.
private theorem integral_iff_nrm_le_one (x:K3) :
    IsIntegral ℤ_[3] x ↔ nrm x ≤ 1:=by
  have hK (a:ℚ_[3]) :
      ‖a‖ ≤ 1 ↔ ∃ b:ℤ_[3],algebraMap ℤ_[3] ℚ_[3] b=a :=
    ⟨fun h=>⟨⟨a,h⟩,rfl⟩,by rintro ⟨b,rfl⟩; exact b.property⟩
  constructor
  · rintro ⟨f,hf,hx⟩
    let g:=f.map (algebraMap ℤ_[3] ℚ_[3])
    have hg:g.Monic:=hf.map _
    have hx':aeval x g=0:=by
      change aeval x (f.map (algebraMap ℤ_[3] ℚ_[3]))=0
      rw[aeval_map_algebraMap ℚ_[3]]
      exact hx
    have hcoeff (n:ℕ):‖g.coeff n‖ ≤ 1:=by
      change ‖(f.map (algebraMap ℤ_[3] ℚ_[3])).coeff n‖ ≤ 1
      rw[coeff_map]
      exact (hK _).2 ⟨_,rfl⟩
    have hroot:=norm_root_le_spectralValue
      (f:=spectralAlgNorm ℚ_[3] K3) (spectralAlgNorm_isPowMul)
      (PadicAlgCl.isNonarchimedean 3) hg hx'
    rw[spectralAlgNorm_def] at hroot
    rw[nrm_eq_norm]
    exact hroot.trans ((spectralValue_le_one_iff hg).2 hcoeff)
  · intro hx
    let g:=minpoly ℚ_[3] x
    have hg:g.Monic:=minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hxg:spectralValue g ≤ 1:=by
      rw[nrm_eq_norm] at hx
      exact hx
    choose c hc using fun n=>(hK _).1 ((spectralValue_le_one_iff hg).1 hxg n)
    let f:ℤ_[3][X]:=∑ n ∈ g.support,C (c n)*X^n
    have hf:f.map (algebraMap ℤ_[3] ℚ_[3])=g:=by
      simp only[f,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
        map_X,hc]
      simpa only[Polynomial.sum] using g.sum_C_mul_X_pow_eq
    refine ⟨f,?_,?_⟩
    · exact Polynomial.monic_of_injective (IsFractionRing.injective ℤ_[3] ℚ_[3])
        (hf.symm ▸ hg)
    · change aeval x f=0
      rw[← aeval_map_algebraMap ℚ_[3],hf]
      exact minpoly.aeval ℚ_[3] x
private lemma nrm_le_one_of_mem_adjoin {u y:K3} (hu:nrm u ≤ 1)
    (hy:y ∈ Algebra.adjoin ℤ_[3] ({u}:Set K3)):nrm y ≤ 1:=by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
      rw[Set.mem_singleton_iff.mp hx]
      exact hu
  | algebraMap r=>exact nrm_algebraMap_padicInt_le_one r
  | add x y hx hy ihx ihy =>
      exact (nrm_add_le_max x y).trans (max_le ihx ihy)
  | mul x y hx hy ihx ihy =>
      rw[nrm_mul]
      have hy0:0 ≤ nrm y:=by rw[nrm_eq_norm]; exact norm_nonneg _
      exact mul_le_one₀ ihx hy0 ihy
private lemma padicInt_sub_eq_three_mul {a b:ℤ_[3]}
    (h:PadicInt.toZMod (p:=3) a=PadicInt.toZMod (p:=3) b) :
    ∃ c:ℤ_[3],a-b=(3:ℤ_[3])*c:=by
  have hmem:a-b ∈ RingHom.ker (PadicInt.toZMod (p:=3)):=by
    rw[RingHom.mem_ker,map_sub,h,sub_self]
  rw[PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p] at hmem
  rw[Ideal.mem_span_singleton] at hmem
  exact hmem
private lemma exists_coeffs_pow {u:K3} {f:ℤ_[3][X]} (hf:f.Monic)
    (hroot:aeval u f=0) (m:ℕ) :
    ∃ a:Fin f.natDegree → ℤ_[3],
      (∑ i:Fin f.natDegree,a i • u^(i:ℕ))=u^m:=by
  classical
  have hspan:=Submodule.span_range_natDegree_eq_adjoin hf hroot
  have hmem_adjoin:u^m ∈ Algebra.adjoin ℤ_[3] ({u}:Set K3) :=
    (Algebra.adjoin ℤ_[3] ({u}:Set K3)).pow_mem
      (Algebra.subset_adjoin (Set.mem_singleton u)) m
  have hmem_span:u^m ∈ Submodule.span ℤ_[3]
      (↑(Finset.image (fun k:ℕ=>u^k) (Finset.range f.natDegree)):Set K3):=by
    rw[hspan]
    exact hmem_adjoin
  have hrange:Set.range (fun i:Fin f.natDegree=>u^(i:ℕ)) =
      (↑(Finset.image (fun k:ℕ=>u^k) (Finset.range f.natDegree)):Set K3):=by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(i:ℕ),Finset.mem_range.mpr i.isLt,rfl⟩)
    · intro hx
      rw[Finset.mem_coe,Finset.mem_image] at hx
      obtain ⟨k,hk,rfl⟩:=hx
      exact ⟨⟨k,Finset.mem_range.mp hk⟩,rfl⟩
  have hmem_range:u^m ∈ Submodule.span ℤ_[3]
      (Set.range (fun i:Fin f.natDegree=>u^(i:ℕ))):=by
    rwa[hrange]
  have hiff:=(Submodule.mem_span_range_iff_exists_fun (R:=ℤ_[3])
    (v:=fun i:Fin f.natDegree=>u^(i:ℕ)) (x:=u^m)).mp hmem_range
  obtain ⟨a,ha⟩:=hiff
  exact ⟨a,ha⟩
private lemma exists_pow_sub_one_small {u:K3} (hu:nrm u=1) :
    ∃ n:ℕ,0 < n ∧ ¬ 3 ∣ n ∧ nrm (u^n-1) < 1:=by
  classical
  have hu_le:nrm u ≤ 1:=le_of_eq hu
  have huInt:IsIntegral ℤ_[3] u:=(integral_iff_nrm_le_one u).mpr hu_le
  obtain ⟨f,hfmonic,hfroot⟩:=huInt
  let d:=f.natDegree
  have hcoef_ex:∀ m:ℕ,∃ a:Fin d → ℤ_[3],
      (∑ i:Fin d,a i • u^(i:ℕ))=u^m:=fun m =>
    exists_coeffs_pow hfmonic hfroot m
  let coef:ℕ → Fin d → ℤ_[3]:=fun m=>Classical.choose (hcoef_ex m)
  have hcoef:∀ m:ℕ,(∑ i:Fin d,coef m i • u^(i:ℕ))=u^m :=
    fun m=>Classical.choose_spec (hcoef_ex m)
  let res:ℕ → (Fin d → ZMod 3):=fun m i =>
    PadicInt.toZMod (p:=3) (coef m i)
  have hlt:Fintype.card (Fin d → ZMod 3) < Fintype.card (Fin (3^d+1)):=by
    simp[ZMod.card]
  obtain ⟨t1,t2,hne,heq⟩:=Fintype.exists_ne_map_eq_of_card_lt
    (fun t:Fin (3^d+1)=>res (t:ℕ)) hlt
  have hval_ne:(t1:ℕ) ≠ (t2:ℕ):=fun h=>hne (Fin.ext h)
  have hpair:∃ i j:ℕ,i < j ∧ res i=res j:=by
    rcases lt_or_gt_of_ne hval_ne with h|h
    · exact ⟨(t1:ℕ),(t2:ℕ),h,heq⟩
    · exact ⟨(t2:ℕ),(t1:ℕ),h,heq.symm⟩
  obtain ⟨i,j,hij,hres⟩:=hpair
  have hb_ex:∀ k:Fin d,∃ c:ℤ_[3],coef j k-coef i k=(3:ℤ_[3])*c:=by
    intro k
    apply padicInt_sub_eq_three_mul
    have hk:res i k=res j k:=congrFun hres k
    exact hk.symm
  let b:Fin d → ℤ_[3]:=fun k=>Classical.choose (hb_ex k)
  have hb:∀ k:Fin d,coef j k-coef i k=(3:ℤ_[3])*b k :=
    fun k=>Classical.choose_spec (hb_ex k)
  let w:K3:=∑ k:Fin d,b k • u^(k:ℕ)
  have hw_mem:w ∈ Algebra.adjoin ℤ_[3] ({u}:Set K3):=by
    dsimp[w]
    refine Subalgebra.sum_mem (Algebra.adjoin ℤ_[3] ({u}:Set K3)) ?_
    intro k hk
    rw[Algebra.smul_def]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (b k)) ?_
    exact (Algebra.adjoin ℤ_[3] ({u}:Set K3)).pow_mem
      (Algebra.subset_adjoin (Set.mem_singleton u)) (k:ℕ)
  have h3map:algebraMap ℤ_[3] K3 (3:ℤ_[3])=(3:K3) :=
    (map_ofNat (algebraMap ℤ_[3] K3) 3).symm
  have hdiff_eq:u^j-u^i=(3:K3)*w:=by
    have hsum_eq:u^j-u^i =
        ∑ k:Fin d,(coef j k-coef i k) • u^(k:ℕ):=by
      calc
        u^j-u^i=(∑ k:Fin d,coef j k • u^(k:ℕ)) -
            (∑ k:Fin d,coef i k • u^(k:ℕ)):=by
              rw[hcoef j,hcoef i]
        _=∑ k:Fin d,(coef j k • u^(k:ℕ) -
              coef i k • u^(k:ℕ)):=by
              rw[Finset.sum_sub_distrib]
        _=∑ k:Fin d,(coef j k-coef i k) • u^(k:ℕ):=by
              apply Finset.sum_congr rfl
              intro k hk
              rw[sub_smul]
    rw[hsum_eq]
    calc
      (∑ k:Fin d,(coef j k-coef i k) • u^(k:ℕ))
         =∑ k:Fin d,(3:K3)*(b k • u^(k:ℕ)):=by
            apply Finset.sum_congr rfl
            intro k hk
            rw[hb k,mul_smul,Algebra.smul_def,h3map]
      _=(3:K3)*w:=by
            rw[Finset.mul_sum]
  have hw_norm:nrm w ≤ 1:=nrm_le_one_of_mem_adjoin hu_le hw_mem
  have hdiff_lt:nrm (u^j-u^i) < 1:=by
    rw[hdiff_eq,nrm_mul]
    have h3pos:0 ≤ nrm (3:K3):=by rw[nrm_eq_norm]; exact norm_nonneg _
    have hbound:nrm (3:K3)*nrm w ≤ nrm (3:K3):=by
      simpa using mul_le_mul_of_nonneg_left hw_norm h3pos
    exact hbound.trans_lt nrm_three_lt_one
  have hfactor:u^j-u^i=u^i*(u^(j-i)-1):=by
    have hj:u^j=u^i*u^(j-i):=by
      have hsplit:j=i+(j-i):=(Nat.add_sub_of_le hij.le).symm
      calc
        u^j=u^(i+(j-i)):=congrArg (fun t=>u^t) hsplit
        _=u^i*u^(j-i):=pow_add u i (j-i)
    rw[hj]
    ring
  have hui:nrm (u^i)=1:=by
    rw[nrm_pow,hu,one_pow]
  have hm_lt:nrm (u^(j-i)-1) < 1:=by
    have h:=hdiff_lt
    rw[hfactor,nrm_mul,hui,one_mul] at h
    exact h
  have hmpos:0 < j-i:=Nat.sub_pos_of_lt hij
  let s:=(j-i).factorization 3
  let n:=(j-i)/3^s
  have hprod:3^s*n=j-i:=Nat.ordProj_mul_ordCompl_eq_self (j-i) 3
  have hnpos:0 < n:=Nat.ordCompl_pos 3 hmpos.ne'
  have hndvd:¬ 3 ∣ n :=
    Nat.not_dvd_ordCompl (n:=j-i) (p:=3) (by norm_num) hmpos.ne'
  have hpow_small:nrm ((u^n)^(3^s)-1) < 1:=by
    have heqpow:(u^n)^(3^s)=u^(j-i):=by
      rw[← pow_mul]
      have hcomm:n*3^s=j-i:=by rw[mul_comm,hprod]
      rw[hcomm]
    rwa[heqpow]
  have hu_n_le:nrm (u^n) ≤ 1:=by
    rw[nrm_pow,hu,one_pow]
  have hsmall:nrm (u^n-1) < 1:=pow3k_step s hu_n_le hpow_small
  exact ⟨n,hnpos,hndvd,hsmall⟩
theorem exists_teich {u:K3} (hu:nrm u=1) :
    ∃ z:K3,∃ n:ℕ,0 < n ∧ ¬ 3 ∣ n ∧ z^n=1 ∧ nrm (u-z) < 1:=by
  obtain ⟨n,hnpos,hndvd,hsmall⟩:=exists_pow_sub_one_small hu
  have:NeZero (n:ℚ_[3]):=⟨by exact_mod_cast hnpos.ne'⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K3 n
  have hpoly:=X_pow_sub_C_eq_prod (R:=K3) hζ (α:=1) (a:=1) hnpos (one_pow n)
  have heval:=congrArg (Polynomial.eval u) hpoly
  simp only[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_prod,mul_one] at heval
  have hprod_eq:nrm (u^n-1)=∏ i ∈ Finset.range n,nrm (u-ζ^i):=by
    rw[heval,nrm_eq_norm,norm_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw[nrm_eq_norm]
  have hex:∃ i ∈ Finset.range n,nrm (u-ζ^i) < 1:=by
    by_contra h
    push Not at h
    have hge:1 ≤ ∏ i ∈ Finset.range n,nrm (u-ζ^i):=by
      apply Finset.one_le_prod
      intro i hi
      exact h i hi
    rw[← hprod_eq] at hge
    linarith
  obtain ⟨i,hi,hdist⟩:=hex
  refine ⟨ζ^i,n,hnpos,hndvd,?_,hdist⟩
  rw[← pow_mul,mul_comm i n,pow_mul,hζ.pow_eq_one,one_pow]
noncomputable def Ebase:Set K3 :=
  {z:K3|(∃ n:ℕ,0 < n ∧ z^n=1) ∨
    (∃ m:ℕ,0 < m ∧ ¬ 3 ∣ m ∧ z^m=3)}
noncomputable def E:IntermediateField ℚ_[3] K3 :=
  IntermediateField.adjoin ℚ_[3] Ebase
theorem isWild_of_fixes_Ebase {σ:Gal3} (hσ:∀ z ∈ Ebase,σ z=z):IsWild σ:=by
  intro x hx
  have hxnorm_ne:nrm x ≠ 0:=by
    rw[nrm_eq_norm]
    exact norm_ne_zero_iff.mpr hx
  obtain ⟨N,hNpos,e,hNnorm⟩:=exists_pow_nrm_eq_zpow hx
  let k:=N.factorization 3
  let m:=N/3^k
  have hNprod:3^k*m=N:=Nat.ordProj_mul_ordCompl_eq_self N 3
  have hmpos:0 < m:=Nat.ordCompl_pos 3 hNpos.ne'
  have hmdvd:¬ 3 ∣ m :=
    Nat.not_dvd_ordCompl (n:=N) (p:=3) (by norm_num) hNpos.ne'
  let y:=x^(3^k)
  have hy_pow:y^m=x^N:=by
    dsimp[y]
    rw[← pow_mul,hNprod]
  have hy_norm_pow:nrm y^m=(3:ℝ)^e:=by
    rw[← nrm_pow,hy_pow,hNnorm]
  obtain ⟨β,hβ⟩:=IsAlgClosed.exists_pow_nat_eq (3:K3) hmpos
  have hβE:β ∈ Ebase:=Or.inr ⟨m,hmpos,hmdvd,hβ⟩
  have hfixβ:σ β=β:=hσ β hβE
  have hβne:β ≠ 0:=by
    intro h0
    rw[h0] at hβ
    rw[zero_pow hmpos.ne'] at hβ
    norm_num at hβ
  let t:=β^(-e)
  have hfixt:σ t=t:=by
    dsimp[t]
    rw[map_zpow₀,hfixβ]
  have ht_ne:t ≠ 0:=by
    dsimp[t]
    exact zpow_ne_zero _ hβne
  have hβ_m_norm:nrm β^m=(3:ℝ)^(-1:ℤ):=by
    rw[← nrm_pow,hβ,nrm_three_eq]
    norm_num[zpow_neg,zpow_one]
  have ht_norm_pow:nrm t^m=(3:ℝ)^e:=by
    have hnt:nrm t=nrm β^(-e):=by
      dsimp[t]
      exact nrm_zpow β (-e)
    rw[hnt]
    have h1:(nrm β^(-e))^m=nrm β^(((-e)*(m:ℤ))):=by
      rw[← zpow_natCast]
      exact (zpow_mul (nrm β) (-e) (m:ℤ)).symm
    have h2:nrm β^(((-e)*(m:ℤ)))=(nrm β^m)^(-e):=by
      have hmul:(-e)*(m:ℤ)=(m:ℤ)*(-e):=by ring
      rw[hmul,zpow_mul,zpow_natCast]
    calc
      (nrm β^(-e))^m=nrm β^(((-e)*(m:ℤ))):=h1
      _=(nrm β^m)^(-e):=h2
      _=((3:ℝ)^(-1:ℤ))^(-e):=by rw[hβ_m_norm]
      _=(3:ℝ)^((-1:ℤ)*(-e)) :=
        (zpow_mul (3:ℝ) (-1) (-e)).symm
      _=(3:ℝ)^e:=by
        congr 1
        ring
  have hy_norm:nrm y=nrm t:=by
    have hy0:0 ≤ nrm y:=by rw[nrm_eq_norm]; exact norm_nonneg _
    have ht0:0 ≤ nrm t:=by rw[nrm_eq_norm]; exact norm_nonneg _
    exact (pow_left_inj₀ hy0 ht0 hmpos.ne').mp (hy_norm_pow.trans ht_norm_pow.symm)
  let u:=y/t
  have hyne:y ≠ 0:=by
    dsimp[y]
    exact pow_ne_zero _ hx
  have hu_norm:nrm u=1:=by
    have hyn_ne:nrm y ≠ 0:=by
      rw[nrm_eq_norm]
      exact norm_ne_zero_iff.mpr hyne
    dsimp[u]
    rw[nrm_div,hy_norm]
    rw[hy_norm] at hyn_ne
    exact div_self hyn_ne
  have hu_ne:u ≠ 0:=by
    intro h0
    rw[h0] at hu_norm
    rw[nrm_eq_norm,norm_zero] at hu_norm
    norm_num at hu_norm
  obtain ⟨z,n,hnpos,hndvd,hzpow,huz⟩:=exists_teich hu_norm
  have hfixz:σ z=z:=hσ z (Or.inl ⟨n,hnpos,hzpow⟩)
  let δ:=u-z
  have hδnorm:nrm δ < 1:=huz
  have hσu:nrm (σ u/u-1) < 1:=by
    have hdiv:σ u/u-1=(σ u-u)/u:=by
      field_simp[hu_ne]
    rw[hdiv]
    have hnum:σ u-u=σ δ-δ:=by
      dsimp[δ]
      rw[map_sub,hfixz]
      ring
    rw[hnum,nrm_div,hu_norm,div_one]
    have hδσ:nrm (σ δ) < 1:=by
      rw[nrm_sigma]
      exact hδnorm
    have hsub:nrm (σ δ-δ) < 1:=by
      have heq:σ δ-δ=σ δ+(-δ):=by ring
      rw[heq]
      have hle:=nrm_add_le_max (σ δ) (-δ)
      rw[nrm_neg] at hle
      exact hle.trans_lt (max_lt hδσ hδnorm)
    exact hsub
  let w:=σ x/x
  have hw_norm:nrm w=1:=by
    dsimp[w]
    rw[nrm_div,nrm_sigma]
    exact div_self hxnorm_ne
  have hsmall:nrm (w^(3^k)-1) < 1:=by
    have hwy:w^(3^k)=σ y/y:=by
      dsimp[w,y]
      rw[map_pow,div_pow]
    rw[hwy]
    have hty:t*u=y:=by
      dsimp[u]
      field_simp[ht_ne]
    have hσy:σ y/y=σ u/u:=by
      calc
        σ y/y=σ (t*u)/(t*u):=by rw[hty]
        _=(t*σ u)/(t*u):=by rw[map_mul,hfixt]
        _=σ u/u:=by field_simp[ht_ne,hu_ne]
    rw[hσy]
    exact hσu
  have hw_le:nrm w ≤ 1:=le_of_eq hw_norm
  exact pow3k_step k hw_le hsmall
theorem mem_Vsub_of_fixes_E {σ:Gal3} (hσ:∀ z ∈ E,σ z=z):σ ∈ Vsub:=by
  rw[mem_Vsub]
  constructor
  · intro x hx
    exact isWild_of_fixes_Ebase
      (fun z hz=>hσ z (IntermediateField.subset_adjoin ℚ_[3] Ebase hz)) x hx
  · intro z n hn hz
    exact hσ z (IntermediateField.subset_adjoin ℚ_[3] Ebase (Or.inl ⟨n,hn,hz⟩))
private noncomputable def red:ℤ_[3] →+* ZMod 3:=PadicInt.toZMod (p:=3)
private lemma red_three:red (3:ℤ_[3])=0:=by
  change PadicInt.toZMod (p:=3) (3:ℤ_[3])=0
  rw[show (3:ℤ_[3])=((3:ℕ):ℤ_[3]) by norm_num,map_natCast]
  exact ZMod.natCast_self 3
private lemma nrm_eq_one_of_pow_eq_one {z:K3} {n:ℕ} (hn:0 < n) (hz:z^n=1) :
    nrm z=1:=by
  have hpow:‖z‖^n=1:=by
    rw[← norm_pow,hz,norm_one]
  have hnorm:‖z‖=1:=(pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hpow
  rw[nrm_eq_norm,hnorm]
private lemma ne_zero_of_pow_eq_one {z:K3} {n:ℕ} (hn:0 < n) (hz:z^n=1) :
    z ≠ 0:=by
  intro h0
  rw[h0,zero_pow hn.ne'] at hz
  exact zero_ne_one hz
private lemma isIntegral_padicInt_of_pow_eq_one {z:K3} {n:ℕ} (hn:0 < n)
    (hz:z^n=1):IsIntegral ℤ_[3] z:=by
  apply (integral_iff_nrm_le_one z).mpr
  rw[nrm_eq_one_of_pow_eq_one hn hz]
private lemma minpoly_padicInt_monic_and_dvd {ζ:K3} {n:ℕ} (hn:0 < n)
    (hζ:ζ^n=1) :
    (minpoly ℤ_[3] ζ).Monic ∧
      minpoly ℤ_[3] ζ ∣ (Polynomial.X^n-1:ℤ_[3][X]):=by
  have hint:=isIntegral_padicInt_of_pow_eq_one hn hζ
  have:IsTorsionFree ℤ_[3] K3 :=
    Module.IsTorsionFree.trans (S:=ℤ_[3]) (R:=ℚ_[3]) (M:=K3)
  constructor
  · exact minpoly.monic hint
  · apply minpoly.isIntegrallyClosed_dvd hint
    simp[hζ]
private lemma squarefree_X_pow_sub_one_zmod3 {n:ℕ} (hnd:¬ 3 ∣ n) :
    Squarefree (Polynomial.X^n-1:(ZMod 3)[X]):=by
  have hsep:(Polynomial.X^n-C (1:ZMod 3)).Separable :=
    Polynomial.separable_X_pow_sub_C' 3 n (1:ZMod 3) hnd one_ne_zero
  have hpoly:(Polynomial.X^n-C (1:ZMod 3):(ZMod 3)[X]) =
      Polynomial.X^n-1:=by simp
  rw[← hpoly]
  exact hsep.squarefree
private lemma red_minpoly_squarefree {ζ:K3} {n:ℕ} (hn:0 < n) (hnd:¬ 3 ∣ n)
    (hζ:ζ^n=1) :
    Squarefree ((minpoly ℤ_[3] ζ).map red):=by
  have hdvd:=(minpoly_padicInt_monic_and_dvd hn hζ).2
  have hmapdvd:((minpoly ℤ_[3] ζ).map red) ∣
      (Polynomial.X^n-1:ℤ_[3][X]).map red :=
    Polynomial.map_dvd red hdvd
  have hmap_poly:(Polynomial.X^n-1:ℤ_[3][X]).map red =
      (Polynomial.X^n-1:(ZMod 3)[X]):=by
    simp
  rw[hmap_poly] at hmapdvd
  exact Squarefree.squarefree_of_dvd hmapdvd (squarefree_X_pow_sub_one_zmod3 hnd)
private lemma red_eq_zero_iff (q:ℤ_[3]) :
    red q=0 ↔ ∃ c:ℤ_[3],q=(3:ℤ_[3])*c:=by
  have hker:red q=0 ↔ q ∈ RingHom.ker red:=by
    simp[RingHom.mem_ker]
  rw[hker]
  change q ∈ RingHom.ker (PadicInt.toZMod (p:=3)) ↔ _
  rw[PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  rfl
private lemma valuation_three_Q3:Padic.valuation (3:ℚ_[3])=1:=by
  rw[show (3:ℚ_[3])=((3:ℕ):ℚ_[3]) by norm_num,
    Padic.valuation_natCast (p:=3),padicValNat_self]
  norm_num
private lemma exists_pow_three_mul_norm_le_one (q:ℚ_[3]) :
    ∃ N:ℕ,‖(3:ℚ_[3])^N*q‖ ≤ 1:=by
  by_cases hq:q=0
  · exact ⟨0,by simp[hq]⟩
  · let N:ℕ:=(max (-(Padic.valuation q)) 0).toNat
    refine ⟨N,?_⟩
    rw[Padic.norm_le_one_iff_val_nonneg]
    have h3ne:(3:ℚ_[3])^N ≠ 0:=pow_ne_zero _ (by norm_num)
    rw[Padic.valuation_mul h3ne hq,Padic.valuation_pow,valuation_three_Q3,mul_one]
    have hN:(N:ℤ)=max (-(Padic.valuation q)) 0 :=
      Int.toNat_of_nonneg (le_max_right _ _)
    have hle:-(Padic.valuation q) ≤ (N:ℤ):=by
      rw[hN]
      exact le_max_left _ _
    omega
private lemma exists_common_three_pow {d:ℕ} (a:Fin d → ℚ_[3]) :
    ∃ N:ℕ,∀ i:Fin d,‖(3:ℚ_[3])^N*a i‖ ≤ 1:=by
  have hex:∀ i:Fin d,∃ Ni:ℕ,‖(3:ℚ_[3])^Ni*a i‖ ≤ 1 :=
    fun i=>exists_pow_three_mul_norm_le_one (a i)
  choose Nof hNof using hex
  let N:=Finset.univ.sup Nof
  refine ⟨N,fun i=>?_⟩
  by_cases hai:a i=0
  · simp[hai]
  · rw[Padic.norm_le_one_iff_val_nonneg]
    have hNof_val:0 ≤ Padic.valuation ((3:ℚ_[3])^(Nof i)*a i) :=
      (Padic.norm_le_one_iff_val_nonneg _).mp (hNof i)
    have h3N_ne:(3:ℚ_[3])^N ≠ 0:=pow_ne_zero _ (by norm_num)
    have h3Ni_ne:(3:ℚ_[3])^(Nof i) ≠ 0:=pow_ne_zero _ (by norm_num)
    rw[Padic.valuation_mul h3N_ne hai,Padic.valuation_mul h3Ni_ne hai] at *
    simp only[Padic.valuation_pow,valuation_three_Q3,mul_one] at *
    have hle:Nof i ≤ N:=Finset.le_sup (f:=Nof) (Finset.mem_univ i)
    have hcast:(Nof i:ℤ) ≤ (N:ℤ):=by exact_mod_cast hle
    omega
private lemma nrm_aeval_padicInt_le_one (ζ:K3) (hζ:nrm ζ ≤ 1) (p:ℤ_[3][X]) :
    nrm (aeval ζ p) ≤ 1:=by
  induction p using Polynomial.induction_on with
  | C a =>
      rw[Polynomial.aeval_C]
      exact nrm_algebraMap_padicInt_le_one a
  | add p q hp hq =>
      rw[map_add]
      exact (nrm_add_le_max _ _).trans (max_le hp hq)
  | monomial n a ih =>
      have hsplit:Polynomial.C a*Polynomial.X^(n+1) =
          (Polynomial.C a*Polynomial.X^n)*Polynomial.X:=by ring
      rw[hsplit,map_mul,Polynomial.aeval_X]
      rw[nrm_mul]
      have hpos:0 ≤ nrm ζ:=by rw[nrm_eq_norm]; exact norm_nonneg _
      exact mul_le_one₀ ih hpos hζ
private lemma squarefree_dvd_of_dvd_sq {g b:(ZMod 3)[X]} (hsq:Squarefree g)
    (hdvd:g ∣ b^2) (hdeg:b.natDegree < g.natDegree):b=0:=by
  have hb:g ∣ b:=(hsq.dvd_pow_iff_dvd (by norm_num:(2:ℕ) ≠ 0)).mp hdvd
  by_contra hb0
  have hle:=natDegree_le_of_dvd hb hb0
  linarith
private lemma exists_coeffs_of_mem_adjoin_simple {ζ ω:K3}
    (hω:ω ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)) :
    ∃ d:ℕ,∃ a:Fin d → ℚ_[3],
      (∑ i:Fin d,algebraMap ℚ_[3] K3 (a i)*ζ^(i:ℕ))=ω ∧
        d=(minpoly ℚ_[3] ζ).natDegree:=by
  let L:=IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)
  have hζint:IsIntegral ℚ_[3] ζ:=Algebra.IsIntegral.isIntegral ζ
  let B:PowerBasis ℚ_[3] L:=IntermediateField.adjoin.powerBasis hζint
  let ωL:L:=⟨ω,hω⟩
  refine ⟨B.dim,fun i=>B.basis.repr ωL i,?_,?_⟩
  · have hrepr:(∑ i:Fin B.dim,B.basis.repr ωL i • B.basis i)=ωL :=
      B.basis.sum_repr ωL
    have hcoe:((∑ i:Fin B.dim,B.basis.repr ωL i • B.basis i:L):K3)=ω:=by
      rw[hrepr]
    rw[← hcoe]
    simp[B,PowerBasis.basis_eq_pow,IntermediateField.adjoin.powerBasis_gen,Algebra.smul_def]
  · rfl
private lemma natDegree_sum_C_mul_X_pow_lt {d:ℕ} (hd:0 < d) (c:Fin d → ℤ_[3]) :
    (∑ i:Fin d,Polynomial.C (c i)*Polynomial.X^(i:ℕ)).natDegree < d:=by
  have hbound:=Polynomial.natDegree_sum_le_of_forall_le
    (s:=Finset.univ) (n:=d-1)
    (f:=fun i:Fin d=>Polynomial.C (c i)*Polynomial.X^(i:ℕ))
    (fun i hi=>(Polynomial.natDegree_C_mul_X_pow_le (c i) (i:ℕ)).trans
      (Nat.le_sub_one_of_lt i.isLt))
  exact hbound.trans_lt (by omega)
private lemma aeval_sum_C_mul_X_pow {d:ℕ} (c:Fin d → ℤ_[3]) (ζ:K3) :
    aeval ζ (∑ i:Fin d,Polynomial.C (c i)*Polynomial.X^(i:ℕ)) =
      ∑ i:Fin d,algebraMap ℤ_[3] K3 (c i)*ζ^(i:ℕ):=by
  simp[Polynomial.aeval_def]
private lemma exists_poly_C_mul_of_red_map_eq_zero {p:ℤ_[3][X]}
    (hp:p.map red=0) :
    ∃ q:ℤ_[3][X],p=Polynomial.C (3:ℤ_[3])*q:=by
  classical
  have hcoeff:∀ i,red (p.coeff i)=0:=by
    intro i
    have h:=congrArg (fun f:(ZMod 3)[X]=>f.coeff i) hp
    simpa[Polynomial.coeff_map] using h
  have hex:∀ i,∃ c:ℤ_[3],p.coeff i=(3:ℤ_[3])*c :=
    fun i=>(red_eq_zero_iff (p.coeff i)).mp (hcoeff i)
  choose c hc using hex
  refine ⟨∑ i ∈ p.support,Polynomial.C (c i)*Polynomial.X^i,?_⟩
  conv_lhs=>rw[Polynomial.as_sum_support_C_mul_X_pow p]
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw[hc i,Polynomial.C_mul]
  ring
private lemma no_primitive_cube_root_in_cyclo {ζ ω:K3} {n:ℕ}
    (hn:0 < n) (hnd:¬ 3 ∣ n) (hζ:ζ^n=1)
    (hω3:ω^3=1) (hω1:ω ≠ 1)
    (hω:ω ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)):False:=by
  classical
  have hωquad:ω^2+ω+1=0:=by
    have hfac:(ω-1)*(ω^2+ω+1)=0:=by
      have:(ω-1)*(ω^2+ω+1)=ω^3-1:=by ring
      rw[this,hω3,sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  have hζnorm1:nrm ζ=1:=nrm_eq_one_of_pow_eq_one hn hζ
  have hζnorm_le:nrm ζ ≤ 1:=le_of_eq hζnorm1
  have hωnorm1:nrm ω=1:=nrm_eq_one_of_pow_eq_one (by norm_num) hω3
  obtain ⟨d,a,ha,hddef⟩:=exists_coeffs_of_mem_adjoin_simple hω
  have hdpos:0 < d:=by
    rw[hddef]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral ζ)
  have hcommon:=exists_common_three_pow a
  let N:=Nat.find hcommon
  have hN:∀ i:Fin d,‖(3:ℚ_[3])^N*a i‖ ≤ 1:=Nat.find_spec hcommon
  have hNmin:∀ m < N,¬ ∀ i:Fin d,‖(3:ℚ_[3])^m*a i‖ ≤ 1 :=
    fun m hm=>Nat.find_min hcommon hm
  let c:Fin d → ℤ_[3]:=fun i=>⟨(3:ℚ_[3])^N*a i,hN i⟩
  have hc_coe:∀ i:Fin d,((c i:ℤ_[3]):ℚ_[3])=(3:ℚ_[3])^N*a i :=
    fun i=>rfl
  let b:ℤ_[3][X]:=∑ i:Fin d,Polynomial.C (c i)*Polynomial.X^(i:ℕ)
  have hbcoeff:∀ i:Fin d,b.coeff (i:ℕ)=c i:=by
    intro i
    dsimp[b]
    rw[Polynomial.finsetSum_coeff]
    rw[Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hne:(i:ℕ) ≠ j:=by
        intro h
        exact hji (Fin.ext h.symm)
      simp[hne]
    · intro hi
      simp at hi
  have h3mapZ:algebraMap ℤ_[3] K3 (3:ℤ_[3])=(3:K3) :=
    (map_ofNat (algebraMap ℤ_[3] K3) 3).symm
  have hb_aeval:aeval ζ b=(3:K3)^N*ω:=by
    have hceq:∀ i:Fin d,algebraMap ℤ_[3] K3 (c i) =
        algebraMap ℚ_[3] K3 ((3:ℚ_[3])^N)*algebraMap ℚ_[3] K3 (a i):=by
      intro i
      rw[IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] K3 (c i)]
      have hcoe:algebraMap ℤ_[3] ℚ_[3] (c i)=((c i:ℤ_[3]):ℚ_[3]):=rfl
      rw[hcoe,hc_coe i,map_mul]
    calc
      aeval ζ b=∑ i:Fin d,algebraMap ℤ_[3] K3 (c i)*ζ^(i:ℕ):=by
        dsimp[b]
        rw[aeval_sum_C_mul_X_pow]
      _=∑ i:Fin d,algebraMap ℚ_[3] K3 ((3:ℚ_[3])^N) *
            (algebraMap ℚ_[3] K3 (a i)*ζ^(i:ℕ)):=by
            apply Finset.sum_congr rfl
            intro i hi
            rw[hceq i]
            ring
      _=algebraMap ℚ_[3] K3 ((3:ℚ_[3])^N) *
            ∑ i:Fin d,algebraMap ℚ_[3] K3 (a i)*ζ^(i:ℕ):=by
            rw[Finset.mul_sum]
      _=algebraMap ℚ_[3] K3 ((3:ℚ_[3])^N)*ω:=by rw[ha]
      _=(3:K3)^N*ω:=by
            have h3Q:algebraMap ℚ_[3] K3 (3:ℚ_[3])=(3:K3) :=
              (map_ofNat (algebraMap ℚ_[3] K3) 3).symm
            rw[map_pow,h3Q]
  let g:ℤ_[3][X]:=minpoly ℤ_[3] ζ
  have hint:IsIntegral ℤ_[3] ζ:=isIntegral_padicInt_of_pow_eq_one hn hζ
  have hgmonic:g.Monic:=minpoly.monic hint
  have hg_intQ:minpoly ℚ_[3] ζ=g.map (algebraMap ℤ_[3] ℚ_[3]) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (R:=ℤ_[3]) (K:=ℚ_[3])
      (S:=K3) (s:=ζ) hint
  have hdeg_g_eq:g.natDegree=d:=by
    rw[hddef,hg_intQ]
    exact (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective ℤ_[3] ℚ_[3]) g).symm
  have hgbar_sqfree:Squarefree (g.map red):=red_minpoly_squarefree hn hnd hζ
  have hgbar_deg:(g.map red).natDegree=g.natDegree:=hgmonic.natDegree_map red
  have hbdeg:b.natDegree < d:=natDegree_sum_C_mul_X_pow_lt hdpos c
  have hmapdeg_g:g.natDegree=(g.map red).natDegree:=hgbar_deg.symm
  by_cases hN0:N=0
  ·
    have hr:aeval ζ b=ω:=by
      have h:=hb_aeval
      rw[hN0] at h
      simpa using h
    let p:ℤ_[3][X]:=(b-1)^2+Polynomial.C (3:ℤ_[3])*b
    have hp_zero:aeval ζ p=0:=by
      dsimp[p]
      rw[map_add,map_pow,map_sub,map_mul,map_one,hr]
      rw[Polynomial.aeval_C,h3mapZ]
      linear_combination hωquad
    have hg_dvd_p:g ∣ p:=by
      have:IsTorsionFree ℤ_[3] K3 :=
        Module.IsTorsionFree.trans (S:=ℤ_[3]) (R:=ℚ_[3]) (M:=K3)
      exact minpoly.isIntegrallyClosed_dvd hint hp_zero
    have hmap_p:p.map red=(b.map red-1)^2:=by
      dsimp[p]
      simp[red_three]
    have hdiv:(g.map red) ∣ (b.map red-1)^2:=by
      have h:=Polynomial.map_dvd red hg_dvd_p
      rwa[hmap_p] at h
    have hdeg_sub:(b.map red-1).natDegree < (g.map red).natDegree:=by
      have hle1:(b-1).natDegree < d:=by
        have hle:=Polynomial.natDegree_sub_le b (1:ℤ_[3][X])
        have h1deg:(1:ℤ_[3][X]).natDegree=0:=Polynomial.natDegree_one
        rw[h1deg] at hle
        have hmax:max b.natDegree 0 < d:=max_lt hbdeg hdpos
        exact hle.trans_lt hmax
      have hle2:((b-1).map red).natDegree ≤ (b-1).natDegree :=
        Polynomial.natDegree_map_le
      have hsubmap:b.map red-1=(b-1).map red:=by
        rw[← Polynomial.map_one red,← Polynomial.map_sub]
      rw[hsubmap,hmapdeg_g.symm,hdeg_g_eq]
      exact hle2.trans_lt hle1
    have hbbar_eq:b.map red-1=0 :=
      squarefree_dvd_of_dvd_sq hgbar_sqfree hdiv hdeg_sub
    have hbbar_one:b.map red=1:=sub_eq_zero.mp hbbar_eq
    have hp_red_zero:(b-1).map red=0:=by
      rw[Polynomial.map_sub,Polynomial.map_one]
      exact sub_eq_zero.mpr hbbar_one
    obtain ⟨q,hq⟩:=exists_poly_C_mul_of_red_map_eq_zero hp_red_zero
    have hω_sub_eq:ω-1=(3:K3)*aeval ζ q:=by
      have h1:aeval ζ (b-1)=ω-1:=by
        rw[map_sub,hr,map_one]
      have h2:aeval ζ (b-1)=(3:K3)*aeval ζ q:=by
        rw[hq,map_mul,Polynomial.aeval_C,h3mapZ]
      calc
        ω-1=aeval ζ (b-1):=h1.symm
        _=(3:K3)*aeval ζ q:=h2
    have hω_sq:nrm (ω-1)^2=1/3:=by
      have hsq:(ω-1)^2=-(3*ω):=by linear_combination hωquad
      have h:=congrArg nrm hsq
      rw[nrm_pow,nrm_neg,nrm_mul,nrm_three_eq,hωnorm1,mul_one] at h
      exact h
    have hnonneg:0 ≤ nrm (ω-1):=by rw[nrm_eq_norm]; exact norm_nonneg _
    have hle:nrm (ω-1) ≤ 1/3:=by
      rw[hω_sub_eq,nrm_mul,nrm_three_eq]
      have hqnorm:nrm (aeval ζ q) ≤ 1:=nrm_aeval_padicInt_le_one ζ hζnorm_le q
      have hq0:0 ≤ nrm (aeval ζ q):=by rw[nrm_eq_norm]; exact norm_nonneg _
      calc
        (1/3:ℝ)*nrm (aeval ζ q) ≤ (1/3)*1:=by
          exact mul_le_mul_of_nonneg_left hqnorm (by norm_num)
        _=1/3:=by ring
    have hsq_le:nrm (ω-1)^2 ≤ (1/3)^2 :=
      pow_le_pow_left₀ hnonneg hle 2
    nlinarith
  ·
    have hNpos:0 < N:=Nat.pos_of_ne_zero hN0
    have hr_quad:(aeval ζ b)^2+(3:K3)^N*aeval ζ b +
        (3:K3)^(2*N)=0:=by
      calc
        (aeval ζ b)^2+(3:K3)^N*aeval ζ b+(3:K3)^(2*N)
           =((3:K3)^N*ω)^2+(3:K3)^N*((3:K3)^N*ω) +
                (3:K3)^(2*N):=by rw[hb_aeval]
        _=((3:K3)^N)^2*(ω^2+ω+1):=by
            rw[show 2*N=N+N by omega,pow_add]
            ring
        _=0:=by rw[hωquad]; ring
    let p:ℤ_[3][X]:=b^2+Polynomial.C ((3:ℤ_[3])^N)*b +
        Polynomial.C ((3:ℤ_[3])^(2*N))
    have hp_zero:aeval ζ p=0:=by
      dsimp[p]
      have hC3 (k:ℕ):aeval ζ (Polynomial.C ((3:ℤ_[3])^k))=(3:K3)^k:=by
        rw[Polynomial.aeval_C,map_pow,h3mapZ]
      rw[map_add,map_add,map_pow,map_mul,hC3 N,hC3 (2*N)]
      exact hr_quad
    have hg_dvd_p:g ∣ p:=by
      have:IsTorsionFree ℤ_[3] K3 :=
        Module.IsTorsionFree.trans (S:=ℤ_[3]) (R:=ℚ_[3]) (M:=K3)
      exact minpoly.isIntegrallyClosed_dvd hint hp_zero
    have hmap_p:p.map red=(b.map red)^2:=by
      dsimp[p]
      have hNne:N ≠ 0:=hNpos.ne'
      have h2Nne:2*N ≠ 0:=by omega
      simp[map_pow,red_three,hNne,h2Nne]
    have hdiv:(g.map red) ∣ (b.map red)^2:=by
      have h:=Polynomial.map_dvd red hg_dvd_p
      rwa[hmap_p] at h
    have hdeg_bmap:(b.map red).natDegree < (g.map red).natDegree:=by
      rw[← hmapdeg_g,hdeg_g_eq]
      have hle:(b.map red).natDegree ≤ b.natDegree:=Polynomial.natDegree_map_le
      exact hle.trans_lt hbdeg
    have hbmap0:b.map red=0 :=
      squarefree_dvd_of_dvd_sq hgbar_sqfree hdiv hdeg_bmap
    have hcoeff0:∀ i:Fin d,red (c i)=0:=by
      intro i
      have h:=congrArg (fun f:(ZMod 3)[X]=>f.coeff (i:ℕ)) hbmap0
      rw[Polynomial.coeff_map,hbcoeff i] at h
      simpa using h
    have hnotP:¬ ∀ i:Fin d,‖(3:ℚ_[3])^(N-1)*a i‖ ≤ 1:=by
      have hlt:N-1 < N:=by omega
      exact hNmin (N-1) hlt
    apply hnotP
    intro i
    have hdvd:∃ e:ℤ_[3],c i=(3:ℤ_[3])*e :=
      (red_eq_zero_iff (c i)).mp (hcoeff0 i)
    obtain ⟨e,he⟩:=hdvd
    have hciQ:((c i:ℤ_[3]):ℚ_[3])=(3:ℚ_[3])*(e:ℚ_[3]):=by
      have h:=congrArg (fun x:ℤ_[3]=>(x:ℚ_[3])) he
      have h3coe:((3:ℤ_[3]):ℚ_[3])=(3:ℚ_[3]):=rfl
      simpa[h3coe] using h
    have heq:(3:ℚ_[3])^(N-1)*a i=(e:ℚ_[3]):=by
      have hpowN:(3:ℚ_[3])*(3:ℚ_[3])^(N-1)=(3:ℚ_[3])^N:=by
        have hNsplit:(N-1)+1=N:=by omega
        calc
          (3:ℚ_[3])*(3:ℚ_[3])^(N-1) =
              (3:ℚ_[3])^((N-1)+1) :=
            (pow_succ' (3:ℚ_[3]) (N-1)).symm
          _=(3:ℚ_[3])^N:=by rw[hNsplit]
      apply mul_left_cancel₀ (show (3:ℚ_[3]) ≠ 0 by norm_num)
      calc
        (3:ℚ_[3])*((3:ℚ_[3])^(N-1)*a i)
           =((3:ℚ_[3])*(3:ℚ_[3])^(N-1))*a i:=by ring
        _=(3:ℚ_[3])^N*a i:=by rw[hpowN]
        _=((c i:ℤ_[3]):ℚ_[3]):=(hc_coe i).symm
        _=(3:ℚ_[3])*(e:ℚ_[3]):=hciQ
    rw[heq]
    exact e.2
private lemma mem_adjoin_of_primitive_pow {ζ ξ:K3} {m:ℕ}[NeZero m]
    (hξ:IsPrimitiveRoot ξ m) (hζ:ζ^m=1) :
    ζ ∈ IntermediateField.adjoin ℚ_[3] ({ξ}:Set K3):=by
  obtain ⟨i,hi,hpow⟩:=hξ.eq_pow_of_pow_eq_one hζ
  rw[← hpow,← zpow_natCast ξ i]
  exact (IntermediateField.adjoin ℚ_[3] ({ξ}:Set K3)).pow_mem
    (IntermediateField.subset_adjoin ℚ_[3] ({ξ}:Set K3) (Set.mem_singleton ξ)) (i:ℤ)
private lemma cyclo_pair {a b:K3} {na nb:ℕ} {ζa ζb:K3}
    (hna:0 < na) (hnda:¬ 3 ∣ na) (hζa:ζa^na=1)
    (hnb:0 < nb) (hndb:¬ 3 ∣ nb) (hζb:ζb^nb=1)
    (ha:a ∈ IntermediateField.adjoin ℚ_[3] ({ζa}:Set K3))
    (hb:b ∈ IntermediateField.adjoin ℚ_[3] ({ζb}:Set K3)) :
    ∃ m:ℕ,∃ ζ:K3,0 < m ∧ ¬ 3 ∣ m ∧ ζ^m=1 ∧
      a ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3) ∧
      b ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3):=by
  classical
  let m:ℕ:=na*nb
  have hmpos:0 < m:=Nat.mul_pos hna hnb
  have hmnd:¬ 3 ∣ m:=by
    intro hd
    have hprime:Nat.Prime 3:=by norm_num
    rcases (Nat.Prime.dvd_mul hprime).mp hd with h|h
    · exact hnda h
    · exact hndb h
  have:NeZero m:=⟨hmpos.ne'⟩
  have:NeZero (m:ℚ_[3]):=⟨by exact_mod_cast hmpos.ne'⟩
  obtain ⟨ζ,hζprim⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K3 m
  have hζm:ζ^m=1:=hζprim.pow_eq_one
  have hζa_m:ζa^m=1:=by
    dsimp[m]
    rw[pow_mul,hζa,one_pow]
  have hζb_m:ζb^m=1:=by
    dsimp[m]
    rw[mul_comm na nb,pow_mul,hζb,one_pow]
  have hζa_in:ζa ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3) :=
    mem_adjoin_of_primitive_pow hζprim hζa_m
  have hζb_in:ζb ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3) :=
    mem_adjoin_of_primitive_pow hζprim hζb_m
  have hle_a:IntermediateField.adjoin ℚ_[3] ({ζa}:Set K3) ≤
      IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3):=by
    rw[IntermediateField.adjoin_le_iff]
    intro y hy
    rw[Set.mem_singleton_iff.mp hy]
    exact hζa_in
  have hle_b:IntermediateField.adjoin ℚ_[3] ({ζb}:Set K3) ≤
      IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3):=by
    rw[IntermediateField.adjoin_le_iff]
    intro y hy
    rw[Set.mem_singleton_iff.mp hy]
    exact hζb_in
  exact ⟨m,ζ,hmpos,hmnd,hζm,hle_a ha,hle_b hb⟩
private lemma exists_cyclo_of_mem_Qur {x:K3} (hx:x ∈ Qur) :
    ∃ n:ℕ,∃ ζ:K3,0 < n ∧ ¬ 3 ∣ n ∧ ζ^n=1 ∧
      x ∈ IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3):=by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n,hn,hnd,hy1⟩
      exact ⟨n,y,hn,hnd,hy1,
        IntermediateField.subset_adjoin ℚ_[3] ({y}:Set K3) (Set.mem_singleton y)⟩
  | algebraMap q =>
      refine ⟨1,1,by norm_num,by norm_num,by norm_num,?_⟩
      exact (IntermediateField.adjoin ℚ_[3] ({1}:Set K3)).algebraMap_mem q
  | add a b ha hb iha ihb =>
      obtain ⟨na,ζa,hna,hnda,hζa,ha_mem⟩:=iha
      obtain ⟨nb,ζb,hnb,hndb,hζb,hb_mem⟩:=ihb
      obtain ⟨m,ζ,hm,hmd,hζm,haζ,hbζ⟩ :=
        cyclo_pair hna hnda hζa hnb hndb hζb ha_mem hb_mem
      exact ⟨m,ζ,hm,hmd,hζm,
        (IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)).add_mem haζ hbζ⟩
  | inv a ha iha =>
      obtain ⟨n,ζ,hn,hnd,hζ,ha_mem⟩:=iha
      exact ⟨n,ζ,hn,hnd,hζ,
        (IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)).inv_mem ha_mem⟩
  | mul a b ha hb iha ihb =>
      obtain ⟨na,ζa,hna,hnda,hζa,ha_mem⟩:=iha
      obtain ⟨nb,ζb,hnb,hndb,hζb,hb_mem⟩:=ihb
      obtain ⟨m,ζ,hm,hmd,hζm,haζ,hbζ⟩ :=
        cyclo_pair hna hnda hζa hnb hndb hζb ha_mem hb_mem
      exact ⟨m,ζ,hm,hmd,hζm,
        (IntermediateField.adjoin ℚ_[3] ({ζ}:Set K3)).mul_mem haζ hbζ⟩
private lemma omega_not_mem_Qur {ω:K3} (hω:IsPrimitiveRoot ω 3):ω ∉ Qur:=by
  intro hωQ
  obtain ⟨n,ζ,hn,hnd,hζ,hωL⟩:=exists_cyclo_of_mem_Qur hωQ
  exact no_primitive_cube_root_in_cyclo hn hnd hζ hω.pow_eq_one (hω.ne_one (by norm_num)) hωL
private lemma exists_aut_fixing_of_not_mem (B:IntermediateField ℚ_[3] K3) {x:K3}
    (hx:x ∉ B) :
    ∃ σ:Gal3,(∀ b ∈ B,σ b=b) ∧ σ x ≠ x:=by
  classical
  have:Algebra.IsAlgebraic ↥B K3 :=
    Algebra.IsAlgebraic.tower_top (K:=ℚ_[3]) (L:=↥B) (A:=K3)
  have:CharZero ↥B :=
    (RingHom.charZero_iff (algebraMap ℚ_[3] ↥B).injective).mp inferInstance
  have hxBot:x ∉ (⊥:Subalgebra ↥B K3):=by
    intro hbot
    change x ∈ Set.range (algebraMap ↥B K3) at hbot
    obtain ⟨b,hb⟩:=hbot
    apply hx
    rw[← hb]
    exact b.2
  have hsep:IsSeparable ↥B x:=IsSeparable.of_integral (F:=↥B) x
  have hsp:((minpoly ↥B x).map (algebraMap ↥B K3)).Splits:=IsAlgClosed.splits _
  obtain ⟨y,hne,hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot (K:=↥B) (L:=K3) hsep hsp).mp hxBot
  have hyroot:aeval y (minpoly ↥B x)=0:=hconj.aeval_eq_zero
  have hK':∀ s:K3,IsIntegral ↥B s ∧
      ((minpoly ↥B s).map (algebraMap ↥B K3)).Splits :=
    fun s=>⟨Algebra.IsIntegral.isIntegral s,IsAlgClosed.splits _⟩
  obtain ⟨φ,hφx⟩:=IntermediateField.exists_algHom_of_splits_of_aeval
    (F:=↥B) (E:=K3) (K:=K3) (x:=x) (y:=y) hK' hyroot
  let φe:K3 ≃ₐ[↥B] K3:=AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  let σ:Gal3:=φe.restrictScalars ℚ_[3]
  refine ⟨σ,?_,?_⟩
  · intro b hb
    have hcomm:=φ.commutes (⟨b,hb⟩:↥B)
    change φ (algebraMap ↥B K3 ⟨b,hb⟩)=algebraMap ↥B K3 ⟨b,hb⟩ at hcomm
    simpa[σ,φe] using hcomm
  · have hσx:σ x=y:=hφx
    rw[hσx]
    exact fun h=>hne h.symm
private lemma comm_on_rootOfUnity {g h:Gal3} {z:K3} {n:ℕ}
    (hn:0 < n) (hz:z^n=1):g (h z)=h (g z):=by
  have hfin:IsOfFinOrder z:=isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hz⟩
  have hdpos:0 < orderOf z:=orderOf_pos_iff.mpr hfin
  have:NeZero (orderOf z):=⟨hdpos.ne'⟩
  have hzprim:IsPrimitiveRoot z (orderOf z):=IsPrimitiveRoot.orderOf z
  have hgz_d:(g z)^orderOf z=1:=by
    rw[← map_pow,hzprim.pow_eq_one,map_one]
  have hhz_d:(h z)^orderOf z=1:=by
    rw[← map_pow,hzprim.pow_eq_one,map_one]
  obtain ⟨a,ha,haeq⟩:=hzprim.eq_pow_of_pow_eq_one hgz_d
  obtain ⟨b,hb,hbeq⟩:=hzprim.eq_pow_of_pow_eq_one hhz_d
  calc
    g (h z)=g (z^b):=by rw[hbeq]
    _=(g z)^b:=by rw[map_pow]
    _=(z^a)^b:=by rw[haeq]
    _=z^(a*b):=by rw[← pow_mul]
    _=z^(b*a):=by rw[mul_comm a b]
    _=(z^b)^a:=by rw[pow_mul]
    _=(h z)^a:=by rw[hbeq]
    _=h (z^a):=by rw[map_pow]
    _=h (g z):=by rw[haeq]
private lemma comm_on_cyclo {g h:Gal3} {x:K3}
    (hx:x ∈ IntermediateField.adjoin ℚ_[3]
      {z:K3|∃ n:ℕ,0 < n ∧ z^n=1}) :
    g (h x)=h (g x):=by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      rcases hy with ⟨n,hn,hy1⟩
      exact comm_on_rootOfUnity hn hy1
  | algebraMap q =>
      calc
        g (h (algebraMap ℚ_[3] K3 q))=g (algebraMap ℚ_[3] K3 q):=by rw[h.commutes q]
        _=algebraMap ℚ_[3] K3 q:=g.commutes q
        _=h (algebraMap ℚ_[3] K3 q):=(h.commutes q).symm
        _=h (g (algebraMap ℚ_[3] K3 q)):=by rw[g.commutes q]
  | add a b ha hb iha ihb =>
      calc
        g (h (a+b))=g (h a+h b):=by rw[map_add]
        _=g (h a)+g (h b):=by rw[map_add]
        _=h (g a)+h (g b):=by rw[iha,ihb]
        _=h (g a+g b):=(map_add h (g a) (g b)).symm
        _=h (g (a+b)):=(congrArg h (map_add g a b)).symm
  | inv a ha iha =>
      calc
        g (h a⁻¹)=g ((h a)⁻¹):=by rw[map_inv₀]
        _=(g (h a))⁻¹:=by rw[map_inv₀]
        _=(h (g a))⁻¹:=by rw[iha]
        _=h ((g a)⁻¹):=(map_inv₀ h (g a)).symm
        _=h (g a⁻¹):=(congrArg h (map_inv₀ g a)).symm
  | mul a b ha hb iha ihb =>
      calc
        g (h (a*b))=g (h a*h b):=by rw[map_mul]
        _=g (h a)*g (h b):=by rw[map_mul]
        _=h (g a)*h (g b):=by rw[iha,ihb]
        _=h (g a*g b):=(map_mul h (g a) (g b)).symm
        _=h (g (a*b)):=(congrArg h (map_mul g a b)).symm
private lemma finrank_adjoin_primitiveRoot3 {B:IntermediateField ℚ_[3] K3} {w:K3}
    (hω:IsPrimitiveRoot w 3) (hwB:w ∉ B) :
    Module.finrank ↥B (IntermediateField.adjoin ↥B ({w}:Set K3))=2:=by
  have:Algebra.IsAlgebraic ↥B K3 :=
    Algebra.IsAlgebraic.tower_top (K:=ℚ_[3]) (L:=↥B) (A:=K3)
  have hw1:w ≠ 1:=hω.ne_one (by norm_num)
  have hw3:w^3=1:=hω.pow_eq_one
  have hwquad:w^2+w+1=0:=by
    have hfac:(w-1)*(w^2+w+1)=0:=by
      have:(w-1)*(w^2+w+1)=w^3-1:=by ring
      rw[this,hw3,sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
  have hint:IsIntegral ↥B w:=Algebra.IsIntegral.isIntegral w
  let fw:(↥B)[X]:=minpoly ↥B w
  have hfw_dvd:fw ∣ (Polynomial.X^2+Polynomial.X+1:(↥B)[X]):=by
    apply minpoly.dvd ↥B w
    simpa using hwquad
  have hdeg_quad:(Polynomial.X^2+Polynomial.X+1:(↥B)[X]).natDegree=2:=by
    compute_degree!
  have hquad_ne:(Polynomial.X^2+Polynomial.X+1:(↥B)[X]) ≠ 0:=by
    intro h0
    have hd:=congrArg Polynomial.natDegree h0
    rw[hdeg_quad,Polynomial.natDegree_zero] at hd
    norm_num at hd
  have hfw_le2:fw.natDegree ≤ 2:=by
    have hle:=Polynomial.natDegree_le_of_dvd hfw_dvd hquad_ne
    rwa[hdeg_quad] at hle
  have hfw_ge2:2 ≤ fw.natDegree:=by
    rw[minpoly.two_le_natDegree_iff hint]
    intro hmem
    obtain ⟨b,hb⟩:=hmem
    apply hwB
    rw[← hb]
    exact b.2
  have hfw_deg:fw.natDegree=2:=le_antisymm hfw_le2 hfw_ge2
  rw[IntermediateField.adjoin.finrank hint]
  exact hfw_deg
private lemma finrank_adjoin_cube_root {B:IntermediateField ℚ_[3] K3} {a c:K3}
    (haB:a ∈ B) (hnc:∀ d ∈ B,d^3 ≠ a) (hc:c^3=a) :
    Module.finrank ↥B (IntermediateField.adjoin ↥B ({c}:Set K3))=3:=by
  have:Algebra.IsAlgebraic ↥B K3 :=
    Algebra.IsAlgebraic.tower_top (K:=ℚ_[3]) (L:=↥B) (A:=K3)
  let aB:↥B:=⟨a,haB⟩
  have ha0:a ≠ 0:=by
    intro h0
    apply hnc 0 B.zero_mem
    simp[h0]
  have hcB:c ∉ B:=by
    intro hcB
    exact hnc c hcB hc
  have hint:IsIntegral ↥B c:=Algebra.IsIntegral.isIntegral c
  let p:(↥B)[X]:=Polynomial.X^3-Polynomial.C aB
  have hp_irred:Irreducible p:=by
    apply X_pow_sub_C_irreducible_of_prime (p:=3) (by norm_num)
    intro b hb3
    have hb3K:(b:K3)^3=a:=by
      have h:=congrArg (fun x:↥B=>(x:K3)) hb3
      simpa[aB] using h
    exact hnc (b:K3) b.2 hb3K
  have hp_monic:p.Monic:=by
    dsimp[p]
    exact Polynomial.monic_X_pow_sub_C aB (by norm_num)
  have hp_root:aeval c p=0:=by
    dsimp[p]
    rw[map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    have ha_map:algebraMap ↥B K3 aB=a:=rfl
    rw[ha_map,hc,sub_self]
  have hfc_eq:minpoly ↥B c=p :=
    (minpoly.eq_of_irreducible_of_monic hp_irred hp_root hp_monic).symm
  have hp_deg:p.natDegree=3:=by
    dsimp[p]
    exact Polynomial.natDegree_X_pow_sub_C
  rw[IntermediateField.adjoin.finrank hint,hfc_eq,hp_deg]
private lemma noncomm_pair (B:IntermediateField ℚ_[3] K3) {w a c:K3}
    (hwB:w ∉ B) (hω:IsPrimitiveRoot w 3)
    (haB:a ∈ B) (hnc:∀ d ∈ B,d^3 ≠ a) (hc:c^3=a) :
    ∃ τ ρ:Gal3,(∀ b ∈ B,τ b=b ∧ ρ b=b) ∧ τ (ρ c) ≠ ρ (τ c):=by
  classical
  let Bw:IntermediateField ↥B K3:=IntermediateField.adjoin ↥B ({w}:Set K3)
  let Bc:IntermediateField ↥B K3:=IntermediateField.adjoin ↥B ({c}:Set K3)
  have hw_fin:Module.finrank ↥B Bw=2:=finrank_adjoin_primitiveRoot3 hω hwB
  have hc_fin:Module.finrank ↥B Bc=3:=finrank_adjoin_cube_root haB hnc hc
  have hw_not_Bc:w ∉ Bc:=by
    intro hmem
    have hle:Bw ≤ Bc:=by
      rw[IntermediateField.adjoin_le_iff]
      intro y hy
      rw[Set.mem_singleton_iff.mp hy]
      exact hmem
    have hdvd:=IntermediateField.finrank_dvd_of_le_right hle
    rw[hw_fin,hc_fin] at hdvd
    norm_num at hdvd
  have hc_not_Bw:c ∉ Bw:=by
    intro hmem
    have hle:Bc ≤ Bw:=by
      rw[IntermediateField.adjoin_le_iff]
      intro y hy
      rw[Set.mem_singleton_iff.mp hy]
      exact hmem
    have hdvd:=IntermediateField.finrank_dvd_of_le_right hle
    rw[hc_fin,hw_fin] at hdvd
    norm_num at hdvd
  let BcQ:IntermediateField ℚ_[3] K3:=Bc.restrictScalars ℚ_[3]
  let BwQ:IntermediateField ℚ_[3] K3:=Bw.restrictScalars ℚ_[3]
  have hw_not_BcQ:w ∉ BcQ:=by
    rw[IntermediateField.mem_restrictScalars]
    exact hw_not_Bc
  have hc_not_BwQ:c ∉ BwQ:=by
    rw[IntermediateField.mem_restrictScalars]
    exact hc_not_Bw
  obtain ⟨τ,hτfixBcQ,hτw⟩:=exists_aut_fixing_of_not_mem BcQ hw_not_BcQ
  obtain ⟨ρ,hρfixBwQ,hρc_ne⟩:=exists_aut_fixing_of_not_mem BwQ hc_not_BwQ
  have hτfixBc:∀ b ∈ Bc,τ b=b:=fun b hb=>hτfixBcQ b hb
  have hρfixBw:∀ b ∈ Bw,ρ b=b:=fun b hb=>hρfixBwQ b hb
  have hτfixB:∀ b ∈ B,τ b=b:=by
    intro b hb
    apply hτfixBc
    have hmem:=Bc.algebraMap_mem (⟨b,hb⟩:↥B)
    simpa using hmem
  have hρfixB:∀ b ∈ B,ρ b=b:=by
    intro b hb
    apply hρfixBw
    have hmem:=Bw.algebraMap_mem (⟨b,hb⟩:↥B)
    simpa using hmem
  have hτc:τ c=c:=hτfixBc c (IntermediateField.subset_adjoin ↥B ({c}:Set K3)
    (Set.mem_singleton c))
  have hρw:ρ w=w:=hρfixBw w (IntermediateField.subset_adjoin ↥B ({w}:Set K3)
    (Set.mem_singleton w))
  have hw3:w^3=1:=hω.pow_eq_one
  have hw1:w ≠ 1:=hω.ne_one (by norm_num)
  have hwquad:w^2+w+1=0:=by
    have hfac:(w-1)*(w^2+w+1)=0:=by
      have:(w-1)*(w^2+w+1)=w^3-1:=by ring
      rw[this,hw3,sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
  have hτw_root:(τ w)^2+τ w+1=0:=by
    have h:=congrArg τ hwquad
    simpa[map_add,map_pow,map_one] using h
  have hτw_diff:(τ w-w)*(τ w-w^2)=0:=by
    have h1:(τ w-w)*(τ w-w^2)=(τ w)^2+τ w+1:=by
      linear_combination (-(τ w))*hwquad+hw3
    rw[h1,hτw_root]
  have hτw_eq:τ w=w^2:=by
    have hne:τ w-w ≠ 0:=sub_ne_zero.mpr hτw
    have hzero:τ w-w^2=0:=(mul_eq_zero.mp hτw_diff).resolve_left hne
    exact sub_eq_zero.mp hzero
  have ha0:a ≠ 0:=by
    intro h0
    apply hnc 0 B.zero_mem
    simp[h0]
  have hc_ne0:c ≠ 0:=by
    intro h0
    rw[h0,zero_pow (by norm_num:(3:ℕ) ≠ 0)] at hc
    exact ha0 hc.symm
  have hρa:ρ a=a:=hρfixB a haB
  have hρc_cube:(ρ c)^3=c^3:=by
    rw[← map_pow,hc,hρa]
  let r:K3:=ρ c/c
  have hr_cube:r^3=1:=by
    dsimp[r]
    rw[div_pow,hρc_cube,div_self (pow_ne_zero 3 hc_ne0)]
  have hr1:r ≠ 1:=by
    intro h1
    apply hρc_ne
    dsimp[r] at h1
    exact (div_eq_one_iff_eq hc_ne0).mp h1
  have hrquad:r^2+r+1=0:=by
    have hfac:(r-1)*(r^2+r+1)=0:=by
      have:(r-1)*(r^2+r+1)=r^3-1:=by ring
      rw[this,hr_cube,sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hr1)
  have hr_roots:r=w ∨ r=w^2:=by
    have hprod:(r-w)*(r-w^2)=0:=by
      have h1:(r-w)*(r-w^2)=r^2+r+1:=by
        linear_combination (-r)*hwquad+hw3
      rw[h1,hrquad]
    rcases mul_eq_zero.mp hprod with h|h
    · left
      exact sub_eq_zero.mp h
    · right
      exact sub_eq_zero.mp h
  have hρc_cases:ρ c=w*c ∨ ρ c=w^2*c:=by
    rcases hr_roots with h|h
    · left
      dsimp[r] at h
      exact (div_eq_iff hc_ne0).mp h
    · right
      dsimp[r] at h
      exact (div_eq_iff hc_ne0).mp h
  have hw_ne0:w ≠ 0:=ne_zero_of_pow_eq_one (by norm_num) hw3
  have hw2_ne_w:w^2 ≠ w:=by
    intro h
    apply hw1
    have hww:w*w=w*1:=by
      calc
        w*w=w^2:=by ring
        _=w:=h
        _=w*1:=by ring
    exact mul_left_cancel₀ hw_ne0 hww
  rcases hρc_cases with hcase|hcase
  · refine ⟨τ,ρ,fun b hb=>⟨hτfixB b hb,hρfixB b hb⟩,?_⟩
    have hleft:τ (ρ c)=w^2*c:=by
      rw[hcase,map_mul,hτw_eq,hτc]
    have hright:ρ (τ c)=w*c:=by rw[hτc,hcase]
    rw[hleft,hright]
    intro heq
    exact hw2_ne_w (mul_right_cancel₀ hc_ne0 heq)
  · refine ⟨τ,ρ,fun b hb=>⟨hτfixB b hb,hρfixB b hb⟩,?_⟩
    have hτw2:τ (w^2)=w:=by
      rw[map_pow,hτw_eq,← pow_mul]
      have hw4:w^(2*2)=w:=by
        have h4:(2*2:ℕ)=3+1:=by norm_num
        rw[h4,pow_add,hw3,one_mul,pow_one]
      exact hw4
    have hleft:τ (ρ c)=w*c:=by
      rw[hcase,map_mul,hτw2,hτc]
    have hright:ρ (τ c)=w^2*c:=by rw[hτc,hcase]
    rw[hleft,hright]
    intro heq
    exact hw2_ne_w (mul_right_cancel₀ hc_ne0 heq).symm
private lemma no_cube_root_in_Qur (D:IntermediateField ℚ_[3] K3)[FiniteDimensional ℚ_[3] D]
    (hD:D ≤ Qur) {a:K3} (ha:a ∈ D) (hnc:∀ d ∈ D,d^3 ≠ a) :
    ∀ d ∈ Qur,d^3 ≠ a:=by
  have:NeZero (3:ℚ_[3]):=⟨by norm_num⟩
  obtain ⟨w,hw⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K3 3
  have hwQur:w ∉ Qur:=omega_not_mem_Qur hw
  have hwD:w ∉ D:=fun h=>hwQur (hD h)
  have hQur_le:Qur ≤ IntermediateField.adjoin ℚ_[3]
      {z:K3|∃ n:ℕ,0 < n ∧ z^n=1}:=by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases hz with ⟨n,hn,hnd,hz1⟩
    exact IntermediateField.subset_adjoin ℚ_[3]
      {z:K3|∃ n:ℕ,0 < n ∧ z^n=1} ⟨n,hn,hz1⟩
  intro d hdQ hd3
  obtain ⟨τ,ρ,_,hnoncomm⟩:=noncomm_pair D hwD hw ha hnc hd3
  exact hnoncomm (comm_on_cyclo (hQur_le hdQ))
private lemma comm_on_radical {g h:Gal3}
    (hgQ:∀ z ∈ Qur,g z=z) (hhQ:∀ z ∈ Qur,h z=z)
    {z:K3} {m:ℕ} (hm:0 < m) (hmd:¬ 3 ∣ m) (hz:z^m=3) :
    g (h z)=h (g z):=by
  have hz_ne0:z ≠ 0:=by
    intro h0
    rw[h0,zero_pow hm.ne'] at hz
    norm_num at hz
  have h3map:(3:K3)=algebraMap ℚ_[3] K3 (3:ℚ_[3]) :=
    map_ofNat (algebraMap ℚ_[3] K3) 3
  have h3fix_g:g (3:K3)=3:=by
    rw[h3map]
    exact g.commutes (3:ℚ_[3])
  have h3fix_h:h (3:K3)=3:=by
    rw[h3map]
    exact h.commutes (3:ℚ_[3])
  let rh:K3:=h z/z
  let rg:K3:=g z/z
  have hrh_pow:rh^m=1:=by
    dsimp[rh]
    rw[div_pow,← map_pow,hz,h3fix_h]
    exact div_self (by norm_num:(3:K3) ≠ 0)
  have hrg_pow:rg^m=1:=by
    dsimp[rg]
    rw[div_pow,← map_pow,hz,h3fix_g]
    exact div_self (by norm_num:(3:K3) ≠ 0)
  have hrhQ:rh ∈ Qur:=by
    apply IntermediateField.subset_adjoin ℚ_[3]
      {z:K3|∃ n:ℕ,0 < n ∧ ¬ 3 ∣ n ∧ z^n=1}
    exact ⟨m,hm,hmd,hrh_pow⟩
  have hrgQ:rg ∈ Qur:=by
    apply IntermediateField.subset_adjoin ℚ_[3]
      {z:K3|∃ n:ℕ,0 < n ∧ ¬ 3 ∣ n ∧ z^n=1}
    exact ⟨m,hm,hmd,hrg_pow⟩
  have hg_rh:g rh=rh:=hgQ rh hrhQ
  have hh_rg:h rg=rg:=hhQ rg hrgQ
  have hrh_mul:rh*z=h z:=by
    dsimp[rh]
    exact div_mul_cancel₀ (h z) hz_ne0
  have hrg_mul:rg*z=g z:=by
    dsimp[rg]
    exact div_mul_cancel₀ (g z) hz_ne0
  calc
    g (h z)=g (rh*z):=by rw[hrh_mul]
    _=g rh*g z:=by rw[map_mul]
    _=rh*(rg*z):=by rw[hg_rh,hrg_mul]
    _=(rh*rg)*z:=by ring
    _=(rg*rh)*z:=by rw[mul_comm rh rg]
    _=rg*(rh*z):=by ring
    _=rg*h z:=by rw[hrh_mul]
    _=h rg*h z:=by rw[hh_rg]
    _=h (rg*z):=by rw[map_mul]
    _=h (g z):=by rw[hrg_mul]
private lemma comm_on_E {g h:Gal3}
    (hgQ:∀ z ∈ Qur,g z=z) (hhQ:∀ z ∈ Qur,h z=z)
    {x:K3} (hx:x ∈ E):g (h x)=h (g x):=by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
      rcases hz with hroot|hrad
      · rcases hroot with ⟨n,hn,hz1⟩
        exact comm_on_cyclo (IntermediateField.subset_adjoin ℚ_[3]
          {z:K3|∃ n:ℕ,0 < n ∧ z^n=1} ⟨n,hn,hz1⟩)
      · rcases hrad with ⟨m,hm,hmd,hz3⟩
        exact comm_on_radical hgQ hhQ hm hmd hz3
  | algebraMap q =>
      calc
        g (h (algebraMap ℚ_[3] K3 q))=g (algebraMap ℚ_[3] K3 q):=by rw[h.commutes q]
        _=algebraMap ℚ_[3] K3 q:=g.commutes q
        _=h (algebraMap ℚ_[3] K3 q):=(h.commutes q).symm
        _=h (g (algebraMap ℚ_[3] K3 q)):=by rw[g.commutes q]
  | add a b ha hb iha ihb =>
      calc
        g (h (a+b))=g (h a+h b):=by rw[map_add]
        _=g (h a)+g (h b):=by rw[map_add]
        _=h (g a)+h (g b):=by rw[iha,ihb]
        _=h (g a+g b):=(map_add h (g a) (g b)).symm
        _=h (g (a+b)):=(congrArg h (map_add g a b)).symm
  | inv a ha iha =>
      calc
        g (h a⁻¹)=g ((h a)⁻¹):=by rw[map_inv₀]
        _=(g (h a))⁻¹:=by rw[map_inv₀]
        _=(h (g a))⁻¹:=by rw[iha]
        _=h ((g a)⁻¹):=(map_inv₀ h (g a)).symm
        _=h (g a⁻¹):=(congrArg h (map_inv₀ g a)).symm
  | mul a b ha hb iha ihb =>
      calc
        g (h (a*b))=g (h a*h b):=by rw[map_mul]
        _=g (h a)*g (h b):=by rw[map_mul]
        _=h (g a)*h (g b):=by rw[iha,ihb]
        _=h (g a*g b):=(map_mul h (g a) (g b)).symm
        _=h (g (a*b)):=(congrArg h (map_mul g a b)).symm
theorem V_moves_noncube_radical (D : IntermediateField ℚ_[3] K3)
    [FiniteDimensional ℚ_[3] D] (hD : D ≤ Qur) {a c : K3} (ha : a ∈ D) (ha0 : a ≠ 0)
    (hnc : ∀ d ∈ D, d ^ 3 ≠ a) (hc : c ^ 3 = a) : ∃ σ ∈ Vsub, σ c ≠ c :=by
  classical
  have _:a ≠ 0:=ha0
  have:NeZero (3:ℚ_[3]):=⟨by norm_num⟩
  obtain ⟨w,hw⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K3 3
  have hwQ:w ∉ Qur:=omega_not_mem_Qur hw
  have hncQ:∀ d ∈ Qur,d^3 ≠ a:=no_cube_root_in_Qur D hD ha hnc
  have haQ:a ∈ Qur:=hD ha
  obtain ⟨τ,ρ,hfixQ,hnoncomm⟩:=noncomm_pair Qur hwQ hw haQ hncQ hc
  have hc_not_E:c ∉ E:=by
    intro hcE
    have hcomm:τ (ρ c)=ρ (τ c) :=
      comm_on_E (g:=τ) (h:=ρ) (fun z hz=>(hfixQ z hz).1)
        (fun z hz=>(hfixQ z hz).2) hcE
    exact hnoncomm hcomm
  obtain ⟨σ,hσfixE,hσc⟩:=exists_aut_fixing_of_not_mem E hc_not_E
  exact ⟨σ,mem_Vsub_of_fixes_E hσfixE,hσc⟩
end Mo214693Skel
