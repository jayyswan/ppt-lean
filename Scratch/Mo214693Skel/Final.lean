import Mo214693Skel.Mod9
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
theorem R_moves_cuberoots (W:Wit) (i j:ℕ) (hij:¬ (3 ∣ i ∧ 3 ∣ j)) :
    ∃ σ ∈ Rsub,σ (W.cθ^i*W.c1^j) ≠ W.cθ^i*W.c1^j:=by
  by_contra hnot
  push_neg at hnot
  let a:K3:=W.θ^i*(1+W.θ)^j
  let c:K3:=W.cθ^i*W.c1^j
  have hθD:W.θ ∈ W.D :=
    IntermediateField.subset_adjoin ℚ_[3] {W.θ} (by simp)
  have h1D:1+W.θ ∈ W.D:=W.D.add_mem W.D.one_mem hθD
  have haD:a ∈ W.D:=W.D.mul_mem (pow_mem hθD i) (pow_mem h1D j)
  have h1θ0:1+W.θ ≠ 0:=by
    intro h
    apply W.theta_ne_neg_one
    linear_combination h
  have ha0:a ≠ 0 :=
    mul_ne_zero (pow_ne_zero i W.theta_ne_zero) (pow_ne_zero j h1θ0)
  have hcθ:W.cθ^3=W.θ:=by
    change (W.α^3)^3=W.θ
    rw[← pow_mul,W.hα]
  have hc3:c^3=a:=by
    change (W.cθ^i*W.c1^j)^3=W.θ^i*(1+W.θ)^j
    rw[mul_pow,← pow_mul,← pow_mul]
    rw[show i*3=3*i by ring,show j*3=3*j by ring]
    rw[pow_mul,pow_mul,hcθ,W.c1_pow_three]
  obtain ⟨F,hF⟩:=exists_frobLift
  have hR:∀ σ ∈ Rsub,σ c=c:=fun σ hσ=>hnot σ hσ
  have hratio:=frob_ratio_cube W hF haD ha0 hc3 hR
  exact mod9_not_cube W hF i j hij (by simpa[a] using hratio)
theorem chars_surj (W:Wit) (ρ:Rsub →* Equiv.Perm (ZMod 9 × ZMod 3))
    (hρ:∀ (σ:Rsub) p,(σ:Gal3) (W.root p)=W.root (ρ σ p)) :
    ∀ a b:ZMod 3,∃ σ:Rsub,chi1 (ρ σ)=a ∧ chi2 (ρ σ)=b:=by
  have hfixω:∀ (σ:Rsub) (e:ℕ),(σ:Gal3) (W.ω^e)=W.ω^e:=by
    intro σ e
    apply σ.2.1.2 (W.ω^e) 3 (by norm_num)
    rw[← pow_mul,mul_comm,pow_mul,W.hω.pow_eq_one,one_pow]
  have mul_chi1:∀ σ τ:Rsub,chi1 (ρ (σ*τ))=chi1 (ρ σ)+chi1 (ρ τ):=by
    intro σ τ
    have hσ:=(R_char_formulas W ρ hρ σ).1
    have hτ:=(R_char_formulas W ρ hρ τ).1
    have hστ:=(R_char_formulas W ρ hρ (σ*τ)).1
    have hcomp:((σ*τ:Rsub):Gal3) W.cθ =
        W.ω^(chi1 (ρ σ)+chi1 (ρ τ)).val*W.cθ:=by
      change (σ:Gal3) ((τ:Gal3) W.cθ)=_
      calc
        (σ:Gal3) ((τ:Gal3) W.cθ) =
            (σ:Gal3) ((W.ω^(chi1 (ρ τ)).val)*W.cθ):=by rw[hτ]
        _=(σ:Gal3) (W.ω^(chi1 (ρ τ)).val)*(σ:Gal3) W.cθ:=by rw[map_mul]
        _=W.ω^(chi1 (ρ τ)).val*(W.ω^(chi1 (ρ σ)).val*W.cθ):=by
              rw[hfixω σ _,hσ]
        _=(W.ω^(chi1 (ρ σ)).val*W.ω^(chi1 (ρ τ)).val)*W.cθ:=by ring
        _=W.ω^(chi1 (ρ σ)+chi1 (ρ τ)).val*W.cθ:=by
              rw[← W.omega_pow_add (chi1 (ρ σ)) (chi1 (ρ τ))]
    have hEq:W.ω^(chi1 (ρ (σ*τ))).val =
        W.ω^(chi1 (ρ σ)+chi1 (ρ τ)).val:=by
      apply mul_right_cancel₀ W.cθ_ne_zero
      exact hστ.symm.trans hcomp
    exact ZMod.val_injective 3 (W.hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hEq)
  have mul_chi2:∀ σ τ:Rsub,chi2 (ρ (σ*τ))=chi2 (ρ σ)+chi2 (ρ τ):=by
    intro σ τ
    have hσ:=(R_char_formulas W ρ hρ σ).2
    have hτ:=(R_char_formulas W ρ hρ τ).2
    have hστ:=(R_char_formulas W ρ hρ (σ*τ)).2
    have hcomp:((σ*τ:Rsub):Gal3) W.c1 =
        W.ω^(chi2 (ρ σ)+chi2 (ρ τ)).val*W.c1:=by
      change (σ:Gal3) ((τ:Gal3) W.c1)=_
      calc
        (σ:Gal3) ((τ:Gal3) W.c1) =
            (σ:Gal3) ((W.ω^(chi2 (ρ τ)).val)*W.c1):=by rw[hτ]
        _=(σ:Gal3) (W.ω^(chi2 (ρ τ)).val)*(σ:Gal3) W.c1:=by rw[map_mul]
        _=W.ω^(chi2 (ρ τ)).val*(W.ω^(chi2 (ρ σ)).val*W.c1):=by
              rw[hfixω σ _,hσ]
        _=(W.ω^(chi2 (ρ σ)).val*W.ω^(chi2 (ρ τ)).val)*W.c1:=by ring
        _=W.ω^(chi2 (ρ σ)+chi2 (ρ τ)).val*W.c1:=by
              rw[← W.omega_pow_add (chi2 (ρ σ)) (chi2 (ρ τ))]
    have hEq:W.ω^(chi2 (ρ (σ*τ))).val =
        W.ω^(chi2 (ρ σ)+chi2 (ρ τ)).val:=by
      apply mul_right_cancel₀ W.c1_ne_zero
      exact hστ.symm.trans hcomp
    exact ZMod.val_injective 3 (W.hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hEq)
  let κ:Rsub → ZMod 3 × ZMod 3:=fun σ=>(chi1 (ρ σ),chi2 (ρ σ))
  have hκ_one:κ 1=0:=by
    have hρ1:ρ 1=1:=map_one ρ
    simp[κ,hρ1,chi1,chi2]
  let S_add:AddSubgroup (ZMod 3 × ZMod 3):={
    carrier:=Set.range κ
    zero_mem':=⟨1,hκ_one⟩
    add_mem':=by
      rintro x y ⟨σ,rfl⟩ ⟨τ,rfl⟩
      refine ⟨σ*τ,?_⟩
      exact Prod.ext (mul_chi1 σ τ) (mul_chi2 σ τ)
    neg_mem':=by
      rintro x ⟨σ,rfl⟩
      refine ⟨σ⁻¹,?_⟩
      have hmul:κ (σ*σ⁻¹)=κ σ+κ σ⁻¹ :=
        Prod.ext (mul_chi1 σ σ⁻¹) (mul_chi2 σ σ⁻¹)
      have h0:κ (σ*σ⁻¹)=0:=by rw[mul_inv_cancel]; exact hκ_one
      have hsum:κ σ+κ σ⁻¹=0:=by rw[← hmul]; exact h0
      have hsum':κ σ⁻¹+κ σ=0:=by rw[add_comm]; exact hsum
      exact eq_neg_of_add_eq_zero_left hsum'
  }
  let Ssub:Submodule (ZMod 3) (ZMod 3 × ZMod 3) :=
    AddSubgroup.toZModSubmodule (n:=3) S_add
  intro a b
  by_contra hnot
  push_neg at hnot
  have hnotmem:(a,b) ∉ Ssub:=by
    intro hmem
    change (a,b) ∈ Set.range κ at hmem
    obtain ⟨σ,hσ⟩:=hmem
    have hσ':chi1 (ρ σ)=a ∧ chi2 (ρ σ)=b:=by simpa[κ] using hσ
    exact (hnot σ hσ'.1) hσ'.2
  obtain ⟨f,hf_ab,hf_ker⟩:=Submodule.exists_le_ker_of_notMem hnotmem
  let ii:ZMod 3:=f (1,0)
  let jj:ZMod 3:=f (0,1)
  have hf_eq:∀ x y:ZMod 3,f (x,y)=ii*x+jj*y:=by
    intro x y
    have hdecomp:(x,y)=x • ((1,0):ZMod 3 × ZMod 3)+y • ((0,1):ZMod 3 × ZMod 3):=by
      ext <;> simp
    rw[hdecomp,map_add,map_smul,map_smul]
    change x • ii+y • jj=ii*x+jj*y
    simp[smul_eq_mul,mul_comm]
  have hnonzero:ii ≠ 0 ∨ jj ≠ 0:=by
    by_contra h
    push_neg at h
    apply hf_ab
    rw[hf_eq a b,h.1,h.2]
    ring
  let i:ℕ:=ii.val
  let j:ℕ:=jj.val
  have hii:(i:ZMod 3)=ii:=ZMod.natCast_zmod_val ii
  have hjj:(j:ZMod 3)=jj:=ZMod.natCast_zmod_val jj
  have hi_lt:i < 3:=ZMod.val_lt ii
  have hj_lt:j < 3:=ZMod.val_lt jj
  have hij:¬ (3 ∣ i ∧ 3 ∣ j):=by
    rintro ⟨h3i,h3j⟩
    have hi0:i=0:=by
      rcases h3i with ⟨k,hk⟩
      omega
    have hj0:j=0:=by
      rcases h3j with ⟨k,hk⟩
      omega
    have hii0:ii=0:=by rw[← hii,hi0]; simp
    have hjj0:jj=0:=by rw[← hjj,hj0]; simp
    exact hnonzero.elim (fun h=>h hii0) (fun h=>h hjj0)
  obtain ⟨σ,hσmem,hmove⟩:=R_moves_cuberoots W i j hij
  let σr:Rsub:=⟨σ,hσmem⟩
  have hmemS:(chi1 (ρ σr),chi2 (ρ σr)) ∈ Ssub:=by
    change (chi1 (ρ σr),chi2 (ρ σr)) ∈ Set.range κ
    exact ⟨σr,rfl⟩
  have hfzero:f (chi1 (ρ σr),chi2 (ρ σr))=0:=by
    have hk:=hf_ker hmemS
    simpa[LinearMap.mem_ker] using hk
  have hlinzero:ii*chi1 (ρ σr)+jj*chi2 (ρ σr)=0:=by
    rw[← hf_eq]
    exact hfzero
  have hs:=R_char_formulas W ρ hρ σr
  have hω1:W.ω^((chi1 (ρ σr)).val*i)*W.ω^((chi2 (ρ σr)).val*j)=1:=by
    rw[← pow_add]
    have hmod:(chi1 (ρ σr)).val*i+(chi2 (ρ σr)).val*j ≡ 0[MOD 3]:=by
      rw[← ZMod.natCast_eq_natCast_iff]
      push_cast
      simp only[ZMod.natCast_zmod_val]
      have h:=hlinzero
      rw[← hii,← hjj] at h
      simpa[mul_comm,mul_left_comm,mul_assoc] using h
    simpa using pow_eq_pow_of_modEq hmod W.hω.pow_eq_one
  have hfixc:σ (W.cθ^i*W.c1^j)=W.cθ^i*W.c1^j:=by
    rw[map_mul,map_pow,map_pow,hs.1,hs.2]
    rw[mul_pow,mul_pow,← pow_mul,← pow_mul]
    calc
      (W.ω^((chi1 (ρ σr)).val*i)*W.cθ^i) *
          (W.ω^((chi2 (ρ σr)).val*j)*W.c1^j) =
          (W.ω^((chi1 (ρ σr)).val*i) *
            W.ω^((chi2 (ρ σr)).val*j))*(W.cθ^i*W.c1^j):=by ring
      _=W.cθ^i*W.c1^j:=by rw[hω1,one_mul]
  exact hmove hfixc
theorem image_eq_W (W:Wit):∃ ρ:Rsub →* Equiv.Perm (ZMod 9 × ZMod 3),
    (∀ (σ:Rsub) p,(σ:Gal3) (W.root p)=W.root (ρ σ p)) ∧ ρ.range.carrier=Wset:=by
  obtain ⟨ρ,hρ,hW⟩:=R_acts_in_Wset W
  refine ⟨ρ,hρ,?_⟩
  ext p
  constructor
  · rintro ⟨σ,rfl⟩
    exact hW σ
  · intro hp
    have:=W_generated ρ.range (fun q ⟨σ,hσ⟩=>hσ ▸ hW σ)
      (fun a b=>by
        obtain ⟨σ,h1,h2⟩:=chars_surj W ρ hρ a b
        exact ⟨ρ σ,⟨σ,rfl⟩,h1,h2⟩) p hp
    exact this
theorem act_pow (W:Wit) (ρ:Rsub →* Equiv.Perm (ZMod 9 × ZMod 3))
    (hρ:∀ (σ:Rsub) p,(σ:Gal3) (W.root p)=W.root (ρ σ p)) (σ:Rsub) (n:ℕ)
    (p:ZMod 9 × ZMod 3):((σ:Gal3)^n) (W.root p)=W.root ((ρ σ^n) p):=by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih =>
    rw[pow_succ,pow_succ]
    show ((σ:Gal3)^n) ((σ:Gal3) (W.root p))=_
    rw[hρ σ p,ih]
    rfl
theorem local_noncommute:∃ σ τ:Gal3,σ ∈ Rsub ∧ τ ∈ Rsub ∧ ∃ w:K3,
    Polynomial.aeval w fb=0 ∧ (σ^3) ((τ^3) w) ≠ (τ^3) ((σ^3) w):=by
  obtain ⟨W⟩:=exists_wit
  obtain ⟨ρ,hρ,hrange⟩:=image_eq_W W
  obtain ⟨p,hp,q,hq,hne⟩:=Wset_cubes_noncommute
  have hp':p ∈ ρ.range.carrier:=by rw[hrange]; exact hp
  have hq':q ∈ ρ.range.carrier:=by rw[hrange]; exact hq
  obtain ⟨σ,rfl⟩:=hp'
  obtain ⟨τ,rfl⟩:=hq'
  have hne':∃ x,((ρ σ^3)*(ρ τ^3)) x ≠ ((ρ τ^3)*(ρ σ^3)) x:=by
    by_contra hcon
    exact hne (Equiv.ext fun x=>by_contra fun h=>hcon ⟨x,h⟩)
  obtain ⟨x,hx⟩:=hne'
  refine ⟨σ,τ,σ.2,τ.2,W.root x,W.aeval_root x,?_⟩
  rw[act_pow W ρ hρ τ 3 x,act_pow W ρ hρ σ 3,act_pow W ρ hρ σ 3 x,
    act_pow W ρ hρ τ 3]
  intro h
  apply hx
  exact W.root_injective h
theorem disproof:¬ IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots):=by
  intro h
  obtain ⟨z,hzT,hz⟩:=transfer h
  obtain ⟨σ,τ,hσ,hτ,w,hw,hne⟩:=local_noncommute
  exact hne (cubes_commute_on_Tloc hσ hτ (roots_mem_Tloc hzT hz hw))
end Mo214693Skel
