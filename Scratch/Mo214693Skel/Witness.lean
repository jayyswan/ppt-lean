import Mathlib
instance instFactPrimeThree:Fact (Nat.Prime 3):=⟨by norm_num⟩
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
def TrinomialRoots (K:Type*)[Field K][Algebra ℚ K]:Set K :=
  {z:K|∃ (A B C:ℚ) (n m:ℕ),m≤n ∧
    (Polynomial.C A*Polynomial.X^n+Polynomial.C B*Polynomial.X^m+Polynomial.C C
     :Polynomial ℚ)≠0 ∧
    Polynomial.aeval z
      (Polynomial.C A*Polynomial.X^n+Polynomial.C B*Polynomial.X^m+Polynomial.C C
       :Polynomial ℚ)=0}
def trinomialRoots:Set ℂ :=
  {z:ℂ|∃ (A B C:ℚ) (n m:ℕ),m≤n ∧
    (Polynomial.C A*Polynomial.X^n+Polynomial.C B*Polynomial.X^m+Polynomial.C C
     :Polynomial ℚ)≠0 ∧
    Polynomial.aeval z
      (Polynomial.C A*Polynomial.X^n+Polynomial.C B*Polynomial.X^m+Polynomial.C C
       :Polynomial ℚ)=0}
theorem trinomialRoots_def:trinomialRoots=TrinomialRoots ℂ:=rfl
noncomputable def fb:ℚ[X]:=(X^3-1)^27+2*(X^3-1)^9-1
noncomputable def g:ℚ[X]:=X^3+2*X-1
noncomputable def f:ℚ[X]:=X^27+2*X^9-1
lemma g_monic:g.Monic:=by
  have h:(2*X-1:ℚ[X]).degree<3:=by
    compute_degree!
  have:=monic_X_pow_add (p:=(2*X-1:ℚ[X])) (n:=3) h
  rw[show g=X^3+(2*X-1) by unfold g; ring]
  exact this
lemma f_monic:f.Monic:=by
  have h:(2*X^9-1:ℚ[X]).degree<27:=by
    compute_degree!
  have:=monic_X_pow_add (p:=(2*X^9-1:ℚ[X])) (n:=27) h
  rw[show f=X^27+(2*X^9-1) by unfold f; ring]
  exact this
lemma f_eq_comp:f=g.comp (X^9):=by
  unfold f g
  simp[Polynomial.comp]
  try ring
lemma fb_eq_comp:fb=f.comp (X^3-1):=by
  unfold fb f
  simp[Polynomial.comp]
  try ring
theorem g_irreducible:Irreducible g:=by
  have hmon:Monic (X^3+2*X-1:ℤ[X]):=by
    have h:(2*X-1:ℤ[X]).degree<3:=by
      compute_degree!
    have:=monic_X_pow_add (p:=(2*X-1:ℤ[X])) (n:=3) h
    rw[show (X^3+2*X-1:ℤ[X])=X^3+(2*X-1) by ring]
    exact this
  have hmap :
      (X^3+2*X-1:ℤ[X]).map (Int.castRingHom (ZMod 3))=X^3+2*X-1:=by
    simp
  have hno:∀ x:ZMod 3,x^3+2*x-1≠0:=by decide
  have key:Irreducible ((X^3+2*X-1:ℤ[X]).map (Int.castRingHom (ZMod 3))):=by
    rw[hmap]
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · have h3:(X^3+2*X-1:(ZMod 3)[X]).natDegree=3:=by compute_degree!
      rw[h3]
      exact Finset.mem_Icc.mpr ⟨by norm_num,le_rfl⟩
    · intro x hx
      rw[IsRoot] at hx
      exact hno x (by simpa using hx)
  have hInt:Irreducible (X^3+2*X-1:ℤ[X]) :=
    Monic.irreducible_of_irreducible_map (f:=(X^3+2*X-1:ℤ[X]))
      (φ:=Int.castRingHom (ZMod 3)) hmon key
  have hrat:=(Monic.irreducible_iff_irreducible_map_fraction_map (R:=ℤ) (K:=ℚ)
    (p:=(X^3+2*X-1:ℤ[X])) hmon).mp hInt
  simpa[g] using hrat
theorem four_not_cube:∀ q:ℚ,q^3≠4:=by
  have hnotint:∀ y:ℤ,y^3≠4:=by
    intro y hy
    have hcube:y.natAbs^3=4:=by
      have h2:(y^3).natAbs=(4:ℤ).natAbs:=by rw[hy]
      rw[Int.natAbs_pow] at h2
      norm_num at h2 ⊢
      exact h2
    have hdvd:y.natAbs∣4:=⟨y.natAbs^2,by rw[← hcube]; ring⟩
    have hle:y.natAbs≤4:=Nat.le_of_dvd (by norm_num) hdvd
    have key:∀ k:ℕ,k≤4→k^3≠4:=by
      intro k hk
      interval_cases k <;> norm_num
    exact key y.natAbs hle hcube
  intro q hq
  have hqR:(q:ℝ)^3=((4:ℤ):ℝ):=by
    have h:((q:ℚ):ℝ)^3=((4:ℚ):ℝ):=by exact_mod_cast hq
    push_cast at h ⊢
    exact h
  have hv:¬ ∃ y:ℤ,(q:ℝ)=y:=by
    rintro ⟨y,hy⟩
    apply hnotint y
    have h:(y:ℝ)^3=((4:ℤ):ℝ):=by rw[← hy]; exact hqR
    exact_mod_cast h
  have hirr:Irrational (q:ℝ) :=
    irrational_nrt_of_notint_nrt 3 4 hqR hv (by norm_num)
  exact hirr ⟨q,rfl⟩
theorem irreducible_cube_of_not_cube {K:Type*}[Field K] {a:K}
    (ha:∀ b:K,b^3≠a):Irreducible (X^3-C a):=by
  simpa using X_pow_sub_C_irreducible_of_prime (p:=3) (by norm_num) ha
lemma cube_expansion {K:Type*}[Field K][Algebra ℚ K] {θ:K}
    (hθ:θ^3+2*θ-1=0) (u v w:ℚ) :
    (algebraMap ℚ K u+algebraMap ℚ K v*θ+algebraMap ℚ K w*θ^2)^3 =
      algebraMap ℚ K (u^3+6*u*v*w+v^3-6*v*w^2+w^3) +
      algebraMap ℚ K (3*u^2*v-12*u*v*w+3*u*w^2-2*v^3
       +3*v^2*w+12*v*w^2-4*w^3)*θ +
      algebraMap ℚ K (3*u^2*w+3*u*v^2-6*u*w^2-6*v^2*w
       +3*v*w^2+4*w^3)*θ^2:=by
  simp only[map_add,map_mul,map_pow,map_sub,map_ofNat]
  have hQ:(algebraMap ℚ K u+algebraMap ℚ K v*θ+algebraMap ℚ K w*θ^2)^3 -
      (algebraMap ℚ K u^3+6*algebraMap ℚ K u*algebraMap ℚ K v*algebraMap ℚ K w
       +algebraMap ℚ K v^3-6*algebraMap ℚ K v*algebraMap ℚ K w^2
       +algebraMap ℚ K w^3
       +(3*algebraMap ℚ K u^2*algebraMap ℚ K v
           -12*algebraMap ℚ K u*algebraMap ℚ K v*algebraMap ℚ K w
           +3*algebraMap ℚ K u*algebraMap ℚ K w^2
           -2*algebraMap ℚ K v^3
           +3*algebraMap ℚ K v^2*algebraMap ℚ K w
           +12*algebraMap ℚ K v*algebraMap ℚ K w^2
           -4*algebraMap ℚ K w^3)*θ
       +(3*algebraMap ℚ K u^2*algebraMap ℚ K w
           +3*algebraMap ℚ K u*algebraMap ℚ K v^2
           -6*algebraMap ℚ K u*algebraMap ℚ K w^2
           -6*algebraMap ℚ K v^2*algebraMap ℚ K w
           +3*algebraMap ℚ K v*algebraMap ℚ K w^2
           +4*algebraMap ℚ K w^3)*θ^2) =
      (θ^3+2*θ-1)*(θ^3*algebraMap ℚ K w^3
       +3*θ^2*algebraMap ℚ K v*algebraMap ℚ K w^2
       +3*θ*algebraMap ℚ K u*algebraMap ℚ K w^2
       +3*θ*algebraMap ℚ K v^2*algebraMap ℚ K w
       -2*θ*algebraMap ℚ K w^3
       +6*algebraMap ℚ K u*algebraMap ℚ K v*algebraMap ℚ K w
       +algebraMap ℚ K v^3-6*algebraMap ℚ K v*algebraMap ℚ K w^2
       +algebraMap ℚ K w^3):=by ring
  rw[hθ,zero_mul] at hQ
  exact sub_eq_zero.mp hQ
lemma zmod2_system (U V W2 W:ZMod 2)
    (h0:U^3+6*U*V*W2+V^3-6*V*W2^2+W2^3=0)
    (h1:3*U^2*V-12*U*V*W2+3*U*W2^2-2*V^3
     +3*V^2*W2+12*V*W2^2-4*W2^3=W^3)
    (h2:3*U^2*W2+3*U*V^2-6*U*W2^2-6*V^2*W2
     +3*V*W2^2+4*W2^3=0) :
    U=0∧V=0∧W2=0∧W=0:=by
  revert U V W2 W
  decide
lemma even_of_system (U V W2 W:ℤ)
    (h0:U^3+6*U*V*W2+V^3-6*V*W2^2+W2^3=0)
    (h1:3*U^2*V-12*U*V*W2+3*U*W2^2-2*V^3
     +3*V^2*W2+12*V*W2^2-4*W2^3=W^3)
    (h2:3*U^2*W2+3*U*V^2-6*U*W2^2-6*V^2*W2
     +3*V*W2^2+4*W2^3=0) :
    (2∣U)∧(2∣V)∧(2∣W2)∧(2∣W):=by
  have hc:=zmod2_system (U:ZMod 2) (V:ZMod 2) (W2:ZMod 2) (W:ZMod 2)
    (by simpa using congrArg (Int.castRingHom (ZMod 2)) h0)
    (by simpa using congrArg (Int.castRingHom (ZMod 2)) h1)
    (by simpa using congrArg (Int.castRingHom (ZMod 2)) h2)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd U 2).mp hc.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd V 2).mp hc.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd W2 2).mp hc.2.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd W 2).mp hc.2.2.2⟩
lemma no_int_system (U V W2 W:ℤ) (hW:W≠0)
    (h0:U^3+6*U*V*W2+V^3-6*V*W2^2+W2^3=0)
    (h1:3*U^2*V-12*U*V*W2+3*U*W2^2-2*V^3
     +3*V^2*W2+12*V*W2^2-4*W2^3=W^3)
    (h2:3*U^2*W2+3*U*V^2-6*U*W2^2-6*V^2*W2
     +3*V*W2^2+4*W2^3=0):False:=by
  suffices ∀ k:ℕ,∀ U V W2 W:ℤ,W.natAbs=k→W≠0 →
      U^3+6*U*V*W2+V^3-6*V*W2^2+W2^3=0 →
      3*U^2*V-12*U*V*W2+3*U*W2^2-2*V^3
       +3*V^2*W2+12*V*W2^2-4*W2^3=W^3 →
      3*U^2*W2+3*U*V^2-6*U*W2^2-6*V^2*W2
       +3*V*W2^2+4*W2^3=0→False from
    this W.natAbs U V W2 W rfl hW h0 h1 h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W2 W hk hW h0 h1 h2
    obtain ⟨hU,hV,hW2,hW'⟩:=even_of_system U V W2 W h0 h1 h2
    obtain ⟨U',hU'⟩:=hU
    obtain ⟨V',hV'⟩:=hV
    obtain ⟨W2',hW2'⟩:=hW2
    obtain ⟨W',hW'⟩:=hW'
    have hW'ne:W'≠0:=by
      intro h0'
      apply hW
      rw[hW',h0']
      ring
    have h0':U'^3+6*U'*V'*W2'+V'^3-6*V'*W2'^2+W2'^3=0:=by
      have h8:8*(U'^3+6*U'*V'*W2'+V'^3-6*V'*W2'^2+W2'^3)=0:=by
        rw[show 8*(U'^3+6*U'*V'*W2'+V'^3-6*V'*W2'^2+W2'^3) =
            (2*U')^3+6*(2*U')*(2*V')*(2*W2')+(2*V')^3
             -6*(2*V')*(2*W2')^2+(2*W2')^3 by ring,
          ← hU',← hV',← hW2']
        exact h0
      exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
    have h1':3*U'^2*V'-12*U'*V'*W2'+3*U'*W2'^2-2*V'^3
       +3*V'^2*W2'+12*V'*W2'^2-4*W2'^3=W'^3:=by
      have h8:8*((3*U'^2*V'-12*U'*V'*W2'+3*U'*W2'^2-2*V'^3
         +3*V'^2*W2'+12*V'*W2'^2-4*W2'^3)-W'^3)=0:=by
        rw[show 8*((3*U'^2*V'-12*U'*V'*W2'+3*U'*W2'^2-2*V'^3
             +3*V'^2*W2'+12*V'*W2'^2-4*W2'^3)-W'^3) =
            (3*(2*U')^2*(2*V')-12*(2*U')*(2*V')*(2*W2')
             +3*(2*U')*(2*W2')^2-2*(2*V')^3
             +3*(2*V')^2*(2*W2')+12*(2*V')*(2*W2')^2
             -4*(2*W2')^3) - (2*W')^3 by ring,
          ← hU',← hV',← hW2',← hW']
        exact sub_eq_zero.mpr h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left (by norm_num))
    have h2':3*U'^2*W2'+3*U'*V'^2-6*U'*W2'^2-6*V'^2*W2'
       +3*V'*W2'^2+4*W2'^3=0:=by
      have h8:8*(3*U'^2*W2'+3*U'*V'^2-6*U'*W2'^2
         -6*V'^2*W2'+3*V'*W2'^2+4*W2'^3)=0:=by
        rw[show 8*(3*U'^2*W2'+3*U'*V'^2-6*U'*W2'^2
             -6*V'^2*W2'+3*V'*W2'^2+4*W2'^3) =
            (3*(2*U')^2*(2*W2')+3*(2*U')*(2*V')^2
             -6*(2*U')*(2*W2')^2-6*(2*V')^2*(2*W2')
             +3*(2*V')*(2*W2')^2+4*(2*W2')^3) by ring,
          ← hU',← hV',← hW2']
        exact h2
      exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
    have hk':W'.natAbs<k:=by
      rw[← hk,hW']
      have h2W:(2*W').natAbs=2*W'.natAbs:=by
        rw[Int.natAbs_mul]
        norm_num
      rw[h2W]
      have hpos:0<W'.natAbs:=Int.natAbs_pos.mpr hW'ne
      omega
    exact ih W'.natAbs hk' U' V' W2' W' rfl hW'ne h0' h1' h2'
lemma coeffs_eq {K:Type*}[Field K][Algebra ℚ K] {θ:K}
    {B:Basis (Fin 3) ℚ K} (hB0:B 0=1) (hB1:B 1=θ) (hB2:B 2=θ^2)
    {c0 c1 c2:ℚ}
    (h:algebraMap ℚ K c0+algebraMap ℚ K c1*θ+algebraMap ℚ K c2*θ^2=θ) :
    c0=0∧c1=1∧c2=0:=by
  have hlin:=Fintype.linearIndependent_iff.mp B.linearIndependent
  have hsum:∑ i:Fin 3,(![c0,c1-1,c2]:Fin 3→ℚ) i • B i=0:=by
    rw[Fin.sum_univ_three]
    simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,hB0,hB1,hB2,Algebra.smul_def,mul_one,
      map_one,map_sub]
    linear_combination h
  have hz:=hlin _ hsum
  have h0:=hz 0
  have h1:=hz 1
  have h2:=hz 2
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  exact ⟨h0,by linarith,h2⟩
theorem x9_sub_gen_irreducible :
    ∀ (E:Type)[Field E][Algebra ℚ E] (x:E),minpoly ℚ x=g →
      Irreducible (X^9-C (AdjoinSimple.gen ℚ x):ℚ⟮x⟯[X]):=by
  intro E _ _ x hx
  let _:Algebra ℚ ↥ℚ⟮x⟯:=IntermediateField.algebra' (ℚ⟮x⟯)
  have hθroot:(AdjoinSimple.gen ℚ x)^3+2*AdjoinSimple.gen ℚ x-1=0:=by
    have h:=aeval_gen_minpoly (F:=ℚ) x
    rw[hx] at h
    simp only[g,map_add,map_sub,map_mul,map_pow,aeval_X,map_one,map_ofNat] at h
    simpa using h
  have hnotcube:∀ b:ℚ⟮x⟯,b^3≠AdjoinSimple.gen ℚ x:=by
    intro b hb
    have hint:IsIntegral ℚ x :=
      minpoly.ne_zero_iff.mp (by rw[hx]; exact g_monic.ne_zero)
    have hdim:(adjoin.powerBasis hint).dim=3:=by
      rw[adjoin.powerBasis_dim,hx]
      unfold g
      compute_degree!
    let B:Basis (Fin 3) ℚ ℚ⟮x⟯:=(adjoin.powerBasis hint).basis.reindex (finCongr hdim)
    have hB0:B 0=1:=by
      simp[B,adjoin.powerBasis_gen]
    have hB1:B 1=AdjoinSimple.gen ℚ x:=by
      simp[B,adjoin.powerBasis_gen]
    have hB2:B 2=(AdjoinSimple.gen ℚ x)^2:=by
      simp[B,adjoin.powerBasis_gen]
    have hdecomp:∃ u v w:ℚ,b=algebraMap ℚ ℚ⟮x⟯ u +
        algebraMap ℚ ℚ⟮x⟯ v*AdjoinSimple.gen ℚ x +
        algebraMap ℚ ℚ⟮x⟯ w*(AdjoinSimple.gen ℚ x)^2:=by
      have hsum:=B.sum_repr b
      rw[Fin.sum_univ_three] at hsum
      refine ⟨B.repr b 0,B.repr b 1,B.repr b 2,?_⟩
      refine hsum.symm.trans ?_
      rw[hB0,hB1,hB2]
      simp[Algebra.smul_def]
    obtain ⟨u,v,w,hbuvw⟩:=hdecomp
    have hcb:algebraMap ℚ ℚ⟮x⟯ (u^3+6*u*v*w+v^3-6*v*w^2+w^3) +
        algebraMap ℚ ℚ⟮x⟯ (3*u^2*v-12*u*v*w+3*u*w^2-2*v^3
         +3*v^2*w+12*v*w^2-4*w^3)*AdjoinSimple.gen ℚ x +
        algebraMap ℚ ℚ⟮x⟯ (3*u^2*w+3*u*v^2-6*u*w^2-6*v^2*w
         +3*v*w^2+4*w^3)*(AdjoinSimple.gen ℚ x)^2 =
        AdjoinSimple.gen ℚ x:=by
      rw[← cube_expansion hθroot u v w,← hbuvw,hb]
    obtain ⟨hc0,hc1,hc2⟩:=coeffs_eq hB0 hB1 hB2 hcb
    obtain ⟨U,V,W2,W,hWpos,hu,hv,hw⟩:∃ (U V W2:ℤ) (W:ℕ),0<W ∧
        (U:ℚ)=u*W∧(V:ℚ)=v*W∧(W2:ℚ)=w*W:=by
      refine ⟨u.num*(v.den*w.den),v.num*(w.den*u.den),w.num*(u.den*v.den),
        u.den*v.den*w.den,?_,?_,?_,?_⟩
      · positivity
      · push_cast
        rw[← Rat.mul_den_eq_num u]
        ring
      · push_cast
        rw[← Rat.mul_den_eq_num v]
        ring
      · push_cast
        rw[← Rat.mul_den_eq_num w]
        ring
    have hF0q:(U:ℚ)^3+6*(U:ℚ)*(V:ℚ)*(W2:ℚ)+(V:ℚ)^3
       -6*(V:ℚ)*(W2:ℚ)^2+(W2:ℚ)^3=0:=by
      have hmul:(u^3+6*u*v*w+v^3-6*v*w^2+w^3) *
          (W:ℚ)^3=0:=by
        rw[hc0]; ring
      have hsub:(U:ℚ)^3+6*(U:ℚ)*(V:ℚ)*(W2:ℚ)+(V:ℚ)^3
         -6*(V:ℚ)*(W2:ℚ)^2+(W2:ℚ)^3 =
          (u^3+6*u*v*w+v^3-6*v*w^2+w^3)*(W:ℚ)^3:=by
        rw[hu,hv,hw]; ring
      rw[hsub,hmul]
    have hF1q:3*(U:ℚ)^2*(V:ℚ)-12*(U:ℚ)*(V:ℚ)*(W2:ℚ)
       +3*(U:ℚ)*(W2:ℚ)^2-2*(V:ℚ)^3
       +3*(V:ℚ)^2*(W2:ℚ)+12*(V:ℚ)*(W2:ℚ)^2
       -4*(W2:ℚ)^3=(W:ℚ)^3:=by
      have hmul:(3*u^2*v-12*u*v*w+3*u*w^2-2*v^3
         +3*v^2*w+12*v*w^2-4*w^3)*(W:ℚ)^3=(W:ℚ)^3:=by
        rw[hc1]; ring
      have hsub:3*(U:ℚ)^2*(V:ℚ)-12*(U:ℚ)*(V:ℚ)*(W2:ℚ)
         +3*(U:ℚ)*(W2:ℚ)^2-2*(V:ℚ)^3
         +3*(V:ℚ)^2*(W2:ℚ)+12*(V:ℚ)*(W2:ℚ)^2
         -4*(W2:ℚ)^3 =
          (3*u^2*v-12*u*v*w+3*u*w^2-2*v^3
           +3*v^2*w+12*v*w^2-4*w^3)*(W:ℚ)^3:=by
        rw[hu,hv,hw]; ring
      rw[hsub,hmul]
    have hF2q:3*(U:ℚ)^2*(W2:ℚ)+3*(U:ℚ)*(V:ℚ)^2
       -6*(U:ℚ)*(W2:ℚ)^2-6*(V:ℚ)^2*(W2:ℚ)
       +3*(V:ℚ)*(W2:ℚ)^2+4*(W2:ℚ)^3=0:=by
      have hmul:(3*u^2*w+3*u*v^2-6*u*w^2-6*v^2*w
         +3*v*w^2+4*w^3)*(W:ℚ)^3=0:=by
        rw[hc2]; ring
      have hsub:3*(U:ℚ)^2*(W2:ℚ)+3*(U:ℚ)*(V:ℚ)^2
         -6*(U:ℚ)*(W2:ℚ)^2-6*(V:ℚ)^2*(W2:ℚ)
         +3*(V:ℚ)*(W2:ℚ)^2+4*(W2:ℚ)^3 =
          (3*u^2*w+3*u*v^2-6*u*w^2-6*v^2*w
           +3*v*w^2+4*w^3)*(W:ℚ)^3:=by
        rw[hu,hv,hw]; ring
      rw[hsub,hmul]
    have hF0:U^3+6*U*V*W2+V^3-6*V*W2^2+W2^3=0:=by
      have hcast:((U^3+6*U*V*W2+V^3-6*V*W2^2+W2^3:ℤ):ℚ) =
          ((0:ℤ):ℚ):=by
        push_cast
        simpa using hF0q
      exact_mod_cast hcast
    have hF1:3*U^2*V-12*U*V*W2+3*U*W2^2-2*V^3
       +3*V^2*W2+12*V*W2^2-4*W2^3=(W:ℤ)^3:=by
      have hcast:((3*U^2*V-12*U*V*W2+3*U*W2^2-2*V^3
         +3*V^2*W2+12*V*W2^2-4*W2^3:ℤ):ℚ) =
          (((W:ℤ)^3:ℤ):ℚ):=by
        push_cast
        simpa using hF1q
      exact_mod_cast hcast
    have hF2:3*U^2*W2+3*U*V^2-6*U*W2^2-6*V^2*W2
       +3*V*W2^2+4*W2^3=0:=by
      have hcast:((3*U^2*W2+3*U*V^2-6*U*W2^2-6*V^2*W2
         +3*V*W2^2+4*W2^3:ℤ):ℚ)=((0:ℤ):ℚ):=by
        push_cast
        simpa using hF2q
      exact_mod_cast hcast
    have hWZ:(W:ℤ)≠0:=by
      have:(0:ℤ)<(W:ℤ):=by exact_mod_cast hWpos
      omega
    exact no_int_system U V W2 (W:ℤ) hWZ hF0 hF1 hF2
  have hcap:=X_pow_sub_C_irreducible_of_prime_pow (p:=3) (n:=2) (K:=ℚ⟮x⟯)
    (by norm_num) (by norm_num) hnotcube
  simpa using hcap
lemma adjoin_add_one_eq {E:Type}[Field E][Algebra ℚ E] (x:E) :
    ℚ⟮x+1⟯=ℚ⟮x⟯:=by
  apply le_antisymm
  · rw[IntermediateField.adjoin_le_iff]
    intro y hy
    rw[Set.mem_singleton_iff] at hy
    rw[hy]
    exact IntermediateField.add_mem ℚ⟮x⟯ (subset_adjoin ℚ {x} (Set.mem_singleton x))
      (IntermediateField.one_mem ℚ⟮x⟯)
  · rw[IntermediateField.adjoin_le_iff]
    intro y hy
    rw[Set.mem_singleton_iff] at hy
    rw[hy]
    have h1:x+1∈(ℚ⟮x+1⟯:Set E) :=
      subset_adjoin ℚ {x+1} (Set.mem_singleton (x+1))
    have hmem:(x+1)-1∈(ℚ⟮x+1⟯:Set E) :=
      IntermediateField.sub_mem ℚ⟮x+1⟯ h1 (IntermediateField.one_mem ℚ⟮x+1⟯)
    rwa[show (x+1)-1=x by ring] at hmem
theorem x3sub1_sub_gen_irreducible :
    ∀ (E:Type)[Field E][Algebra ℚ E] (x:E),minpoly ℚ x=f →
      Irreducible (X^3-1-C (AdjoinSimple.gen ℚ x):ℚ⟮x⟯[X]):=by
  intro E _ _ x hx
  have hpoly:(X^3-1-C (AdjoinSimple.gen ℚ x):ℚ⟮x⟯[X])
     =X^3-C (1+AdjoinSimple.gen ℚ x):=by
    rw[map_add,map_one]
    ring
  rw[hpoly]
  apply irreducible_cube_of_not_cube
  intro b hb
  let _:Algebra ℚ ↥ℚ⟮x⟯:=IntermediateField.algebra' (ℚ⟮x⟯)
  let _:Algebra ℚ ↥ℚ⟮x+1⟯:=IntermediateField.algebra' (ℚ⟮x+1⟯)
  have hint:IsIntegral ℚ x :=
    minpoly.ne_zero_iff.mp (by rw[hx]; exact f_monic.ne_zero)
  have hint1:IsIntegral ℚ (x+1):=hint.add isIntegral_one
  have hshift:minpoly ℚ (x+1)=f.comp (X-C 1):=by
    have h:=minpoly.add_algebraMap (A:=ℚ) x 1
    simpa[hx] using h
  have hcoeff:(f.comp (X-C 1)).coeff 0=-4:=by
    rw[coeff_zero_eq_eval_zero,Polynomial.eval_comp]
    simp[f]
    norm_num
  have hdeg:(f.comp (X-C 1)).natDegree=27:=by
    rw[show f.comp (X-C 1)=(X-C 1)^27+2*(X-C 1)^9-1 by
      unfold f; simp[Polynomial.comp]]
    compute_degree!
  have hnorm:Algebra.norm ℚ (AdjoinSimple.gen ℚ (x+1))=4:=by
    have hp:=Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hint1)
    rw[adjoin.powerBasis_gen hint1,adjoin.powerBasis_dim hint1,minpoly_gen,
      hshift,hcoeff,hdeg] at hp
    norm_num at hp
    exact hp
  let e:=IntermediateField.equivOfEq (adjoin_add_one_eq x)
  have he:e (AdjoinSimple.gen ℚ (x+1))=1+AdjoinSimple.gen ℚ x:=by
    apply Subtype.ext
    simp[e,AdjoinSimple.coe_gen]
    ring
  have hN:Algebra.norm ℚ (1+AdjoinSimple.gen ℚ x)=4:=by
    have h2:Algebra.norm ℚ (e (AdjoinSimple.gen ℚ (x+1)))=4:=by
      rw[Algebra.norm_eq_of_algEquiv e,hnorm]
    rwa[he] at h2
  have h:=congrArg (Algebra.norm ℚ) hb
  rw[map_pow,hN] at h
  exact four_not_cube (Algebra.norm ℚ b) h
theorem f_irreducible:Irreducible f:=by
  have h:Irreducible (g.comp (X^9)):=by
    refine Polynomial.irreducible_comp (K:=ℚ) (f:=g) (g:=(X^9:ℚ[X]))
      g_monic (monic_X_pow 9) g_irreducible ?_
    intro E _ _ x hx
    simpa only[Polynomial.map_pow,map_X] using x9_sub_gen_irreducible E x hx
  rwa[← f_eq_comp] at h
theorem fb_irreducible:Irreducible fb:=by
  have h:Irreducible (f.comp (X^3-1)):=by
    refine Polynomial.irreducible_comp (K:=ℚ) (f:=f) (g:=(X^3-1:ℚ[X]))
      f_monic (monic_X_pow_sub_C (1:ℚ) (n:=3) (by norm_num)) f_irreducible ?_
    intro E _ _ x hx
    simpa only[Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,map_X] using
      x3sub1_sub_gen_irreducible E x hx
  rwa[← fb_eq_comp] at h
lemma fb_monic:fb.Monic:=by
  have hne:(X^3-C (1:ℚ)).natDegree≠0:=by
    have h:(X^3-C (1:ℚ):ℚ[X]).natDegree=3:=by compute_degree!
    rw[h]
    norm_num
  have h:=f_monic.comp (monic_X_pow_sub_C (1:ℚ) (n:=3) (by norm_num)) hne
  rw[fb_eq_comp]
  simpa using h
lemma g_natDegree:g.natDegree=3:=by
  unfold g
  compute_degree!
lemma f_natDegree:f.natDegree=27:=by
  unfold f
  compute_degree!
lemma fb_natDegree:fb.natDegree=81:=by
  unfold fb
  compute_degree!
end Mo214693Skel
