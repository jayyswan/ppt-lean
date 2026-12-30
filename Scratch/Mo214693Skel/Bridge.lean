import Mo214693Skel.Local
namespace Mo214693Skel
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField
noncomputable def Tloc:IntermediateField ℚ K3:=IntermediateField.adjoin ℚ (TrinomialRoots K3)
theorem transfer (h:IsAlgClosed (IntermediateField.adjoin ℚ trinomialRoots)) :
    ∃ z:K3,z∈Tloc∧Polynomial.aeval z fb=0:=by
  let L:IntermediateField ℚ ℂ:=IntermediateField.adjoin ℚ trinomialRoots
  let fbL:L[X]:=fb.map (algebraMap ℚ L)
  have hnat:fbL.natDegree=81:=by
    rw[show fbL.natDegree=fb.natDegree by
      exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective fb]
    rw[fb_natDegree]
  have hfbLne:fbL≠0:=by
    intro h0
    have:=congrArg Polynomial.natDegree h0
    simp[hnat] at this
  have hdeg:fbL.degree≠0:=by
    rw[Polynomial.degree_eq_natDegree hfbLne,hnat]
    norm_num
  haveI:IsAlgClosed L:=h
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root fbL hdeg
  have hxfbL:Polynomial.aeval x fbL=0:=by
    simpa[Polynomial.aeval_def,Polynomial.IsRoot.def] using hx
  have hgen:∀ y∈trinomialRoots,IsAlgebraic ℚ y:=by
    rintro y ⟨A,B,C,n,m,hm,hpne,hy⟩
    exact ⟨_,hpne,hy⟩
  haveI:Algebra.IsAlgebraic ℚ L :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F:=ℚ) (E:=ℂ)
      (S:=trinomialRoots)).mpr hgen
  let ι:L →ₐ[ℚ] K3:=IsAlgClosed.lift
  have hxfb:Polynomial.aeval x fb=0:=by
    rw[← Polynomial.aeval_map_algebraMap L x fb]
    exact hxfbL
  refine ⟨ι x,?_,?_⟩
  · have hmem:∀ (y:ℂ) (hy:y∈L),ι ⟨y,hy⟩∈Tloc:=by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hyS =>
        have hyS':y∈trinomialRoots:=hyS
        obtain ⟨A,B,C,n,m,hm,hpne,hyroot⟩:=hyS
        let p:ℚ[X] :=
          Polynomial.C A*Polynomial.X^n+Polynomial.C B*Polynomial.X^m+Polynomial.C C
        have hyLroot :
            Polynomial.aeval
              (⟨y,IntermediateField.subset_adjoin ℚ trinomialRoots hyS'⟩:L) p=0:=by
          refine (Polynomial.aeval_algebraMap_eq_zero_iff_of_injective
            (algebraMap L ℂ).injective).mp ?_
          simpa[p] using hyroot
        refine IntermediateField.subset_adjoin ℚ (TrinomialRoots K3) ⟨A,B,C,n,m,hm,hpne,?_⟩
        rw[Polynomial.aeval_algHom_apply ι]
        exact (congrArg ι hyLroot).trans (map_zero ι)
      | algebraMap q =>
        have hq:ι ⟨algebraMap ℚ ℂ q,L.algebraMap_mem q⟩=algebraMap ℚ K3 q:=by
          exact ι.commutes q
        rw[hq]
        exact Tloc.algebraMap_mem q
      | add a b ha hb iha ihb =>
        change ι ((⟨a,ha⟩:L)+⟨b,hb⟩)∈Tloc
        rw[map_add]
        exact Tloc.add_mem iha ihb
      | inv a ha iha =>
        change ι (⟨a,ha⟩:L)⁻¹∈Tloc
        rw[map_inv₀]
        exact Tloc.inv_mem iha
      | mul a b ha hb iha ihb =>
        change ι ((⟨a,ha⟩:L)*⟨b,hb⟩)∈Tloc
        rw[map_mul]
        exact Tloc.mul_mem iha ihb
    exact hmem x x.2
  · rw[Polynomial.aeval_algHom_apply ι]
    exact (congrArg ι hxfb).trans (map_zero ι)
theorem normal_Tloc:Normal ℚ Tloc:=by
  have hgenInt:∀ y∈TrinomialRoots K3,IsIntegral ℚ y:=by
    rintro y ⟨A,B,C,n,m,hm,hpne,hy⟩
    exact (isAlgebraic_iff_isIntegral.mp ⟨_,hpne,hy⟩)
  have hgenSplit:∀ y∈TrinomialRoots K3,
      IsIntegral ℚ y∧((minpoly ℚ y).map (algebraMap ℚ Tloc)).Splits:=by
    rintro y ⟨A,B,C,n,m,hm,hpne,hyroot⟩
    let p:ℚ[X]:=Polynomial.C A*Polynomial.X^n+Polynomial.C B*Polynomial.X^m+Polynomial.C C
    have hyroot':Polynomial.aeval y p=0:=by simpa[p] using hyroot
    have hyalg:IsAlgebraic ℚ y:=⟨p,hpne,hyroot'⟩
    have hpK:(p.map (algebraMap ℚ K3)).Splits:=IsAlgClosed.splits (p.map (algebraMap ℚ K3))
    have hpT:(p.map (algebraMap ℚ Tloc)).Splits:=by
      refine IntermediateField.splits_of_splits (K:=ℚ) (L:=K3) (F:=Tloc) (p:=p) hpK ?_
      intro z hz
      have hzp:Polynomial.aeval z p=0:=Polynomial.aeval_eq_zero_of_mem_rootSet hz
      exact IntermediateField.subset_adjoin ℚ (TrinomialRoots K3)
        ⟨A,B,C,n,m,hm,hpne,by simpa[p] using hzp⟩
    refine ⟨isAlgebraic_iff_isIntegral.mp hyalg,?_⟩
    have hdvd:minpoly ℚ y∣p:=minpoly.dvd ℚ y hyroot'
    have hdvdT:(minpoly ℚ y).map (algebraMap ℚ Tloc)∣p.map (algebraMap ℚ Tloc) :=
      Polynomial.map_dvd _ hdvd
    have hpTne:p.map (algebraMap ℚ Tloc)≠0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ Tloc).injective).mpr hpne
    exact Polynomial.Splits.of_dvd hpT hpTne hdvdT
  have hMemSplit:∀ x∈TrinomialRoots K3,
      IsIntegral ℚ x∧((minpoly ℚ x).map (algebraMap ℚ Tloc)).Splits:=hgenSplit
  refine { toIsAlgebraic:=?_,splits':=?_ }
  · apply (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F:=ℚ) (E:=K3)
      (S:=TrinomialRoots K3)).mpr
    intro y hy
    exact (isAlgebraic_iff_isIntegral.mpr (hgenInt y hy))
  · intro x
    have hx:=IntermediateField.splits_of_mem_adjoin (F:=ℚ) (K:=K3) (L:=Tloc) hMemSplit x.2
    have hEq:minpoly ℚ x=minpoly ℚ (x:K3):=IntermediateField.minpoly_eq x
    rw[hEq]
    exact hx
theorem mem_of_root_minpoly {z w:K3} (hz:z∈Tloc)
    (hw:Polynomial.aeval w (minpoly ℚ z)=0):w∈Tloc:=by
  let f:ℚ[X]:=minpoly ℚ z
  let zT:Tloc:=⟨z,hz⟩
  have hzint:IsIntegral ℚ z:=by
    exact (normal_Tloc.isIntegral zT).map Tloc.val
  have hf:f≠0:=minpoly.ne_zero hzint
  have hsplit:(f.map (algebraMap ℚ Tloc)).Splits:=by
    have h:=normal_Tloc.splits zT
    have hEq:minpoly ℚ zT=minpoly ℚ (zT:K3):=IntermediateField.minpoly_eq zT
    rw[hEq] at h
    simpa[zT,f] using h
  have hwroot:w∈f.rootSet K3:=by
    rw[Polynomial.mem_rootSet_of_ne hf]
    exact hw
  have himage:=Polynomial.Splits.image_rootSet_algebraMap (R:=ℚ) (A:=Tloc) (B:=K3)
    (f:=f) hsplit
  rw[← himage] at hwroot
  obtain ⟨y,hyroot,hyw⟩:=hwroot
  have hy:(y:K3)∈Tloc:=y.2
  simpa[← hyw] using hy
theorem roots_mem_Tloc {z w:K3} (hz:z∈Tloc) (hfz:Polynomial.aeval z fb=0)
    (hfw:Polynomial.aeval w fb=0):w∈Tloc:=by
  have hmin:minpoly ℚ z=fb :=
    (minpoly.eq_of_irreducible_of_monic fb_irreducible hfz fb_monic).symm
  exact mem_of_root_minpoly hz (by rw[hmin]; exact hfw)
end Mo214693Skel
