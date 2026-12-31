-- lemma_highrank: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_highrank_d29104c6) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory TauCeti

open scoped Manifold ContDiff

/-- Nonzero direct local cohomology forces a smooth homotopy equivalence to
attain at least the cohomological degree as real differential rank. -/
theorem exists_finrank_mfderiv_ge_of_local_cohomology_nonzero
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    [T2Space X] [T2Space Y] [ParacompactSpace X] [ParacompactSpace Y]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {Ytilde : TopCat.{0}} [SimplyConnectedSpace Ytilde]
    {G : Type} [Group G] [MulAction G Ytilde]
    {p : Ytilde ⟶ TopCat.of Y} (hG : IsQuotientCoveringMap p.hom G) (V : Rep ℝ G)
    (f : ContinuousMap.HomotopyEquiv X Y)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f.toFun)
    {d : ℕ} (hd : 1 ≤ d)
    (hcoh : Nontrivial ↥(LocalCoefficientSystem.cohomology (hG.associatedLocalSystem ℝ V) d)) :
    ∃ x : X, d ≤ Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f.toFun x).toLinearMap) := by
  classical
  by_contra h
  have hr (x : X) : Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f.toFun x).toLinearMap) < d :=
    Nat.lt_of_not_ge (fun hx => h ⟨x, hx⟩)
  let L := hG.associatedLocalSystem ℝ V
  let P := localDeRhamPullback f.toFun hf L
  have hp : P.f d = 0 := by
    have hpre : localFormPullbackPresheaf f.toFun hf L d = 0 := by
      apply NatTrans.ext
      funext U
      change localFormPullbackOn f.toFun hf L d (Opposite.unop U) = 0
      let W := Opposite.unop U
      let S := (TopologicalSpace.Opens.map (TopCat.ofHom f.toFun)).obj W
      let g : S → W := fun x => ⟨f.toFun x, x.2⟩
      have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g := localFormPullbackOn_smooth f.toFun hf W
      have hgRank (x : S) : Module.finrank ℝ
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x).toLinearMap.range < d := by
        let i : W → Y := Subtype.val
        let j : S → X := Subtype.val
        have hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := contMDiff_subtype_val
        have hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j := contMDiff_subtype_val
        let y := g x
        let invI : Y → W := fun z => if hz : z ∈ W then ⟨z, hz⟩ else y
        have heq : i ∘ invI =ᶠ[nhds (i y)] id := by
          filter_upwards [W.isOpen.mem_nhds y.2] with z hz
          change z ∈ W at hz
          simp [i, invI, hz]
        have hinv : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ invI (i y) :=
          (ContMDiffAt.subtypeVal_comp_iff W invI (i y)).mp
            (contMDiff_id.contMDiffAt.congr_of_eventuallyEq heq)
        have hleft : invI ∘ i = id := by
          funext z
          simp [invI, i, z.2]
        have hchain := mfderiv_comp y (hinv.mdifferentiableAt (by simp))
          (hi.mdifferentiable (by simp) y)
        rw [hleft, mfderiv_id] at hchain
        let I := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i y
        have hI : Function.Injective I := by
          intro v w hvw
          have h' (u : F) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) invI (i y) (I u) = u :=
            (congrArg (fun l : F →L[ℝ] F => l u) hchain).symm
          rw [← h' v, ← h' w, hvw]
        let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x
        let A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f.toFun (j x)
        let J := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j x
        have hc : I.comp D = A.comp J := by
          have h₁ := mfderiv_comp x (hi.mdifferentiable (by simp) (g x))
            (hg.mdifferentiable (by simp) x)
          have h₂ := mfderiv_comp x (hf.mdifferentiable (by simp) (j x))
            (hj.mdifferentiable (by simp) x)
          exact h₁.symm.trans h₂
        let embedding : D.toLinearMap.range →ₗ[ℝ] A.toLinearMap.range :=
          (I.toLinearMap.comp D.toLinearMap.range.subtype).codRestrict _ (by
            rintro ⟨_, w, rfl⟩
            exact ⟨J w, (congrArg (fun l : E →L[ℝ] F => l w) hc).symm⟩)
        exact (LinearMap.finrank_le_finrank_of_injective
          (f := embedding) (fun _ _ he => Subtype.ext (hI (congrArg Subtype.val he)))).trans_lt (hr x.1)
      have hscalar : (SmoothForm.mpullback (k := d) g hg :
          SmoothForm 𝓘(ℝ, F) W ℝ d →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) S ℝ d) = 0 := by
        ext form x v
        let D := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x).toLinearMap
        let b : Fin d → D.range := fun i => ⟨D (v i), ⟨v i, rfl⟩⟩
        have hdep : ¬LinearIndependent ℝ (D ∘ v) := by
          intro hi
          have hb : LinearIndependent ℝ b := hi.of_comp D.range.subtype
          exact (not_le_of_gt (hgRank x)) (by simpa using hb.fintype_card_le_finrank)
        change (form.val (g x)).toAlternatingMap (D ∘ v) = 0
        exact (form.val (g x)).toAlternatingMap.map_linearDependent _ hdep
      apply ModuleCat.hom_ext
      change TensorProduct.map (SmoothForm.mpullback (F := ℝ) (k := d) g hg)
        (flatSectionsPullback f.toFun L S W fun x => x.2) = 0
      rw [hscalar, TensorProduct.map_zero_left]
    have hsh : localFormPullbackSheaf f.toFun hf L d = 0 := by
      unfold localFormPullbackSheaf
      dsimp only
      rw [hpre]
      apply ((sheafificationAdjunction (Opens.grothendieckTopology Y)
        (ModuleCat.{0} ℝ)).homEquiv _ _).injective
      rw [Equiv.apply_symm_apply]
      erw [Adjunction.homEquiv_apply]
      erw [Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
    change (localFormPullbackSheaf f.toFun hf L d).hom.app
      (Opposite.op (⊤ : TopologicalSpace.Opens Y)) = 0
    rw [hsh]
    rfl
  trace "after hp"
  have hP : HomologicalComplex.homologyMap P d = 0 := by
    apply (cancel_epi ((localDeRhamComplex (E := F) L).homologyπ d)).mp
    rw [HomologicalComplex.homologyπ_naturality]
    have hz : HomologicalComplex.cyclesMap P d = 0 := by
      apply (cancel_mono ((localDeRhamComplex (E := E)
        ((LocalCoefficientSystem.pullback f.toFun).obj L)).iCycles d)).mp
      simp [HomologicalComplex.cyclesMap_i, hp]
    simp [hz]
  trace "after homologyMap"
  obtain ⟨e, he⟩ := localDeRham_comparison
  trace "after comparison"
  have hnat := he f.toFun hf L d
  trace "after naturality"
  change HomologicalComplex.homologyMap P d ≫ _ = _ ≫
    LocalCoefficientSystem.cohomologyPullback (TopCat.ofHom f.toFun) L d at hnat
  trace "after change"
  simp only [hP, Limits.zero_comp] at hnat
  trace "after simp"
  let H := LocalCoefficientSystem.cohomologyPullback (TopCat.ofHom f.toFun) L d
  have hz : H = 0 := by
    apply (cancel_epi (e F Y L d).hom).mp
    rw [Limits.comp_zero]
    exact hnat.symm
  trace "after cancel"
  letI : IsIso H := local_system_cohomology_pullback_isIso_of_homotopyEquiv
    (X := TopCat.of X) (Y := TopCat.of Y) L f d
  trace "after iso"
  have hzero : Limits.IsZero (L.cohomology d) := Limits.IsZero.of_mono_eq_zero H hz
  trace "after zero"
  letI : Subsingleton ↥(L.cohomology d) := ModuleCat.subsingleton_of_isZero hzero
  trace "after subsingleton"
  exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton ↥(L.cohomology d)))
    (show Nontrivial ↥(L.cohomology d) from hcoh)