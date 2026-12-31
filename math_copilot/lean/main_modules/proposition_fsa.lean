-- proposition_fsa: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_fsa_abf08ebe) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson Topology AlgebraicGeometry
open scoped Manifold

attribute [local instance] hrTeichProper hrTeichContinuous hrTeichFree hrTeichLocallyCompact

open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace

/-- In the holomorphic presentation of the standing HR data (after conjugating
 the source when necessary), the descent is induced by a finite surjective
 morphism of the given algebraic models. The proper–locally-quasi-finite
 finiteness criterion is `AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`;
 scheme surjectivity can be checked on closed points using
 `AlgebraicGeometry.Scheme.Hom.isConstructible_image` and
 `Topology.IsConstructible.subset_iff_inter_closedPoints_subset`. -/
theorem hrPluriharmonicDescent_finite_surjective {g : ℕ} [hg : Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [H.FiniteIndex]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S) (hMax : C.IsMaximal (hrBasedRepresentation H x))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (hu : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g)
      (⇑(hrPluriharmonicDescent H S x).map)) :
    letI := @teichmullerSubgroupChartedSpace g hg
    letI := @teichmullerSubgroupIsManifold g hg
    letI := @teichmullerSubgroupConnectedSpace g hg
    ∃ ha : IsAlgebraicMap (.ofQuasiProjective S)
        (.ofQuasiProjective (moduliQuasiProjectiveStructure H))
        (⇑(hrPluriharmonicDescent H S x).map),
      IsFinite ha.schemeLift.hom ∧ Surjective ha.schemeLift.hom := by
  have iotaEmbedding {F M : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      [FiniteDimensional ℂ F] [TopologicalSpace M] [ChartedSpace F M]
      [IsManifold 𝓘(ℂ, F) ⊤ M] [ConnectedSpace M] {T : SmoothQuasiProjectiveStructure F M}
      (D : QPCompactification T) :
      IsEmbedding (fun z : M ↦ (show T.X_alg.Analytification ℂ from T.iota z)) := by
    let P := D.diskProjectiveTarget
    letI : LocallyOfFiniteType (D.Xbar_alg ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType D.denseCompactification.obj.p)
    letI : LocallyOfFiniteType (P.V ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (D.Xbar_alg ↘ Spec (.of ℂ)))
    obtain ⟨e, he⟩ := disk_analytification_projective_points P
    let e' : (analytifyScheme D.Xbar_alg : Type) ≃ₜ D.analyticSpace := e
    have he' (z : analytifyScheme D.Xbar_alg) :
        (D.kappa.symm (e' z)).point = (analytifySchemeι D.Xbar_alg).base z := he z
    let k := (isAnalyticSpaceAnalytification_analytifyScheme D.Xbar_alg).topHomeomorph
    let h := k.val.symm.trans e'
    have hh (q : D.Xbar_alg.Analytification ℂ) : h q = D.kappa q := by
      have hpoint : (D.kappa.symm (h q)).point = q.toScheme :=
        (he' (k.val.symm q)).trans ((k.property (k.val.symm q)).trans
          (congrArg Scheme.Analytification.toScheme (k.val.apply_symm_apply q)))
      have hq : (show D.Xbar_alg.Analytification ℂ from D.kappa.symm (h q)) = q :=
        Scheme.Analytification.toScheme_injective hpoint
      calc
        h q = D.kappa (D.kappa.symm (h q)) := (D.kappa.apply_symm_apply _).symm
        _ = D.kappa q := congrArg D.kappa hq
    let i : M → T.X_alg.Analytification ℂ := fun z ↦ T.iota z
    let j := D.j.analytificationMap (K := ℂ)
    have hcomp : (h ∘ j) ∘ i =
        fun x ↦ D.kappa (qpCompactificationInteriorPoint D.denseCompactification (T.iota x)) :=
      funext fun x ↦ hh (j (i x))
    have hEmb : IsEmbedding ((h ∘ j) ∘ i) := by
      rw [hcomp]
      exact D.interior_embedding
    have hj : IsEmbedding j := (D.j.isOpenEmbedding_analytificationMap (K := ℂ)).isEmbedding
    exact (IsEmbedding.of_comp_iff (h.isEmbedding.comp hj)).mp hEmb
  letI := @teichmullerSubgroupChartedSpace g hg
  letI := @teichmullerSubgroupIsManifold g hg
  letI := @teichmullerSubgroupConnectedSpace g hg
  let Q := moduliQuasiProjectiveStructure H
  let f : GrowthQuotient H X → teichmullerSubgroupQuotient H :=
    (hrPluriharmonicDescent H S x).map
  have ha : IsAlgebraicMap (.ofQuasiProjective S) (.ofQuasiProjective Q) f :=
    hrPluriharmonicDescent_isAlgebraicMap H S x hu
  have hp : IsProperMap f := hrPluriharmonicDescent_isProperMap H S x C hMax
  obtain ⟨CQ, -, -⟩ := Q.exists_smooth_snc_compactification
  let eS : GrowthQuotient H X ≃ₜ S.X_alg.Analytification ℂ :=
    Equiv.toHomeomorphOfIsInducing S.iota (iotaEmbedding C).isInducing
  let eQ : teichmullerSubgroupQuotient H ≃ₜ Q.X_alg.Analytification ℂ :=
    Equiv.toHomeomorphOfIsInducing Q.iota (iotaEmbedding CQ).isInducing
  have hmap : ha.schemeLift.hom.analytificationMap (K := ℂ) = eQ ∘ f ∘ eS.symm := by
    funext z
    obtain ⟨w, rfl⟩ := eS.surjective z
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact ha.schemeLift.onPoints w
  have hpan : IsProperMap (ha.schemeLift.hom.analytificationMap (K := ℂ)) := by
    rw [hmap]
    exact eQ.isProperMap.comp (hp.comp eS.symm.isProperMap)
  letI : IsQuasiProjective ((ComplexAlgebraicModel.ofQuasiProjective S).scheme ↘ Spec (.of ℂ)) :=
    S.quasiProjective
  letI : IsQuasiProjective ((ComplexAlgebraicModel.ofQuasiProjective Q).scheme ↘ Spec (.of ℂ)) :=
    Q.quasiProjective
  letI : IsProper ha.schemeLift.hom := ha.isProper_of_analytification hpan
  refine ⟨ha, isFinite_of_analytificationMap _ hpan ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := eQ.surjective y
    have hfin : (f ⁻¹' {z}).Finite := hrPluriharmonicDescent_finite_fibers H S x C hMax z
    rw [hmap]
    refine (hfin.preimage eS.symm.injective.injOn).subset ?_
    intro w hw
    exact eQ.injective hw
  · have hf : Function.Surjective f := hrPluriharmonicDescent_surjective H S x C hMax hDim
    have hsurj : Function.Surjective (ha.schemeLift.hom.analytificationMap (K := ℂ)) := by
      rw [hmap]
      exact eQ.surjective.comp (hf.comp eS.symm.surjective)
    have hrange : IsClosed (Set.range ha.schemeLift.hom) :=
      ha.schemeLift.hom.isClosedMap.isClosed_range
    let B := ComplexAlgebraicModel.ofQuasiProjective Q
    have hclosed : closedPoints B.scheme ⊆ Set.range ha.schemeLift.hom := by
      rw [← Scheme.Analytification.range_toScheme (K := ℂ) (X := B.scheme)]
      rintro _ ⟨q, rfl⟩
      obtain ⟨p, hpq⟩ := hsurj q
      exact ⟨p.toScheme, (Scheme.Analytification.toScheme_analytificationMap
        ha.schemeLift.hom p).symm.trans (congrArg Scheme.Analytification.toScheme hpq)⟩
    letI : JacobsonSpace B.scheme := LocallyOfFiniteType.jacobsonSpace (B.scheme ↘ Spec (.of ℂ))
    have hall := closure_minimal hclosed hrange
    rw [closure_closedPoints] at hall
    exact ⟨fun y ↦ hall (Set.mem_univ y)⟩