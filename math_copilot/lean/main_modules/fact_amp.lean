-- fact_amp: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_amp_236d3b4c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson CategoryTheory TauCeti Manifold
open scoped Manifold

/-- Triangulating a projective compactification and its boundary gives a model of
its open part as the complement of a subcomplex in a finite realization. -/
theorem SmoothQuasiProjectiveStructure.exists_triangulatedComplement
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ X] [ConnectedSpace X]
    (QX : SmoothQuasiProjectiveStructure E X) :
    ∃ (V : Type) (K : AbstractSimplicialComplex V) (_ : Finite (TauCeti.SetLike.Face K))
      (P : PreAbstractSimplicialComplex V),
      Nonempty (X ≃ₜ {y : K.Realization | y.1.support ∉ P}) := by
  sorry

/-- The finite CW type used to define the ordinary Euler characteristic. -/
theorem SmoothQuasiProjectiveStructure.finiteCWType
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ X] [ConnectedSpace X]
    (QX : SmoothQuasiProjectiveStructure E X) : TauCeti.FiniteCWType X := by
  obtain ⟨V, K, hK, P, ⟨e⟩⟩ := QX.exists_triangulatedComplement
  letI := hK
  letI := AbstractSimplicialComplex.instFiniteCWTypeComplement K P
  exact e.finiteCWType

/-- A finite surjection onto a torsion-free finite-index moduli cover is an
isomorphism if the two ordinary Euler characteristics agree. -/
theorem finite_moduli_cover_map_isIso_of_eulerChar_eq
    {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ X] [ConnectedSpace X]
    (QX : SmoothQuasiProjectiveStructure E X) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := teichmullerSubgroupChartedSpace H
    letI := teichmullerSubgroupIsManifold H
    letI := teichmullerSubgroupConnectedSpace H
    ∀ (QY : SmoothQuasiProjectiveStructure (TeichmullerComplexModel g)
        (teichmullerSubgroupQuotient H))
      (f : X → teichmullerSubgroupQuotient H)
      (hf : IsFiniteMap (ComplexAlgebraicModel.ofQuasiProjective QX)
        (ComplexAlgebraicModel.ofQuasiProjective QY) f),
      Function.Surjective f →
      @TauCeti.eulerChar X _ (SmoothQuasiProjectiveStructure.finiteCWType QX) =
        @TauCeti.eulerChar (teichmullerSubgroupQuotient H) _
          (SmoothQuasiProjectiveStructure.finiteCWType QY) →
      CategoryTheory.IsIso (IsAlgebraicMap.schemeLift (IsFiniteMap.isAlgebraicMap hf)).hom := by
  sorry