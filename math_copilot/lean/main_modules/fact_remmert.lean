-- fact_remmert: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_remmert_0456f802) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open PaperLib.Geometry.Complex.Analytic

/-- Remmert's proper mapping theorem for complex manifolds. -/
theorem proper_holomorphic_range_isAnalytic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace F N]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [IsManifold (modelWithCornersSelf ℂ F) ⊤ N]
    {f : M → N} (hf : MDifferentiable (modelWithCornersSelf ℂ E)
      (modelWithCornersSelf ℂ F) f) (hp : IsProperMap f) :
    IsMComplexAnalyticSet F (Set.range f) := by sorry

/-- The image of a proper holomorphic map with finite fibers has the same analytic
 dimension as the whole source. The empty set has dimension zero in this convention. -/
theorem proper_holomorphic_range_dimension_of_finite_fibers
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace F N]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [IsManifold (modelWithCornersSelf ℂ F) ⊤ N]
    {f : M → N} (hf : MDifferentiable (modelWithCornersSelf ℂ E)
      (modelWithCornersSelf ℂ F) f) (hp : IsProperMap f)
    (hfinite : ∀ y : N, (f ⁻¹' ({y} : Set N)).Finite)
    {m n : ℕ} (e : E ≃L[ℂ] (Fin m → ℂ)) (e' : F ≃L[ℂ] (Fin n → ℂ)) :
    (analyticDimensionData e' (proper_holomorphic_range_isAnalytic hf hp)).dim =
      (analyticDimensionData e (isMComplexAnalyticSet_univ (E := E) (M := M))).dim := by sorry