-- fact_analytic_dimension_basic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_analytic_dimension_basic_6fd595dc) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open PaperLib.Geometry.Complex.Analytic Set

/-- Every global component is a nonempty analytic subset of the ambient manifold. -/
theorem analyticComponent_analytic_nonempty
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A C : Set M} (hA : IsMComplexAnalyticSet E A)
    (hC : C ∈ (analyticDimensionData e hA).comp) :
    IsMComplexAnalyticSet E C ∧ C.Nonempty := by sorry

/-- An analytic subset is the union of its global components. -/
theorem sUnion_analyticComponents
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A : Set M} (hA : IsMComplexAnalyticSet E A) :
    ⋃₀ (analyticDimensionData e hA).comp = A := by sorry

/-- The global components are locally finite in the ambient manifold. For compact `A`,
restrict the family to the subtype `A` and use `LocallyFinite.finite_of_compact`. -/
theorem analyticComponents_locallyFinite
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A : Set M} (hA : IsMComplexAnalyticSet E A) :
    LocallyFinite (fun C : (analyticDimensionData e hA).comp => (C : Set M)) := by sorry

/-- The dimension of a nonempty analytic subset is the maximum of the component dimensions. -/
theorem analyticDimension_isGreatest_componentDimensions
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A : Set M} (hA : IsMComplexAnalyticSet E A) (hne : A.Nonempty) :
    IsGreatest (Set.range fun C : (analyticDimensionData e hA).comp =>
      (analyticDimensionData e (analyticComponent_analytic_nonempty e hA C.property).1).dim)
      (analyticDimensionData e hA).dim := by sorry

/-- The empty analytic subset has no components and has dimension zero. -/
theorem analyticDimensionData_empty
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (hA : IsMComplexAnalyticSet E (∅ : Set M)) :
    (analyticDimensionData e hA).comp = ∅ ∧ (analyticDimensionData e hA).dim = 0 := by sorry

/-- Analytic dimension is bounded by the ambient complex dimension. -/
theorem analyticDimension_le_finrank
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A : Set M} (hA : IsMComplexAnalyticSet E A) :
    (analyticDimensionData e hA).dim ≤ Module.finrank ℂ E := by sorry

/-- A nonempty complex manifold has the complex dimension of its model space. -/
theorem analyticDimension_univ
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [Nonempty M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) :
    (analyticDimensionData e (isMComplexAnalyticSet_univ (E := E) (M := M))).dim =
      Module.finrank ℂ E := by sorry

/-- The whole empty complex manifold has dimension zero. -/
theorem analyticDimension_univ_of_isEmpty
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsEmpty M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) :
    (analyticDimensionData e (isMComplexAnalyticSet_univ (E := E) (M := M))).dim = 0 := by sorry

/-- Analytic dimension is monotone under inclusion, including for the empty subset. -/
theorem analyticDimension_mono
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A B : Set M} (hA : IsMComplexAnalyticSet E A) (hB : IsMComplexAnalyticSet E B)
    (hAB : A ⊆ B) :
    (analyticDimensionData e hA).dim ≤ (analyticDimensionData e hB).dim := by sorry

/-- A nonempty analytic subset has dimension zero exactly when it is discrete. -/
theorem analyticDimension_eq_zero_iff_discrete
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    {A : Set M} (hA : IsMComplexAnalyticSet E A) (hne : A.Nonempty) :
    (analyticDimensionData e hA).dim = 0 ↔ DiscreteTopology A := by sorry