-- def_analytic_dimension: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_analytic_dimension_442c03fd) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open PaperLib.Geometry.Complex.Analytic

/-- Membership in the `d`-dimensional regular locus in the chosen model coordinates. -/
def IsAnalyticRegularAtOfDim {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    (s : Set M) (x : M) (d : ℕ) {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) : Prop :=
  x ∈ complexAnalyticRegLocus e d s Set.univ

/-- The locus where the analytic set is locally an embedded complex submanifold. -/
def analyticRegularLocus {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] (s : Set M)
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) : Set M :=
  ⋃ d : ℕ, complexAnalyticRegLocus e d s Set.univ

/-- The regular locus of an analytic set does not depend on the model equivalence. -/
theorem analyticRegularLocus_eq_of_equiv {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] {s : Set M}
    (_hs : IsMComplexAnalyticSet E s) {n n' : ℕ}
    (e : E ≃L[ℂ] (Fin n → ℂ)) (e' : E ≃L[ℂ] (Fin n' → ℂ)) :
    analyticRegularLocus s e = analyticRegularLocus s e' := sorry

/-- Dimension and global irreducible components, specified in terms of the regular locus. -/
structure AnalyticDimensionData {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] (s : Set M)
    (_hs : IsMComplexAnalyticSet E s) {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) where
  dim : ℕ
  comp : Set (Set M)
  dim_spec : s.Nonempty → IsGreatest {d | (complexAnalyticRegLocus e d s Set.univ).Nonempty} dim
  dim_empty : s = ∅ → dim = 0
  comp_spec : comp = {C | ∃ x ∈ analyticRegularLocus s e,
    C = closure (connectedComponentIn (analyticRegularLocus s e) x)}

/-- Construct the complex dimension and global irreducible components of an analytic subset. -/
noncomputable def analyticDimensionData {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] {s : Set M}
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (hs : IsMComplexAnalyticSet E s) : AnalyticDimensionData s hs e := sorry