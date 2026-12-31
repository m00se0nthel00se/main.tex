-- fact_jk_quasi_finite: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_jk_quasi_finite_a43b2799) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff

/-- Javanpeykar–Kucharczyk: Borel hyperbolicity pulls back along a quasi-finite
morphism, in the smooth quasiprojective setting of `IsBorelHyperbolic`. -/
theorem IsBorelHyperbolic.of_quasiFiniteMap
    {E F Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y]
    [ConnectedSpace Y]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Z]
    [ConnectedSpace Z]
    {S : SmoothQuasiProjectiveStructure E Y} {T : SmoothQuasiProjectiveStructure F Z}
    {f : Y → Z}
    (hf : IsQuasiFiniteMap (ComplexAlgebraicModel.ofQuasiProjective S)
      (ComplexAlgebraicModel.ofQuasiProjective T) f)
    (hZ : IsBorelHyperbolic T) : IsBorelHyperbolic S := by
  sorry