-- fact_brunebarbe_independence: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_brunebarbe_independence_a9fb98f3) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff

universe v

/-- Maximality for one projective compactification implies maximality for any
other projective compactification of the same smooth quasiprojective variety. -/
theorem QPCompactification.isMaximal_independent
    {E X : Type} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Group G] [TopologicalSpace X]
    [ChartedSpace E X]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [ConnectedSpace X]
    {S : SmoothQuasiProjectiveStructure E X}
    (C₀ C₁ : QPCompactification S)
    {x₀ : X}
    (ρ : FundamentalGroup X x₀ →* G) (h : C₀.IsMaximal ρ) : C₁.IsMaximal ρ := by
  sorry