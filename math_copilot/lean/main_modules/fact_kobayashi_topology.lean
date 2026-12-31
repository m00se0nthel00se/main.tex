-- fact_kobayashi_topology: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kobayashi_topology_e5021ed4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold
open Filter

/-- Barth's theorem: on a Kobayashi hyperbolic complex manifold, the Kobayashi
balls of positive radius form a neighborhood basis for the manifold topology. -/
theorem kobayashiManifoldDist_nhds_hasBasis
    (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    (h : Complex.IsKobayashiHyperbolic E M) (x : M) :
    (nhds x).HasBasis (fun r : ENNReal => 0 < r)
      (fun r => {y : M | Complex.kobayashiManifoldDist E M x y < r}) := by
  sorry