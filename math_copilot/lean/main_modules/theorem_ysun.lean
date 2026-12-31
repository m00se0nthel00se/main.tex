-- theorem_ysun: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_ysun_a5483242) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold

/-- Sun's stratum theorem: a nonconstant harmonic map from a connected
Riemannian domain into the WP completion stays in any stratum it meets. -/
theorem wp_harmonic_range_subset_stratum {g m : ℕ} [Fact (2 ≤ g)]
    {M : Type*} [EMetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (u : M → UniformSpace.Completion (WeilPetersson.TeichmullerSpace g))
    (hu : letI := wpCompletion_isCATZeroSpace g
          IsKSHarmonicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Set.univ u)
    (h_nonconstant : ∃ x y : M, u x ≠ u y)
    (σ : Multicurve g) (h_meets : (Set.range u ∩ wpStratum σ).Nonempty) :
    Set.range u ⊆ wpStratum σ := by
  sorry