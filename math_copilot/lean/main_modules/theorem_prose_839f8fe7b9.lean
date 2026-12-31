-- theorem_prose_839f8fe7b9: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_839f8fe7b9_76ea3c7e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold ContDiff

/-- A WP-completion-valued harmonic map whose image is contained in a stratum
is smooth with respect to that stratum's Kähler atlas. -/
theorem wp_harmonic_smooth_into_stratum {g m : ℕ} [Fact (2 ≤ g)]
    {M : Type*} [EMetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ⊤ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (u : M → UniformSpace.Completion (WeilPetersson.TeichmullerSpace g))
    (hu : letI := wpCompletion_isCATZeroSpace g
          IsKSHarmonicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Set.univ u)
    (h_nonconstant : ∃ x y : M, u x ≠ u y)
    (σ : Multicurve g) (hσ : Set.range u ⊆ wpStratum σ) :
    let K := wpStratumKahlerData σ
    letI := K.2.charts
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, WPStratumModel K.1) ∞
      (fun x : M => (⟨u x, hσ ⟨x, rfl⟩⟩ : wpStratum σ)) := by
  sorry

/-- A nonconstant WP-completion-valued harmonic map on a connected domain has
image in one stratum (Sun's Theorem 1.1) and is smooth as a map into it. On a
disconnected domain the assertion is componentwise, with constant restrictions
smooth in the stratum of their value. -/
theorem wp_harmonic_single_smooth_stratum {g m : ℕ} [Fact (2 ≤ g)]
    {M : Type*} [EMetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ⊤ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (u : M → UniformSpace.Completion (WeilPetersson.TeichmullerSpace g))
    (hu : letI := wpCompletion_isCATZeroSpace g
          IsKSHarmonicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Set.univ u)
    (h_nonconstant : ∃ x y : M, u x ≠ u y) :
    ∃ (σ : Multicurve g) (hσ : Set.range u ⊆ wpStratum σ),
      let K := wpStratumKahlerData σ
      letI := K.2.charts
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, WPStratumModel K.1) ∞
        (fun x : M => (⟨u x, hσ ⟨x, rfl⟩⟩ : wpStratum σ)) := by
  sorry