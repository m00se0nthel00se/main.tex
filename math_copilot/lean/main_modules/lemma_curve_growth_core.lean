-- lemma_curve_growth_core: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_curve_growth_core_07a4c351) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal BigOperators

/-- Diskwise logarithmic energy growth is equivalent to bounded nonnegative
excess energy on the truncated cores. The upstairs KS metric is the pullback
of a metric in the conformal class of the punctured surface. -/
theorem PuncturedSurfaceSection.hasLogarithmicEnergyGrowth_iff_core
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A : PuncturedSurfaceRepresentation M Z n}
    {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
    [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
    [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
    [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
    [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
    {U : PuncturedSurfaceCover A Mt}
    (hmetric : ∃ s : A.surface.carrier → ℝ, (∀ b, 0 < s b) ∧
      ∀ (x : Mt) (v w : TangentSpace (𝓘(ℝ, ℂ)) x),
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s (U.projection x) * inner ℝ (D v) (D w))
    (f : PuncturedSurfaceSection U)
    {F : Set Mt}
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume (𝓘(ℝ, ℂ)) Mt)) :
    f.HasLogarithmicEnergyGrowth ↔ ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      f.coreEnergy hF r < ⊤ ∧
      0 ≤ (f.coreEnergy hF r).toReal - ∑ j : Fin n, A.energy j * Real.log (1 / r) ∧
      (f.coreEnergy hF r).toReal - ∑ j : Fin n, A.energy j * Real.log (1 / r) ≤ C := by
  sorry