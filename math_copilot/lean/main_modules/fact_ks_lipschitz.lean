-- fact_ks_lipschitz: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_0c7308b8) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On the interior half-ball the Lipschitz bound is uniform for the prescribed
ball geometry and energy, independently of the harmonic map and NPC target. -/
theorem ksHarmonic_lipschitzOnWith_halfBall (x : M) (r : NNReal) (hr : 0 < r)
    (hc : IsCompact (closure (Metric.eball x (r : ℝ≥0∞)))) (A : ℝ≥0∞) :
    ∃ L : NNReal, ∀ {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
      {U : Set M} {u : M → Z} (hu : IsKSHarmonicOn I U u),
      closure (Metric.eball x (r : ℝ≥0∞)) ⊆ U →
      ksEnergy I hu.hasLocallyFiniteKSEnergy (Metric.eball x (r : ℝ≥0∞)) = A →
      LipschitzOnWith L u (Metric.eball x ((r : ℝ≥0∞) / 2)) := by
  sorry

/-- A KS harmonic map is Lipschitz on a neighborhood of each interior point. -/
theorem IsKSHarmonicOn.locallyLipschitzOn
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set M} {u : M → Z} (hu : IsKSHarmonicOn I U u) :
    ∀ x ∈ U, ∃ (W : Set M) (L : NNReal),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ LipschitzOnWith L u W := by
  sorry