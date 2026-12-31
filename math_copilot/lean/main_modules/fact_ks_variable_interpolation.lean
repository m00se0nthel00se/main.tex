-- fact_ks_variable_interpolation: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_variable_interpolation_912d2750) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped Manifold

/-- Pointwise evaluation of the CAT(0) segments (`isGeodesicSegment_catZeroGeodesic`)
at the spatially varying parameter `a`. -/
noncomputable def ksVariableGeodesicInterpolation {M Z : Type*} [MetricSpace Z]
    [IsCATZeroSpace Z] (f₀ f₁ : M → Z) (a : M → ℝ) : M → Z :=
  fun x => catZeroGeodesic (f₀ x) (f₁ x) (a x)

/-- KS1, Lemma 2.4.1: local finite energy is preserved by geodesic interpolation
with a locally Lipschitz parameter. The directional speed estimate is not part of
this assumption. -/
theorem hasLocallyFiniteKSEnergy_variableGeodesicInterpolation
    {E H M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set M} (hU : IsOpen U) {f₀ f₁ : M → Z} {a : M → ℝ}
    (h₀ : HasLocallyFiniteKSEnergy I U f₀) (h₁ : HasLocallyFiniteKSEnergy I U f₁)
    (hbounded : ∀ x ∈ U, ∃ s ∈ nhdsWithin x U, ∃ C : ℝ,
      ∀ y ∈ s, dist (f₀ y) (f₁ y) ≤ C)
    (ha : Set.MapsTo a U (Set.Icc 0 1)) (haLip : LocallyLipschitzOn U a) :
    HasLocallyFiniteKSEnergy I U (ksVariableGeodesicInterpolation f₀ f₁ a) := by sorry