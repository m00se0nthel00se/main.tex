-- fact_ks_sobolev_criterion: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_sobolev_criterion_393f5bff) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped ENNReal Manifold Topology

/-- The spherical test energy with ordinary surface-area normalization.
Only centers whose closed radius-`r` ball lies in `V` are used. -/
noncomputable def ksSphereTestEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] (V : Set M) (f : M → Z) : ℝ≥0∞ := by
  classical
  exact ⨆ φ : {u : M → NNReal // Continuous u ∧ HasCompactSupport u ∧
      tsupport u ⊆ V ∧ ∀ x, u x ≤ 1},
    limsup (fun r : ℝ => ∫⁻ x in V,
      (φ.val x : ℝ≥0∞) *
        (if {y : M | edist x y ≤ ENNReal.ofReal r} ⊆ V then
          ksSphereApproxEnergy (Module.finrank ℝ E) V f r x
        else 0) ∂(riemannianVolume I M)) (𝓝[>] (0 : ℝ))

/-- The local KS membership criterion on relatively compact open subdomains.
Use all such open sets: for a model with corners they include relative
neighborhoods at the ambient boundary, which need not be detected by
`IsKSLipschitzDomain` tests alone. The squared-distance integral is tested
at every basepoint, equivalently at one basepoint on these finite-volume
subdomains when the target is inhabited. -/
theorem hasLocallyFiniteKSEnergy_iff_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {U : Set M} (_hU : IsOpen U) (f : M → Z) :
    HasLocallyFiniteKSEnergy I U f ↔
      ∀ V : Set M, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        AEStronglyMeasurable f ((riemannianVolume I M).restrict V) ∧
        (∀ q : Z, (∫⁻ x in V, edist (f x) q ^ 2 ∂(riemannianVolume I M)) < ⊤) ∧
        ksSphereTestEnergy I V f < ⊤ := by
  sorry

/-- The ordinary spherical-test supremum is the trace-normalized energy
of the restriction multiplied by the Euclidean unit ball volume. The
corresponding density formula is `ksSphereApproxEnergy_weakLimit`. -/
theorem ksSphereTestEnergy_eq_ksEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U V : Set M} {f : M → Z} (hf : HasLocallyFiniteKSEnergy I U f)
    (_hV : IsOpen V) (_hVc : IsCompact (closure V)) (_hVU : closure V ⊆ U) :
    ksSphereTestEnergy I V f =
      ksEuclideanUnitBallVolume (Module.finrank ℝ E) * ksEnergy I hf V := by
  sorry