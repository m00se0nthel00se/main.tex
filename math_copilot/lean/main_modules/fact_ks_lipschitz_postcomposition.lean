-- fact_ks_lipschitz_postcomposition: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_postcomposition_c2ba9cc2) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped ENNReal Manifold Topology

/-- The Lebesgue volume of the Euclidean unit ball. -/
noncomputable def ksEuclideanUnitBallVolume (n : ℕ) : ℝ≥0∞ :=
  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The KS spherical difference quotient with surface measure rescaled by `r⁻¹`
in each of the `n - 1` tangential dimensions. The Euclidean unit ball factor
converts diameter-normalized Hausdorff measure to surface area. -/
noncomputable def ksSphereApproxEnergy
    {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {Z : Type*} [MetricSpace Z]
    (n : ℕ) (Ω : Set M) (f : M → Z) (r : ℝ) (x : M) : ℝ≥0∞ :=
  (ksEuclideanUnitBallVolume (n - 1) / (2 : ℝ≥0∞) ^ (n - 1)) *
    (∫⁻ y in {y | edist x y = ENNReal.ofReal r} ∩ Ω,
      edist (f x) (f y) ^ 2 ∂Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)) /
    (ENNReal.ofReal r ^ (n - 1) * ENNReal.ofReal r ^ 2)

/-- KS1, Theorems 1.5.1 and 1.10: the spherical approximate energies converge
against compactly supported continuous tests to an absolutely continuous
measure with density `ω_n * ksEnergyDensity I hf`. -/
theorem ksSphereApproxEnergy_weakLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} {f : M → Z} (hf : HasLocallyFiniteKSEnergy I Ω f) :
    let μ := (riemannianVolume I M).restrict Ω
    let n := Module.finrank ℝ E
    let ρ := fun x => ksEuclideanUnitBallVolume n * ENNReal.ofReal (ksEnergyDensity I hf x)
    AEMeasurable ρ μ ∧
    (∀ K : Set M, IsCompact K → K ⊆ Ω → (μ.withDensity ρ) K < ⊤) ∧
    ∀ u : M → NNReal, Continuous u → HasCompactSupport u → tsupport u ⊆ Ω →
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        AEMeasurable (fun x => (u x : ℝ≥0∞) * ksSphereApproxEnergy n Ω f r x) μ ∧
        (∫⁻ x, (u x : ℝ≥0∞) * ksSphereApproxEnergy n Ω f r x ∂μ) < ⊤) ∧
      Tendsto (fun r : ℝ => ∫⁻ x, (u x : ℝ≥0∞) * ksSphereApproxEnergy n Ω f r x ∂μ)
        (𝓝[>] 0) (𝓝 (∫⁻ x, (u x : ℝ≥0∞) ∂(μ.withDensity ρ))) := by
  sorry

/-- Squared metric difference quotient along the time maps of a local flow. -/
noncomputable def ksFlowApproxEnergy {M Z : Type*} [MetricSpace Z]
    (f : M → Z) (ψ : ℝ → M → M) (t : ℝ) (x : M) : ℝ :=
  dist (f x) (f (ψ t x)) ^ 2 / t ^ 2

/-- KS1, Theorem 1.7 with (1.8i), and Theorem 1.9.6: local flow quotients
converge to the directional density of the generating vector field. The flow
only has to be defined for small times at the points in the test support. -/
theorem ksFlowApproxEnergy_weakLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} {f : M → Z} (hf : HasLocallyFiniteKSEnergy I Ω f)
    (V : (x : M) → TangentSpace I x) (hV : IsLocallyLipschitzKSVectorField I Ω V)
    (u : M → ℝ) (hu : Continuous u) (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω)
    (ψ : ℝ → M → M) (δ : ℝ) (hδ : 0 < δ)
    (hψ₀ : ∀ x ∈ tsupport u, ψ 0 x = x)
    (hψ : ∀ x ∈ tsupport u, ∀ t ∈ Set.Ioo (-δ) δ,
      ψ t x ∈ Ω ∧ HasMFDerivAt (modelWithCornersSelf ℝ ℝ) I (fun s => ψ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t x)))) :
    let μ := (riemannianVolume I M).restrict Ω
    let q := fun (t : ℝ) (x : M) => u x * ksFlowApproxEnergy f ψ t x
    (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (q t) μ) ∧
    Tendsto (fun t : ℝ => ∫ x, q t x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, u x * ksDirectionalEnergy ((ksPullbackTensor I hf).form x) (V x) ∂μ)) := by
  sorry

/-- KS1 §1.12: on each Lipschitz graph patch the trace is given almost
 everywhere by the essential one-sided limit on the inward transverse lines.
 Essential limits allow the ambient map to be given by an a.e. representative. -/
theorem ksTrace_transverseLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} {f : M → Z} (hΩ : IsKSLipschitzDomain I Ω)
    (hΩc : IsCompact (closure Ω)) (hf : HasFiniteKSEnergy I Ω f)
    (b : frontier Ω) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    let c := extChartAt I (b : M)
    ∀ (e : E ≃L[ℝ] (ℝ × F)) (g : F → ℝ) (K : NNReal) (W : Set (ℝ × F)),
      let a : E → ℝ × F := fun y => e (y - c (b : M))
      LipschitzWith K g → g 0 = 0 → IsOpen W → 0 ∈ W → W ⊆ a '' c.target →
      (a '' (c '' (Ω ∩ c.source))) ∩ W = {p | g p.2 < p.1} ∩ W →
      ∀ᵐ x : frontier Ω ∂ksBoundaryMeasure E Ω,
        (x : M) ∈ c.source → a (c (x : M)) ∈ W →
        Tendsto (fun t : ℝ => f (c.symm (c (x : M) + e.symm (t, 0))))
          (𝓝[>] (0 : ℝ) ⊓ ae (volume : Measure ℝ))
          (𝓝 (ksTrace I hΩ hΩc hf.localEnergy hf.energy_lt_top hf.l2 x)) := by
  sorry

/-- KS1, Theorem 1.12.2: the trace is stable for metric `L²` convergence of
Sobolev maps with uniformly bounded energy. -/
theorem ksTrace_l2_stable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} {f : M → Z} {fseq : ℕ → M → Z}
    (hΩ : IsKSLipschitzDomain I Ω) (hΩc : IsCompact (closure Ω))
    (hf : HasFiniteKSEnergy I Ω f) (hseq : ∀ j, HasFiniteKSEnergy I Ω (fseq j))
    (hbound : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j, ksEnergy I (hseq j).localEnergy Ω ≤ C)
    (hlim : Tendsto (fun j => ∫⁻ x in Ω, edist (fseq j x) (f x) ^ 2
      ∂(riemannianVolume I M)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x,
      edist (ksTrace I hΩ hΩc (hseq j).localEnergy (hseq j).energy_lt_top (hseq j).l2 x)
        (ksTrace I hΩ hΩc hf.localEnergy hf.energy_lt_top hf.l2 x) ^ 2
      ∂(ksBoundaryMeasure E Ω)) atTop (𝓝 0) := by
  sorry