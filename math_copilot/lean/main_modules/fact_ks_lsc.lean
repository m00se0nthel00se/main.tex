-- fact_ks_lsc: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lsc_8a0ff43e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped ENNReal Manifold

/-- A local metric `L²` limit with locally bounded liminf energy has locally
finite Korevaar–Schoen energy. -/
theorem hasLocallyFiniteKSEnergy_of_liminf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set M} {f : M → Z} {fseq : ℕ → M → Z}
    (hfseq : ∀ j, HasLocallyFiniteKSEnergy I U (fseq j))
    (hfmeas : AEStronglyMeasurable f ((riemannianVolume I M).restrict U))
    (hconv : ∀ K : Set M, IsCompact K → K ⊆ U →
      Tendsto (fun j => ∫⁻ x in K, edist (fseq j x) (f x) ^ (2 : ℕ)
        ∂(riemannianVolume I M)) atTop (𝓝 0))
    (hliminf : ∀ K : Set M, IsOpen K → IsCompact (closure K) → closure K ⊆ U →
      liminf (fun j => ksEnergy I (hfseq j) K) atTop < ⊤) :
    HasLocallyFiniteKSEnergy I U f := by
  sorry

/-- Korevaar–Schoen energy on an open subregion is lower semicontinuous
under local metric `L²` convergence. -/
theorem ksEnergy_le_liminf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set M} {f : M → Z} {fseq : ℕ → M → Z}
    (hfseq : ∀ j, HasLocallyFiniteKSEnergy I U (fseq j))
    (hfmeas : AEStronglyMeasurable f ((riemannianVolume I M).restrict U))
    (hconv : ∀ K : Set M, IsCompact K → K ⊆ U →
      Tendsto (fun j => ∫⁻ x in K, edist (fseq j x) (f x) ^ (2 : ℕ)
        ∂(riemannianVolume I M)) atTop (𝓝 0))
    (hliminf : ∀ K : Set M, IsOpen K → IsCompact (closure K) → closure K ⊆ U →
      liminf (fun j => ksEnergy I (hfseq j) K) atTop < ⊤)
    (V : Set M) (hV : IsOpen V) (hVU : V ⊆ U) :
    ksEnergy I (hasLocallyFiniteKSEnergy_of_liminf I hfseq hfmeas hconv hliminf) V ≤
      liminf (fun j => ksEnergy I (hfseq j) V) atTop := by
  sorry