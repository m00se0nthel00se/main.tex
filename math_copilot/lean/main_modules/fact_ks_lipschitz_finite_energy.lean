-- fact_ks_lipschitz_finite_energy: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_finite_energy_db1df66b) was built before module sources were kept,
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
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] {U : Set M} {f : M → Z}

 theorem hasLocallyFiniteKSEnergy_of_locallyLipschitzOn (hU : IsOpen U)
    (hf : ∀ x ∈ U, ∃ (W : Set M) (L : NNReal), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      LipschitzOnWith L f W) : HasLocallyFiniteKSEnergy I U f := by sorry

variable [IsCATZeroSpace Z]

 theorem ksDirectionalEnergy_le_of_lipschitzOnWith
    (hf : HasLocallyFiniteKSEnergy I U f) {L : NNReal} (hL : LipschitzOnWith L f U)
    (V : (x : M) → TangentSpace I x) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      ksDirectionalEnergy ((ksPullbackTensor I hf).form x) (V x) ≤
        (L : ℝ) ^ 2 * inner ℝ (V x) (V x) := by sorry

 theorem ksEnergy_le_of_lipschitzOnWith
    (hf : HasLocallyFiniteKSEnergy I U f) {L : NNReal} (hL : LipschitzOnWith L f U) :
    ksEnergy I hf U ≤ (Module.finrank ℝ E : ℝ≥0∞) * (L : ℝ≥0∞) ^ 2 *
      riemannianVolume I M U := by sorry

 theorem ksEnergy_lt_top_of_lipschitzOnWith_closure
    (hf : HasLocallyFiniteKSEnergy I U f) (hc : IsCompact (closure U))
    {L : NNReal} (hL : LipschitzOnWith L f (closure U)) : ksEnergy I hf U < ⊤ := by sorry