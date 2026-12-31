-- def_ks_energy: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {f : M → Z}

/-- The squared KS gradient is the Riemannian trace of the pullback form.
`TauCeti.bilinFormTrace_eq_sum` computes it in any orthonormal basis of the tangent fiber. -/
noncomputable def ksEnergyDensity (hf : HasLocallyFiniteKSEnergy I U f) (x : M) : ℝ :=
  TauCeti.bilinFormTrace ((ksPullbackTensor I hf).form x)

/-- The KS energy on a region is the lower integral against restricted Riemannian volume. -/
noncomputable def ksEnergy (hf : HasLocallyFiniteKSEnergy I U f) (V : Set M) : ℝ≥0∞ :=
  ∫⁻ x in V, ENNReal.ofReal (ksEnergyDensity I hf x) ∂(TauCeti.riemannianVolume I M)

/-- The density is the Riemannian trace of the KS pullback tensor. -/
theorem ksEnergy_mono (hf : HasLocallyFiniteKSEnergy I U f) (x : M) :
    ksEnergyDensity I hf x = TauCeti.bilinFormTrace ((ksPullbackTensor I hf).form x) := rfl

/-- The energy on `V` is the lower integral of the density over `V`. -/
theorem ksEnergy_union (hf : HasLocallyFiniteKSEnergy I U f) (V : Set M) :
    ksEnergy I hf V =
      ∫⁻ x in V, ENNReal.ofReal (ksEnergyDensity I hf x) ∂(TauCeti.riemannianVolume I M) := rfl