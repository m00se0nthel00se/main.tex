-- fact_poincare_zero_trace: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_poincare_zero_trace_f4accc82) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory Set TauCeti
open scoped ENNReal Manifold

/-- Dirichlet Poincaré inequality for real finite-energy maps with zero KS trace.
The Euclidean comparison is `TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball`
for library `W1p` functions in `w1p0Submodule` on a domain contained in a ball;
that result is not a hypothesis of this Riemannian KS inequality. -/
theorem ks_poincare_zero_trace
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ⊤ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, E)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, E)) ⊤ E
      (fun x : M => TangentSpace (𝓘(ℝ, E)) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ, E)) x)]
    [IsRiemannianManifold (𝓘(ℝ, E)) M]
    {Ω : Set M} (hΩ : IsKSLipschitzDomain (𝓘(ℝ, E)) Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ x ∈ Ω, (frontier (connectedComponentIn Ω x)).Nonempty) :
    ∃ C : NNReal, ∀ (φ : M → ℝ)
      (hφ : HasLocallyFiniteKSEnergy (𝓘(ℝ, E)) Ω φ)
      (hfin : ksEnergy (𝓘(ℝ, E)) hφ Ω < ∞)
      (hL2 : ∃ q : ℝ, (∫⁻ x in Ω, edist (φ x) q ^ 2 ∂(riemannianVolume (𝓘(ℝ, E)) M)) < ∞),
      ksTrace (𝓘(ℝ, E)) hΩ hcompact hφ hfin hL2 = AEEqFun.const (frontier Ω) 0 →
      (∫⁻ x in Ω, ENNReal.ofReal (φ x ^ 2) ∂(riemannianVolume (𝓘(ℝ, E)) M)) ≤
        (C : ℝ≥0∞) * ksEnergy (𝓘(ℝ, E)) hφ Ω := by
  sorry