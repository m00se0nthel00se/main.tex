-- fact_ks_naturality: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_naturality_eaed255e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {f : M → Z}

theorem ksPullbackTensor_comp_target_isometry (hf : HasLocallyFiniteKSEnergy I U f)
    (i : Z ≃ᵢ Z) :
    ∃ hi : HasLocallyFiniteKSEnergy I U (i ∘ f),
      ∀ᵐ x ∂(riemannianVolume I M).restrict U,
        (ksPullbackTensor I hi).form x = (ksPullbackTensor I hf).form x := by sorry

theorem ksPullbackTensor_restrict_open (hf : HasLocallyFiniteKSEnergy I U f)
    {V : Set M} (hV : IsOpen V) (hVU : V ⊆ U)
    {f' : M → Z} (hagree : Set.EqOn f f' V) :
    ∃ hVf : HasLocallyFiniteKSEnergy I V f',
      ∀ᵐ x ∂(riemannianVolume I M).restrict V,
        (ksPullbackTensor I hVf).form x = (ksPullbackTensor I hf).form x := by sorry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {N : Type*} [EMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContinuousRiemannianBundle F (fun x : N => TangentSpace J x)]
  [IsRiemannianManifold J N]

/-- The chain rule for local Sobolev pullback tensors. Precomposition preserves
locally finite energy, not necessarily finite total energy: on `(0, 1)`, the
identity has finite energy, but its composite with `t ↦ √t` does not. -/
theorem ksPullbackTensor_comp_diffeomorph (hf : HasLocallyFiniteKSEnergy I U f)
    (φ : Diffeomorph J I N M ⊤) :
    ∃ hcomp : HasLocallyFiniteKSEnergy J (φ ⁻¹' U) (f ∘ φ),
      ∀ᵐ x ∂(riemannianVolume J N).restrict (φ ⁻¹' U),
        ∀ v w : TangentSpace J x,
          (ksPullbackTensor J hcomp).form x v w =
            (ksPullbackTensor I hf).form (φ x)
              (mfderiv J I φ x v) (mfderiv J I φ x w) := by sorry

/- Conformal density scaling is a consequence of the chain rule by taking
   `TauCeti.bilinFormTrace` and applying `TauCeti.bilinFormTrace_eq_sum` in
   orthonormal bases. In real dimension two the volume factor from
   `TauCeti.WithMetric.lintegral_riemannianVolume_rescale` gives the integrated
   energy invariance by change of variables. Neither is a separate assumption. -/