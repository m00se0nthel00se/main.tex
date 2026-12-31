-- lemma_cutoff: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_cutoff_a5f1b948) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal BigOperators TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

/-- Squared norm of the alternating two-form obtained by wedging a scalar
covector with the section differential composed with the complex structure.
The section differential is paired by its KS pullback tensor. The factor of
one half converts the sum over ordered pairs to the two-form norm. -/
noncomputable def cutoffWedgeNormSq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (p : LinearMap.BilinForm ℝ V) (a : V →L[ℝ] ℝ) (J : V → V) : ℝ :=
  let b := stdOrthonormalBasis ℝ V
  (∑ i, ∑ j, let v := a (b i) • J (b j) - a (b j) • J (b i)
    p v v) / 2

/-- The uniform cutoff-wedge estimate. The section integral on the base is
computed on a fundamental domain with the lifted Poincaré metric; in local
product charts the integral conversions are `MeasureTheory.lintegral_prod`
and `MeasureTheory.integral_prod`. -/
theorem harmonicSection_cutoff_wedge_uniform {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
    (_hSurface : Module.finrank ℂ E = 2)
    {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
    {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
    (K : C.PoincareKahler P) (η : PoincareCutoffProfile)
    {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
    [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {proj : X → M} (hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {ρ : G →* (Z ≃ᵢ Z)} (hss : ∀ γ : G, Metric.IsSemisimple (ρ γ))
    (k : FlatBundleSection ρ X) (hk : PrototypeLocallyLipschitz E proj (k : X → Z))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (_hbound : C.boundary.Nonempty →
      HasSurfacePrototypeEnergyBound (N := N) hproj hF hss k hk u hu) :
    ∃ A : NNReal, ∀ n : ℕ+,
      (∫⁻ x in F,
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
        let J := fun v : TangentSpace 𝓘(ℝ, E) x => d.inverse (show E from Complex.I • (show E from d v))
        let a := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : X => P.cutoff η n (proj y)) x
        ENNReal.ofReal (cutoffWedgeNormSq
          ((ksPullbackTensor 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy).form x) a J)
        ∂(riemannianVolume 𝓘(ℝ, E) X)) ≤ (A : ℝ≥0∞) := by
  sorry