-- proposition_shell: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_shell_cee2f5a1) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal BigOperators TauCeti.ComplexManifold

/-- Area of the smooth part of one divisor component in its induced metric. -/
noncomputable def poincareComponentArea
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
    {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
    (K : C.PoincareKahler P) (j : Fin B.numComponents) : ℝ :=
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI : MeasurableSpace (B.smoothComponent j) := borel _
  letI : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
  let g := (K.curvePair j).metric.toContinuousRiemannianMetric
  letI : RiemannianBundle (fun x : B.smoothComponent j => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toRiemannianMetric⟩
  letI := Bundle.instIsContinuousRiemannianBundle g
  (riemannianVolume 𝓘(ℝ, ℂ) (B.smoothComponent j) Set.univ).toReal

/-- The shell is an open base domain for locally finite KS energy. -/
theorem normalTubeAnnulus_isOpen
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
    {B : C.SNCBoundary} (N : C.NormalTubes B)
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius) :
    IsOpen (N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂) := by sorry

attribute [local instance] IsometryEquiv.instMulAction

/-- Uniform shell asymptotics and comparison for the prototype section. -/
theorem prototypeSection_shell_estimates
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
    (_hSurface : Module.finrank ℂ E = 2)
    {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
    {B : C.SNCBoundary} (N : C.NormalTubes B) (_hBoundary : C.boundary.Nonempty)
    {P : C.PoincareKahlerInput N} (K : C.PoincareKahler P)
    (J : letI := N.ambientCharts; ∀ j : Fin B.numComponents,
      letI := N.componentCharts j
      CurveDivisorRestriction (B.component j))
    {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
    [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {proj : X → M} (hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (u w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u w = K.openData.pair.metric.inner (proj x) (d u) (d w))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {ρ : G →* (Z ≃ᵢ Z)} {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : IsProperNPCRepresentation ρ Λ hgen)
    (hss : ∀ g : G, Metric.IsSemisimple (ρ g))
    (meridian : Fin B.numComponents → G)
    (_hmeridian : letI := N.ambientCharts; ∀ j : Fin B.numComponents,
      letI := N.componentCharts j
      ∃ (p : B.smoothComponent j) (r : ℝ) (l : ℝ → X),
        0 < r ∧ r < 1 ∧ ContinuousOn l (Set.Icc 0 1) ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r →
          (N.tube j).extendedChart p.1 (p.1, z) ∈ Set.range C.inclusion) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, C.inclusion (proj (l s)) =
          (N.tube j).extendedChart p.1
            (p.1, ksLogPolarPoint (diskLogRadius r) (2 * Real.pi * s))) ∧
        l 1 = meridian j • l 0)
    (k : FlatBundleSection ρ X) (hk : PrototypeLocallyLipschitz E proj (k : X → Z)) :
    let hper : PrototypePeripheralSemisimple N proj ρ := by
      intro j a p hp r hr hr' θ l g hl he hg
      exact hss g
    let V := buildPrototypeSection N k hproj hk hper
    let v := prototypeSection N k V
    let A := ∑ j : Fin B.numComponents, circleEnergy (ρ (meridian j)) * poincareComponentArea K j
    let B₀ := (Real.pi / 2) * ∑ j : Fin B.numComponents,
      circleEnergy (ρ (meridian j)) * (letI := N.ambientCharts; letI := N.componentCharts j
        ((J j).selfIntersection : ℝ))
    ∃ hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ (v : X → Z),
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
        let D := N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂
        let t₁ := Real.log (1 / r₁)
        let t₂ := Real.log (1 / r₂)
        let Ev := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (prototypeSection_equivariant V) hv hF D
        (Ev < ⊤ ∧ |Ev.toReal - A * (t₁ - t₂) + B₀ * Real.log (t₁ / t₂)| ≤ C₀) ∧
          ∀ (f : X → Z)
            (heq : ∀ (g : G) (x : X), x ∈ proj ⁻¹' D → f (g • x) = ρ g (f x))
            (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) (proj ⁻¹' D) f),
            Ev ≤ sectionEnergyOpen 𝓘(ℝ, E) proj (normalTubeAnnulus_isOpen N h₁ h₁₂ h₂)
              (ρ := ρ) heq hf hF D + ENNReal.ofReal C₀ := by sorry