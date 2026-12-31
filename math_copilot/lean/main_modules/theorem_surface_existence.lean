-- theorem_surface_existence: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_surface_existence_d5a242c7) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal BigOperators TauCeti.ComplexManifold
attribute [local instance] IsometryEquiv.instMulAction

/-- Harmonic-section existence and comparison with the prototype for the
Poincaré metric of a surface. The geodesic distance convexity
(`TauCeti.IsGeodesicSegment.dist_le_add` on
`TauCeti.isGeodesicSegment_catZeroGeodesic`), nested convex intersection
(`PaperLib.Metric.nonempty_iInter_of_antitone_isGeodesicallyConvex`), and weak
maximum principle (`TauCeti.PDE.UniformlyEllipticOn.value_le_const_of_measure_ne_top`)
are tools for the proof, not additional hypotheses. -/
theorem exists_harmonicSection_surface {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
    (_hSurface : Module.finrank ℂ E = 2)
    {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
    {B : C.SNCBoundary} (N : C.NormalTubes B)
    {P : C.PoincareKahlerInput N} (K : C.PoincareKahler P)
    {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ⊤ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
    [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {proj : X → M} (hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ proj)
    (_hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {ρ : G →* (Z ≃ᵢ Z)} {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : IsProperNPCRepresentation ρ Λ hgen)
    (hss : ∀ g : G, Metric.IsSemisimple (ρ g))
    (k : FlatBundleSection ρ X) (hk : PrototypeLocallyLipschitz E proj (k : X → Z)) :
    ∃ (u : FlatBundleSection ρ X)
      (hu : IsHarmonicSection 𝓘(ℝ, E) u),
      (∀ x : X, ∃ (W : Set X) (L : NNReal),
        IsOpen W ∧ x ∈ W ∧ LipschitzOnWith L (u.lift : X → Z) W) ∧
      let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ)
        (fun g x => u.map_smul' g x) hu.hasLocallyFiniteKSEnergy hF
      (C.boundary = ∅ → Eu Set.univ < ⊤) ∧
      (C.boundary.Nonempty →
        let hper : PrototypePeripheralSemisimple N proj ρ := by
          intro j a p hp r hr hr' θ l g hl he hg
          exact hss g
        let V := buildPrototypeSection N k hproj hk hper
        let v := prototypeSection N k V
        ∃ (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ (v : X → Z)) (A : NNReal),
          ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
            Eu (N.truncatedManifold s) ≤
              sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (prototypeSection_equivariant V)
                hv hF (N.truncatedManifold s) + (A : ℝ≥0∞)) := by sorry