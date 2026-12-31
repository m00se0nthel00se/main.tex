-- proposition_surface_pluri: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_surface_pluri_658358e1) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti WeilPetersson
open scoped Manifold ContDiff ENNReal Matrix TauCeti.ComplexManifold
attribute [local instance] IsometryEquiv.instMulAction

/- Pluriharmonicity of the surface-existence section. The equation is written on
its universal cover in the WP stratum, so it expresses the descended covariant
equation on the section. The disk criterion tests holomorphic lifts, and the
metric criterion uses the pullback of any Kähler metric on the base.
Compactly supported Stokes in the proof is
`TauCeti.integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary`. -/
set_option maxHeartbeats 3000000 in
theorem harmonicSection_surface_pluriharmonic {E S : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S] [ConnectedSpace S]
    (_hSurface : Module.finrank ℂ E = 2)
    {Q : SmoothQuasiProjectiveStructure E S} {C : QPCompactification Q}
    {B : C.SNCBoundary} (N : C.NormalTubes B) {P : C.PoincareKahlerInput N}
    (K : C.PoincareKahler P)
    {X G : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [Group G] [MulAction G X]
    {proj : X → S} (hproj : IsQuotientCoveringMap proj G)
    (_hhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ proj)
    (_hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {g : ℕ} [Fact (2 ≤ g)] (ρ : G →* MappingClassGroup g)
    {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : letI := wpCompletion_isCATZeroSpace g
      IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hgen)
    (hss : ∀ γ : G, Metric.IsSemisimple (mcgCompletionAction g (ρ γ)))
    (k : FlatBundleSection ((mcgCompletionAction g).comp ρ) X)
    (hk : PrototypeLocallyLipschitz E proj
      (k : X → UniformSpace.Completion (TeichmullerSpace g)))
    (u : FlatBundleSection ((mcgCompletionAction g).comp ρ) X)
    (hu : letI := wpCompletion_isCATZeroSpace g
      IsHarmonicSection 𝓘(ℝ, E) u)
    (_hLip : ∀ x : X, ∃ (W : Set X) (L : NNReal),
      IsOpen W ∧ x ∈ W ∧ LipschitzOnWith L
        (u.lift : X → UniformSpace.Completion (TeichmullerSpace g)) W)
    (_hEnergy :
      letI := wpCompletion_isCATZeroSpace g
      let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := (mcgCompletionAction g).comp ρ)
        (fun γ x => u.map_smul' γ x) hu.hasLocallyFiniteKSEnergy hF
      (C.boundary = ∅ → Eu Set.univ < ⊤) ∧
      (C.boundary.Nonempty →
        let hper : PrototypePeripheralSemisimple N proj ((mcgCompletionAction g).comp ρ) :=
          fun _ _ _ _ _ _ _ _ _ γ _ _ _ => hss γ
        let V := buildPrototypeSection N k hproj hk hper
        let v := prototypeSection N k V
        ∃ (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ
            (v : X → UniformSpace.Completion (TeichmullerSpace g))) (A : NNReal),
          ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
            Eu (N.truncatedManifold s) ≤
              sectionEnergy 𝓘(ℝ, E) proj (prototypeSection_equivariant V)
                hv hF (N.truncatedManifold s) + (A : ℝ≥0∞))) :
    ∃ (σ : Multicurve g) (hσ : Set.range u.lift ⊆ wpStratum σ),
      let L := wpStratumKahlerData σ
      let T := WPStratumModel L.1
      let Y := wpStratum σ
      letI := L.2.charts
      letI := L.2.properties.complexManifold
      letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, T) y) := ⟨L.2.metric⟩
      letI := L.2.properties.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
      let v : X → Y := fun x => ⟨u.lift x, hσ ⟨x, rfl⟩⟩
      (∀ (x : X) (a : E ≃L[ℂ] (Fin 2 → ℂ)) (b : T ≃L[ℂ] (Fin L.1 → ℂ)),
        let z := a (extChartAt 𝓘(ℂ, E) x x)
        let f := siuBochnerMapCoords a b v x
        let h := siuBochnerHermitian L.2.properties.form b (v x)
        ∀ (j l : Fin 2) (c : Fin L.1),
          pluriharmonicMixedDerivative (fun i : Fin 2 => Pi.single i (1 : ℂ))
            f (siuBochnerChristoffel h) z j l c = 0) ∧
      IsKahlerPluriharmonicMap (E := E) (F := T) v ∧
      (∀ (form : SmoothTwoForm 𝓘(ℝ, E) S),
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E S) →
        ∀ (R : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)),
          letI := R
          ∀ [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : X => TangentSpace 𝓘(ℝ, E) x)],
            (∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
              let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
              let J := (SmoothAlmostComplexStructure.ofComplexManifold E S).toEndomorphism (proj x)
              R.g.inner x a b = form.val (proj x) ![d a, J (d b)]) →
            TauCeti.Manifold.IsHarmonicMap 𝓘(ℝ, E) 𝓘(ℝ, T) v) := by sorry