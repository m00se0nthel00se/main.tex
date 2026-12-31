-- theorem_existence_wp: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_existence_wp_9a097759) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti WeilPetersson UniformSpace MulOpposite TopologicalSpace
open scoped Manifold Bundle ContDiff TauCeti.ComplexManifold
attribute [local instance] wpCompletion_isCATZeroSpace IsometryEquiv.instMulAction

/-- Existence of an equivariant pluriharmonic map to the Weil–Petersson completion, with logarithmic energy growth. -/
theorem exists_wp_equivariant_pluriharmonic_map {E M V : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [ConnectedSpace M] (Q : SmoothQuasiProjectiveStructure E M)
    {b : M} {g : ℕ} [Fact (2 ≤ g)] (ρ : FundamentalGroup M b →* MappingClassGroup g)
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ⊤ V]
    [SimplyConnectedSpace V] [MulAction (FundamentalGroup M b) V]
    {q : V → M} (_hqhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ q)
    (hq : IsQuotientCoveringMap q (FundamentalGroup M b)) (v : q ⁻¹' {b})
    (_hend : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
    (Λ : Finset ρ.range) (hΛ : Subgroup.closure (Λ : Set ρ.range) = ⊤)
    (_hproper : IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ.range.subtype) Λ hΛ) :
    let Z := Completion (TeichmullerSpace g)
    let r := (mcgCompletionAction g).comp ρ
    ∃ u : MulActionHom (⇑r) V Z,
      let f : V → Z := u
      (∀ x : V, ∃ (S : Set E) (a : NNReal), IsOpen S ∧ extChartAt 𝓘(ℂ, E) x x ∈ S ∧
        S ⊆ (extChartAt 𝓘(ℂ, E) x).target ∧
        LipschitzOnWith a (fun y => f ((extChartAt 𝓘(ℂ, E) x).symm y)) S) ∧
      (∀ (S : Opens ℂ) (φ : S → V), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ →
        ∀ (F : ℂ → Z), (∀ z : S, F z = f (φ z)) → IsKSHarmonicLocallyOnComplex S F) ∧
      (∀ (S : Opens (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))) (φ : S → V),
        let H := EuclideanSpace ℂ (Fin (Module.finrank ℂ E))
        letI : IsContinuousRiemannianBundle H (fun x : H => TangentSpace 𝓘(ℝ, H) x) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, H)) (n := 1)
        IsLocalDiffeomorph 𝓘(ℂ, H) 𝓘(ℂ, E) ⊤ φ →
        ∀ z : S, ∃ (N : Set H) (F : H → Z), IsOpen N ∧ (z : H) ∈ N ∧ N ⊆ S ∧
          (∀ w : S, (w : H) ∈ N → F w = f (φ w)) ∧ IsKSHarmonicOn 𝓘(ℝ, H) N F) ∧
      (∀ (form : SmoothTwoForm 𝓘(ℝ, E) M),
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) →
        ∀ (mV : EMetricSpace V) (htop : ‹TopologicalSpace V› = mV.toUniformSpace.toTopologicalSpace),
          letI := mV.replaceTopology htop
          ∀ [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
            [RiemannianBundle (fun x : V => TangentSpace 𝓘(ℝ, E) x)]
            [IsContinuousRiemannianBundle E (fun x : V => TangentSpace 𝓘(ℝ, E) x)]
            [IsRiemannianManifold 𝓘(ℝ, E) V],
            (∀ (x : V) (a d : TangentSpace 𝓘(ℝ, E) x),
              let dq := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x
              let J := (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism (q x)
              (RiemannianBundle.g (E := fun y : V => TangentSpace 𝓘(ℝ, E) y)).inner x a d =
                SmoothBundleForm.eval₂ form (q x) (dq a) (J (dq d))) →
            IsKSHarmonicOn 𝓘(ℝ, E) Set.univ f) ∧
      ((∃ z : Z, ∀ x, f x = z) ∨
        ∃ (σ : Multicurve g) (hσ : Set.range f ⊆ wpStratum σ),
          let data := wpStratumKahlerData σ
          let T := WPStratumModel data.1
          letI := data.2.charts
          letI := data.2.properties.complexManifold
          letI : RiemannianBundle (fun y : wpStratum σ => TangentSpace 𝓘(ℝ, T) y) := ⟨data.2.metric⟩
          letI := data.2.properties.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
          let F : V → wpStratum σ := fun x => ⟨f x, hσ ⟨x, rfl⟩⟩
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, T) ∞ F ∧ IsKahlerPluriharmonicMap (E := E) (F := T) F ∧
          ∀ γ : FundamentalGroup M b, r γ '' wpStratum σ = wpStratum σ) ∧
      (∀ (d : ContinuousMap (LocalMonodromyDisc 1) (GrowthQuotient (FundamentalGroup M b) V)),
        IsHolomorphicPuncturedGrowthDisc (E := E) ((curveOrbitQuotientDescend hq) ∘ d) →
        ∀ (K : QPCompactification Q), K.IsSNCBoundary → ∀ (F : GrowthDisc → K.analyticSpace),
          K.IsGrowthDiscExtension ((curveOrbitQuotientDescend hq) ∘ d) F →
          ∀ l : PuncturedDiskLift d,
            (l.pullbackSection (curveOrbitQuotientCover hq) r (fun γ x => u.map_smul' γ x)).AllAnnuliLogarithmicEstimate) := by
  sorry