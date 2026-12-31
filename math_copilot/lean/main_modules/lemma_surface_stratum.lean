-- lemma_surface_stratum: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_surface_stratum_9ac02faa) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti WeilPetersson
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

section SurfaceRechart
variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ⊤ X]
  [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ⊤ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle V (fun x : X => TangentSpace 𝓘(ℝ, V) x)]

set_option maxHeartbeats 1000000 in
theorem surfaceRechart_volume (e : Diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) X X ⊤)
    (he : (e : X → X) = id)
    (hi : ∀ x (v w : TangentSpace 𝓘(ℝ, V) x),
      inner ℝ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) e x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) e x w) = inner ℝ v w)
    (dim : Module.finrank ℝ E = Module.finrank ℝ V) :
    riemannianVolume 𝓘(ℝ, E) X = riemannianVolume 𝓘(ℝ, V) X := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  apply eq_riemannianVolume_iff.mpr
  intro center
  rw [← riemannianVolume_restrict_source]
  ext region hm
  rw [Measure.restrict_apply hm, Measure.restrict_apply hm]
  let chart := chartAt V center
  let area := chart '' (region ∩ chart.source)
  have ha : MeasurableSet area := by
    exact (measurableSet_image_extChartAt_iff (I := 𝓘(ℝ, V)) center
      (s := region ∩ chart.source) (by rw [extChartAt_source]; exact Set.inter_subset_right)).mpr
        (hm.inter chart.open_source.measurableSet)
  have ht : area ⊆ chart.target := Set.image_subset_iff.mpr fun _ h => chart.map_source h.2
  have hd : ∀ p ∈ area, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) chart.symm p :=
    fun _ hp => (mdifferentiable_chart center).mdifferentiableAt_symm (ht hp)
  have hinj := chart.symm.injOn.mono ht
  have left := smoothDensity_volume_image_basis (V := E) (Module.finBasis ℝ V) (finCongr dim)
    (f := e ∘ chart.symm) ha (e.injective.comp_injOn hinj)
    (fun p hp => (e.mdifferentiable (by simp) _).comp p (hd p hp))
  have right := smoothDensity_volume_image_model (V := V) ha hinj hd
  have him : chart.symm '' area = region ∩ chart.source :=
    chart.toPartialEquiv.symm_image_image_of_subset_source Set.inter_subset_right
  have him' : (e ∘ chart.symm) '' area = region ∩ chart.source := by
    rw [Set.image_comp, him, he, Set.image_id]
  rw [him'] at left
  rw [him] at right
  refine left.trans (Eq.trans ?_ right.symm)
  apply setLIntegral_congr_fun ha
  intro p hp
  unfold smoothDensity_jacobian
  simp only [mfderiv_comp p (e.mdifferentiable (by simp) _) (hd p hp)]
  congr 3
  ext i j
  exact hi _ _ _

variable [IsRiemannianManifold 𝓘(ℝ, E) X] [IsRiemannianManifold 𝓘(ℝ, V) X]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

set_option maxHeartbeats 1500000 in
theorem surfaceRechart_harmonic
    (hve : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ⊤ (id : X → X))
    (hev : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ⊤ (id : X → X))
    (hi : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, V) x),
      inner ℝ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) id x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) id x w) = inner ℝ v w)
    (dim : Module.finrank ℝ E = Module.finrank ℝ V)
    (f : X → Z) (hf : IsKSHarmonicOn 𝓘(ℝ, E) Set.univ f) :
    IsKSHarmonicOn 𝓘(ℝ, V) Set.univ f := by
  let e : Diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) X X ⊤ := ⟨Equiv.refl X, hve, hev⟩
  have vol := surfaceRechart_volume e rfl hi dim
  have energy : ∀ (w : X → Z) (hw : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ w)
      (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, V) Set.univ w) (B : Set X),
      ksEnergy 𝓘(ℝ, E) hw B = ksEnergy 𝓘(ℝ, V) hv B := by
    intro w hw hv B
    obtain ⟨_, hform⟩ := ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, V) hw e
    unfold ksEnergy
    rw [vol]
    apply lintegral_congr_ae
    simp only [Set.preimage_univ, Measure.restrict_univ] at hform
    filter_upwards [ae_restrict_of_ae hform] with x hx
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, V) x)
    let A := (e.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.isometryOfInner (hi x)
    change ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hw x) = ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, V) hv x)
    apply congrArg ENNReal.ofReal
    refine (bilinFormTrace_eq_sum ((ksPullbackTensor 𝓘(ℝ, E) hw).form x) (b.map A)).trans ?_
    refine Eq.trans ?_ (bilinFormTrace_eq_sum ((ksPullbackTensor 𝓘(ℝ, V) hv).form x) b).symm
    exact Finset.sum_congr rfl fun i _ => (hx (b i) (b i)).symm
  obtain ⟨hc, hu, hmin⟩ := hf
  have hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, V) Set.univ f :=
    (ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, V) hu e).choose
  refine ⟨hc, hv, ?_⟩
  intro x hx
  obtain ⟨B, ho, hb, hcomp, hsub, hB⟩ := hmin x hx
  refine ⟨B, ho, hb, hcomp, hsub, ?_⟩
  intro w hw hsupport
  have hw' : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ w :=
    (ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) hw e.symm).choose
  rw [← energy f hu hv B, ← energy w hw' hw B]
  exact hB w hw' hsupport

end SurfaceRechart

set_option maxHeartbeats 1000000 in
theorem surfaceRechart_charts {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ⊤ X] (a : E ≃L[ℝ] V) :
    ∃ _ : ChartedSpace V X, IsManifold 𝓘(ℝ, V) ⊤ X ∧
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ⊤ (id : X → X) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ⊤ (id : X → X) := by
  let change := fun c : OpenPartialHomeomorph X E => c.trans a.toHomeomorph.toOpenPartialHomeomorph
  letI charts : ChartedSpace V X := {
    atlas := change '' atlas E X
    chartAt := fun x => change (chartAt E x)
    mem_chart_source := fun x => ⟨mem_chart_source E x, Set.mem_univ _⟩
    chart_mem_atlas := fun x => ⟨_, chart_mem_atlas E x, rfl⟩ }
  refine ⟨charts, ?_, ?_, ?_⟩
  · apply isManifold_of_contDiffOn
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    refine a.contDiff.comp_contDiffOn
      ((((contDiffGroupoid ⊤ 𝓘(ℝ, E)).compatible hc hd).1).comp a.symm.contDiff.contDiffOn ?_)
    intro y hy
    exact ⟨⟨hy.1.1.2, hy.1.2.1⟩, Set.mem_range_self _⟩
  · intro x
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine a.symm.contDiff.contDiffWithinAt.congr_of_mem (fun y hy => ?_) ?_
    · exact (chartAt E x).right_inv (show a.symm y ∈ (chartAt E x).target from hy.1.2.2)
    · exact ⟨(extChartAt _ x).map_source (mem_extChartAt_source x), trivial,
        by simp only [mfld_simps]⟩
  · intro x
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine a.contDiff.contDiffWithinAt.congr_of_mem (fun y hy => ?_) ?_
    · exact congrArg a ((chartAt E x).right_inv (show y ∈ (chartAt E x).target from hy.1.2))
    · exact ⟨(extChartAt _ x).map_source (mem_extChartAt_source x), trivial,
        by simp only [mfld_simps]⟩

set_option maxHeartbeats 3000000 in
/-- The section supplied by surface existence has constant lift or a smooth lift
into a single exact WP stratum preserved by the monodromy. The energy hypotheses
are the comparison bounds of surface existence, with finite total energy in the
compact case. -/
theorem harmonicSection_surface_constant_or_smooth_stratum {E S : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S] [ConnectedSpace S]
    (_hSurface : Module.finrank ℂ E = 2)
    {Q : SmoothQuasiProjectiveStructure E S} {C : QPCompactification Q}
    {B : C.SNCBoundary} (N : C.NormalTubes B) {P : C.PoincareKahlerInput N}
    (K : C.PoincareKahler P)
    {X G : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ⊤ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [Group G] [MulAction G X]
    {proj : X → S} (hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ proj)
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
    let f : X → UniformSpace.Completion (TeichmullerSpace g) := u.lift
    (∃ z, ∀ x, f x = z) ∨
      ∃ (σ : Multicurve g) (hσ : Set.range f ⊆ wpStratum σ),
        let L := wpStratumKahlerData σ
        letI := L.2.charts
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, WPStratumModel L.1) ∞
          (fun x : X => (⟨f x, hσ ⟨x, rfl⟩⟩ : wpStratum σ)) ∧
        ∀ γ : G, (mcgCompletionAction g (ρ γ)) '' wpStratum σ = wpStratum σ := by
  let f : X → UniformSpace.Completion (TeichmullerSpace g) := u.lift
  obtain ⟨base⟩ := (inferInstance : Nonempty X)
  by_cases hconst : ∀ x, f x = f base
  · exact Or.inl ⟨f base, hconst⟩
  push Not at hconst
  obtain ⟨point, hpoint⟩ := hconst
  have hsingle : ∃ (σ : Multicurve g) (hσ : Set.range f ⊆ wpStratum σ),
      let L := wpStratumKahlerData σ
      letI := L.2.charts
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, WPStratumModel L.1) ∞
        (fun x : X => (⟨f x, hσ ⟨x, rfl⟩⟩ : wpStratum σ)) := by
    let V := EuclideanSpace ℝ (Fin 4)
    have dim : Module.finrank ℝ E = Module.finrank ℝ V := by
      rw [smoothDensity_model_finrank N (proj base)]
      simp [V]
    obtain ⟨charts, hman, hve, hev⟩ := surfaceRechart_charts (X := X)
      (ContinuousLinearEquiv.ofFinrankEq dim)
    let e : Diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) X X ⊤ := ⟨Equiv.refl X, hve, hev⟩
    have hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x) :=
      fun x => (_hsmooth.mfderivToContinuousLinearEquiv (by simp) x).injective
    let metric := K.openData.pair.metric.pullback proj (_hsmooth.contMDiff.of_le (by simp)) hinj
    let metricV := metric.pullback e (e.contMDiff.of_le (by simp))
      (fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x) := ⟨metricV.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ, V) x) :=
      ⟨metricV.inner, metricV.contMDiff, fun _ _ _ => rfl⟩
    letI : IsContinuousRiemannianBundle V (fun x : X => TangentSpace 𝓘(ℝ, V) x) :=
      Bundle.instIsContinuousRiemannianBundle metricV.toContinuousRiemannianMetric
    let iso : RiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, E) X X :=
      ⟨⟨Equiv.refl X, hve.of_le le_top, hev.of_le le_top⟩,
        fun x v w => _hmetric x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) e x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) e x w)⟩
    letI : IsRiemannianManifold 𝓘(ℝ, V) X := by
      constructor
      intro x y
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      apply le_antisymm
      · simpa only [ENNReal.coe_one, one_mul] using!
          TauCeti.Manifold.riemannianEDist_le_mul (iso.toDiffeomorph.contMDiff.of_le (by simp))
            (C := 1) one_ne_zero (fun z v => by rw [iso.coe_toDiffeomorph, iso.norm_mfderiv]; simp) x y
      · simpa only [ENNReal.coe_one, one_mul] using!
          TauCeti.Manifold.riemannianEDist_le_mul (iso.symm.toDiffeomorph.contMDiff.of_le (by simp))
            (C := 1) one_ne_zero (fun z v => by rw [iso.symm.coe_toDiffeomorph, iso.symm.norm_mfderiv]; simp) x y
    letI := wpCompletion_isCATZeroSpace g
    have harmonic := surfaceRechart_harmonic hve hev iso.inner_mfderiv dim f hu
    obtain ⟨σ, hσ, hs⟩ := wp_harmonic_single_smooth_stratum (m := 4) f harmonic
      ⟨point, base, hpoint⟩
    refine ⟨σ, hσ, ?_⟩
    letI := (wpStratumKahlerData σ).2.charts
    exact hs.comp (hev.of_le le_top)
  obtain ⟨σ, hσ, hsmooth⟩ := hsingle
  refine Or.inr ⟨σ, hσ, hsmooth, ?_⟩
  intro γ
  rw [wpStratum_image_mcgCompletionAction]
  suffices ρ γ • σ = σ by rw [this]
  by_contra hne
  apply Set.disjoint_left.mp (wpStratum_pairwise_disjoint g hne) _ (hσ ⟨γ • base, rfl⟩)
  rw [← wpStratum_image_mcgCompletionAction]
  exact ⟨f base, hσ ⟨base, rfl⟩, (u.map_smul' γ base).symm⟩