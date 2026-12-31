-- theorem_surface: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_surface_8bd59d37) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti WeilPetersson TopologicalSpace
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

/-- The transverse-disk estimate of `transverse_disk_energy_excess`, with the Euclidean log-cylinder metric. -/
noncomputable def SurfaceDiskEnergyExcess {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (v : DiskSection 1 I) : Prop :=
  letI : NormedSpace ℝ ℂ := instInnerProductSpaceRealComplex.toNormedSpace
  letI := @instRiemannianBundleTangentSpaceRealModelWithCornersSelf ℂ
    Complex.instNormedAddCommGroup instInnerProductSpaceRealComplex
  letI := @instIsRiemannianManifoldModelWithCornersSelfReal ℂ
    Complex.instNormedAddCommGroup instInnerProductSpaceRealComplex
  letI := diskCylinderContinuousRiemannianBundle
  letI : EMetricSpace ℂ := Complex.instNormedField.toMetricSpace.toEMetricSpace
  letI : MeasurableSpace ℂ := Complex.measurableSpace
  ∃ hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) v.ambient,
    ∀ R : ℝ, 0 < R → R < 1 → ∃ A : ℝ,
      ∀ r : ℝ, 0 < r → r < R →
        let e := ksEnergy 𝓘(ℝ, ℂ) hv (diskAnnulusRect r R)
        let excess := e.toReal - circleEnergy I * Real.log (R / r)
        e < ⊤ ∧ 0 ≤ excess ∧ excess ≤ A

/-- Holomorphic disks transverse to the unique incident component of the SNC boundary. -/
noncomputable def IsSurfaceTransverseDisk {E S : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S] [ConnectedSpace S]
    {Q : SmoothQuasiProjectiveStructure E S} {C : QPCompactification Q}
    (B : C.SNCBoundary) (f : transverseUnitDisk → C.analyticSpace) : Prop :=
  letI : NormedSpace ℂ ℂ := NormedField.toNormedSpace
  letI : FiniteDimensional ℂ ℂ := Module.Finite.self ℂ
  C.IsHolomorphic (F := ℂ) f ∧
    (let o : transverseUnitDisk := ⟨0, Metric.mem_ball_self zero_lt_one⟩
     ∃ (j : Fin B.numComponents) (hj : f o ∈ B.component j)
       (χ : C.SNCBoundaryChart B.component (f o)),
       (∀ k : Fin B.numComponents, f o ∈ B.component k → k = j) ∧
       mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
         (fun z : transverseUnitDisk => χ.chart (f z) (χ.coordinate ⟨j, hj⟩)) o ≠ 0)

/-- The stratum regularity and disk test for the lift of a surface section. -/
noncomputable def HasSurfacePluriharmonicStratum {E : Type} {X G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [Group G] [MulAction G X] {g : ℕ} [Fact (2 ≤ g)]
    (ρ : G →* MappingClassGroup g)
    (u : letI := instWPMetricSpace g
      FlatBundleSection ((mcgCompletionAction g).comp ρ) X) : Prop :=
  letI := instWPMetricSpace g
  let ρZ := (mcgCompletionAction g).comp ρ
  ∃ (σ : Multicurve g) (hσ : Set.range u.lift ⊆ wpStratum σ),
    let L := wpStratumKahlerData σ
    let T := WPStratumModel L.1
    let Y := wpStratum σ
    letI := L.2.charts
    letI := L.2.properties.complexManifold
    letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, T) y) := ⟨L.2.metric⟩
    letI := L.2.properties.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
    let v : X → Y := fun x => ⟨u.lift x, hσ ⟨x, rfl⟩⟩
    IsKahlerPluriharmonicMap (E := E) (F := T) v ∧
    ((∃ z : UniformSpace.Completion (TeichmullerSpace g), ∀ x, u.lift x = z) ∨
      (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, T) ∞ v ∧
        ∀ γ : G, (ρZ γ) '' wpStratum σ = wpStratum σ))

theorem surfaceLift_lipschitzInCharts {E X Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [RiemannianBundle (fun point : X => TangentSpace 𝓘(ℝ, E) point)]
    [IsContinuousRiemannianBundle E (fun point : X => TangentSpace 𝓘(ℝ, E) point)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [MetricSpace Z] {lift : X → Z}
    (hlift : ∀ point : X, ∃ (U : Set X) (bound : NNReal),
      IsOpen U ∧ point ∈ U ∧ LipschitzOnWith bound lift U) (point : X) :
    ∃ (W : Set E) (bound : NNReal),
      IsOpen W ∧ extChartAt 𝓘(ℂ, E) point point ∈ W ∧
      W ⊆ (extChartAt 𝓘(ℂ, E) point).target ∧
      LipschitzOnWith bound (fun coord : E => lift ((extChartAt 𝓘(ℂ, E) point).symm coord)) W := by
  let chart := extChartAt 𝓘(ℝ, E) point
  let center := chart point
  change ∃ (W : Set E) (bound : NNReal), IsOpen W ∧ center ∈ W ∧ W ⊆ chart.target ∧
    LipschitzOnWith bound (lift ∘ chart.symm) W
  have hcenter : center ∈ chart.target := chart.map_source (mem_extChartAt_source point)
  have hopen : IsOpen chart.target := isOpen_extChartAt_target point
  have hsmooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 chart.symm center :=
    (contMDiffOn_extChartAt_symm point).contMDiffAt (hopen.mem_nhds hcenter)
  obtain ⟨radius, hradius, chartBound, hchart⟩ :=
    IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hsmooth
  obtain ⟨U, liftBound, hU, hpoint, hlocal⟩ := hlift point
  have hcenter_inv : chart.symm center = point := chart.left_inv (mem_extChartAt_source point)
  have hnear : chart.target ∩ chart.symm ⁻¹' U ∈ nhds center :=
    Filter.inter_mem (hopen.mem_nhds hcenter) (hsmooth.continuousAt.preimage_mem_nhds (by
      rw [hcenter_inv]
      exact hU.mem_nhds hpoint))
  obtain ⟨smaller, hsmaller, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨Metric.ball center (min radius smaller), liftBound * chartBound,
    Metric.isOpen_ball, Metric.mem_ball_self (lt_min hradius hsmaller), ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_right _ _)).trans (hsub.trans Set.inter_subset_left)
  · have hmaps : Set.MapsTo chart.symm (Metric.ball center (min radius smaller)) U := by
      intro coord hcoord
      have hmem := hsub (Metric.ball_subset_ball (min_le_right radius smaller) hcoord)
      exact hmem.2
    exact hlocal.comp (hchart.mono (Metric.ball_subset_ball (min_le_left _ _))) hmaps

section SurfaceAssembly

open Filter
open scoped BigOperators

variable {E S : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S] [ConnectedSpace S]
    {Q : SmoothQuasiProjectiveStructure E S} {C : QPCompactification Q}
    {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

set_option maxHeartbeats 1200000 in
theorem surfaceSNC_chart_differentiable (N : C.NormalTubes B) {point : C.analyticSpace}
    (χ : C.SNCBoundaryChart B.component point) :
    letI := N.ambientCharts
    MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin χ.reference.dim → ℂ) χ.chart χ.chart.source ∧
      MDifferentiableOn 𝓘(ℂ, Fin χ.reference.dim → ℂ) 𝓘(ℂ, ℂ × ℂ) χ.chart.symm χ.chart.target := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  have hId : C.IsHolomorphic (F := ℂ × ℂ) (id : C.analyticSpace → C.analyticSpace) :=
    (N.analytic_compatibility id).mp mdifferentiable_id
  have hint := ((qpSmoothProjective_holomorphic_iff C B.smooth id).mpr hId).2 χ.reference
  refine ⟨?_, ?_⟩
  · have hmaps : Set.MapsTo χ.reference.intrinsic χ.chart.source
        (χ.reference.intrinsic.target ∩ χ.reference.intrinsic.symm ⁻¹' χ.chart.source) := by
      intro pt hpt
      refine ⟨χ.reference.intrinsic.map_source (χ.source_subset hpt), ?_⟩
      change χ.reference.intrinsic.symm (χ.reference.intrinsic pt) ∈ χ.chart.source
      rwa [χ.reference.intrinsic.left_inv (χ.source_subset hpt)]
    exact (χ.forward_holomorphic.comp (hint.mono χ.source_subset) hmaps).congr
      (fun pt hpt => congrArg χ.chart (χ.reference.intrinsic.left_inv (χ.source_subset hpt)).symm)
  · let U : Opens (Fin χ.reference.dim → ℂ) := ⟨χ.chart.target, χ.chart.open_target⟩
    let f : U → C.analyticSpace := fun coord => χ.chart.symm coord
    have hholo : C.IsHolomorphic (F := Fin χ.reference.dim → ℂ) f := by
      intro coord
      exact ((χ.inverse_holomorphic coord coord.property).mdifferentiableAt
        (χ.chart.open_target.mem_nhds coord.property)).comp coord
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    have hsm : ContMDiff 𝓘(ℂ, Fin χ.reference.dim → ℂ) 𝓘(ℂ, ℂ × ℂ) 1 f :=
      ((N.analytic_compatibility f).mpr hholo).contMDiff
    intro coord hcoord
    have hlocal : ContMDiffAt 𝓘(ℂ, Fin χ.reference.dim → ℂ) 𝓘(ℂ, ℂ × ℂ) 1
        χ.chart.symm coord :=
      contMDiffAt_subtype_iff.mp (hsm.contMDiffAt (x := (⟨coord, hcoord⟩ : U)))
    exact (hlocal.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt

set_option maxHeartbeats 1200000 in
theorem surfaceSNC_chart_second (N : C.NormalTubes B) {point : C.analyticSpace}
    (χ : C.SNCBoundaryChart B.component point) (j : {j : Fin B.numComponents // point ∈ B.component j}) :
    letI := N.ambientCharts
    ∃ ψ : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ),
      ψ.source = χ.chart.source ∧ ψ point = 0 ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ψ ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ψ.symm ψ.target ∧
      ∀ pt, (ψ pt).2 = χ.chart pt (χ.coordinate j) := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  obtain ⟨hχ, hχinv⟩ := surfaceSNC_chart_differentiable N χ
  let D : PartialDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin χ.reference.dim → ℂ)
      C.analyticSpace (Fin χ.reference.dim → ℂ) 1 :=
    { toPartialEquiv := χ.chart.toPartialEquiv
      open_source := χ.chart.open_source
      open_target := χ.chart.open_target
      contMDiffOn_toFun := hχ.contMDiffOn χ.chart.open_source
      contMDiffOn_invFun := hχinv.contMDiffOn χ.chart.open_target }
  have hdim : χ.reference.dim = 2 := by
    have h := (D.isLocalDiffeomorphAt _ _ _ χ.center_mem).finrank_eq one_ne_zero
    simpa [Module.finrank_prod, Module.finrank_pi] using h.symm
  let idx : Fin 2 ≃ Fin χ.reference.dim :=
    (finCongr hdim.symm).trans (Equiv.swap ((finCongr hdim.symm) 1) (χ.coordinate j))
  have hidx : idx 1 = χ.coordinate j := by simp [idx]
  let T : (Fin χ.reference.dim → ℂ) ≃L[ℂ] ℂ × ℂ :=
    ((LinearEquiv.piCongrLeft ℂ (fun _ : Fin χ.reference.dim => ℂ) idx).symm.trans
      (LinearEquiv.finTwoArrow ℂ ℂ)).toContinuousLinearEquiv
  let ψ := χ.chart.transHomeomorph T.toHomeomorph
  refine ⟨ψ, rfl, ?_, ?_, ?_, ?_⟩
  · change T (χ.chart point) = 0
    rw [χ.center_zero, map_zero]
  · have hT : MDifferentiable 𝓘(ℂ, Fin χ.reference.dim → ℂ) 𝓘(ℂ, ℂ × ℂ) T :=
      T.toContinuousLinearMap.differentiable.mdifferentiable
    exact hT.comp_mdifferentiableOn hχ
  · have hT : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin χ.reference.dim → ℂ) T.symm :=
      T.symm.toContinuousLinearMap.differentiable.mdifferentiable
    exact hχinv.comp hT.mdifferentiableOn (fun _ h => h)
  · intro pt
    change χ.chart pt (idx 1) = _
    rw [hidx]

set_option maxHeartbeats 1200000 in
theorem surfaceTransverseDisk_chart (N : C.NormalTubes B)
    (f : transverseUnitDisk → C.analyticSpace) (hf : IsSurfaceTransverseDisk B f) :
    letI := N.ambientCharts
    let o : transverseUnitDisk := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ∃ ψ : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ),
      f o ∈ ψ.source ∧ ψ (f o) = 0 ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ψ ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ψ.symm ψ.target ∧
      (∀ pt ∈ ψ.source, pt ∈ C.boundary ↔ (ψ pt).2 = 0) ∧
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : transverseUnitDisk => (ψ (f z)).2) o ≠ 0 := by
  letI := N.ambientCharts
  obtain ⟨j, hj, χ, huniq, hderiv⟩ := hf.2
  obtain ⟨ψ, hsource, hzero, hψ, hψinv, hcoord⟩ := surfaceSNC_chart_second N χ ⟨j, hj⟩
  refine ⟨ψ, hsource.symm ▸ χ.center_mem, hzero, hψ, hψinv, ?_, ?_⟩
  · intro pt hpt
    have hpt' : pt ∈ χ.chart.source := hsource ▸ hpt
    have heq : pt ∈ B.component j ↔ χ.chart pt (χ.coordinate ⟨j, hj⟩) = 0 :=
      ⟨fun h => (χ.component_eq ⟨j, hj⟩ pt).mp (fun _ => h),
        fun h => (χ.component_eq ⟨j, hj⟩ pt).mpr h hpt'⟩
    rw [hcoord, ← heq, B.boundary_eq]
    refine ⟨?_, fun h => Set.mem_iUnion.mpr ⟨j, h⟩⟩
    intro hb
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hb
    by_cases hmem : f ⟨0, Metric.mem_ball_self zero_lt_one⟩ ∈ B.component l
    · rwa [huniq l hmem] at hl
    · exact (Set.disjoint_left.mp (χ.absent l hmem) hl (hsource ▸ hpt)).elim
  · rw [show (fun z : transverseUnitDisk => (ψ (f z)).2) =
      fun z => χ.chart (f z) (χ.coordinate ⟨j, hj⟩) from funext fun z => hcoord (f z)]
    exact hderiv

theorem surfaceCover_countableGroup {G : Type*} [Group G] {Λ : Finset G}
    (hgen : Subgroup.closure (Λ : Set G) = ⊤) : Countable G := by
  letI : Countable (FreeGroup ↥(Λ : Set G)) := by
    unfold FreeGroup
    infer_instance
  apply Function.Surjective.countable (f := FreeGroup.lift (Subtype.val : ↥(Λ : Set G) → G))
  exact FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (by simpa using hgen)

theorem surfaceCover_topology {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [Group G] [MulAction G X] [Countable G]
    {proj : X → Y} (hp : IsQuotientCoveringMap proj G) :
    T2Space X ∧ SecondCountableTopology X := by
  classical
  refine ⟨t2Space_iff_nhds.mpr ?_, ?_⟩
  · intro x y hne
    by_cases h : proj x = proj y
    · obtain ⟨U, V, hU, hV, hx, hy, hdis⟩ := hp.isCoveringMap.isSeparatedMap x y h hne
      exact ⟨U, hU.mem_nhds hx, V, hV.mem_nhds hy, hdis⟩
    · obtain ⟨U, V, hU, hV, hx, hy, hdis⟩ := t2_separation h
      exact ⟨_, (hU.preimage hp.continuous).mem_nhds hx,
        _, (hV.preimage hp.continuous).mem_nhds hy, hdis.preimage proj⟩
  · have hc : IsCoveringMap proj := hp.isCoveringMap
    choose hd V hmem hV hpre H _ using fun y => hc y
    obtain ⟨T, hT, hcover⟩ := _root_.countable_cover_nhds fun y => (hV y).mem_nhds (hmem y)
    letI : Countable T := hT.to_subtype
    letI (i : T) : SecondCountableTopology (proj ⁻¹' V i : Set X) := by
      letI := hd i
      letI : Countable (proj ⁻¹' {i.1} : Set X) :=
        Countable.of_equiv G (hp.fiberEquivGroup ⟨(hp.surjective i).choose,
          (hp.surjective i).choose_spec⟩).symm
      exact (H i).secondCountableTopology
    apply secondCountableTopology_of_countable_cover (U := fun i : T => proj ⁻¹' V i) (fun i => hpre i)
    apply Set.eq_univ_of_forall
    intro x
    have hx := hcover.ge (Set.mem_univ (proj x))
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hyt, hyv⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hyt⟩, hyv⟩

set_option maxHeartbeats 1200000 in
theorem surfaceCover_measurableDomain {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] [Group G] [MulAction G X]
    {proj : X → Y} (hp : IsQuotientCoveringMap proj G) (μ : Measure X) :
    ∃ F : Set X, IsFundamentalDomain G F μ := by
  classical
  let localHomeo := hp.isCoveringMap.isLocalHomeomorph
  let inv (y : Y) := localHomeo.localInverseAt (hp.surjective y).choose
  let V (y : Y) := (inv y).source
  have hv (y : Y) : y ∈ V y := by
    have h := localHomeo.apply_self_mem_localInverseAt_source (x := (hp.surjective y).choose)
    rw [(hp.surjective y).choose_spec] at h
    exact h
  have hV (y : Y) : IsOpen (V y) := (inv y).open_source
  obtain ⟨T, hT, hcover⟩ := _root_.countable_cover_nhds (fun y => (hV y).mem_nhds (hv y))
  letI : Countable T := hT.to_subtype
  let rank : T ↪ ℕ := (nonempty_embedding_nat T).some
  let piece (i : T) : Set X := (inv i).target \
    proj ⁻¹' (⋃ j : {j : T // rank j < rank i}, V j.1.1)
  let F : Set X := ⋃ i : T, piece i
  refine ⟨F, IsFundamentalDomain.mk' ?_ ?_⟩
  · refine (MeasurableSet.iUnion fun i : T =>
      (inv i).open_target.measurableSet.diff ?_).nullMeasurableSet
    exact ((isOpen_iUnion fun j : {j : T // rank j < rank i} => hV j.1.1).preimage
      hp.continuous).measurableSet
  · have hproj_inj : Set.InjOn proj F := by
      intro a ha b hb hab
      obtain ⟨i, hi⟩ : ∃ i : T, a ∈ piece i := Set.mem_iUnion.mp ha
      obtain ⟨j, hj⟩ : ∃ j : T, b ∈ piece j := Set.mem_iUnion.mp hb
      have hpi : proj a ∈ V i := by
        rw [← congrFun (localHomeo.localInverseAt_symm (hp.surjective i).choose) a]
        exact (inv i).map_target hi.1
      have hpj : proj b ∈ V j := by
        rw [← congrFun (localHomeo.localInverseAt_symm (hp.surjective j).choose) b]
        exact (inv j).map_target hj.1
      have hsame : rank i = rank j := le_antisymm
        (le_of_not_gt fun hlt => hi.2 (Set.mem_iUnion.mpr ⟨⟨j, hlt⟩, hab.symm ▸ hpj⟩))
        (le_of_not_gt fun hlt => hj.2 (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hab ▸ hpi⟩))
      have hij := rank.injective hsame
      subst j
      exact localHomeo.injOn_localInverseAt_target hi.1 hj.1 hab
    intro x
    have hx : ∃ i : T, proj x ∈ V i := by
      have := hcover.ge (Set.mem_univ (proj x))
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp this
      obtain ⟨hT, hV⟩ := Set.mem_iUnion.mp hy
      exact ⟨⟨y, hT⟩, hV⟩
    let good (n : ℕ) := ∃ i : T, rank i = n ∧ proj x ∈ V i
    have hex : ∃ n, good n := by
      obtain ⟨i, hi⟩ := hx
      exact ⟨rank i, i, rfl, hi⟩
    obtain ⟨i, hi, hpi⟩ := Nat.find_spec hex
    let y := inv i (proj x)
    have hy : proj y = proj x := localHomeo.apply_localInverseAt_of_mem hpi
    have hyF : y ∈ F := by
      refine Set.mem_iUnion.mpr ⟨i, (inv i).map_source hpi, ?_⟩
      intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact (Nat.find_min hex (j.2.trans_eq hi)) ⟨j.1, rfl, hy ▸ hj⟩
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp hy
    have hγF : γ • x ∈ F := by
      change γ • x = y at hγ
      rwa [hγ]
    refine ⟨γ, hγF, fun δ hδ => ?_⟩
    haveI := hp.isCancelSMul
    exact IsCancelSMul.right_cancel δ γ x
      (hproj_inj hδ hγF ((hp.map_smul δ).trans (hp.map_smul γ).symm))

theorem surfaceReduced_of_chart {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    (chart : OpenPartialHomeomorph A (ℂ × ℂ))
    (hchart : MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) chart chart.source)
    (hinv : MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) chart.symm chart.target)
    (coord : (ℂ × ℂ) →L[ℂ] ℂ) (hcoord : coord ≠ 0) {D : Set A}
    (hzero : ∀ x ∈ chart.source, coord (chart x) = 0 ↔ x ∈ D) :
    IsReducedHypersurfaceEquation (E := ℂ × ℂ) D chart.source (coord ∘ chart) := by
  have hlinear : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) coord :=
    coord.differentiable.mdifferentiable
  have hmap := hlinear.comp_mdifferentiableOn hchart
  refine ⟨chart.open_source, hmap, hzero, ?_⟩
  rintro x ⟨hx, _⟩ hd
  have ht := chart.map_source hx
  have heq : ((coord ∘ chart) ∘ chart.symm) =ᶠ[nhds (chart x)] coord := by
    filter_upwards [chart.open_target.mem_nhds ht] with y hy
    exact congrArg coord (chart.right_inv hy)
  have hd' : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (coord ∘ chart)
      (chart.symm (chart x)) := by
    rw [chart.left_inv hx]
    exact hmap.mdifferentiableAt (chart.open_source.mem_nhds hx)
  have hcomp := mfderiv_comp (chart x) hd'
    (hinv.mdifferentiableAt (chart.open_target.mem_nhds ht))
  rw [chart.left_inv hx, hd] at hcomp
  have hc' : mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ((coord ∘ chart) ∘ chart.symm) (chart x) = 0 :=
    hcomp.trans (ContinuousLinearMap.zero_comp _)
  apply hcoord
  rw [mfderiv_eq_fderiv, heq.fderiv_eq, coord.fderiv] at hc'
  exact hc'

theorem surfaceDivisor_reduced (N : C.NormalTubes B) (j : Fin B.numComponents) :
    letI := N.ambientCharts
    ∀ x ∈ B.component j, ∃ U f, x ∈ U ∧
      IsReducedHypersurfaceEquation (E := ℂ × ℂ) (B.component j) U f := by
  letI := N.ambientCharts
  intro x hx
  have hb : x ∈ C.boundary := B.boundary_eq.symm ▸ Set.mem_iUnion.mpr ⟨j, hx⟩
  let χ := (B.localChart x hb).some
  obtain ⟨ψ, hsource, _, hψ, hinv, hcoord⟩ := surfaceSNC_chart_second N χ ⟨j, hx⟩
  refine ⟨ψ.source, (ContinuousLinearMap.snd ℂ ℂ ℂ) ∘ ψ, hsource.symm ▸ χ.center_mem,
    surfaceReduced_of_chart ψ hψ hinv (ContinuousLinearMap.snd ℂ ℂ ℂ) ?_ ?_⟩
  · intro h
    have := DFunLike.congr_fun h ((0 : ℂ), (1 : ℂ))
    simpa using this
  · intro y hy
    change (ψ y).2 = 0 ↔ _
    rw [hcoord]
    exact ⟨fun h => (χ.component_eq ⟨j, hx⟩ y).mpr h (hsource ▸ hy),
      fun h => (χ.component_eq ⟨j, hx⟩ y).mp (fun _ => h)⟩

set_option maxHeartbeats 1200000 in
noncomputable def surfaceNorm_of_partition {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace A] [ChartedSpace F A] [IsManifold 𝓘(ℂ, F) ⊤ A]
    {D : Set A} (line : HolomorphicLineBundleAtlas F A) (σ : ∀ x, line.Fiber x)
    (equation : line.Index → A → ℂ)
    (hreduced : ∀ i, IsReducedHypersurfaceEquation (E := F) D (line.domain i) (equation i))
    (hsec : ∀ i x (hx : x ∈ line.domain i), σ x = line.frame i x hx (equation i x))
    (heq : ∀ i j x, x ∈ line.domain i ∩ line.domain j →
      line.transition i j x * equation j x = equation i x)
    (φ : SmoothPartitionOfUnity line.Index 𝓘(ℝ, F) A Set.univ)
    (hφ : φ.IsSubordinate line.domain) : PoincareSectionNorm (F := F) D := by
  classical
  let weight (j : line.Index) (x : A) : ℝ :=
    ∑ᶠ i, φ i x • Complex.normSq (line.transition i j x)
  have htrans (i j l : line.Index) (x : A)
      (hi : x ∈ line.domain i) (hj : x ∈ line.domain j) (hl : x ∈ line.domain l) :
      line.transition i l x = line.transition i j x * line.transition j l x := by
    letI := line.frameLinear x
    letI := line.frameModule x
    apply (line.frame i x hi).injective
    have hil := line.transition_frame i l x hi hl 1
    have hjl := line.transition_frame j l x hj hl 1
    have hij := line.transition_frame i j x hi hj (line.transition j l x)
    simp only [mul_one] at hil hjl
    exact hil.symm.trans (hjl.trans hij)
  have hweight (j l : line.Index) (x : A) (hx : x ∈ line.domain j ∩ line.domain l) :
      weight l x = Complex.normSq (line.transition j l x) * weight j x := by
    rw [show weight l x = ∑ᶠ i, φ i x • Complex.normSq (line.transition i l x) from rfl]
    unfold weight
    rw [mul_finsum]
    congr 1
    funext i
    by_cases hi : φ i x = 0
    · simp [hi]
    · have hmem : x ∈ line.domain i := hφ i (subset_closure hi)
      rw [htrans i j l x hmem hx.1 hx.2, Complex.normSq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hproduct (j l : line.Index) (x : A) (hx : x ∈ line.domain j ∩ line.domain l) :
      Complex.normSq (equation j x) * weight j x = Complex.normSq (equation l x) * weight l x := by
    rw [← heq j l x hx, Complex.normSq_mul, hweight j l x hx]
    ring
  let index (x : A) := (line.covers x).choose
  refine
    { line := line
      definingSection := σ
      equation := equation
      reduced := hreduced
      section_eq := hsec
      weight := weight
      weight_smooth := ?_
      weight_pos := ?_
      weight_transition := hweight
      normSq := fun x => Complex.normSq (equation (index x) x) * weight (index x) x
      normSq_eq := fun j x hx => hproduct (index x) j x ⟨(line.covers x).choose_spec, hx⟩ }
  · intro j x hx
    apply ContMDiffAt.contMDiffWithinAt
    refine φ.contMDiffAt_finsum fun i hxi => ?_
    have hh : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ∞ (line.transition i j) x :=
      ((line.holomorphic_transition i j).contMDiffOn
      ((line.isOpen_domain i).inter (line.isOpen_domain j))).contMDiffAt
      (((line.isOpen_domain i).inter (line.isOpen_domain j)).mem_nhds ⟨hφ i hxi, hx⟩)
    have hsq : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
      change ContDiff ℝ ∞ (fun z : ℂ => Complex.reCLM z * Complex.reCLM z +
        Complex.imCLM z * Complex.imCLM z)
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact hsq.contMDiff.contMDiffAt.comp x (hh.restrictScalars ℝ)
  · intro j x hx
    exact φ.finsum_smul_mem_convex (g := fun i y => Complex.normSq (line.transition i j y))
      (Set.mem_univ x)
      (fun i hi => Complex.normSq_pos.mpr (line.transition_ne_zero i j x
        ⟨hφ i (subset_closure hi), hx⟩)) (convex_Ioi (0 : ℝ))

theorem surfacePartition_with_unit_regions {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [ChartedSpace F A] [IsManifold 𝓘(ℝ, F) ∞ A] {ι : Type*} {α : Type*} [Finite α]
    (U : ι → Set A) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (special : α → ι) (K : α → Set A) (hK : ∀ p, IsClosed (K p))
    (hsub : ∀ p, K p ⊆ U (special p))
    (hsep : ∀ p q, p ≠ q → Disjoint (K p) (U (special q))) :
    ∃ φ : SmoothPartitionOfUnity ι 𝓘(ℝ, F) A Set.univ,
      φ.IsSubordinate U ∧ ∀ p x, x ∈ K p → ∀ i, i ≠ special p → φ i x = 0 := by
  classical
  let V (i : ι) := if i ∈ Set.range special then U i else U i \ ⋃ p, K p
  have hopen (i : ι) : IsOpen (V i) := by
    by_cases hi : i ∈ Set.range special
    · simpa only [V, if_pos hi] using hU i
    · simpa only [V, if_neg hi, Set.sdiff_eq] using
        (hU i).inter (isClosed_iUnion_of_finite hK).isOpen_compl
  have hVsub (i : ι) : V i ⊆ U i := by
    by_cases hi : i ∈ Set.range special
    · simp only [V, if_pos hi, Set.Subset.rfl]
    · simp only [V, if_neg hi, Set.diff_subset]
  have hVcov : (Set.univ : Set A) ⊆ ⋃ i, V i := by
    intro x _
    by_cases hk : x ∈ ⋃ p, K p
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hk
      exact Set.mem_iUnion.mpr ⟨special p, by
        simpa only [V, if_pos (Set.mem_range_self p)] using hsub p hp⟩
    · obtain ⟨i, hi⟩ := hcover x
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      by_cases his : i ∈ Set.range special
      · simpa only [V, if_pos his] using hi
      · simpa only [V, if_neg his] using (show x ∈ U i \ ⋃ p, K p from ⟨hi, hk⟩)
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, F) isClosed_univ V hopen hVcov
  refine ⟨φ, fun i => (hφ i).trans (hVsub i), ?_⟩
  intro p x hx i hi
  by_contra hnonzero
  have hmem := hφ i (subset_closure hnonzero)
  by_cases his : i ∈ Set.range special
  · obtain ⟨q, rfl⟩ := his
    have hne : p ≠ q := fun h => hi (by rw [h])
    exact Set.disjoint_left.mp (hsep p q hne) hx (hVsub _ hmem)
  · have hmem' : x ∈ U i \ ⋃ p, K p := by simpa only [V, if_neg his] using hmem
    exact hmem'.2 (Set.mem_iUnion.mpr ⟨p, hx⟩)

set_option maxHeartbeats 1500000 in
theorem surfaceKahler_of_potentials {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace A] [ChartedSpace F A] [IsManifold 𝓘(ℂ, F) ⊤ A]
    [IsManifold 𝓘(ℝ, F) ∞ A]
    {ι : Type*} (U : ι → Set A) (pot : ι → A → ℝ)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (pot i) (U i))
    (hover : ∀ i j x, x ∈ U i → x ∈ U j →
      manifoldLeviForm F (pot i) x = manifoldLeviForm F (pot j) x)
    (hpos : ∀ i x, x ∈ U i → ∀ v : F, v ≠ 0 →
      0 < poincareLeviTwoFormValue (pot i) x v (Complex.I • v)) :
    ∃ form : SmoothTwoForm 𝓘(ℝ, F) A,
      form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F A) := by
  classical
  let index (x : A) := (hcov x).choose
  let ω₀ : RoughForm 𝓘(ℝ, F) A ℝ 2 := fun x => poincareRoughLevi (pot (index x)) x
  have hrestrict (i : ι) (x : A) (hx : x ∈ U i) : ω₀ x = poincareRoughLevi (pot i) x := by
    apply ContinuousAlternatingMap.ext
    intro vec
    have hvec : vec = ![vec 0, vec 1] := by
      funext k
      fin_cases k <;> rfl
    rw [hvec]
    change poincareRoughLevi (pot (index x)) x ![vec 0, vec 1] = _
    rw [poincareRoughLevi_eval (ho (index x)) (hcov x).choose_spec (hsm (index x)) (vec 0) (vec 1),
      poincareRoughLevi_eval (ho i) hx (hsm i) (vec 0) (vec 1)]
    unfold poincareLeviTwoFormValue
    rw [hover (index x) i x (hcov x).choose_spec hx]
  have hsmooth : IsSmoothForm 𝓘(ℝ, F) ∞ ω₀ := by
    apply (isSmoothForm_def _ _).mpr
    intro x
    obtain ⟨i, hx⟩ := hcov x
    apply (poincareRoughLevi_smoothAt (ho i) hx (hsm i)).congr_of_eventuallyEq
    filter_upwards [(ho i).mem_nhds hx] with y hy
    rw [hrestrict i y hy]
  let form : SmoothTwoForm 𝓘(ℝ, F) A := ⟨ω₀, hsmooth⟩
  have hval (i : ι) (x : A) (hx : x ∈ U i) (left right : F) :
      poincareTwoFormValue form x left right = poincareLeviTwoFormValue (pot i) x left right := by
    change ω₀ x ![left, right] = _
    rw [hrestrict i x hx, poincareRoughLevi_eval (ho i) hx (hsm i)]
  refine ⟨form, SmoothTwoForm.isKahler_ofComplexManifold_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · apply (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero form).mpr
    intro x
    obtain ⟨i, hx⟩ := hcov x
    have heq : ∀ᶠ y in nhds x, ω₀ y =
        ((-(1 / 4) : ℝ) • mextDerivWithin (poincareRoughDC (pot i)) (U i)) y := by
      filter_upwards [(ho i).mem_nhds hx] with y hy
      rw [hrestrict i y hy]
      simp only [poincareRoughLevi, Pi.smul_apply,
        mextDerivWithin_of_mem_nhds ((ho i).mem_nhds hy)]
    change mextDeriv ω₀ x = 0
    rw [mextDeriv_congr_of_eventuallyEq heq, ← mextDerivWithin_of_mem_nhds ((ho i).mem_nhds hx),
      mextDerivWithin_smul _ ((ho i).uniqueMDiffOn x hx)]
    rw [mextDerivWithin_mextDerivWithin _ ((poincareDCSmoothOn (ho i) (hsm i)).of_le (by simp))
      (ho i).uniqueMDiffOn (by rw [(ho i).interior_eq]; exact subset_closure) hx, smul_zero]
  · let rotate (v : F) := Complex.I • v
    intro x left right
    obtain ⟨i, hx⟩ := hcov x
    change poincareTwoFormValue form x (rotate left) (rotate right) =
      poincareTwoFormValue form x left right
    exact (hval i x hx (rotate left) (rotate right)).trans
      ((poincareLeviInvariant (F := F) (pot i) x left right).trans (hval i x hx left right).symm)
  · let rotate (v : F) := Complex.I • v
    intro x v hv
    obtain ⟨i, hx⟩ := hcov x
    change 0 < poincareTwoFormValue form x v (rotate v)
    exact lt_of_lt_of_eq (hpos i x hx v hv) (hval i x hx v (rotate v)).symm

set_option maxHeartbeats 800000 in
theorem surfaceLevi_log_norm_pos {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (point vec : F) (hvec : vec ≠ 0) :
    0 < poincareLeviTwoFormValue (fun z : F => Real.log (1 + ‖z‖ ^ 2))
      point vec (Complex.I • vec) := by
  letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  let height (z : F) : ℝ := 1 + ‖z‖ ^ 2
  have hs : ContDiff ℝ ∞ height := contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hpos : 0 < height point := by dsimp [height]; positivity
  let bilinear : F →L[ℝ] (F →L[ℝ] ℝ) := innerSL ℝ
  let deriv : F →L[ℝ] (F →L[ℝ] ℝ) := (2 : ℝ) • bilinear
  have hdiff : fderiv ℝ height = (deriv : F → F →L[ℝ] ℝ) := by
    funext z
    have hz : fderiv ℝ height z = (2 : ℕ) • bilinear z :=
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).fderiv
    rw [hz]
    change (2 : ℕ) • bilinear z = ((2 : ℝ) • bilinear) z
    rw [ContinuousLinearMap.smul_apply, two_smul ℝ, two_nsmul]
  have hfirst (v : F) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) height point v =
      2 * (inner ℂ point v).re := by
    rw [mfderiv_eq_fderiv, hdiff]
    rfl
  have hsecond (u v : F) : fderiv ℝ (fderiv ℝ height) point u v =
      2 * (inner ℂ u v).re := by
    rw [hdiff, deriv.fderiv]
    rfl
  have hheight : poincareLeviTwoFormValue height point vec (Complex.I • vec) = ‖vec‖ ^ 2 := by
    have hre (z : F) : (inner ℂ z z).re = ‖z‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
    unfold poincareLeviTwoFormValue
    rw [manifoldLeviForm_eq_leviForm, map_smul]
    change (Complex.I * leviForm height point vec vec).im = _
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      re_leviForm_apply, hsecond, hsecond, hre vec, hre (Complex.I • vec), norm_smul,
      Complex.norm_I, one_mul]
    ring
  have hrot : Complex.I • (Complex.I • vec) = -vec := by simp [smul_smul]
  have hcs : (inner ℂ point vec).re ^ 2 + (inner ℂ point vec).im ^ 2 ≤
      ‖point‖ ^ 2 * ‖vec‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (inner ℂ point vec))
      (norm_inner_le_norm (𝕜 := ℂ) point vec) 2
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith only [h]
  have hsplit := poincareLeviLogSplit (hs.contMDiff.contMDiffAt (x := point)) hpos
    vec (Complex.I • vec)
  let df : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) height point
  change -poincareLeviTwoFormValue (Real.log ∘ height) point vec (Complex.I • vec) =
    (df (Complex.I • vec) * df (Complex.I • vec) - df vec * df (Complex.I • (Complex.I • vec))) /
      (4 * height point ^ 2) - poincareLeviTwoFormValue height point vec (Complex.I • vec) /
        height point at hsplit
  have hdf (v : F) : df v = 2 * (inner ℂ point v).re := hfirst v
  simp only [hrot, hdf, inner_smul_right, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.neg_re, hheight] at hsplit
  change 0 < poincareLeviTwoFormValue (Real.log ∘ height) point vec (Complex.I • vec)
  have hn : 0 < ‖vec‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvec)
  have hden : 0 < height point ^ 2 := sq_pos_of_pos hpos
  have hlt : (inner ℂ point vec).re ^ 2 + (inner ℂ point vec).im ^ 2 <
      ‖vec‖ ^ 2 * height point := by
    dsimp [height]
    nlinarith only [hcs, hn]
  have hbound : ((inner ℂ point vec).re ^ 2 + (inner ℂ point vec).im ^ 2) /
      height point ^ 2 < ‖vec‖ ^ 2 / height point := by
    apply (div_lt_iff₀ hden).2
    convert hlt using 1
    field_simp
  have hring : ((2 * -(inner ℂ point vec).im) * (2 * -(inner ℂ point vec).im) -
      (2 * (inner ℂ point vec).re) * -(2 * (inner ℂ point vec).re)) /
      (4 * height point ^ 2) =
      ((inner ℂ point vec).re ^ 2 + (inner ℂ point vec).im ^ 2) / height point ^ 2 := by ring
  have hneg : 2 * (inner ℂ point (-vec)).re = -(2 * (inner ℂ point vec).re) := by
    rw [inner_neg_right, Complex.neg_re]
    ring
  rw [hneg, hring] at hsplit
  linarith only [hbound, hsplit]

def surfaceAffineRepresentative {n : ℕ} (i : Fin (n + 1))
    (p : Projectivization ℂ (Fin (n + 1) → ℂ)) : Fin (n + 1) → ℂ :=
  Fin.insertNth (α := fun _ => ℂ) i 1 (Projectivization.affineChart i p)

noncomputable def surfaceAffineHeight {n : ℕ} (i : Fin (n + 1))
    (p : Projectivization ℂ (Fin (n + 1) → ℂ)) : ℝ :=
  ∑ j, Complex.normSq (surfaceAffineRepresentative i p j)

theorem surfaceAffineHeight_eq {n : ℕ} (i : Fin (n + 1))
    (p : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    surfaceAffineHeight i p = 1 +
      ‖(PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
        (Projectivization.affineChart i p)‖ ^ 2 := by
  unfold surfaceAffineHeight
  rw [Fin.sum_univ_succAbove _ i, EuclideanSpace.norm_sq_eq]
  simp [surfaceAffineRepresentative, Complex.sq_norm]

theorem surfaceAffineHeight_overlap {n : ℕ} {i j : Fin (n + 1)}
    {p : Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hi : p ∈ Projectivization.affineOpen i) (hj : p ∈ Projectivization.affineOpen j) :
    surfaceAffineRepresentative i p j ≠ 0 ∧
      surfaceAffineHeight i p =
        Complex.normSq (surfaceAffineRepresentative i p j) * surfaceAffineHeight j p := by
  have hi' := (Projectivization.mem_affineOpen_iff i p).mp hi
  have hj' := (Projectivization.mem_affineOpen_iff j p).mp hj
  have hrep (k : Fin (n + 1)) : surfaceAffineRepresentative i p k =
      surfaceAffineRepresentative i p j * surfaceAffineRepresentative j p k := by
    unfold surfaceAffineRepresentative
    rw [← Projectivization.rep_div_rep_eq_insertNth_affineChart k hi,
      ← Projectivization.rep_div_rep_eq_insertNth_affineChart j hi,
      ← Projectivization.rep_div_rep_eq_insertNth_affineChart k hj]
    field_simp
  constructor
  · unfold surfaceAffineRepresentative
    rw [← Projectivization.rep_div_rep_eq_insertNth_affineChart j hi]
    exact div_ne_zero hj' hi'
  · unfold surfaceAffineHeight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [hrep k, Complex.normSq_mul])

set_option maxHeartbeats 1600000 in
theorem surfaceKahler_of_projective_immersion {A F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace A] [ChartedSpace F A]
    [IsManifold 𝓘(ℂ, F) ⊤ A] [IsManifold 𝓘(ℝ, F) ∞ A] {n : ℕ}
    (f : A → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) f x)) :
    ∃ form : SmoothTwoForm 𝓘(ℝ, F) A,
      form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F A) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let U (i : Fin (n + 1)) := f ⁻¹' Projectivization.affineOpen i
  let affine (i : Fin (n + 1)) := e ∘ Projectivization.affineChart i ∘ f
  let pot (i : Fin (n + 1)) (x : A) := Real.log (surfaceAffineHeight i (f x))
  let φ (z : EuclideanSpace ℂ (Fin n)) := Real.log (1 + ‖z‖ ^ 2)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.add (contDiff_id.norm_sq ℝ)).log
    (fun z => by change (1 : ℝ) + ‖z‖ ^ 2 ≠ 0; positivity)
  have ho (i : Fin (n + 1)) : IsOpen (U i) :=
    (Projectivization.isOpen_affineOpen i).preimage hf.continuous
  have hcov (x : A) : ∃ i, x ∈ U i := Projectivization.exists_mem_affineOpen (f x)
  have hpot (i : Fin (n + 1)) : pot i = φ ∘ affine i := by
    funext x
    exact congrArg Real.log (surfaceAffineHeight_eq i (f x))
  have ha (i : Fin (n + 1)) :
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ (affine i) (U i) :=
    e.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn
      ((Projectivization.contMDiffOn_affineChart i ∞).comp hf.contMDiff.contMDiffOn
        (Set.mapsTo_preimage _ _))
  have hsm (i : Fin (n + 1)) : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (pot i) (U i) := by
    rw [hpot]
    exact hφ.contMDiff.comp_contMDiffOn ((ha i).restrictScalars ℝ)
  refine surfaceKahler_of_potentials U pot ho hcov hsm ?_ ?_
  · intro i j x hxi hxj
    let c (y : A) := surfaceAffineRepresentative i (f y) j
    have hc : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, ℂ) 2 c x := by
      exact (contDiff_apply ℂ (fun _ : Fin (n + 1) => ℂ) j).contMDiff.contMDiffAt.comp x
        (((Projectivization.contMDiffOn_insertNth_affineChart i 2).contMDiffAt
          ((Projectivization.isOpen_affineOpen i).mem_nhds hxi)).comp x hf.contMDiff.contMDiffAt)
    have hn := (surfaceAffineHeight_overlap hxi hxj).1
    have heq : pot i =ᶠ[nhds x] (fun y => Real.log (Complex.normSq (c y))) + pot j := by
      filter_upwards [(ho i).mem_nhds hxi, (ho j).mem_nhds hxj] with y hiy hjy
      obtain ⟨hne, hmul⟩ := surfaceAffineHeight_overlap hiy hjy
      have hpos : 0 < surfaceAffineHeight j (f y) := by rw [surfaceAffineHeight_eq]; positivity
      change Real.log (surfaceAffineHeight i (f y)) =
        Real.log (Complex.normSq (c y)) + Real.log (surfaceAffineHeight j (f y))
      rw [hmul, Real.log_mul ((Complex.normSq_pos.mpr hne).ne') hpos.ne']
    rw [manifoldLeviForm_congr_of_eventuallyEq heq,
      manifoldLeviForm_add (poincareLogNormSmoothAt hc hn)
        (((hsm j).contMDiffAt ((ho j).mem_nhds hxj)).of_le (by simp)),
      poincareLeviLogNorm hc hn, zero_add]
  · intro i x hx v hv
    have ha' := ((ha i).contMDiffAt ((ho i).mem_nhds hx)).of_le
      (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    let chart := Projectivization.affineOpenPartialHomeomorph (K := ℂ) i
    have hchart : IsLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 chart (f x) :=
      chart.isLocalDiffeomorphAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (Projectivization.affineOpenPartialHomeomorph_mem_atlas i)) hx
    have hD : Function.Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (affine i) x) := by
      have hch := hchart.contMDiffAt.mdifferentiableAt one_ne_zero
      have he : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ e :=
        e.toDiffeomorph.isLocalDiffeomorph
      have heAt := he ((chart ∘ f) x)
      have he0 : (∞ : ℕ∞ω) ≠ 0 := by simp
      change Function.Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
        (e ∘ (chart ∘ f)) x)
      rw [mfderiv_comp x (heAt.contMDiffAt.mdifferentiableAt he0) (hch.comp x (hf x)),
        mfderiv_comp x hch (hf x), ← heAt.mfderivToContinuousLinearEquiv_coe he0,
        ← hchart.mfderivToContinuousLinearEquiv_coe one_ne_zero]
      exact (heAt.mfderivToContinuousLinearEquiv he0).injective.comp
        ((hchart.mfderivToContinuousLinearEquiv one_ne_zero).injective.comp (hinj x))
    rw [hpot, poincareLeviTwoFormValue, manifoldLeviForm_comp_apply
      ((hφ.contMDiff.contMDiffAt).of_le (by simp)) ha']
    let D : F →L[ℂ] EuclideanSpace ℂ (Fin n) := mfderiv 𝓘(ℂ, F) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (affine i) x
    change 0 < (manifoldLeviForm _ φ (affine i x) (D v) (D (Complex.I • v))).im
    rw [map_smul]
    apply surfaceLevi_log_norm_pos
    exact fun h => hv (hD (h.trans (map_zero _).symm))

set_option maxHeartbeats 1800000 in
theorem surfaceAmbient_immersion (N : C.NormalTubes B) :
    letI := N.ambientCharts
    MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin C.N → ℂ) C.ambientMap ∧
    ∀ x, Function.Injective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin C.N → ℂ) C.ambientMap x) := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  let J := 𝓘(ℂ, Fin C.N → ℂ)
  let I := 𝓘(ℂ, ℂ × ℂ)
  have hId : C.IsHolomorphic (F := ℂ × ℂ) (id : C.analyticSpace → C.analyticSpace) :=
    (N.analytic_compatibility id).mp mdifferentiable_id
  have hf : MDifferentiable I J C.ambientMap := hId
  refine ⟨hf, ?_⟩
  intro x
  obtain ⟨c, hxc, _⟩ := qpSmoothProjective_submanifold C B.smooth x
  let I' := 𝓘(ℂ, Fin c.dim → ℂ)
  have hx : x ∈ c.intrinsic.source := by rw [c.intrinsic_source]; exact hxc
  have forward := ((qpSmoothProjective_holomorphic_iff C B.smooth id).mpr hId).2 c
  let W : Opens (Fin c.dim → ℂ) := ⟨c.intrinsic.target, c.intrinsic.open_target⟩
  let insertion (z : Fin c.dim → ℂ) (k : Fin C.N) : ℂ :=
    if h : k.val < c.dim then z ⟨k.val, h⟩ else 0
  have hIns : ContDiff ℂ ⊤ insertion := by
    apply contDiff_pi.mpr
    intro k
    by_cases h : k.val < c.dim
    · simpa only [insertion, dif_pos h] using contDiff_apply ℂ (fun _ : Fin c.dim => ℂ) ⟨k.val, h⟩
    · simpa only [insertion, dif_neg h] using
        (contDiff_const : ContDiff ℂ ⊤ (fun _ : Fin c.dim → ℂ => (0 : ℂ)))
  let inv (z : W) : C.analyticSpace := c.intrinsic.symm z
  have hInv (z : W) : C.ambientMap (inv z) ∈ c.U := by
    have hz := c.intrinsic.map_target z.property
    rw [c.intrinsic_source] at hz
    exact hz
  let invU (z : W) : c.U := ⟨C.ambientMap (inv z), hInv z⟩
  have hFlat (z : W) : insertion z = (c.flatten (invU z)).val := by
    funext k
    by_cases hk : k.val < c.dim
    · have hcoord := c.intrinsic_apply (inv z) (hInv z) (⟨k.val, hk⟩ : Fin c.dim)
      have hz : c.intrinsic (inv z) = (z : Fin c.dim → ℂ) := c.intrinsic.right_inv z.property
      rw [hz] at hcoord
      rw [show Fin.castLE c.dim_le (⟨k.val, hk⟩ : Fin c.dim) = k from Fin.ext rfl] at hcoord
      simpa only [insertion, dif_pos hk, invU, QPCompactification.ambientMap] using hcoord
    · simp only [insertion, dif_neg hk]
      exact ((c.flatten_zero (invU z)).mp (inv z).property k (le_of_not_gt hk)).symm
  let inV (z : W) : c.V := ⟨insertion z, hFlat z ▸ (c.flatten (invU z)).property⟩
  have hsmooth : ContMDiff I' J ⊤ (C.ambientMap ∘ inv) := by
    have hV : ContMDiff I' J ⊤ inV := (TauCeti.ContMDiff.subtypeVal_comp_iff c.V inV).mp
      (hIns.contMDiff.comp contMDiff_subtype_val)
    have hEq : (C.ambientMap ∘ inv) = (Subtype.val : c.U → _) ∘ c.flatten.symm ∘ inV := by
      funext z
      have h := show inV z = c.flatten (invU z) from Subtype.ext (hFlat z)
      change C.ambientMap (inv z) = (c.flatten.symm (inV z)).val
      rw [h]
      exact congrArg (fun w : c.U => w.val) (c.flatten.left_inv (invU z)).symm
    rw [hEq]
    exact contMDiff_subtype_val.comp (c.flatten.symm.contMDiff.comp hV)
  have hLocal : IsLocalDiffeomorphAt I I' 1 c.intrinsic x := by
    let d : PartialDiffeomorph I I' C.analyticSpace (Fin c.dim → ℂ) 1 :=
      { toPartialEquiv := c.intrinsic.toPartialEquiv
        open_source := c.intrinsic.open_source
        open_target := c.intrinsic.open_target
        contMDiffOn_toFun := forward.contMDiffOn c.intrinsic.open_source
        contMDiffOn_invFun := by
          have hsm : ContMDiff I' I 1 inv :=
            ((N.analytic_compatibility inv).mpr (hsmooth.mdifferentiable (by simp))).contMDiff
          intro z hz
          exact ((contMDiffAt_subtype_iff (U := W)).mp
            (hsm.contMDiffAt (x := (⟨z, hz⟩ : W)))).contMDiffWithinAt }
    exact d.isLocalDiffeomorphAt I I' 1 hx
  let O : Opens C.analyticSpace := ⟨c.intrinsic.source, c.intrinsic.open_source⟩
  let xO : O := ⟨x, hx⟩
  let subst (y : O) : c.U := ⟨C.ambientMap y, by
    have hy := y.property
    change y.val ∈ c.intrinsic.source at hy
    rw [c.intrinsic_source] at hy
    exact hy⟩
  let read (z : c.U) (j : Fin c.dim) : ℂ := (c.flatten z).val (Fin.castLE c.dim_le j)
  have hRead : ContMDiff J I' 1 read := by
    have hpr : ContDiff ℂ 1 (fun z : Fin C.N → ℂ => fun j : Fin c.dim => z (Fin.castLE c.dim_le j)) :=
      contDiff_pi.mpr (fun j => contDiff_apply ℂ (fun _ : Fin C.N => ℂ) (Fin.castLE c.dim_le j))
    exact hpr.contMDiff.comp (contMDiff_subtype_val.comp (c.flatten.contMDiff.of_le (by simp)))
  have hSubst : ContMDiff I J 1 subst := (TauCeti.ContMDiff.subtypeVal_comp_iff c.U subst).mp
    ((hf.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp contMDiff_subtype_val)
  have hEq : (c.intrinsic ∘ (Subtype.val : O → C.analyticSpace)) = read ∘ subst := by
    funext y j
    exact c.intrinsic_apply y (subst y).property j
  let D := mfderiv I I (Subtype.val : O → C.analyticSpace) xO
  have hO := isLocalDiffeomorph_subtype_val (I := I) (n := 1) xO
  let hD := hO.mfderivToContinuousLinearEquiv one_ne_zero
  have hD' : hD.toContinuousLinearMap = D := hO.mfderivToContinuousLinearEquiv_coe one_ne_zero
  have hfactor₁ : (mfderiv I I' c.intrinsic x).comp D =
      (mfderiv J I' read (subst xO)).comp (mfderiv I J subst xO) := by
    rw [← mfderiv_comp xO (hRead.contMDiffAt.mdifferentiableAt one_ne_zero)
      (hSubst.contMDiffAt.mdifferentiableAt one_ne_zero), ← hEq]
    exact (mfderiv_comp xO (hLocal.contMDiffAt.mdifferentiableAt one_ne_zero)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)).symm
  have hfactor₂ : (mfderiv I J C.ambientMap x).comp D =
      (mfderiv J J (Subtype.val : c.U → _) (subst xO)).comp (mfderiv I J subst xO) := by
    rw [← mfderiv_comp xO (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      (hSubst.contMDiffAt.mdifferentiableAt one_ne_zero)]
    exact (mfderiv_comp xO (hf x) (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)).symm
  intro v w hvw
  obtain ⟨v', hv'⟩ := hD.surjective v
  obtain ⟨w', hw'⟩ := hD.surjective w
  have hvD : D v' = v := by rw [← hD']; exact hv'
  have hwD : D w' = w := by rw [← hD']; exact hw'
  have hsub : mfderiv I J subst xO v' = mfderiv I J subst xO w' := by
    have h := isLocalDiffeomorph_subtype_val (I := J) (n := 1) (subst xO)
    have hInj : Function.Injective (mfderiv J J (Subtype.val : c.U → _) (subst xO)) := by
      rw [← h.mfderivToContinuousLinearEquiv_coe one_ne_zero]
      exact (h.mfderivToContinuousLinearEquiv one_ne_zero).injective
    apply hInj
    change ((mfderiv J J (Subtype.val : c.U → _) (subst xO)).comp (mfderiv I J subst xO)) v' =
        ((mfderiv J J (Subtype.val : c.U → _) (subst xO)).comp (mfderiv I J subst xO)) w'
    rw [← hfactor₂]
    change mfderiv I J C.ambientMap x (D v') = mfderiv I J C.ambientMap x (D w')
    rwa [hvD, hwD]
  have hInj : Function.Injective (mfderiv I I' c.intrinsic x) := by
    rw [← hLocal.mfderivToContinuousLinearEquiv_coe one_ne_zero]
    exact (hLocal.mfderivToContinuousLinearEquiv one_ne_zero).injective
  apply hInj
  change mfderiv I I' c.intrinsic x v = mfderiv I I' c.intrinsic x w
  rw [← hvD, ← hwD]
  change ((mfderiv I I' c.intrinsic x).comp D) v' = ((mfderiv I I' c.intrinsic x).comp D) w'
  rw [hfactor₁]
  exact congrArg (mfderiv J I' read (subst xO)) hsub

theorem surfaceTransition_eq_one {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace A] [ChartedSpace F A] {D U V : Set A} {f t : A → ℂ}
    (hf : IsReducedHypersurfaceEquation (E := F) D U f) (hV : IsOpen V)
    (ht : ContinuousOn t (U ∩ V)) (heq : ∀ y ∈ U ∩ V, t y * f y = f y)
    {x : A} (hx : x ∈ U ∩ V) : t x = 1 := by
  by_contra hne
  have hn := (hf.1.inter hV).mem_nhds hx
  have ht' : ContinuousAt t x := ht.continuousAt hn
  have hne' : ∀ᶠ y in nhds x, t y ≠ 1 := ht'.eventually (isOpen_ne.mem_nhds hne)
  have hz : f =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [hn, hne'] with y hy hty
    have hmul : (t y - 1) * f y = 0 := by rw [sub_mul, heq y hy, one_mul, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hty)
  have hxD := (hf.2.2.1 x hx.1).mp hz.eq_of_nhds
  apply hf.2.2.2 x ⟨hx.1, hxD⟩
  rw [hz.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]

theorem surfaceCrossing_radii (N : C.NormalTubes B) :
    letI := N.ambientCharts
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ p : B.crossings, ε < (N.crossingChart p).firstRadius ∧
        ε < (N.crossingChart p).secondRadius := by
  letI := N.ambientCharts
  letI : Finite B.crossings := shellAux_g_finite_crossings N
  let rad : Option B.crossings → ℝ := fun
    | none => 1
    | some p => min (N.crossingChart p).firstRadius (N.crossingChart p).secondRadius
  obtain ⟨p, _, hp⟩ := Set.exists_min_image Set.univ rad Set.finite_univ
    ⟨none, Set.mem_univ _⟩
  have hpos : 0 < rad p := by
    cases p with
    | none => exact one_pos
    | some p => exact lt_min (N.crossingChart p).firstRadius_pos (N.crossingChart p).secondRadius_pos
  refine ⟨rad p / 2, by positivity, ?_, ?_⟩
  · have h := hp none (Set.mem_univ _)
    change rad p ≤ 1 at h
    linarith
  · intro q
    have h := hp (some q) (Set.mem_univ _)
    change rad p ≤ min (N.crossingChart q).firstRadius (N.crossingChart q).secondRadius at h
    have hh := le_min_iff.mp h
    constructor <;> linarith only [hpos, hh.1, hh.2]

set_option maxHeartbeats 2200000 in
theorem surfaceCrossing_norm (N : C.NormalTubes B) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : letI := N.ambientCharts; ∀ p : B.crossings,
      ε < (N.crossingChart p).firstRadius ∧ ε < (N.crossingChart p).secondRadius)
    (j : Fin B.numComponents) :
    let N' := lsuA_scaledTubes N ε h0 h1 (fun p => ⟨(hr p).1.le, (hr p).2.le⟩)
    letI := N'.ambientCharts
    ∃ H : PoincareSectionNorm (F := ℂ × ℂ) (B.component j),
      ∀ (p : B.crossings) (hj : p.1 ∈ B.component j),
        let c := N'.crossingChart p
        ∃ i : H.line.Index, H.line.domain i = c.chart.source ∧
          ∀ y ∈ c.chart.source, H.weight i y = 1 ∧
            H.equation i y = (if c.axis ⟨j, hj⟩ then (c.chart y).2 else (c.chart y).1) := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI : Finite B.crossings := shellAux_g_finite_crossings N
  let N' := lsuA_scaledTubes N ε h0 h1 (fun p => ⟨(hr p).1.le, (hr p).2.le⟩)
  let Pts := {p : B.crossings // p.1 ∈ B.component j}
  let old (p : Pts) := N.crossingChart p.1
  let small (p : Pts) := N'.crossingChart p.1
  let coord (p : Pts) : (ℂ × ℂ) →L[ℂ] ℂ :=
    if (old p).axis ⟨j, p.2⟩ then ContinuousLinearMap.snd ℂ ℂ ℂ
    else ContinuousLinearMap.fst ℂ ℂ ℂ
  have hc (p : Pts) : coord p ≠ 0 := by
    unfold coord
    split_ifs
    · intro h
      simpa using DFunLike.congr_fun h ((0 : ℂ), (1 : ℂ))
    · intro h
      simpa using DFunLike.congr_fun h ((1 : ℂ), (0 : ℂ))
  have hε : (ε : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h0.ne')
  let eqn (p : Pts) := ((ε : ℂ)⁻¹ • coord p) ∘ (old p).chart
  have hcoord (p : Pts) (y : C.analyticSpace) :
      coord p ((small p).chart y) = eqn p y := by
    change coord p ((ε : ℂ)⁻¹ • (old p).chart y) = _
    exact map_smul (coord p) _ _
  have hlarge (p : Pts) : IsReducedHypersurfaceEquation (E := ℂ × ℂ) (B.component j)
      (old p).chart.source (eqn p) := by
    refine surfaceReduced_of_chart _ (old p).holo (old p).holo_inv _
      (smul_ne_zero hε (hc p)) ?_
    intro y hy
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hε, false_or]
    have h := ((old p).component_eq ⟨j, p.2⟩ ⟨y, hy⟩).symm
    by_cases ha : (old p).axis ⟨j, p.2⟩ = true <;> simpa [coord, ha] using h
  have hsmall (p : Pts) : IsReducedHypersurfaceEquation (E := ℂ × ℂ) (B.component j)
      (small p).chart.source (eqn p) := by
    rw [show eqn p = coord p ∘ (small p).chart from funext fun y => (hcoord p y).symm]
    refine surfaceReduced_of_chart _ (small p).holo (small p).holo_inv _ (hc p) ?_
    intro y hy
    have h := ((small p).component_eq ⟨j, p.2⟩ ⟨y, hy⟩).symm
    by_cases ha : (old p).axis ⟨j, p.2⟩ = true <;>
      simpa [coord, ha, show (small p).axis = (old p).axis from rfl] using h
  obtain ⟨L, σ, f, _, hf, hsec, hframes, htrans⟩ :=
    exists_divisor_line_bundle (B.component j) (B.component_closed j) (surfaceDivisor_reduced N j)
  choose large hL hfL using fun p : Pts => hframes _ _ (hlarge p)
  choose little hS hfS using fun p : Pts => hframes _ _ (hsmall p)
  let box := Metric.closedBall (0 : ℂ) ε ×ˢ Metric.closedBall (0 : ℂ) ε
  let K (p : Pts) := (old p).chart.symm '' box
  have hbox (p : Pts) : box ⊆ (old p).chart.target := by
    rw [(old p).target_eq]
    rintro z ⟨hz, hw⟩
    exact ⟨lt_of_le_of_lt hz (hr p.1).1, lt_of_le_of_lt hw (hr p.1).2⟩
  have hK (p : Pts) : IsClosed (K p) :=
    (((isCompact_closedBall (0 : ℂ) ε).prod (isCompact_closedBall (0 : ℂ) ε)).image_of_continuousOn
      ((old p).chart.symm.continuousOn.mono (hbox p))).isClosed
  have hsub (p : Pts) : K p ⊆ L.domain (large p) := by
    rw [hL]
    rintro y ⟨z, hz, rfl⟩
    exact (old p).chart.map_target (hbox p hz)
  have hsep (p q : Pts) (hpq : p ≠ q) : Disjoint (K p) (L.domain (large q)) := by
    rw [hL]
    refine (N.crossing_disjoint p.1 q.1 (fun h => hpq (Subtype.ext h))).mono_left ?_
    simpa only [hL] using hsub p
  have hsmallK (p : Pts) : (small p).chart.source ⊆ K p := by
    intro y hy
    change y ∈ (old p).chart.source ∧ ‖((old p).chart y).1‖ < ε ∧
      ‖((old p).chart y).2‖ < ε at hy
    exact ⟨(old p).chart y, ⟨by simpa using hy.2.1.le, by simpa using hy.2.2.le⟩,
      (old p).chart.left_inv hy.1⟩
  obtain ⟨φ, hφ, hφone⟩ := surfacePartition_with_unit_regions (F := ℂ × ℂ)
    L.domain L.isOpen_domain L.covers large K hK hsub hsep
  let H := surfaceNorm_of_partition L σ f hf hsec htrans φ hφ
  refine ⟨H, fun p hj => ?_⟩
  let q : Pts := ⟨p, hj⟩
  refine ⟨little q, hS q, fun y hy => ⟨?_, ?_⟩⟩
  · have hyK : y ∈ K q := hsmallK q hy
    have hyL : y ∈ L.domain (large q) := hsub q hyK
    have hyS : y ∈ L.domain (little q) := hS q ▸ hy
    have hsum : φ (large q) y = 1 := by
      have h := φ.sum_eq_one (Set.mem_univ y)
      rwa [finsum_eq_single (fun i => φ i y) (large q) (fun i hi => hφone q y hyK i hi)] at h
    have ht : L.transition (large q) (little q) y = 1 := by
      apply surfaceTransition_eq_one (hf (large q)) (L.isOpen_domain (little q))
        (L.holomorphic_transition _ _).continuousOn ?_ ⟨hyL, hyS⟩
      intro x hx
      simpa only [hfL q, hfS q] using htrans (large q) (little q) x hx
    change (∑ᶠ i, φ i y • Complex.normSq (L.transition i (little q) y)) = 1
    rw [finsum_eq_single (fun i => φ i y • Complex.normSq (L.transition i (little q) y))
      (large q) (fun i hi => by rw [hφone q y hyK i hi, zero_smul]),
      hsum, ht, Complex.normSq_one, one_smul]
  · change f (little q) y = _
    rw [hfS q, ← hcoord]
    change coord q ((small q).chart y) =
      (if (old q).axis ⟨j, q.2⟩ then ((small q).chart y).2 else ((small q).chart y).1)
    by_cases ha : (old q).axis ⟨j, q.2⟩ = true <;>
      simp [coord, ha]

set_option maxHeartbeats 1600000 in
theorem surfacePoincare_input (N : C.NormalTubes B) :
    ∃ N' : C.NormalTubes B, Nonempty (C.PoincareKahlerInput N') := by
  classical
  obtain ⟨ε, h0, h1, hr⟩ := surfaceCrossing_radii N
  let N' := lsuA_scaledTubes N ε h0 h1 (fun p => ⟨(hr p).1.le, (hr p).2.le⟩)
  letI := N'.ambientCharts
  letI := N'.ambientComplex
  letI := N'.ambientReal
  obtain ⟨hf, hfinj⟩ := surfaceAmbient_immersion N'
  obtain ⟨form, hform⟩ := surfaceKahler_of_projective_immersion C.ambientMap hf hfinj
  choose H hH using fun j => surfaceCrossing_norm N ε h0 h1 hr j
  have hcont (j : Fin B.numComponents) : Continuous (H j).normSq := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨i, hxi⟩ := (H j).line.covers x
    have hU := (H j).line.isOpen_domain i
    have he : (H j).normSq =ᶠ[nhds x]
        fun y => Complex.normSq ((H j).equation i y) * (H j).weight i y := by
      filter_upwards [hU.mem_nhds hxi] with y hy
      exact (H j).normSq_eq i y hy
    apply ContinuousAt.congr _ he.symm
    exact (Complex.continuous_normSq.continuousAt.comp
      (((H j).reduced i).2.1.continuousOn.continuousAt (hU.mem_nhds hxi))).mul
      (((H j).weight_smooth i).continuousOn.continuousAt (hU.mem_nhds hxi))
  have hbdd (j : Fin B.numComponents) : BddAbove (Set.range (H j).normSq) :=
    (isCompact_range (hcont j)).bddAbove
  choose bound hbound using hbdd
  let M := 1 + ∑ j, max 0 (bound j)
  refine ⟨N', ⟨⟨form, hform, H, ?_, 1 + Real.log M, ?_⟩⟩⟩
  · intro p j
    exact hH j.1 p j.2
  · intro j x hx
    obtain ⟨i, hi⟩ := (H j).line.covers x
    have hpos : 0 < (H j).normSq x := by
      rw [(H j).normSq_eq i x hi]
      exact mul_pos (Complex.normSq_pos.mpr (fun h => hx ((((H j).reduced i).2.2.1 x hi).mp h)))
        ((H j).weight_pos i x hi)
    have hj := Finset.single_le_sum (f := fun j => max 0 (bound j))
      (fun i _ => le_max_left 0 (bound i)) (Finset.mem_univ j)
    have hb : (H j).normSq x ≤ M := by
      have hb := hbound j (Set.mem_range_self x)
      have hbj := le_max_right 0 (bound j)
      dsimp [M]
      linarith
    have hh := Real.log_le_log hpos hb
    change 1 ≤ 1 + Real.log M - Real.log ((H j).normSq x)
    linarith

theorem surfaceCover_localAnchor {X Y G Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [MulAction G X] [MetricSpace Z] {proj : X → Y}
    (hp : IsQuotientCoveringMap proj G) (ρ : G →* (Z ≃ᵢ Z)) (base : Z)
    (V : Set Y) (hV : IsOpen V) (inv : Y → X) (hi : ContinuousOn inv V)
    (hsec : ∀ y ∈ V, proj (inv y) = y) :
    ∃ anchor : X → Z,
      (∀ x, proj x ∈ V → anchor =ᶠ[nhds x] fun _ => anchor x) ∧
      (∀ γ x, proj x ∈ V → anchor (γ • x) = ρ γ (anchor x)) := by
  classical
  let deck (x : X) : G := if hx : proj x ∈ V then
    hp.fiberEquivGroup ⟨inv (proj x), hsec (proj x) hx⟩ ⟨x, rfl⟩ else 1
  have hdeck (x : X) (hx : proj x ∈ V) : deck x • inv (proj x) = x := by
    simpa only [deck, dif_pos hx] using hp.fiberEquivGroup_smul_self
      (e := ⟨inv (proj x), hsec (proj x) hx⟩) (e' := ⟨x, rfl⟩)
  letI := hp.isCancelSMul
  refine ⟨fun x => ρ (deck x) base, ?_, ?_⟩
  · intro x hx
    let loc := hp.isLocalHomeomorph
    let chart := loc.localInverseAt x
    have hxChart : x ∈ chart.target := loc.self_mem_localInverseAt_target
    have hnear := chart.open_target.mem_nhds hxChart
    have hnear' : (fun y => deck x • inv (proj y)) ⁻¹' chart.target ∈ nhds x := by
      letI := hp.toContinuousConstSMul
      have hcon := (continuous_const_smul (deck x)).continuousAt.comp
        ((hi.continuousAt (hV.mem_nhds hx)).comp hp.continuous.continuousAt)
      apply hcon.preimage_mem_nhds
      change chart.target ∈ nhds (deck x • inv (proj x))
      rwa [hdeck x hx]
    filter_upwards [hnear, hnear', hp.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)]
      with y hy hy' hyV
    have he : deck x • inv (proj y) = y :=
      loc.injOn_localInverseAt_target hy' hy ((hp.map_smul _).trans (hsec _ hyV))
    have hd : deck y = deck x := IsCancelSMul.right_cancel _ _ _ ((hdeck y hyV).trans he.symm)
    exact congrArg (fun γ => ρ γ base) hd
  · intro γ x hx
    have hx' : proj (γ • x) ∈ V := by rwa [hp.map_smul γ]
    have he := hdeck (γ • x) hx'
    rw [hp.map_smul γ] at he
    have hd : deck (γ • x) = γ * deck x := IsCancelSMul.right_cancel _ _ _ (by
      rw [he, mul_smul, hdeck x hx])
    change ρ (deck (γ • x)) base = ρ γ (ρ (deck x) base)
    rw [hd, map_mul]
    rfl

set_option maxHeartbeats 1200000 in
theorem surfacePrototype_update {X Z : Type*} [TopologicalSpace X] [MetricSpace Z]
    [IsCATZeroSpace Z] {proj : X → S} (hp : Continuous proj)
    {f anchor : X → Z} (hf : PrototypeLocallyLipschitz E proj f)
    (time : S → ℝ) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ time)
    (hrange : ∀ s, time s ∈ Set.Icc 0 1)
    (hanchor : ∀ x, proj x ∈ tsupport time → anchor =ᶠ[nhds x] fun _ => anchor x) :
    PrototypeLocallyLipschitz E proj (fun x => catZeroGeodesic (f x) (anchor x) (time (proj x))) := by
  intro x
  obtain ⟨U, hU, L, hmaps, hL⟩ := hf x
  by_cases hx : proj x ∈ tsupport time
  · let chart := chartAt E (proj x)
    let w := chart (proj x)
    have hw : w ∈ chart.target := chart.map_source (mem_chart_source E (proj x))
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 chart.symm w :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1)).contMDiffAt (chart.open_target.mem_nhds hw)
    have hdiff : ContDiffAt ℝ 1 (time ∘ chart.symm) w :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hs.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffAt.comp w hc))
    obtain ⟨M, V, hV, hM⟩ := hdiff.exists_lipschitzOnWith
    have hV' : (chart ∘ proj) ⁻¹' (V ∩ Metric.ball w 1) ∈ nhds x :=
      ((chart.continuousAt (mem_chart_source E (proj x))).comp hp.continuousAt).preimage_mem_nhds
        (inter_mem hV (Metric.ball_mem_nhds w zero_lt_one))
    let W := U ∩ (chart ∘ proj) ⁻¹' (V ∩ Metric.ball w 1) ∩ {y | anchor y = anchor x}
    let A : NNReal := L + nndist (f x) (anchor x)
    refine ⟨W, inter_mem (inter_mem hU hV') (hanchor x hx), L + M * A,
      fun y hy => hmaps hy.1.1, ?_⟩
    intro y hy z hz
    have htime : |time (proj y) - time (proj z)| ≤ (M : ℝ) * dist (chart (proj y)) (chart (proj z)) := by
      have h := hM.dist_le_mul (chart (proj y)) (hy.1.2.1 : chart (proj y) ∈ V)
        (chart (proj z)) (hz.1.2.1 : chart (proj z) ∈ V)
      simpa only [Function.comp_apply, Real.dist_eq,
        chart.left_inv (hmaps hy.1.1), chart.left_inv (hmaps hz.1.1)] using h
    have hA : dist (f z) (anchor x) ≤ A := by
      have hz' : dist (chart (proj z)) w < 1 := hz.1.2.2
      have h := hL z hz.1.1 x (mem_of_mem_nhds hU)
      refine (dist_triangle _ (f x) _).trans ?_
      simp only [A, NNReal.coe_add, coe_nndist]
      exact add_le_add (h.trans (mul_le_of_le_one_right L.coe_nonneg hz'.le)) le_rfl
    change dist (catZeroGeodesic (f y) (anchor y) (time (proj y)))
      (catZeroGeodesic (f z) (anchor z) (time (proj z))) ≤ _
    rw [show anchor y = anchor x from hy.2, show anchor z = anchor x from hz.2]
    let τ := time (proj y)
    let υ := time (proj z)
    let a := anchor x
    refine (dist_triangle _ (catZeroGeodesic (f z) a τ) _).trans ?_
    have h₁ := (isGeodesicSegment_catZeroGeodesic (f y) a).dist_le_add
      (isGeodesicSegment_catZeroGeodesic (f z) a) (hrange (proj y))
    simp only [dist_self, mul_zero, add_zero] at h₁
    have h₂ := (isGeodesicSegment_catZeroGeodesic (f z) a).dist_eq τ (hrange (proj y))
      υ (hrange (proj z))
    rw [h₂]
    have h₁' := h₁.trans (mul_le_of_le_one_left dist_nonneg (sub_le_self _ (hrange (proj y)).1))
    have h₂' := mul_le_mul htime hA dist_nonneg (by positivity : 0 ≤ (M : ℝ) * _)
    push_cast
    rw [add_mul, mul_right_comm (M : ℝ)]
    exact add_le_add (h₁'.trans (hL y hy.1.1 z hz.1.1)) h₂'
  · have hn := hp.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)
    refine ⟨U ∩ proj ⁻¹' (tsupport time)ᶜ, inter_mem hU hn, L, fun y hy => hmaps hy.1, ?_⟩
    intro y hy z hz
    have hy0 : time (proj y) = 0 := image_eq_zero_of_notMem_tsupport hy.2
    have hz0 : time (proj z) = 0 := image_eq_zero_of_notMem_tsupport hz.2
    simpa only [hy0, hz0, catZeroGeodesic_zero] using hL y hy.1 z hz.1

set_option maxHeartbeats 2300000 in
theorem surfacePrototype_exists {X G Z : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [T2Space S] [SecondCountableTopology S] [MetricSpace Z] [IsCATZeroSpace Z] [Nonempty Z]
    {proj : X → S} (hp : IsQuotientCoveringMap proj G) (ρ : G →* (Z ≃ᵢ Z)) :
    ∃ k : FlatBundleSection ρ X, PrototypeLocallyLipschitz E proj (k : X → Z) := by
  classical
  let I := 𝓘(ℝ, E)
  letI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace E S
  let homeo := hp.isLocalHomeomorph
  let inv (p : S) := homeo.localInverseAt (hp.surjective p).choose
  let V (p : S) := (inv p).source
  have hmem (p : S) : p ∈ V p := by
    have h := homeo.apply_self_mem_localInverseAt_source (x := (hp.surjective p).choose)
    rw [(hp.surjective p).choose_spec] at h
    exact h
  obtain ⟨ι, φ, hφ⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ
    (fun p _ => (inv p).open_source.mem_nhds (hmem p))
  letI : Encodable ι := φ.locallyFinite.encodable (fun i => (φ i).nonempty_support)
  let base : Z := Classical.arbitrary Z
  choose anchor hlocal heq using fun i : ι => surfaceCover_localAnchor hp ρ base
    (V (φ.c i)) (inv (φ.c i)).open_source (inv (φ.c i)) (inv (φ.c i)).continuousOn
    (fun _ hs => homeo.apply_localInverseAt_of_mem hs)
  let step (i : ι) (f : X → Z) (x : X) := catZeroGeodesic (f x) (anchor i x) (φ i (proj x))
  let F : ℕ → X → Z := Nat.rec (fun _ => base) fun n prev =>
    match Encodable.decode₂ ι n with
    | none => prev
    | some i => step i prev
  have hsucc (n : ℕ) : F (n + 1) =
      match Encodable.decode₂ ι n with
      | none => F n
      | some i => step i (F n) := rfl
  have hβ (i : ι) (p : S) : φ i p ∈ Set.Icc 0 1 := ⟨(φ i).nonneg, (φ i).le_one⟩
  have hF : ∀ n, PrototypeLocallyLipschitz E proj (F n) := by
    intro n
    induction n with
    | zero =>
      intro x
      refine ⟨proj ⁻¹' (chartAt E (proj x)).source,
        hp.continuous.continuousAt.preimage_mem_nhds
          ((chartAt E (proj x)).open_source.mem_nhds (mem_chart_source E (proj x))),
        0, fun _ h => h, ?_⟩
      intros
      simp [F]
    | succ n ih =>
      rw [hsucc]
      split
      · exact ih
      · rename_i i _
        exact surfacePrototype_update hp.continuous ih (φ i) (φ i).contMDiff (hβ i)
          (fun x hx => hlocal i x (hφ i hx))
  let valid (n : ℕ) (p : S) := ∀ i, φ i p ≠ 0 → Encodable.encode i < n
  have hbound (p : S) : ∃ U ∈ nhds p, ∃ n, ∀ y ∈ U, valid n y := by
    obtain ⟨U, hU, hf⟩ := φ.locallyFinite p
    let indices := hf.toFinset
    refine ⟨U, hU, indices.sup Encodable.encode + 1, ?_⟩
    intro y hy i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode)
      (hf.mem_toFinset.mpr ⟨y, hi, hy⟩))
  have hex (p : S) : ∃ n, valid n p := by
    obtain ⟨U, hU, n, hn⟩ := hbound p
    exact ⟨n, hn p (mem_of_mem_nhds hU)⟩
  have hstable (x : X) (n m : ℕ) (hn : valid n (proj x)) (hnm : n ≤ m) : F m x = F n x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hsucc]
      split
      · exact ih
      · rename_i i hi
        have ht : φ i (proj x) = 0 := by
          by_contra hne
          have hh := hn i hne
          rw [Encodable.decode₂_eq_some.mp hi] at hh
          exact (not_lt_of_ge hm) hh
        simpa [step, ht] using ih
  let f (x : X) := F ((hex (proj x)).choose) x
  have hf (x : X) (n : ℕ) (hn : valid n (proj x)) : f x = F n x := by
    have hm := (hex (proj x)).choose_spec
    exact (hstable x _ (max (hex (proj x)).choose n) hm (le_max_left ..)).symm.trans
      (hstable x _ _ hn (le_max_right ..))
  have hdeck (γ : G) (x : X) (n : ℕ)
      (hov : ∃ i, Encodable.encode i < n ∧ φ i (proj x) = 1) :
      F n (γ • x) = ρ γ (F n x) := by
    induction n with
    | zero => obtain ⟨i, h, _⟩ := hov; exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      obtain ⟨i, hi, hone⟩ := hov
      have hstep (j : ι) (hprev : F n (γ • x) = ρ γ (F n x)) :
          step j (F n) (γ • x) = ρ γ (step j (F n) x) := by
        by_cases hj : φ j (proj x) = 0
        · simpa only [step, hp.map_smul γ, hj, catZeroGeodesic_zero] using hprev
        · have hmem' := hφ j (subset_closure hj)
          simp only [step, hp.map_smul γ, hprev, heq j γ x hmem']
          exact (((isGeodesicSegment_catZeroGeodesic (F n x) (anchor j x)).comp_isometry
            (ρ γ).isometry).eq_catZeroGeodesic (hβ j (proj x))).symm
      rw [hsucc]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | hie
      · have hprev := ih ⟨i, hil, hone⟩
        split
        · exact hprev
        · exact hstep _ hprev
      · have hdecode : Encodable.decode₂ ι n = some i := Encodable.decode₂_eq_some.mpr hie
        rw [hdecode]
        have hmem' := hφ i (subset_closure (show φ i (proj x) ≠ 0 by rw [hone]; exact one_ne_zero))
        simpa only [step, hp.map_smul γ, hone, catZeroGeodesic_one] using heq i γ x hmem'
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro γ x
    obtain ⟨n, hn⟩ := hex (proj x)
    have hn' : valid n (proj (γ • x)) := by rwa [hp.map_smul γ]
    change f (γ • x) = ρ γ (f x)
    rw [hf _ n hn', hf _ n hn]
    let i := φ.ind (proj x) (Set.mem_univ _)
    have hi : φ i (proj x) = 1 := φ.apply_ind _ _
    exact hdeck γ x n ⟨i, hn i (by rw [hi]; exact one_ne_zero), hi⟩
  · intro x
    obtain ⟨V, hV, n, hn⟩ := hbound (proj x)
    obtain ⟨U, hU, L, hmaps, hL⟩ := hF n x
    refine ⟨U ∩ proj ⁻¹' V, inter_mem hU (hp.continuous.continuousAt.preimage_mem_nhds hV), L,
      fun y hy => hmaps hy.1, ?_⟩
    intro y hy z hz
    change dist (f y) (f z) ≤ _
    rw [hf _ n (hn _ hy.2), hf _ n (hn _ hz.2)]
    exact hL y hy.1 z hz.1

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem surfaceSection_of_metric_and_prototype
    (hSurface : Module.finrank ℂ E = 2) (K : C.PoincareKahler P)
    {X G : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SimplyConnectedSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [Group G] [MulAction G X]
    {proj : X → S} (hproj : IsQuotientCoveringMap proj G)
    (hhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ proj)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {g : ℕ} [Fact (2 ≤ g)] (ρ : G →* MappingClassGroup g)
    {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (hproper : letI := instWPMetricSpace g
      letI := wpCompletion_isCATZeroSpace g
      IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hgen)
    (k : letI := instWPMetricSpace g; FlatBundleSection ((mcgCompletionAction g).comp ρ) X)
    (hk : letI := instWPMetricSpace g
      PrototypeLocallyLipschitz E proj (k : X → UniformSpace.Completion (TeichmullerSpace g)))
    (hcharts : letI := N.ambientCharts
      ∀ (f : transverseUnitDisk → C.analyticSpace), IsSurfaceTransverseDisk B f →
        let o : transverseUnitDisk := ⟨0, Metric.mem_ball_self zero_lt_one⟩
        ∃ χ : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ),
          f o ∈ χ.source ∧ χ (f o) = 0 ∧
          MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) χ χ.source ∧
          MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) χ.symm χ.target ∧
          (∀ x ∈ χ.source, x ∈ C.boundary ↔ (χ x).2 = 0) ∧
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : transverseUnitDisk => (χ (f z)).2) o ≠ 0) :
    letI := instWPMetricSpace g
    ∃ u : FlatBundleSection ((mcgCompletionAction g).comp ρ) X,
      (∀ x : X, ∃ (W : Set E) (A : NNReal),
        IsOpen W ∧ extChartAt 𝓘(ℂ, E) x x ∈ W ∧
        W ⊆ (extChartAt 𝓘(ℂ, E) x).target ∧
        LipschitzOnWith A (fun y : E => u.lift ((extChartAt 𝓘(ℂ, E) x).symm y)) W) ∧
      HasSurfacePluriharmonicStratum (E := E) ρ u ∧
      (∀ (f : transverseUnitDisk → C.analyticSpace), IsSurfaceTransverseDisk B f →
        ∀ (f₀ : C(LocalMonodromyDisc 1, S)),
          (∀ z : LocalMonodromyDisc 1, C.inclusion (f₀ z) = f ⟨z.1, z.2.1⟩) →
          ∀ (L : C(diskHalfCylinder 1, X)),
            (∀ w, proj (L w) = f₀ (transverseDiskLogProjection w)) →
            ∀ (m : G) (hL : ∀ w, L (diskAngularShift 1 w) = m • L w),
              letI := wpCompletion_isCATZeroSpace g
              SurfaceDiskEnergyExcess (transverseDiskPullbackSection u L m hL)) := by
  letI := instWPMetricSpace g
  letI := wpCompletion_isCATZeroSpace g
  have hss (γ : G) := mcgCompletionAction_isSemisimple (ρ γ)
  obtain ⟨u, hu, hLip, hEnergy⟩ :=
    exists_harmonicSection_surface hSurface N K hproj hsmooth hmetric hF hproper hss k hk
  obtain ⟨σ, hσ, _, hpluri, _⟩ :=
    harmonicSection_surface_pluriharmonic hSurface N K hproj hhol hmetric hF
      ρ hproper hss k hk u hu hLip hEnergy
  refine ⟨u, surfaceLift_lipschitzInCharts hLip, ⟨σ, hσ, hpluri, ?_⟩, ?_⟩
  · rcases harmonicSection_surface_constant_or_smooth_stratum hSurface N K hproj hsmooth
        hmetric hF ρ hproper hss k hk u hu hLip (by with_unfolding_all exact hEnergy) with
      hc | ⟨τ, hτ, hsm, hstable⟩
    · exact Or.inl hc
    · have hEq : τ = σ := by
        let x : X := Classical.choice inferInstance
        let p := u.lift x
        have hs := (wpStratumData g).mem_iff σ p |>.mp (hσ ⟨x, rfl⟩)
        have ht := (wpStratumData g).mem_iff τ p |>.mp (hτ ⟨x, rfl⟩)
        apply Subtype.ext
        ext curve
        exact (ht curve).symm.trans (hs curve)
      subst τ
      exact Or.inr ⟨hsm, hstable⟩
  · intro f hf f₀ hf₀ L hLproj m hL
    have hb : C.boundary.Nonempty := by
      obtain ⟨j, hj, _⟩ := hf.2
      exact ⟨_, B.boundary_eq.symm ▸ Set.mem_iUnion.mpr ⟨j, hj⟩⟩
    exact transverse_disk_energy_excess hSurface K hproj hhol hmetric hF ρ hproper k hk u hu
      (hEnergy.2 hb) ⟨σ, hσ, hpluri⟩ f
      ((N.analytic_compatibility f).mpr hf.1)
      f₀ hf₀ (hcharts f hf) L hLproj m hL

end SurfaceAssembly

/-- Existence on a connected smooth projective surface with SNC boundary. The simply
connected quotient cover presents the fundamental group by its deck action; the disk test
for the stratum-valued lift expresses harmonicity on local holomorphic lifts of base disks. -/
theorem exists_pluriharmonicSection_surface {E S : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ⊤ S] [ConnectedSpace S]
    (_hSurface : Module.finrank ℂ E = 2)
    {Q : SmoothQuasiProjectiveStructure E S} (C : QPCompactification Q)
    (B : C.SNCBoundary)
    {X G : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [SimplyConnectedSpace X] [Group G] [MulAction G X]
    {proj : X → S} (_hproj : IsQuotientCoveringMap proj G)
    (_hhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ proj)
    {g : ℕ} [Fact (2 ≤ g)] (ρ : G →* MappingClassGroup g)
    {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : letI := instWPMetricSpace g
      letI := wpCompletion_isCATZeroSpace g
      IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hgen) :
    letI := instWPMetricSpace g
    let Z := UniformSpace.Completion (TeichmullerSpace g)
    letI : MetricSpace Z := UniformSpace.Completion.instMetricSpace
    let ρZ := (mcgCompletionAction g).comp ρ
    ∃ u : FlatBundleSection ρZ X,
      (∀ x : X, ∃ (W : Set E) (A : NNReal),
        IsOpen W ∧ extChartAt 𝓘(ℂ, E) x x ∈ W ∧
        W ⊆ (extChartAt 𝓘(ℂ, E) x).target ∧
        LipschitzOnWith A (fun y : E => u.lift ((extChartAt 𝓘(ℂ, E) x).symm y)) W) ∧
      HasSurfacePluriharmonicStratum (E := E) ρ u ∧
      (∀ (f : transverseUnitDisk → C.analyticSpace), IsSurfaceTransverseDisk B f →
        ∀ (f₀ : C(LocalMonodromyDisc 1, S)),
          (∀ z : LocalMonodromyDisc 1, C.inclusion (f₀ z) = f ⟨z.1, z.2.1⟩) →
          ∀ (L : C(diskHalfCylinder 1, X)),
            (∀ w, proj (L w) = f₀ (transverseDiskLogProjection w)) →
            ∀ (m : G) (hL : ∀ w, L (diskAngularShift 1 w) = m • L w),
              letI := wpCompletion_isCATZeroSpace g
              SurfaceDiskEnergyExcess (transverseDiskPullbackSection u L m hL)) := by
  letI := instWPMetricSpace g
  let Z := UniformSpace.Completion (TeichmullerSpace g)
  letI : MetricSpace Z := UniformSpace.Completion.instMetricSpace
  letI : IsCATZeroSpace Z := wpCompletion_isCATZeroSpace g
  let ρZ := (mcgCompletionAction g).comp ρ
  haveI : Nonempty (TeichmullerSpace g) := by
    obtain ⟨equiv⟩ := teichmuller_contractible g (Fact.out : 2 ≤ g)
    exact ⟨equiv.symm 0⟩
  letI : Nonempty Z := ⟨(↑(Classical.arbitrary (TeichmullerSpace g)) : Z)⟩
  letI : T2Space S := C.interior_embedding.t2Space
  letI : SecondCountableTopology S := C.interior_embedding.secondCountableTopology
  letI : Countable G := surfaceCover_countableGroup hgen
  obtain ⟨hT2, hSC⟩ := surfaceCover_topology _hproj
  letI : T2Space X := hT2
  letI : SecondCountableTopology X := hSC
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨k, hk⟩ := surfacePrototype_exists (E := E) (Z := Z) _hproj ρZ
  obtain ⟨N, ⟨P⟩⟩ := surfacePoincare_input (C.normalTubes B _hSurface)
  let K := C.poincareKahler P
  let I := 𝓘(ℝ, E)
  have hsmooth : IsLocalDiffeomorph I I ⊤ proj := _hhol.restrictScalars ℝ
  have hImm (x : X) : Function.Injective (mfderiv I I proj x) :=
    by
      rw [← (hsmooth x).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hsmooth x).mfderivToContinuousLinearEquiv (by simp)).injective
  let metric := K.openData.pair.metric.pullback proj
    (show ContMDiff I I ((∞ : ℕ∞ω) + 1) proj from hsmooth.contMDiff.of_le le_top) hImm
  letI : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : MetricSpace X := MetricSpace.ofRiemannianMetric I X
  letI : IsRiemannianManifold I X := ⟨fun _ _ => rfl⟩
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨F, hF⟩ := surfaceCover_measurableDomain _hproj (riemannianVolume I X)
  exact surfaceSection_of_metric_and_prototype _hSurface K _hproj _hhol hsmooth (fun _ _ _ => rfl)
    hF ρ _hproper k hk (surfaceTransverseDisk_chart N)