-- proposition_necessary: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_necessary_4dfe7115) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson Manifold
open scoped Manifold ContDiff

/-- A continuous lift of a holomorphic map through a local biholomorphism is holomorphic. -/
theorem necAux_lift_mdifferentiableAt {E F T M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace T] [ChartedSpace E T] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {p : T → M} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p)
    {f : N → M} {A : N → T} {z : N} (hf : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, E) f z)
    (hA : ContinuousAt A z) (hpA : ∀ᶠ y in 𝓝 z, p (A y) = f y) :
    MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, E) A z := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p (A z) := hp (A z)
  have h1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) hloc.localInverse (p (A z)) :=
    hloc.mdifferentiableAt_localInverse (by simp)
  have hpz : p (A z) = f z := hpA.self_of_nhds
  rw [hpz] at h1
  have h2 : ∀ᶠ y in 𝓝 z, hloc.localInverse (p (A y)) = A y :=
    hA.eventually hloc.localInverse_eventuallyEq_left
  have h3 : A =ᶠ[𝓝 z] hloc.localInverse ∘ f := by
    filter_upwards [h2, hpA] with y hy hy'
    rw [Function.comp_apply, ← hy', hy]
  exact (h1.comp z hf).congr_of_eventuallyEq h3

/-- A holomorphic map into Teichmüller space is holomorphic in every Bers coordinate. -/
theorem necAux_bers_differentiableAt {g : ℕ} (hg : 2 ≤ g) (A' : ℂ → TeichmullerSpace g) (w : ℂ)
    (hA' : letI := teichmullerChartedSpace g hg
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TeichmullerComplexModel g) A' w)
    (X : TeichmullerMarkedRiemannSpace g hg) :
    DifferentiableAt ℂ (fun z => (teichmullerComplexStructure g hg).bersChart X
        ((teichmullerComplexStructure g hg).uniformization (A' z))) w := by
  let := teichmullerChartedSpace g hg
  have := teichmullerIsManifold g hg
  let : TopologicalSpace (TeichmullerMarkedRiemannSpace g hg) :=
    (teichmullerComplexStructure g hg).markedTopology
  have he : (teichmullerComplexStructure g hg).uniformization.toOpenPartialHomeomorph.trans
      ((teichmullerComplexStructure g hg).bersChart X) ∈
        atlas (TeichmullerComplexModel g) (TeichmullerSpace g) := by
    show _ ∈ (teichmullerComplexStructure g hg).chartedSpace.atlas
    rw [(teichmullerComplexStructure g hg).transportedAtlas]
    exact Set.mem_range_self X
  have hsrc : A' w ∈ ((teichmullerComplexStructure g hg).uniformization.toOpenPartialHomeomorph.trans
      ((teichmullerComplexStructure g hg).bersChart X)).source := by
    simp [(teichmullerComplexStructure g hg).bersChart_source X]
  have h1 := mdifferentiableAt_atlas (I := 𝓘(ℂ, TeichmullerComplexModel g)) he hsrc
  have h2 := h1.comp w hA'
  exact mdifferentiableAt_iff_differentiableAt.1 h2

/-- The extension `diskLiftExtend` restricts to the original map on the unit disk. -/
theorem necAux_diskLiftExtend_coe {A : Type*} (g : unitDiskOpen → A) (base t : unitDiskOpen) :
    diskLiftExtend g base t.val = g t := by
  unfold diskLiftExtend
  exact dite_eq_left t.2

/-- A boundary disk whose punctured part has a lift converging at the puncture cannot exist. -/
theorem necAux_no_limit {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)
    (a : AnalyticBoundaryDisk C) {T : Type*} [TopologicalSpace T] {p : T → M} (hp : Continuous p)
    (B : ℂ → T) (hB : ∀ z : puncturedUnitDiskOpen, p (B z.val) = a.punctured z)
    (u : T) (hu : Filter.Tendsto B (𝓝[≠] (0:ℂ)) (𝓝 u)) : False := by
  apply a.center_outside
  refine ⟨p u, ?_⟩
  have hdisk : Continuous a.disk := by
    have h : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (Fin C.N → ℂ))
        (C.ambientMap ∘ a.disk) := a.disk_holomorphic
    exact Topology.IsInducing.subtypeVal.continuous_iff.2 h.continuous
  have hincl : Continuous C.inclusion := C.interior_embedding.continuous
  have h1 : Filter.Tendsto (fun z => C.inclusion (p (B z))) (𝓝[≠] (0:ℂ))
      (𝓝 (C.inclusion (p u))) :=
    ((hincl.comp hp).tendsto u).comp hu
  have hD : ContinuousAt (diskLiftExtend a.disk maximalityDiskCenter) (0:ℂ) := by
    have hopen : Topology.IsOpenEmbedding (Subtype.val : unitDiskOpen → ℂ) :=
      unitDiskOpen.isOpen.isOpenEmbedding_subtypeVal
    have hiff := hopen.continuousAt_iff (g := diskLiftExtend a.disk maximalityDiskCenter)
      (x := maximalityDiskCenter)
    refine hiff.1 ?_
    have hcomp : diskLiftExtend a.disk maximalityDiskCenter ∘ (Subtype.val : unitDiskOpen → ℂ) =
        a.disk := funext fun t => necAux_diskLiftExtend_coe a.disk maximalityDiskCenter t
    rw [hcomp]
    exact hdisk.continuousAt
  have h2 : Filter.Tendsto (diskLiftExtend a.disk maximalityDiskCenter) (𝓝[≠] (0:ℂ))
      (𝓝 (a.disk maximalityDiskCenter)) := by
    have h := hD.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    rwa [show diskLiftExtend a.disk maximalityDiskCenter (0:ℂ) = a.disk maximalityDiskCenter from
      necAux_diskLiftExtend_coe a.disk maximalityDiskCenter maximalityDiskCenter] at h
  have h3 : (fun z => C.inclusion (p (B z))) =ᶠ[𝓝[≠] (0:ℂ)]
      diskLiftExtend a.disk maximalityDiskCenter := by
    have hmem : Metric.ball (0:ℂ) 1 \ {0} ∈ 𝓝[≠] (0:ℂ) :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 one_pos) _
    filter_upwards [hmem] with z hz
    have e1 : p (B z) = a.punctured ⟨z, hz⟩ := hB ⟨z, hz⟩
    have e2 : C.inclusion (a.punctured ⟨z, hz⟩) = a.disk (puncturedUnitDiskPoint ⟨z, hz⟩) :=
      a.agrees ⟨z, hz⟩
    have e3 : diskLiftExtend a.disk maximalityDiskCenter z =
        a.disk (puncturedUnitDiskPoint ⟨z, hz⟩) :=
      necAux_diskLiftExtend_coe a.disk maximalityDiskCenter (puncturedUnitDiskPoint ⟨z, hz⟩)
    show C.inclusion (p (B z)) = diskLiftExtend a.disk maximalityDiskCenter z
    rw [e1, e2, e3]
  exact tendsto_nhds_unique h1 (h2.congr' h3.symm)

/-- Extension by a default value of a map on the punctured unit disk to the plane. -/
def necAuxExtend {T : Type*} (A : LocalMonodromyDisc 1 → T) (z : ℂ) : T := by
  classical
  exact if h : z ∈ Metric.ball (0 : ℂ) 1 \ {0} then A ⟨z, h⟩
    else A (localMeridianPoint 1 zero_lt_one)

theorem necAuxExtend_coe {T : Type*} (A : LocalMonodromyDisc 1 → T) (z : LocalMonodromyDisc 1) :
    necAuxExtend A z.val = A z := by
  unfold necAuxExtend
  exact dite_eq_left z.2

theorem necAux_main {g : ℕ} (hg : 2 ≤ g) (H : Subgroup (MappingClassGroup g))
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ U] [T2Space U] [LocallyCompactSpace U]
    [MulAction H U] [ContinuousConstSMul H U] [IsCancelSMul H U]
    [ProperlyDiscontinuousSMul H U] [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ H U]
    [ConnectedSpace (MulAction.orbitRel.Quotient H U)]
    (S : SmoothQuasiProjectiveStructure E (MulAction.orbitRel.Quotient H U))
    (C : QPCompactification S) (a : AnalyticBoundaryDisk C)
    (h1 : localMeridianClass zero_lt_one a.restriction = 1)
    (Φ : U ≃ₜ TeichmullerSpace g) (c : ℂ → ℂ) (hc : c = id ∨ c = starRingEnd ℂ)
    (hΦ : letI := teichmullerChartedSpace g hg
      ∀ (B : ℂ → U) (w : ℂ), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) B (c w) →
        MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TeichmullerComplexModel g) (fun u => Φ (B (c u))) w) :
    False := by
  have hcov : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel H U)) H :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨A, hA⟩ := mmax_lift_of_trivial hcov a.restriction h1
  have hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (Quotient.mk (MulAction.orbitRel H U)) :=
    TauCeti.isLocalDiffeomorph_quotientMk
  have hA_hol : ∀ z : puncturedUnitDiskOpen,
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun y : puncturedUnitDiskOpen => A y) z := fun z =>
    necAux_lift_mdifferentiableAt hπ (a.holomorphic z) A.continuous.continuousAt
      (Filter.Eventually.of_forall hA)
  have hB_hol : ∀ w ∈ Metric.ball (0:ℂ) 1 \ {0},
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (necAuxExtend A) w := fun w hw => by
    have h := hA_hol ⟨w, hw⟩
    have hcomp : (fun y : puncturedUnitDiskOpen => A y) =
        necAuxExtend A ∘ (Subtype.val : puncturedUnitDiskOpen → ℂ) :=
      funext fun y => (necAuxExtend_coe A y).symm
    rw [hcomp] at h
    exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 h
  have hc1 : ∀ w ∈ Metric.ball (0:ℂ) 1 \ {0}, c w ∈ Metric.ball (0:ℂ) 1 \ {0} := by
    rcases hc with rfl | rfl
    · intro w hw; exact hw
    · intro w hw
      simpa [Metric.mem_ball, dist_zero_right] using hw
  have hc2 : Filter.Tendsto c (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    rcases hc with rfl | rfl
    · exact Filter.tendsto_id
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_conj.tendsto' 0 0 (map_zero _)).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun z hz => by simpa using hz
  have hc3 : ∀ z, c (c z) = z := by
    rcases hc with rfl | rfl
    · intro z; rfl
    · intro z; simp
  have hA'_hol : ∀ w ∈ Metric.ball (0:ℂ) 1 \ {0},
      letI := teichmullerChartedSpace g hg
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TeichmullerComplexModel g)
        (fun u => Φ (necAuxExtend A (c u))) w :=
    fun w hw => hΦ (necAuxExtend A) w (hB_hol (c w) (hc1 w hw))
  obtain ⟨x, hx⟩ := mmax_teichmuller_removable hg (fun u => Φ (necAuxExtend A (c u)))
    (fun X w hw => (necAux_bers_differentiableAt hg _ w (hA'_hol w hw) X).differentiableWithinAt)
  have hlim1 : Filter.Tendsto (fun z => necAuxExtend A (c z)) (𝓝[≠] (0:ℂ)) (𝓝 (Φ.symm x)) := by
    have h := (Φ.symm.continuous.tendsto x).comp hx
    refine h.congr (fun z => ?_)
    simp
  have hlim : Filter.Tendsto (necAuxExtend A) (𝓝[≠] (0:ℂ)) (𝓝 (Φ.symm x)) := by
    have h := hlim1.comp hc2
    refine h.congr (fun z => ?_)
    simp [hc3]
  exact necAux_no_limit C a hcov.isCoveringMap.continuous (necAuxExtend A)
    (fun z => by rw [necAuxExtend_coe A z]; exact hA z) (Φ.symm x) hlim

/-- A smooth quasiprojective quotient equivariantly uniformized by Teichmüller
space, holomorphically or antiholomorphically, is maximal for its identity
fundamental-group representation. -/
theorem quotient_isMaximal_of_equivariant_biholomorphism_or_antibiholomorphism
    {g : ℕ} (hg : 2 ≤ g) (H : Subgroup (MappingClassGroup g))
    [H.FiniteIndex] [IsMulTorsionFree H]
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ U] [T2Space U] [LocallyCompactSpace U]
    [MulAction H U] [ContinuousConstSMul H U] [IsCancelSMul H U]
    [ProperlyDiscontinuousSMul H U] [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ H U]
    [ConnectedSpace (MulAction.orbitRel.Quotient H U)] :
    letI := teichmullerChartedSpace g hg
    letI := teichmullerIsManifold g hg
    let M := MulAction.orbitRel.Quotient H U
    letI : ChartedSpace E M := MulAction.instChartedSpaceQuotient
    letI : IsManifold (modelWithCornersSelf ℂ E) ⊤ M := TauCeti.instIsManifoldQuotient
    ∀ (S : SmoothQuasiProjectiveStructure E M),
      ((∃ Φ : Diffeomorph (modelWithCornersSelf ℂ E)
          (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) U (TeichmullerSpace g) ⊤,
          ∀ (γ : H) (u : U), Φ (γ • u) = γ • Φ u) ∨
       (∃ Φ : U ≃ₜ TeichmullerSpace g,
          Complex.IsAntiholomorphic E U (TeichmullerComplexModel g) (TeichmullerSpace g) Φ ∧
          Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E U Φ.symm ∧
          ∀ (γ : H) (u : U), Φ (γ • u) = γ • Φ u)) →
      ∀ (C : QPCompactification S) (x₀ : M),
        C.IsMaximal (MonoidHom.id (FundamentalGroup M x₀)) := by
  intro M S hΦ C x₀ a δ h
  let := teichmullerChartedSpace g hg
  have h1 : localMeridianClass zero_lt_one a.restriction = 1 := by
    have h' : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (localMeridianClass zero_lt_one a.restriction) = 1 := h
    exact (MulEquiv.map_eq_one_iff _).1 h'
  rcases hΦ with ⟨Φ, -⟩ | ⟨Φ, hΦ1, -, -⟩
  · exact necAux_main hg H S C a h1 Φ.toHomeomorph id (Or.inl rfl)
      (fun B w hB => (Φ.mdifferentiable (by simp) _).comp w hB)
  · exact necAux_main hg H S C a h1 Φ (starRingEnd ℂ) (Or.inr rfl)
      (fun B w hB => maxproper_antiholo_comp (F := Φ) (φ := B) (z := w) (hΦ1 _) hB)