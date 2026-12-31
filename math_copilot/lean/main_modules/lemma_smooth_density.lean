-- lemma_smooth_density: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_smooth_density_22bacfa8) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold BigOperators

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}
  {P : C.PoincareKahlerInput N} {K : C.PoincareKahler P}
  {j : Fin B.numComponents} {Ω : Set ℂ}

/-- The shell on the logarithmic covering. -/
def poincareTubeShell (Ω : Set ℂ) (r : ℝ) : Set NormalTubeCylinder :=
  normalTubeCylinderDomain Ω ∩ {q | 0 < ‖(normalTubeCylinderProjection q).2‖ ∧
    ‖(normalTubeCylinderProjection q).2‖ < r}

/-- A shell chart obtained by taking a single period of the logarithmic angle. -/
def poincareTubeShellChart (Ω : Set ℂ) (r θ₀ : ℝ) : Set NormalTubeCylinder :=
  poincareTubeShell Ω r ∩ {q | θ₀ < q 3 ∧ q 3 < θ₀ + 2 * Real.pi}

/-- The product coordinates in the open manifold, used only on sufficiently small punctured shells. -/
noncomputable def PoincareTubeCoordinates.openPoint (D : PoincareTubeCoordinates K j Ω)
    (q : NormalTubeCylinder) : M := by
  classical
  exact Function.invFun C.inclusion (D.point (normalTubeCylinderProjection q))

/-- Matrix of the open Kähler metric in the logarithmic frame. -/
noncomputable def PoincareTubeCoordinates.shellMetric (D : PoincareTubeCoordinates K j Ω)
    (q : NormalTubeCylinder) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k =>
    let d := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q
    K.openData.pair.metric.inner (D.openPoint q)
      (d (poincareTubeFrame i)) (d (poincareTubeFrame k))

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- The ambient Riemannian volume pulled back to an injective angular chart
and extended by zero outside that chart. -/
noncomputable def PoincareTubeCoordinates.shellVolume (D : PoincareTubeCoordinates K j Ω)
    (r θ₀ : ℝ) : Measure NormalTubeCylinder :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨K.openData.pair.metric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle K.openData.pair.metric.toContinuousRiemannianMetric
  let U := poincareTubeShellChart Ω r θ₀
  Measure.map (Subtype.val : U → NormalTubeCylinder)
    (Measure.comap (fun q : U => D.openPoint q) (TauCeti.riemannianVolume 𝓘(ℝ, E) M))

/-- The KS gradient density for the open Kähler metric, multiplied by its
volume Jacobian relative to the product coordinate measure. -/
noncomputable def PoincareTubeCoordinates.shellEnergyDensity
    (D : PoincareTubeCoordinates K j Ω) (r θ₀ : ℝ)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : NormalTubeCylinderSection Ω Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (q : NormalTubeCylinder) : ℝ :=
  let G := D.shellMetric q
  let tensor := (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form q
  ((D.shellVolume r θ₀).rnDeriv (poincareTubeReferenceMeasure Ω) q).toReal *
    ∑ i : Fin 4, ∑ k : Fin 4, G⁻¹ i k * tensor (poincareTubeFrame i) (poincareTubeFrame k)

theorem smoothDensity_projection_norm (point : NormalTubeCylinder) :
    ‖(normalTubeCylinderProjection point).2‖ = Real.exp (-point 2) := by
  simp [normalTubeCylinderProjection, Complex.norm_exp, Complex.mul_re]

theorem smoothDensity_projection_log (point : NormalTubeCylinder) :
    poincareTubeLogRadius (normalTubeCylinderProjection point).2 = point 2 := by
  rw [poincareTubeLogRadius, smoothDensity_projection_norm, one_div, ← Real.exp_neg, neg_neg,
    Real.log_exp]

theorem smoothDensity_shell_depth {radius threshold : ℝ} (hradius : radius ≤ Real.exp (-threshold))
    {point : NormalTubeCylinder} (hpoint : point ∈ poincareTubeShell Ω radius) :
    threshold < point 2 := by
  have hnorm : ‖(normalTubeCylinderProjection point).2‖ < radius := hpoint.2.2
  rw [smoothDensity_projection_norm] at hnorm
  have hlt := Real.exp_lt_exp.mp (hnorm.trans_le hradius)
  linarith

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_chooseRadius (D : PoincareTubeCoordinates K j Ω) {radius : ℝ}
    (hradius : 0 < radius) {lower bound constant : ℝ} (hlower : 0 < lower)
    (hconstant : 0 < constant)
    (hmetric : ∀ u ∈ Ω, lower ≤ D.lambda u) (hcurvature : ∀ u ∈ Ω, |D.kappa u| ≤ bound) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ radius ∧
      ∀ q ∈ poincareTubeShell Ω r₀,
        let u := (normalTubeCylinderProjection q).1
        D.lambda u - D.kappa u / D.ell u (q 2) - constant / (D.ell u (q 2)) ^ 2 ≥
          D.lambda u / 2 := by
  obtain ⟨threshold, hthreshold⟩ := D.ell_bounds
  let cutoff := max threshold (max 1 (4 * (bound + constant) / lower))
  refine ⟨min radius (Real.exp (-cutoff)), lt_min hradius (Real.exp_pos _), min_le_left .., ?_⟩
  intro point hpoint
  dsimp only
  let u := (normalTubeCylinderProjection point).1
  have hu : u ∈ Ω := hpoint.1.1
  have hdepth := smoothDensity_shell_depth (min_le_right radius (Real.exp (-cutoff))) hpoint
  have hle : cutoff ≤ D.ell u (point 2) := hdepth.le.trans
    (hthreshold u hu _ ((le_max_left ..).trans hdepth.le)).1
  have hone : 1 ≤ D.ell u (point 2) :=
    ((le_max_left 1 _).trans (le_max_right threshold _)).trans hle
  have hpos : 0 < D.ell u (point 2) := zero_lt_one.trans_le hone
  have hlarge : 4 * (bound + constant) ≤ lower * D.ell u (point 2) := by
    have hscale := ((le_max_right 1 (4 * (bound + constant) / lower)).trans
      (le_max_right threshold _)).trans hle
    linarith [(div_le_iff₀ hlower).mp hscale]
  have hκ : D.kappa u / D.ell u (point 2) ≤ bound / D.ell u (point 2) :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (hcurvature u hu)) hpos.le
  have hsquare : D.ell u (point 2) ≤ D.ell u (point 2) ^ 2 := by nlinarith
  have hC : constant / (D.ell u (point 2)) ^ 2 ≤ constant / D.ell u (point 2) :=
    div_le_div_of_nonneg_left hconstant.le hpos hsquare
  have herror : (bound + constant) / D.ell u (point 2) ≤ lower / 4 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  rw [add_div] at herror
  change D.lambda u - _ - _ ≥ D.lambda u / 2
  linarith [hmetric u hu]

open Set Filter

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_base_closure (D : PoincareTubeCoordinates K j Ω) :
    ∀ u ∈ closure Ω, D.chart.symm u ∈ B.smoothComponent j := by
  intro u hu
  exact D.closure_base_smooth (mem_image_of_mem _ hu)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_productChart (D : PoincareTubeCoordinates K j Ω) :
    OpenPartialHomeomorph (ℂ × ℂ) C.analyticSpace :=
  letI := N.ambientCharts
  letI := N.componentCharts j
  (D.chart.symm.prod (OpenPartialHomeomorph.refl ℂ)).trans ((N.tube j).productChart D.center)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_product_source (D : PoincareTubeCoordinates K j Ω) :
    closure Ω ×ˢ Metric.ball (0 : ℂ) 1 ⊆ (smoothDensity_productChart D).source := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  intro point hpoint
  have hb := D.base_tube (mem_image_of_mem (⇑D.chart.symm) hpoint.1)
  change (point ∈ (D.chart.symm.prod (OpenPartialHomeomorph.refl ℂ)).source ∧
    (D.chart.symm point.1, point.2) ∈ ((N.tube j).productChart D.center).source)
  simp only [OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.refl_source, mem_prod, mem_univ, and_true,
    (N.tube j).source_eq]
  exact ⟨D.base_target hpoint.1, hb, hpoint.2⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_point_smooth (D : PoincareTubeCoordinates K j Ω) :
    letI := N.ambientCharts
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ D.point (smoothDensity_productChart D).source := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  letI := N.componentComplex j
  have hbase : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ D.chart.symm D.chart.target := by
    have hcomplex : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ D.chart.symm D.chart.target :=
      D.holo_inv.contMDiffOn D.chart.open_target
    simpa using hcomplex.restrictScalars ℝ
  have hp : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℂ × ℂ ↦ (D.chart.symm p.1, p.2)) (D.chart.target ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hbase.prodMap contMDiff_id.contMDiffOn
  exact ((N.tube j).smooth_product D.center).comp (hp.mono fun _ hp ↦ hp.1) fun _ hp ↦ hp.2

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_small_product (D : PoincareTubeCoordinates K j Ω) :
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ D.patchRadius ∧
      ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < radius → D.point (u, z) ∈ range C.inclusion := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  let tube := N.tube j
  let others : Set C.analyticSpace :=
    ⋃ other : {other : Fin B.numComponents // other ≠ j}, B.component other.1
  let good : Set (ℂ × ℂ) := (smoothDensity_productChart D).source ∩ D.point ⁻¹' othersᶜ
  have hothers : IsClosed others :=
    isClosed_iUnion_of_finite fun other : {other : Fin B.numComponents // other ≠ j} ↦
      B.component_closed other.1
  have hgood : IsOpen good :=
    (smoothDensity_productChart D).isOpen_inter_preimage hothers.isOpen_compl
  have hprod : closure Ω ×ˢ ({0} : Set ℂ) ⊆ good := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    have hz' : z = 0 := hz
    subst z
    refine ⟨smoothDensity_product_source D ⟨hu, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
    have hb : D.chart.symm u ∈ tube.base D.center := D.base_tube (mem_image_of_mem _ hu)
    have hpoint : D.point (u, 0) = (D.chart.symm u).val := tube.zero_section D.center _ hb
    rw [mem_preimage, hpoint]
    change (D.chart.symm u).val ∉ others
    intro hothers
    obtain ⟨other, hother⟩ := mem_iUnion.mp hothers
    exact (smoothDensity_base_closure D u hu : D.chart.symm u ∉ _) (mem_iUnion.mpr ⟨other, hother⟩)
  obtain ⟨δ, hδ, hthick⟩ :=
    (D.compact_base.prod (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
      hgood hprod
  obtain ⟨_, m, L, hm, hL, hnormal, htaylor⟩ := D.taylor_control_09129439dc
  obtain ⟨radius, hradius, hrad, hLr⟩ :=
    tubeSmallRadius_09129439dc (lt_min hδ D.patchRadius_pos) hm hL
  have hradδ := hrad.trans (min_le_left δ D.patchRadius)
  have hradD := hrad.trans (min_le_right δ D.patchRadius)
  refine ⟨radius, hradius, hradD, ?_⟩
  intro u hu z hz hnorm
  have hpt : (u, z) ∈ good := hthick <| Metric.mem_thickening_iff.mpr
    ⟨(u, 0), ⟨hu, rfl⟩, by simpa [Prod.dist_eq, dist_zero_right] using hnorm.trans_le hradδ⟩
  have hball : z ∈ Metric.closedBall (0 : ℂ) D.patchRadius := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm.le.trans hradD
  have hne : D.zetaInCoordinates (u, z) ≠ 0 := by
    intro hzero
    have h := (htaylor u hu z hball).2
    rw [hzero, zero_sub, norm_neg, norm_mul, pow_two] at h
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    exact (not_le_of_gt (by linarith : m / 2 < m))
      ((hnormal u hu).1.trans (((le_of_mul_le_mul_right (by simpa [mul_assoc] using h) hzn)).trans
        (hLr ‖z‖ hzn.le hnorm.le)))
  have hframe := D.frame_covers (mem_image_of_mem _ (show (u, z) ∈ _ from ⟨hu, hball⟩))
  have hj : D.point (u, z) ∉ B.component j := fun hj ↦ hne <|
    ((P.sectionNorm j).reduced D.frameIndex).2.2.1 _ hframe |>.mpr hj
  by_contra hout
  have hboundary : D.point (u, z) ∈ C.boundary := hout
  rw [B.boundary_eq, mem_iUnion] at hboundary
  obtain ⟨other, hother⟩ := hboundary
  by_cases heq : other = j
  · exact hj (heq ▸ hother)
  · exact hpt.2 (mem_iUnion.mpr ⟨⟨other, heq⟩, hother⟩)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_kappa_bounded (D : PoincareTubeCoordinates K j Ω) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ u ∈ Ω, |D.kappa u| ≤ bound := by
  obtain ⟨U, hU, hsub, _, hweight, hpos, _⟩ := D.patch_regular_09129439dc
  let W := (fun u : ℂ ↦ (u, (0 : ℂ))) ⁻¹' U
  have hW : IsOpen W := hU.preimage (by fun_prop)
  have hWsub : closure Ω ⊆ W := fun u hu ↦ hsub
    ⟨hu, Metric.mem_closedBall_self D.patchRadius_pos.le⟩
  have hb : ContDiffOn ℝ ∞ D.logBaseB W := by
    have hw : ContDiffOn ℝ ∞ (fun u : ℂ ↦ D.scalars.weight (u, 0)) W :=
      hweight.comp (by fun_prop) fun _ hu ↦ hu
    have hne : ∀ u ∈ W, D.scalars.weight (u, 0) ≠ 0 := fun u hu ↦ (hpos (u, 0) hu).ne'
    exact (hw.inv hne).log fun u hu ↦ inv_ne_zero (hne u hu)
  have hderiv : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ D.logBaseB)) W :=
    (hb.fderiv_of_isOpen hW (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).fderiv_of_isOpen hW (by simp)
  have hκ : ContinuousOn D.kappa W := by
    rw [show D.kappa = (fun u : ℂ ↦
      (fderiv ℝ (fderiv ℝ D.logBaseB) u 1 1 +
        fderiv ℝ (fderiv ℝ D.logBaseB) u (Complex.I • (1 : ℂ)) (Complex.I • (1 : ℂ))) / 4) by
      funext u
      exact TauCeti.re_leviForm_apply D.logBaseB u 1 1]
    exact (((hderiv.continuousOn.clm_apply continuousOn_const).clm_apply
      continuousOn_const).add ((hderiv.continuousOn.clm_apply continuousOn_const).clm_apply
      continuousOn_const)).div_const 4
  obtain ⟨bound, hbound, hupper⟩ := tubeCompactBound_09129439dc D.compact_base
    (hκ.abs.mono hWsub)
  exact ⟨bound, hbound, fun u hu ↦ hupper u (subset_closure hu)⟩

theorem smoothDensity_pullbackMetric_smooth
    {F V X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X]
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (TangentSpace 𝓘(ℝ, V) : X → Type _))
    {W : Set F} (hW : IsOpen W) {f : F → X} (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f W)
    (first second : F) :
    ContDiffOn ℝ ∞ (fun x ↦ metric.inner (f x)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f x first) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f x second)) W := by
  have hlift (direction : F) : ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, V).tangent) ∞
      (fun x : F ↦ (⟨f x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f x direction⟩ :
        TangentBundle 𝓘(ℝ, V) X)) W := by
    intro x hx
    let lift : F → TangentBundle 𝓘(ℝ, F) F :=
      fun y ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm (y, direction)
    have hlift : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).tangent) ∞ lift :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, F) direction ∞
    have hfx : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f (lift x).1 := hf.contMDiffAt (hW.mem_nhds hx)
    have htangent : ContMDiffAt (𝓘(ℝ, F).tangent) (𝓘(ℝ, V).tangent) ∞
        (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, V) f) (lift x) := hfx.contMDiffAt_tangentMap (by simp)
    exact (htangent.comp x hlift.contMDiffAt).contMDiffWithinAt
  intro x hx
  have hpair := (metric.contMDiff.comp_contMDiffOn hf).clm_bundle_apply₂
    (F₁ := V) (F₂ := V) (F₃ := ℝ) (E₃ := Bundle.Trivial X ℝ) (hlift first) (hlift second)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((contMDiffWithinAt_totalSpace_iff.mp (hpair x hx)).2))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_lambda_lower (D : PoincareTubeCoordinates K j Ω) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ u ∈ Ω, lower ≤ D.lambda u := by
  let := N.componentCharts j
  let := N.componentComplex j
  let := N.componentReal j
  by_cases hbase : (closure Ω).Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun u hu ↦ (hbase ⟨u, subset_closure hu⟩).elim⟩
  obtain ⟨center, hcenter⟩ := hbase
  have hcomp : Nonempty (B.smoothComponent j) :=
    ⟨⟨D.chart.symm center, smoothDensity_base_closure D center hcenter⟩⟩
  let chart := D.chart.subtypeRestr hcomp
  have htarget : closure Ω ⊆ chart.target := by
    intro u hu
    have hu' := D.base_target hu
    let p : B.smoothComponent j := ⟨D.chart.symm u, smoothDensity_base_closure D u hu⟩
    have hp : p.val ∈ D.chart.source := D.chart.map_target hu'
    simpa only [show D.chart p.val = u from D.chart.right_inv hu'] using
      D.chart.map_subtype_source hcomp hp
  have hval : EqOn (Subtype.val ∘ chart.symm : ℂ → B.component j) D.chart.symm chart.target := by
    intro u hu
    have hp := chart.map_target hu
    apply D.chart.injOn (show (chart.symm u).val ∈ D.chart.source from by
      simpa only [chart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp)
      (D.chart.map_target (D.chart.subtypeRestr_target_subset hcomp hu))
    exact (chart.right_inv hu).trans (D.chart.right_inv (D.chart.subtypeRestr_target_subset hcomp hu)).symm
  have hinv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ chart.symm chart.target := by
    have hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ D.chart.symm D.chart.target :=
      D.holo_inv.contMDiffOn D.chart.open_target
    have hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ D.chart.symm D.chart.target := by
      simpa using hc.restrictScalars ℝ
    intro u hu
    apply (ContMDiffWithinAt.subtypeVal_comp_iff (B.smoothComponent j) chart.symm _ u).mp
    exact ((hr.mono (D.chart.subtypeRestr_target_subset hcomp)).congr hval) u hu
  have hforward : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ chart chart.source := by
    have hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ D.chart D.chart.source :=
      D.holo.contMDiffOn D.chart.open_source
    have hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ D.chart D.chart.source := by
      simpa using hc.restrictScalars ℝ
    have hmaps : MapsTo (Subtype.val : B.smoothComponent j → B.component j)
        chart.source D.chart.source := by
      intro x hx
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx
    exact hr.comp contMDiff_subtype_val.contMDiffOn hmaps
  let derivative (u : ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chart.symm u (1 : ℂ)
  let coefficient (u : ℂ) := (K.curvePair j).metric.inner (chart.symm u) (derivative u) (derivative u)
  have hcont := smoothDensity_pullbackMetric_smooth (K.curvePair j).metric
    chart.open_target hinv (1 : ℂ) (1 : ℂ)
  have hcontinuous : ContinuousOn coefficient (closure Ω) := hcont.continuousOn.mono htarget
  have hpositive : ∀ u ∈ closure Ω, 0 < coefficient u := by
    intro u hu
    have hmem := htarget hu
    have hf := hforward.contMDiffAt (chart.open_source.mem_nhds (chart.map_target hmem))
    have hforward' := hf.mdifferentiableAt (by simp)
    have hinv' := (hinv.contMDiffAt (chart.open_target.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hinverse := chart.mfderiv_apply_mfderiv_symm_apply hmem hforward' hinv' (1 : ℂ)
    apply (K.curvePair j).metric.pos
    intro hzero
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chart.symm u (1 : ℂ) = 0 at hzero
    rw [hzero, map_zero] at hinverse
    exact one_ne_zero (α := ℂ) hinverse.symm
  have hcoeff : ∀ u ∈ Ω, coefficient u = D.lambda u := by
    intro u hu
    have hmem := htarget (subset_closure hu)
    have hdiff : derivative u = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.chart.symm u (1 : ℂ) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chart.symm u (1 : ℂ) = _
      rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℂ))
        (I := 𝓘(ℝ, ℂ)) (f := chart.symm) (x := u) (1 : ℂ)]
      exact DFunLike.congr_fun (Filter.eventuallyEq_of_mem (chart.open_target.mem_nhds hmem)
        hval).mfderiv_eq _
    simpa [coefficient, hdiff] using (D.metric_eq u hu (chart.symm u) (hval hmem)).2 1 1
  obtain ⟨best, hbest, hmin⟩ := D.compact_base.exists_isMinOn ⟨center, hcenter⟩ hcontinuous
  refine ⟨coefficient best, hpositive best hbest, fun u hu ↦ ?_⟩
  rw [← hcoeff u hu]
  exact hmin (subset_closure hu)

theorem smoothDensity_projection_smooth :
    ContDiff ℝ ∞ normalTubeCylinderProjection := by
  unfold normalTubeCylinderProjection
  have component (index : Fin 4) : ContDiff ℝ ∞ (fun p : NormalTubeCylinder ↦ p index) :=
    (EuclideanSpace.proj (𝕜 := ℝ) index : NormalTubeCylinder →L[ℝ] ℝ).contDiff
  have complexComponent (index : Fin 4) : ContDiff ℝ ∞
      (fun p : NormalTubeCylinder ↦ (p index : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (component index)
  have hb : ContDiff ℝ ∞ (fun p : NormalTubeCylinder ↦ (⟨p 0, p 1⟩ : ℂ)) := by
    have heq : (fun p : NormalTubeCylinder ↦ (⟨p 0, p 1⟩ : ℂ)) =
        fun p ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    rw [heq]
    exact (complexComponent 0).add ((complexComponent 1).mul contDiff_const)
  exact hb.prodMk (((complexComponent 2).neg.add
    ((complexComponent 3).mul contDiff_const)).cexp)

theorem smoothDensity_projection_injOn (radius angle : ℝ) :
    InjOn normalTubeCylinderProjection (poincareTubeShellChart Ω radius angle) := by
  intro left hl right hr heq
  have hfirst := congrArg Prod.fst heq
  have hsecond := congrArg Prod.snd heq
  have hzero : left 0 = right 0 := congrArg Complex.re hfirst
  have hone : left 1 = right 1 := congrArg Complex.im hfirst
  have htwo : left 2 = right 2 := neg_injective <| Real.exp_injective <| by
    simpa only [smoothDensity_projection_norm] using congrArg norm hsecond
  obtain ⟨integer, hexp⟩ := Complex.exp_eq_exp_iff_exists_int.mp hsecond
  have heqangle : left 3 = right 3 + (integer : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hexp
  have ha1 : angle < left 3 := hl.2.1
  have ha2 : left 3 < angle + 2 * Real.pi := hl.2.2
  have hb1 : angle < right 3 := hr.2.1
  have hb2 : right 3 < angle + 2 * Real.pi := hr.2.2
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hupper : (integer : ℝ) < 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hp.le]
  have hlower : (-1 : ℝ) < integer := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hp.le]
  have hinteger : integer = 0 := by
    have h₁ : integer < 1 := by exact_mod_cast hupper
    have h₂ : -1 < integer := by exact_mod_cast hlower
    omega
  have hthree : left 3 = right 3 := by simpa [hinteger] using heqangle
  ext index
  fin_cases index <;> assumption

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_inverseInterior_smooth :
    letI := N.ambientCharts
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) ∞ (Function.invFun C.inclusion) (range C.inclusion) := by
  classical
  let := N.ambientCharts
  let := N.ambientComplex
  let interior : TopologicalSpace.Opens C.analyticSpace := ⟨range C.inclusion, C.interior_open⟩
  let inverse : interior → M := fun x ↦ Function.invFun C.inclusion x.val
  have hEq : C.inclusion ∘ inverse = (Subtype.val : interior → C.analyticSpace) := by
    funext x
    exact Function.invFun_eq x.property
  have hholo : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) inverse := by
    apply (C.interior_test_holomorphic inverse).mpr
    change MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin C.N → ℂ)
      (C.ambientMap ∘ (C.inclusion ∘ inverse))
    rw [hEq]
    exact (N.analytic_compatibility _).mp ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  have hr : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) ∞ inverse := by
    have hh : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ inverse := hholo.contMDiff
    simpa using hh.restrictScalars ℝ
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := interior) (x := ⟨x, hx⟩)).mp
    hr.contMDiffAt).contMDiffWithinAt

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_openPoint_smooth_injOn (D : PoincareTubeCoordinates K j Ω) {r : ℝ}
    (hr : r ≤ D.patchRadius)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → D.point (u, z) ∈ range C.inclusion)
    (angle : ℝ) :
    ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) ∞ D.openPoint (poincareTubeShell Ω r) ∧
      InjOn D.openPoint (poincareTubeShellChart Ω r angle) := by
  let := N.ambientCharts
  have hsource : MapsTo normalTubeCylinderProjection (poincareTubeShell Ω r)
      (smoothDensity_productChart D).source := by
    intro q hq
    apply smoothDensity_product_source D
    refine ⟨subset_closure hq.1.1, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right] using
      hq.2.2.trans (hr.trans_lt D.patchRadius_lt_one)
  have hmaps : MapsTo (D.point ∘ normalTubeCylinderProjection) (poincareTubeShell Ω r)
      (range C.inclusion) := by
    intro q hq
    exact hinside _ (subset_closure hq.1.1) _ (norm_pos_iff.mp hq.2.1) hq.2.2
  refine ⟨smoothDensity_inverseInterior_smooth.comp
    ((smoothDensity_point_smooth D).comp smoothDensity_projection_smooth.contMDiff.contMDiffOn hsource)
    hmaps, ?_⟩
  intro left hleft right hright heq
  have hleft' := Function.invFun_eq (hmaps hleft.1)
  have hright' := Function.invFun_eq (hmaps hright.1)
  apply smoothDensity_projection_injOn r angle hleft hright
  apply (smoothDensity_productChart D).injOn (hsource hleft.1) (hsource hright.1)
  exact hleft'.symm.trans ((congrArg C.inclusion heq).trans hright')

theorem smoothDensity_shell_open (hΩ : IsOpen Ω) (radius : ℝ) :
    IsOpen (poincareTubeShell Ω radius) := by
  let pr := normalTubeCylinderProjection
  have hpr : Continuous pr := smoothDensity_projection_smooth.continuous
  have hbase : IsOpen {q | (pr q).1 ∈ Ω} := hΩ.preimage hpr.fst
  have ht : Continuous (fun q : NormalTubeCylinder ↦ q 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  have hn : Continuous (fun q : NormalTubeCylinder ↦ ‖(pr q).2‖) := hpr.snd.norm
  have htime : IsOpen {q : NormalTubeCylinder | 0 < q 2} := isOpen_lt continuous_const ht
  have hpos : IsOpen {q : NormalTubeCylinder | 0 < ‖(pr q).2‖} :=
    isOpen_lt continuous_const hn
  have hlt : IsOpen {q : NormalTubeCylinder | ‖(pr q).2‖ < radius} :=
    isOpen_lt hn continuous_const
  exact (hbase.inter htime).inter (hpos.inter hlt)

theorem smoothDensity_shellChart_open (hΩ : IsOpen Ω) (radius angle : ℝ) :
    IsOpen (poincareTubeShellChart Ω radius angle) := by
  have ht : Continuous (fun q : NormalTubeCylinder ↦ q 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  exact (smoothDensity_shell_open hΩ radius).inter
    ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const))

noncomputable def smoothDensity_complexCoordinate (index : Fin 4) : NormalTubeCylinder →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj index)

theorem smoothDensity_projection_deriv (q v : NormalTubeCylinder) :
    (show ℂ × ℂ from mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ)
      normalTubeCylinderProjection q v) =
      ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I,
        (normalTubeCylinderProjection q).2 * (-(v 2 : ℂ) + (v 3 : ℂ) * Complex.I)) := by
  let base := smoothDensity_complexCoordinate 0 + Complex.I • smoothDensity_complexCoordinate 1
  let logarithm := -smoothDensity_complexCoordinate 2 +
    Complex.I • smoothDensity_complexCoordinate 3
  have hbase (point : NormalTubeCylinder) :
      base point = (normalTubeCylinderProjection point).1 := by
    apply Complex.ext <;> simp [base, smoothDensity_complexCoordinate,
      normalTubeCylinderProjection, mul_comm]
  have hlog (point : NormalTubeCylinder) :
      logarithm point = -(point 2 : ℂ) + (point 3 : ℂ) * Complex.I := by
    simp [logarithm, smoothDensity_complexCoordinate, mul_comm]
  have hderiv := base.hasFDerivAt.prodMk
    ((Complex.hasStrictFDerivAt_exp_real (logarithm q)).hasFDerivAt.comp q logarithm.hasFDerivAt)
  have heq : (fun point : NormalTubeCylinder ↦ (base point, Complex.exp (logarithm point))) =
      normalTubeCylinderProjection := by
    funext point
    exact Prod.ext (hbase point) (congrArg Complex.exp (hlog point))
  have hderiv' : HasFDerivAt normalTubeCylinderProjection
      (base.prod ((Complex.exp (logarithm q) • 1) ∘L logarithm)) q := heq ▸ hderiv
  have hD : (show NormalTubeCylinder →L[ℝ] ℂ × ℂ from mfderiv 𝓘(ℝ, NormalTubeCylinder)
      𝓘(ℝ, ℂ × ℂ) normalTubeCylinderProjection q) =
      fderiv ℝ normalTubeCylinderProjection q := mfderiv_eq_fderiv
  have hDv := DFunLike.congr_fun (hD.trans hderiv'.fderiv) v
  refine hDv.trans ?_
  change (base v, Complex.exp (logarithm q) * logarithm v) = _
  rw [← hlog v]
  exact Prod.ext (by simp [base, smoothDensity_complexCoordinate, mul_comm])
    (by rw [← heq])

theorem smoothDensity_projection_frame (q : NormalTubeCylinder) :
    (fun i ↦ (show ℂ × ℂ from mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ)
      normalTubeCylinderProjection q (poincareTubeFrame i))) =
    ![(1, 0), (Complex.I, 0), (0, (normalTubeCylinderProjection q).2),
      (0, (normalTubeCylinderProjection q).2 * Complex.I)] := by
  funext index
  rw [smoothDensity_projection_deriv]
  fin_cases index <;> simp [poincareTubeFrame, PiLp.single_apply]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_inclusion_holo :
    letI := N.ambientCharts
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) C.inclusion := by
  let := N.ambientCharts
  exact (N.analytic_compatibility _).mpr C.interior_holomorphic

theorem smoothDensity_mfderiv_complex {F V X Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → Y} {point : X} (h : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, V) f point) (v : F) :
    (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f point (Complex.I • v)) =
      Complex.I • (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f point v) := by
  have hreal (w : F) : (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f point w) =
      (show V from mfderiv 𝓘(ℂ, F) 𝓘(ℂ, V) f point w) :=
    (h.mfderiv_restrictScalarsSelf_apply ℝ w).symm
  rw [hreal, hreal]
  exact (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, V) f point).map_smul Complex.I v

theorem smoothDensity_tangentLift {F V X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X] {f : F → X} {point : F}
    (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f point) (direction : F) :
    ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, V).tangent) ∞
      (fun x : F ↦ (⟨f x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f x direction⟩ :
        TangentBundle 𝓘(ℝ, V) X)) point := by
  let lift : F → TangentBundle 𝓘(ℝ, F) F :=
    fun y ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm (y, direction)
  have hlift : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).tangent) ∞ lift :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, F) direction ∞
  have hfx : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f (lift point).1 := hf
  exact (hfx.contMDiffAt_tangentMap (by simp)).comp point hlift.contMDiffAt

theorem smoothDensity_smulTangentLift {F V X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℂ, V) ∞ X] {f : F → X} {point : F}
    (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f point) (direction : F) :
    ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, V).tangent) ∞
      (fun x : F ↦ (⟨f x, (show V from Complex.I •
        (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f x direction))⟩ :
        TangentBundle 𝓘(ℝ, V) X)) point := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold V X
  have hJ := J.toEndomorphism.contMDiff.contMDiffAt.comp point hf
  have hlift := smoothDensity_tangentLift hf direction
  have h := hJ.clm_bundle_apply hlift
  convert h using 1
  funext y
  congr 1

theorem smoothDensity_smoothTwoForm_pullback {F V X : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ∞ X] {f : F → X} {W : Set F} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f W) (form : SmoothTwoForm 𝓘(ℝ, V) X)
    (first second : F) :
    ContDiffOn ℝ ∞ (fun p ↦ form.eval₂ (f p)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p first)
      (show TangentSpace 𝓘(ℝ, V) (f p) from
        Complex.I • (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p second))) W := by
  let U : TopologicalSpace.Opens F := ⟨W, hW⟩
  let firstField (p : U) : TangentSpace 𝓘(ℝ, V) (f p) :=
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p first
  let secondField (p : U) : TangentSpace 𝓘(ℝ, V) (f p) :=
    Complex.I • (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p second)
  have hA : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, V).tangent) ∞
      (fun p : U ↦ (⟨f p, firstField p⟩ : TangentBundle 𝓘(ℝ, V) X)) :=
    fun p ↦ contMDiffAt_subtype_iff.mpr
      (smoothDensity_tangentLift (hf.contMDiffAt (hW.mem_nhds p.property)) first)
  have hB : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, V).tangent) ∞
      (fun p : U ↦ (⟨f p, secondField p⟩ : TangentBundle 𝓘(ℝ, V) X)) :=
    fun p ↦ contMDiffAt_subtype_iff.mpr
      (smoothDensity_smulTangentLift (hf.contMDiffAt (hW.mem_nhds p.property)) second)
  have h := form.contMDiff_apply hA hB
  intro point hp
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  apply ContMDiffAt.contMDiffWithinAt
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨point, hp⟩)).mp (h (⟨point, hp⟩ : U))

theorem smoothDensity_height_smooth {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ∞ X]
    {divisor : Set X} (H : PoincareSectionNorm (F := V) divisor) (constant : ℝ)
    {point : X} (hpoint : point ∉ divisor) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (poincareLogHeight constant H.normSq) point := by
  obtain ⟨index, hindex⟩ := H.line.covers point
  have hdom := (H.line.isOpen_domain index).mem_nhds hindex
  have hcomplex := (H.reduced index).2.1.contMDiffOn (n := ∞) (H.line.isOpen_domain index)
  have heq : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (H.equation index) point := by
    simpa using (hcomplex.contMDiffAt hdom).restrictScalars ℝ
  have hn := (H.weight_smooth index).contMDiffAt hdom
  have hnormSq : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ z.re * z.re + z.im * z.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hproduct := (hnormSq.contMDiff.contMDiffAt.comp point heq).mul hn
  have hne : Complex.normSq (H.equation index point) * H.weight index point ≠ 0 :=
    mul_ne_zero (Complex.normSq_pos.mpr (fun h ↦ hpoint
      (((H.reduced index).2.2.1 point hindex).mp h))).ne' (H.weight_pos index point hindex).ne'
  have hlog := ((Real.contDiffAt_log (n := ∞)).mpr hne).contMDiffAt.comp point hproduct
  have hlocal := (contMDiffAt_const (c := constant)).sub hlog
  apply hlocal.congr_of_eventuallyEq
  exact Filter.mem_of_superset hdom fun x hx ↦ by
    change poincareLogHeight constant H.normSq x = constant - Real.log
      (Complex.normSq (H.equation index x) * H.weight index x)
    rw [poincareLogHeight, H.normSq_eq _ _ hx]

theorem smoothDensity_height_deriv {F V X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℂ, V) ∞ X] {f : F → X} {W : Set F} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f W) {height : X → ℝ}
    (hheight : ∀ p ∈ W, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ height (f p))
    (direction : F) (rotated : Bool) :
    ContDiffOn ℝ ∞ (fun p ↦ (show ℝ from
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) height (f p) (if rotated then
        (show V from Complex.I • (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p direction))
          else mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p direction))) W := by
  intro p hp
  let lift (p : F) : TangentBundle 𝓘(ℝ, V) X :=
    ⟨f p, if rotated then
        (show V from Complex.I • (show V from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p direction))
      else mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f p direction⟩
  have hf' := hf.contMDiffAt (hW.mem_nhds hp)
  have hlift : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, V).tangent) ∞ lift p := by
    cases rotated
    · exact smoothDensity_tangentLift hf' direction
    · exact smoothDensity_smulTangentLift hf' direction
  have ht : ContMDiffAt (𝓘(ℝ, V).tangent) (𝓘(ℝ, ℝ).tangent) ∞
      (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, ℝ) height) (lift p) :=
    (hheight p hp).contMDiffAt_tangentMap (by simp)
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp p
    (ht.comp p hlift)
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt

theorem smoothDensity_dlogNorm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ Real.log (Complex.normSq w))
      ((2 : ℝ) • (Complex.reCLM.comp ((z⁻¹ : ℂ) • ContinuousLinearMap.id ℝ ℂ))) z := by
  have heq := (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
    (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt) (x := z)
  have h := heq.log (Complex.normSq_pos.mpr hz).ne'
  convert h using 1
  · rfl
  · ext w
    change 2 * (z⁻¹ * w).re = _
    rw [mul_comm z⁻¹ w, ← div_eq_mul_inv, Complex.div_re]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      Pi.add_apply, Pi.mul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      ← Complex.normSq_apply, div_eq_mul_inv]
    ring

theorem smoothDensity_height_deriv_frame {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ∞ X]
    {divisor : Set X} (H : PoincareSectionNorm (F := V) divisor) (constant : ℝ)
    {point : X} {index : H.line.Index} (hindex : point ∈ H.line.domain index)
    (hpoint : point ∉ divisor) (v : V) :
    let h := poincareLogHeight constant H.normSq
    let z := H.equation index
    let w := Real.log ∘ H.weight index
    let dh : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) h point
    let dz : V →L[ℝ] ℂ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) z point
    let dw : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) w point
    (⟨-dh v / 2, dh (Complex.I • v) / 2⟩ : ℂ) = dz v / z point +
      (⟨dw v / 2, -dw (Complex.I • v) / 2⟩ : ℂ) := by
  dsimp only
  let z := H.equation index
  let w := Real.log ∘ H.weight index
  have hdom := (H.line.isOpen_domain index).mem_nhds hindex
  have hz : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, ℂ) z point :=
    (H.reduced index).2.1.mdifferentiableAt hdom
  have hzr : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) z point := by
    simpa using hz.restrictScalars ℝ
  have hweight := (H.weight_smooth index).contMDiffAt hdom
  have hw : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) w point :=
    ((((Real.contDiffAt_log (n := ∞)).mpr (H.weight_pos index point hindex).ne').contMDiffAt.comp
      point hweight).mdifferentiableAt (by simp))
  have hne : z point ≠ 0 := fun h ↦ hpoint (((H.reduced index).2.2.1 _ hindex).mp h)
  let g : X → ℝ := (fun t : ℂ ↦ Real.log (Complex.normSq t)) ∘ z
  have hgz := smoothDensity_dlogNorm hne
  have hg : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) g point :=
    hgz.differentiableAt.mdifferentiableAt.comp point hzr
  have heev : poincareLogHeight constant H.normSq =ᶠ[𝓝 point]
      (fun x ↦ constant - g x - w x) := by
    have hneev : ∀ᶠ x in 𝓝 point, z x ≠ 0 := hzr.continuousAt.eventually_ne hne
    filter_upwards [hdom, hneev] with x hx hzx
    rw [poincareLogHeight, H.normSq_eq _ _ hx, Real.log_mul
      (Complex.normSq_pos.mpr hzx).ne' (H.weight_pos _ _ hx).ne']
    change constant - (Real.log (Complex.normSq (z x)) + w x) = constant - g x - w x
    have : g x = Real.log (Complex.normSq (z x)) := rfl
    rw [this]
    ring
  let dz : V →L[ℝ] ℂ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) z point
  let dw : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) w point
  have hcalc (direction : V) : (show ℝ from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ)
      (poincareLogHeight constant H.normSq) point direction) =
      -(2 * (dz direction / z point).re) - dw direction := by
    have hderiv (direction : V) : (show ℝ from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) g point direction) =
        2 * (dz direction / z point).re := by
      refine (mfderiv_comp_apply point hgz.differentiableAt.mdifferentiableAt hzr direction).trans ?_
      have hh : (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
          (fun t : ℂ ↦ Real.log (Complex.normSq t)) (z point)) =
          (2 : ℝ) • (Complex.reCLM.comp ((z point)⁻¹ • ContinuousLinearMap.id ℝ ℂ)) :=
        (show _ = fderiv ℝ (fun t : ℂ ↦ Real.log (Complex.normSq t)) (z point) from
          mfderiv_eq_fderiv).trans hgz.fderiv
      change _ = 2 * (dz direction / z point).re
      rw [show (dz direction / z point : ℂ) = (z point)⁻¹ * dz direction by
        rw [div_eq_mul_inv, mul_comm]]
      exact DFunLike.congr_fun hh (dz direction)
    have hlocal : (show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ)
        (poincareLogHeight constant H.normSq) point) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (((fun _ : X ↦ constant) - g) - w) point := by
      exact heev.mfderiv_eq
    have hlocal' := DFunLike.congr_fun hlocal direction
    rw [mfderiv_sub (mdifferentiableAt_const.sub hg) hw,
      mfderiv_sub mdifferentiableAt_const hg, mfderiv_const] at hlocal'
    exact hlocal'.trans (by
      change 0 - (show ℝ from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) g point direction) - dw direction = _
      rw [hderiv, zero_sub])
  let dh : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (poincareLogHeight constant H.normSq) point
  change (⟨-dh v / 2, dh (Complex.I • v) / 2⟩ : ℂ) = dz v / z point +
    (⟨dw v / 2, -dw (Complex.I • v) / 2⟩ : ℂ)
  have hh (direction : V) : dh direction = -(2 * (dz direction / z point).re) - dw direction := hcalc direction
  rw [hh v, hh (Complex.I • v)]
  have hI : dz (Complex.I • v) = Complex.I * dz v := smoothDensity_mfderiv_complex hz v
  rw [hI]
  apply Complex.ext
  · simp only [Complex.add_re]; ring
  · simp only [Complex.add_im, mul_div_assoc, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    ring

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_shell_chain (D : PoincareTubeCoordinates K j Ω) {radius : ℝ}
    (hr : radius ≤ D.patchRadius)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < radius → D.point (u, z) ∈ range C.inclusion)
    {q : NormalTubeCylinder} (hq : q ∈ poincareTubeShell Ω radius) (v : NormalTubeCylinder) :
    letI := N.ambientCharts
    let x := D.openPoint q
    let p := normalTubeCylinderProjection q
    C.inclusion x = D.point p ∧
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q v)) =
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ) normalTubeCylinderProjection q v)) := by
  let := N.ambientCharts
  let x := D.openPoint q
  let p := normalTubeCylinderProjection q
  have hdeq : EqOn (C.inclusion ∘ D.openPoint) (D.point ∘ normalTubeCylinderProjection)
      (poincareTubeShell Ω radius) := by
    intro y hy
    exact Function.invFun_eq (hinside _ (subset_closure hy.1.1) _ (norm_pos_iff.mp hy.2.1) hy.2.2)
  refine ⟨hdeq hq, ?_⟩
  have hU := (smoothDensity_shell_open D.isOpen_base radius).mem_nhds hq
  have hEq := Filter.eventuallyEq_of_mem hU hdeq
  have hdiff : MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q :=
    (((smoothDensity_openPoint_smooth_injOn D hr hinside 0).1).contMDiffAt hU).mdifferentiableAt
      (by simp)
  have hincl : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x := by
    simpa using ((smoothDensity_inclusion_holo (N := N)).mdifferentiableAt (x := x)).restrictScalars ℝ
  have hball : p.2 ∈ Metric.ball (0 : ℂ) 1 := by
    have hbound : ‖p.2‖ < 1 := hq.2.2.trans (hr.trans_lt D.patchRadius_lt_one)
    simpa only [Metric.mem_ball, dist_zero_right] using hbound
  have hsource := smoothDensity_product_source D (show p ∈ closure Ω ×ˢ Metric.ball (0 : ℂ) 1 from
    ⟨subset_closure hq.1.1, hball⟩)
  have hpoint : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p := by
    have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ D.point (smoothDensity_productChart D).source :=
      smoothDensity_point_smooth D
    exact (hs.contMDiffAt ((smoothDensity_productChart D).open_source.mem_nhds hsource)).mdifferentiableAt
      (by simp)
  have hpr := (smoothDensity_projection_smooth.differentiable (by simp)).differentiableAt
    (x := q) |>.mdifferentiableAt
  exact (mfderiv_comp_apply q hincl hdiff v).symm.trans
    ((DFunLike.congr_fun hEq.mfderiv_eq v).trans (mfderiv_comp_apply q hpoint hpr v))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_ambientHeight (P : C.PoincareKahlerInput N)
    (index : Fin B.numComponents) : C.analyticSpace → ℝ :=
  letI := N.ambientCharts
  poincareLogHeight P.c₀ (P.sectionNorm index).normSq

noncomputable def smoothDensity_heightVector {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] (h : X → ℝ) (x : X) (v : V) : ℂ :=
  let d : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) h x
  ⟨-d v / 2, d (Complex.I • v) / 2⟩

def smoothDensity_complexDot (v w : ℂ) : ℝ := v.re * w.re + v.im * w.im

theorem smoothDensity_logLevi {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ∞ X]
    {height : X → ℝ} {point : X} (hh : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 2 height point)
    (hpos : 0 < height point) (v w : V) :
    -poincareLeviTwoFormValue (Real.log ∘ height) point v (Complex.I • w) =
      smoothDensity_complexDot (smoothDensity_heightVector height point v)
        (smoothDensity_heightVector height point w) / (height point) ^ 2 -
      poincareLeviTwoFormValue height point v (Complex.I • w) / height point := by
  let d : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) height point
  let c : StrongDual ℂ V := StrongDual.extendRCLike (𝕜 := ℂ) (F := V)
    (mvfderiv 𝓘(ℝ, V) height point)
  have hcFormula (u : V) : c u = (d u : ℂ) - Complex.I * ((d (Complex.I • u) : ℝ) : ℂ) := rfl
  have hcre (u : V) : (c u).re = d u := by
    rw [hcFormula]; simp [Complex.mul_re]
  have hcim (u : V) : (c u).im = -d (Complex.I • u) := by
    rw [hcFormula]; simp [Complex.mul_im]
  have hcI : c (Complex.I • w) = Complex.I * c w := c.map_smul Complex.I w
  have hsecond : iteratedDeriv 2 Real.log (height point) = -((height point) ^ 2)⁻¹ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      Real.deriv_log', deriv_inv]
  have heq := manifoldLeviForm_scalar_comp_apply
    ((Real.contDiffAt_log (n := 2)).mpr hpos.ne') hh v (Complex.I • w)
  rw [Real.deriv_log, hsecond] at heq
  change _ = _ + (_ : ℂ) * ((4 : ℂ)⁻¹ * (star (c v) * c (Complex.I • w))) at heq
  rw [hcI] at heq
  have hfour : ((4 : ℂ)⁻¹).re = (4 : ℝ)⁻¹ := by norm_num [Complex.inv_re]
  have hfour' : ((4 : ℂ)⁻¹).im = 0 := by norm_num [Complex.inv_im]
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero, sub_zero, zero_sub,
    hcre, hcim, hfour, hfour'] at him
  change -(manifoldLeviForm V (Real.log ∘ height) point v (Complex.I • w)).im =
    ((-d v / 2) * (-d w / 2) + (d (Complex.I • v) / 2) * (d (Complex.I • w) / 2)) /
      (height point)^2 - (manifoldLeviForm V height point v (Complex.I • w)).im / height point
  rw [him]
  ring

theorem smoothDensity_levi_pullback {V F X Y : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace V X]
    [TopologicalSpace Y] [ChartedSpace F Y] {g : X → Y} {value : Y → ℝ} {point : X}
    (hg : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, F) 2 g point)
    (hv : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 2 value (g point)) (v w : V) :
    poincareLeviTwoFormValue (value ∘ g) point v w = poincareLeviTwoFormValue value (g point)
      (show F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) g point v)
      (show F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) g point w) := by
  have hd (u : V) : (show F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) g point u) =
      (show F from mfderiv 𝓘(ℂ, V) 𝓘(ℂ, F) g point u) :=
    ((hg.mdifferentiableAt (by norm_num)).mfderiv_restrictScalarsSelf_apply ℝ u).symm
  rw [hd v, hd w]
  exact congrArg Complex.im (manifoldLeviForm_comp_apply hv hg v w)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_ambient_metric_formula (K : C.PoincareKahler P) (x : M) (v w : E) :
    letI := N.ambientCharts
    letI := N.ambientReal
    let y := C.inclusion x
    let di := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x
    let v' : ℂ × ℂ := di v
    let w' : ℂ × ℂ := di w
    K.openData.pair.metric.inner x v w = K.openData.multiple *
      poincareTwoFormValue P.background y v' (Complex.I • w') +
      ∑ index, (smoothDensity_complexDot
          (smoothDensity_heightVector (V := ℂ × ℂ) (smoothDensity_ambientHeight P index) y v')
          (smoothDensity_heightVector (V := ℂ × ℂ) (smoothDensity_ambientHeight P index) y w') /
            (smoothDensity_ambientHeight P index y) ^ 2 -
          poincareTwoFormValue (K.curvature index) y v' (Complex.I • w') /
            smoothDensity_ambientHeight P index y) := by
  let := N.ambientCharts
  let := N.ambientReal
  let := N.ambientComplex
  dsimp only
  let y := C.inclusion x
  let di : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x
  have hci := (smoothDensity_inclusion_holo (N := N)).mdifferentiableAt (x := x)
  have hC (v : E) : di (Complex.I • v) = Complex.I • di v := smoothDensity_mfderiv_complex hci v
  have hreal : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x := by
    simpa using hci.restrictScalars ℝ
  let dT (index) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (P.T index) x
  let dH (index) : (ℂ × ℂ) →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ)
    (smoothDensity_ambientHeight P index) y
  have hd (index) (direction : E) : dT index direction = dH index (di direction) := by
    have hy : y ∉ B.component index := by
      intro hy
      apply (show y ∉ C.boundary from fun hy ↦ hy (mem_range_self x))
      rw [B.boundary_eq]
      exact mem_iUnion.mpr ⟨index, hy⟩
    exact mfderiv_comp_apply x
      ((smoothDensity_height_smooth (P.sectionNorm index) P.c₀ hy).mdifferentiableAt (by simp))
      hreal direction
  have hI : Complex.I • (Complex.I • w) = -w := by
    rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  rw [K.openData.pair.metric_eq, K.openData.formula]
  change K.openData.multiple * poincareTwoFormValue P.background y (di v) (di (Complex.I • w)) -
      ∑ index, poincareLeviTwoFormValue (fun z : M ↦ Real.log (P.T index z)) x v (Complex.I • w) = _
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, hC w]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  have hsplit := K.correction_split index x v (Complex.I • w)
  change _ = (dT index (Complex.I • v) * dT index (Complex.I • w) -
    dT index v * dT index (Complex.I • (Complex.I • w))) / (4 * (P.T index x)^2) -
    poincareTwoFormValue (K.curvature index) y (di v) (di (Complex.I • w)) / P.T index x at hsplit
  rw [hI, map_neg, hd index v, hd index w, hd index (Complex.I • v), hd index (Complex.I • w)] at hsplit
  rw [hC v, hC w, show P.T index x = smoothDensity_ambientHeight P index y from rfl] at hsplit
  refine hsplit.trans ?_
  change _ = (-(dH index (di v)) / 2 * (-(dH index (di w)) / 2) +
      dH index (Complex.I • di v) / 2 * (dH index (Complex.I • di w) / 2)) /
      (smoothDensity_ambientHeight P index y) ^ 2 -
    poincareTwoFormValue (K.curvature index) y (di v) (Complex.I • di w) /
      smoothDensity_ambientHeight P index y
  ring

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_ambientRegular (K : C.PoincareKahler P)
    (j : Fin B.numComponents) (y : C.analyticSpace) (v w : ℂ × ℂ) : ℝ :=
  letI := N.ambientCharts
  letI := N.ambientReal
  K.openData.multiple * poincareTwoFormValue P.background y v (Complex.I • w) +
    ∑ index ∈ Finset.univ.erase j,
      (smoothDensity_complexDot
        (smoothDensity_heightVector (smoothDensity_ambientHeight P index) y v)
        (smoothDensity_heightVector (smoothDensity_ambientHeight P index) y w) /
          smoothDensity_ambientHeight P index y ^ 2 -
        poincareTwoFormValue (K.curvature index) y v (Complex.I • w) /
          smoothDensity_ambientHeight P index y)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_regular_contDiff (D : PoincareTubeCoordinates K j Ω)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hsub : W ⊆ (smoothDensity_productChart D).source)
    (havoid : ∀ p ∈ W, ∀ index ≠ j, D.point p ∉ B.component index) (v w : ℂ × ℂ) :
    letI := N.ambientCharts
    ContDiffOn ℝ ∞ (fun p ↦ smoothDensity_ambientRegular K j (D.point p)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p v)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p w)) W := by
  let := N.ambientCharts
  let := N.ambientReal
  let := N.ambientComplex
  let diff (p : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p
  have hpoint := (smoothDensity_point_smooth D).mono hsub
  have hform (form : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) C.analyticSpace) :
      ContDiffOn ℝ ∞ (fun p ↦ poincareTwoFormValue form (D.point p) (diff p v)
        (Complex.I • diff p w)) W := by
    exact smoothDensity_smoothTwoForm_pullback hW hpoint form v w
  dsimp only [smoothDensity_ambientRegular]
  refine (contDiffOn_const.mul (hform P.background)).add (ContDiffOn.sum ?_)
  intro index hindex
  have hne : index ≠ j := Finset.ne_of_mem_erase hindex
  let height := smoothDensity_ambientHeight P index
  have hh (p) (hp : p ∈ W) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ height (D.point p) :=
    smoothDensity_height_smooth (P.sectionNorm index) P.c₀ (havoid p hp index hne)
  have hval : ContDiffOn ℝ ∞ (fun p ↦ height (D.point p)) W :=
    fun p hp ↦ ((contMDiffAt_iff_contDiffAt.mp ((hh p hp).comp p
      (hpoint.contMDiffAt (hW.mem_nhds hp))))).contDiffWithinAt
  have hhne (p) (hp : p ∈ W) : height (D.point p) ≠ 0 :=
    (zero_lt_one.trans_le (P.height_ge_one index (D.point p) (havoid p hp index hne))).ne'
  have hderiv (direction : ℂ × ℂ) (rotated : Bool) :=
    smoothDensity_height_deriv hW hpoint hh direction rotated
  have hre (direction : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p ↦
      (smoothDensity_heightVector height (D.point p) (diff p direction)).re) W :=
    ((hderiv direction false).neg).div_const 2
  have him (direction : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p ↦
      (smoothDensity_heightVector height (D.point p) (diff p direction)).im) W :=
    (hderiv direction true).div_const 2
  have hdot := ((hre v).mul (hre w)).add ((him v).mul (him w))
  exact (hdot.div (hval.pow 2) (fun p hp ↦ pow_ne_zero _ (hhne p hp))).sub
    ((hform (K.curvature index)).div hval hhne)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_zeroParam (D : PoincareTubeCoordinates K j Ω) {u : ℂ} (hu : u ∈ Ω) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    ∃ p : ℂ → B.smoothComponent j, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ p u ∧
      (Subtype.val ∘ p : ℂ → B.component j) =ᶠ[𝓝 u] D.chart.symm ∧
      (B.smoothComponentInclusion j ∘ p) =ᶠ[𝓝 u] (fun y ↦ D.point (y, 0)) := by
  let := N.ambientCharts
  let := N.ambientComplex
  let := N.componentCharts j
  let := N.componentComplex j
  let x : B.smoothComponent j := ⟨D.chart.symm u, D.base_smooth u hu⟩
  let chart := D.chart.subtypeRestr (show Nonempty (B.smoothComponent j) from ⟨x⟩)
  have htarget (y : ℂ) (hy : y ∈ Ω) : y ∈ chart.target := by
    have hy' := D.base_target (subset_closure hy)
    let a : B.smoothComponent j := ⟨D.chart.symm y, D.base_smooth y hy⟩
    have ha : a.val ∈ D.chart.source := D.chart.map_target hy'
    simpa only [show D.chart a.val = y from D.chart.right_inv hy'] using
      D.chart.map_subtype_source (show Nonempty (B.smoothComponent j) from ⟨x⟩) ha
  have hval : EqOn (Subtype.val ∘ chart.symm : ℂ → B.component j) D.chart.symm chart.target := by
    intro y hy
    have hy' := D.chart.subtypeRestr_target_subset (show Nonempty (B.smoothComponent j) from ⟨x⟩) hy
    apply D.chart.injOn (show (chart.symm y).val ∈ D.chart.source from by
      simpa only [chart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using chart.map_target hy)
      (D.chart.map_target hy')
    exact (chart.right_inv hy).trans (D.chart.right_inv hy').symm
  refine ⟨chart.symm, ?_, eventuallyEq_of_mem (chart.open_target.mem_nhds (htarget u hu)) hval, ?_⟩
  · apply (ContMDiffAt.subtypeVal_comp_iff (B.smoothComponent j) chart.symm u).mp
    exact (((D.holo_inv.contMDiffOn (n := ∞) D.chart.open_target).mono
      (D.chart.subtypeRestr_target_subset ⟨x⟩)).congr hval).contMDiffAt
      (chart.open_target.mem_nhds (htarget u hu))
  · filter_upwards [D.isOpen_base.mem_nhds hu] with y hy
    have hbase : D.chart.symm y ∈ (N.tube j).base D.center :=
      D.base_tube (mem_image_of_mem _ (subset_closure hy))
    change ((chart.symm y).val : C.analyticSpace) = (N.tube j).productChart D.center (D.chart.symm y, 0)
    rw [show (chart.symm y).val = D.chart.symm y from hval (htarget y hy),
      (N.tube j).zero_section D.center _ hbase]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_zeroBlocks (D : PoincareTubeCoordinates K j Ω) {u : ℂ} (hu : u ∈ Ω)
    (v w : ℂ) :
    letI := N.ambientCharts
    letI := N.ambientReal
    let y := D.point (u, 0)
    let d (a : ℂ) : ℂ × ℂ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point (u, 0) (a, 0)
    smoothDensity_ambientRegular K j y (d v) (d w) = D.lambda u * (star v * w).re ∧
      poincareTwoFormValue (K.curvature j) y (d v) (Complex.I • d w) =
        D.kappa u * (star v * w).re := by
  let := N.ambientCharts
  let := N.ambientComplex
  let := N.ambientReal
  let := N.componentCharts j
  let := N.componentComplex j
  let := N.componentReal j
  obtain ⟨param, hparam, hval, hzero⟩ := smoothDensity_zeroParam D hu
  let k := B.smoothComponentInclusion j
  let x := param u
  let y := D.point (u, 0)
  let a (v : ℂ) : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) param u v
  let d (v : ℂ) : ℂ × ℂ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point (u, 0) (v, 0)
  let dk : ℂ →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k x
  have hky : k x = y := hzero.eq_of_nhds
  have hk : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) k :=
    (N.component_holo j).comp ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  have hk2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 k x :=
    (hk.mdifferentiableOn.contMDiffOn isOpen_univ).contMDiffAt (by simp)
  have hkr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k x := by
    simpa using hk.mdifferentiableAt.restrictScalars ℝ (x := x)
  have hpr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) param u := by
    simpa using (hparam.restrictScalars ℝ).mdifferentiableAt (by simp)
  have hmem := smoothDensity_product_source D (show (u, (0 : ℂ)) ∈ _ from
    ⟨subset_closure hu, Metric.mem_ball_self zero_lt_one⟩)
  have hpt := (smoothDensity_point_smooth D).contMDiffAt
    ((smoothDensity_productChart D).open_source.mem_nhds hmem)
  let i : ℂ →L[ℝ] (ℂ × ℂ) := ContinuousLinearMap.inl ℝ ℂ ℂ
  have hdiff (v : ℂ) : dk (a v) = d v := by
    have h₁ := mfderiv_comp_apply u hkr hpr v
    have h₂ := mfderiv_comp_apply u (hpt.mdifferentiableAt (by simp))
      i.differentiableAt.mdifferentiableAt v
    have h₃ := DFunLike.congr_fun (show
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (k ∘ param) u =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (D.point ∘ i) u from hzero.mfderiv_eq) v
    have h₄ : (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) i u v) = (v, 0) :=
      DFunLike.congr_fun i.hasFDerivAt.hasMFDerivAt.mfderiv v
    exact h₁.symm.trans (h₃.trans (h₂.trans (congrArg
      (fun velocity : ℂ × ℂ ↦ (show ℂ × ℂ from
        mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point (i u) velocity)) h₄)))
  have hI (w : ℂ) : dk (Complex.I • w) = Complex.I • dk w :=
    smoothDensity_mfderiv_complex hk.mdifferentiableAt w
  have hmet : (K.curvePair j).metric.inner x (a v) (a w) = D.lambda u * (star v * w).re := by
    have hdiff' (v : ℂ) : a v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.chart.symm u v :=
      (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℂ))
        (I := 𝓘(ℝ, ℂ)) (f := param) (x := u) v).symm.trans (DFunLike.congr_fun hval.mfderiv_eq v)
    rw [hdiff' v, hdiff' w]
    exact (D.metric_eq u hu x hval.eq_of_nhds).2 v w
  have hone (index : Fin B.numComponents) (hne : index ≠ j) : y ∉ B.component index := by
    rw [← hky]
    exact fun hm ↦ x.property (mem_iUnion.mpr ⟨⟨index, hne⟩, hm⟩)
  change smoothDensity_ambientRegular K j y (d v) (d w) = _ ∧
    poincareTwoFormValue (K.curvature j) y (d v) (Complex.I • d w) = _
  constructor
  · rw [← hmet, (K.curvePair j).metric_eq, K.curve_formula]
    change _ = K.openData.multiple * poincareTwoFormValue P.background (k x)
      (dk (a v)) (dk (Complex.I • a w)) - ∑ index ∈ Finset.univ.erase j,
      poincareLeviTwoFormValue (fun z ↦ Real.log ((smoothDensity_ambientHeight P index) (k z)))
        x (a v) (Complex.I • a w)
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, hI, hdiff v, hdiff w, hky]
    unfold smoothDensity_ambientRegular
    congr 1
    apply Finset.sum_congr rfl
    intro index hi
    have hne := hone index (Finset.ne_of_mem_erase hi)
    let H := smoothDensity_ambientHeight P index
    have hs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ H y :=
      smoothDensity_height_smooth (P.sectionNorm index) P.c₀ hne
    have hs' : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 (Real.log ∘ H) (k x) := by
      rw [hky]
      exact (((Real.contDiffAt_log (n := 2)).mpr
        (zero_lt_one.trans_le (P.height_ge_one index y hne)).ne').contMDiffAt.comp y
        (hs.of_le (by simp)))
    have hpull := smoothDensity_levi_pullback hk2 hs' (a v) (Complex.I • a w)
    change _ = poincareLeviTwoFormValue (Real.log ∘ H) (k x) (dk (a v)) (dk (Complex.I • a w)) at hpull
    rw [hI, hdiff v, hdiff w, hky] at hpull
    change _ = -poincareLeviTwoFormValue ((Real.log ∘ H) ∘ k) x (a v) (Complex.I • a w)
    rw [hpull, smoothDensity_logLevi (hs.of_le (by simp)) (zero_lt_one.trans_le
      (P.height_ge_one index y hne)), K.curvature_eq index y hne]
    rfl
  · let H := P.sectionNorm j
    have hc : y ∈ H.line.domain D.frameIndex := D.frame_covers (mem_image_of_mem _
      (show (u, (0 : ℂ)) ∈ _ from ⟨subset_closure hu, Metric.mem_closedBall_self D.patchRadius_pos.le⟩))
    let W := Real.log ∘ H.weight D.frameIndex
    have hw : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 W y :=
      ((Real.contDiffAt_log (n := 2)).mpr (H.weight_pos _ y hc).ne').contMDiffAt.comp y
        (((H.weight_smooth _).contMDiffAt ((H.line.isOpen_domain _).mem_nhds hc)).of_le (by simp))
    have hkparam : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 (k ∘ param) u :=
      hk2.comp u (hparam.of_le (by simp))
    have hda (v : ℂ) : (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (k ∘ param) u v) = d v :=
      (mfderiv_comp_apply u hkr hpr v).trans (hdiff v)
    have hdI : d (Complex.I • w) = Complex.I • d w :=
      (hda _).symm.trans ((smoothDensity_mfderiv_complex
        (hkparam.mdifferentiableAt (by norm_num)) w).trans (congrArg _ (hda w)))
    have hw' : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 W ((k ∘ param) u) := by
      change ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 W (k x)
      rwa [hky]
    have hpull := smoothDensity_levi_pullback hkparam hw' v (Complex.I • w)
    rw [hda v, hda (Complex.I • w), hdI] at hpull
    change poincareLeviTwoFormValue (W ∘ k ∘ param) u v (Complex.I • w) =
      poincareLeviTwoFormValue W (k x) (d v) (Complex.I • d w) at hpull
    rw [hky] at hpull
    have heq : W ∘ k ∘ param =ᶠ[𝓝 u] -D.logBaseB := by
      filter_upwards [hzero] with u' hu'
      change Real.log (H.weight D.frameIndex (k (param u'))) = -Real.log ((D.scalars.weight (u', 0))⁻¹)
      rw [Real.log_inv, neg_neg]
      exact congrArg (fun z ↦ Real.log (H.weight D.frameIndex z)) hu'
    rw [K.curvature_local_frame j D.frameIndex y hc, ← hpull]
    unfold poincareLeviTwoFormValue
    rw [manifoldLeviForm_congr_of_eventuallyEq heq, manifoldLeviForm_neg, LinearMap.neg_apply,
      LinearMap.neg_apply, Complex.neg_im, neg_neg, ← poincareLeviTwoFormValue, D.levi_logBaseB u hu]
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

noncomputable def smoothDensity_formBilin {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    (form : SmoothTwoForm 𝓘(ℝ, V) X) (y : X) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w ↦ form.eval₂ y v (Complex.I • w))
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_add_left ..)
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_smul_left ..)
    (fun v w z ↦ by
      simp only [smul_add]; exact SmoothBundleForm.eval₂_add_right form y v _ _)
    (fun c v w ↦ by
      rw [smul_comm Complex.I c w]; exact SmoothBundleForm.eval₂_smul_right form y c v _)

noncomputable def smoothDensity_heightLinear {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] (height : X → ℝ) (y : X) : V →ₗ[ℝ] ℂ where
  toFun := smoothDensity_heightVector height y
  map_add' v w := by
    let d : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) height y
    apply Complex.ext
    · change -d (v + w) / 2 = -d v / 2 + -d w / 2
      rw [map_add]; ring
    · change d (Complex.I • (v + w)) / 2 = d (Complex.I • v) / 2 + d (Complex.I • w) / 2
      rw [smul_add, map_add]; ring
  map_smul' c v := by
    let d : V →L[ℝ] ℝ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) height y
    rw [RingHom.id_apply]
    apply Complex.ext
    · change -d (c • v) / 2 = (c • (⟨-d v / 2, d (Complex.I • v) / 2⟩ : ℂ)).re
      rw [map_smul]
      simp [Complex.real_smul, Complex.mul_re]; ring
    · change d (Complex.I • (c • v)) / 2 = (c • (⟨-d v / 2, d (Complex.I • v) / 2⟩ : ℂ)).im
      rw [smul_comm Complex.I c v, map_smul]
      simp [Complex.real_smul, Complex.mul_im]; ring

noncomputable def smoothDensity_dotBilin : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ smoothDensity_complexDot
    (fun _ _ _ ↦ by simp only [smoothDensity_complexDot, Complex.add_re, Complex.add_im]; ring)
    (fun _ _ _ ↦ by simp only [smoothDensity_complexDot, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [smoothDensity_complexDot, Complex.add_re, Complex.add_im]; ring)
    (fun _ _ _ ↦ by simp only [smoothDensity_complexDot, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]; ring)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_regularBilin (K : C.PoincareKahler P) (j : Fin B.numComponents)
    (y : C.analyticSpace) : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  letI := N.ambientCharts
  letI := N.ambientReal
  K.openData.multiple • smoothDensity_formBilin P.background y +
    ∑ index ∈ Finset.univ.erase j,
      let H := smoothDensity_ambientHeight P index
      let a := smoothDensity_heightLinear H y
      (H y ^ 2)⁻¹ • smoothDensity_dotBilin.comp a a -
        (H y)⁻¹ • smoothDensity_formBilin (K.curvature index) y

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_regularBilin_apply (K : C.PoincareKahler P) (j : Fin B.numComponents)
    (y : C.analyticSpace) (v w : ℂ × ℂ) :
    smoothDensity_regularBilin K j y v w = smoothDensity_ambientRegular K j y v w := by
  let := N.ambientCharts
  let := N.ambientReal
  simp only [smoothDensity_regularBilin, smoothDensity_ambientRegular, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    smoothDensity_formBilin, LinearMap.mk₂_apply, smoothDensity_dotBilin,
    LinearMap.BilinForm.comp_apply, smoothDensity_heightLinear, LinearMap.coe_mk,
    AddHom.coe_mk, poincareTwoFormValue, SmoothBundleForm.eval₂, div_eq_mul_inv, mul_comm]

noncomputable def smoothDensity_productFrame : Fin 4 → (ℂ × ℂ) :=
  ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]

def smoothDensity_productCoeff (v : ℂ × ℂ) : Fin 4 → ℝ :=
  ![v.1.re, v.1.im, v.2.re, v.2.im]

theorem smoothDensity_product_decompose (v : ℂ × ℂ) :
    ∑ i, smoothDensity_productCoeff v i • smoothDensity_productFrame i = v := by
  simp only [Fin.sum_univ_four, smoothDensity_productCoeff, smoothDensity_productFrame,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  apply Prod.ext
  all_goals
    apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]

theorem smoothDensity_productCoeff_le (v : ℂ × ℂ) (i : Fin 4) :
    |smoothDensity_productCoeff v i| ≤ ‖v‖ := by
  fin_cases i
  · exact (Complex.abs_re_le_norm v.1).trans (norm_fst_le v)
  · exact (Complex.abs_im_le_norm v.1).trans (norm_fst_le v)
  · exact (Complex.abs_re_le_norm v.2).trans (norm_snd_le v)
  · exact (Complex.abs_im_le_norm v.2).trans (norm_snd_le v)

theorem smoothDensity_bilinear_norm {b : LinearMap.BilinForm ℝ (ℂ × ℂ)} {L : ℝ}
    (hb : ∀ i k : Fin 4, |b (smoothDensity_productFrame i) (smoothDensity_productFrame k)| ≤ L)
    (v w : ℂ × ℂ) : |b v w| ≤ 16 * L * ‖v‖ * ‖w‖ := by
  have hproof (i k : Fin 4) : |smoothDensity_productCoeff v i *
      (smoothDensity_productCoeff w k * b (smoothDensity_productFrame i) (smoothDensity_productFrame k))|
        ≤ ‖v‖ * (‖w‖ * L) := by
    simp only [abs_mul]
    exact mul_le_mul (smoothDensity_productCoeff_le _ _)
      (mul_le_mul (smoothDensity_productCoeff_le _ _) (hb i k) (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  have hEq : b v w = ∑ i : Fin 4, ∑ k : Fin 4, smoothDensity_productCoeff v i *
      (smoothDensity_productCoeff w k * b (smoothDensity_productFrame i) (smoothDensity_productFrame k)) := by
    nth_rw 1 [← smoothDensity_product_decompose v, ← smoothDensity_product_decompose w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hEq]
  calc
    _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, |smoothDensity_productCoeff v i *
        (smoothDensity_productCoeff w k * b (smoothDensity_productFrame i) (smoothDensity_productFrame k))| :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ _i : Fin 4, ∑ _k : Fin 4, ‖v‖ * (‖w‖ * L) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hproof i k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem smoothDensity_bilinear_uniform {W : Set (ℂ × ℂ)} (hW : IsOpen W) {radius : ℝ}
    (hr : 0 < radius) (hbase : IsCompact (closure Ω))
    (hsub : closure Ω ×ˢ Metric.closedBall (0 : ℂ) radius ⊆ W)
    {b : (ℂ × ℂ) → LinearMap.BilinForm ℝ (ℂ × ℂ)}
    (hb : ∀ i k : Fin 4, ContDiffOn ℝ ∞ (fun p ↦ b p
      (smoothDensity_productFrame i) (smoothDensity_productFrame k)) W) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ closure Ω, ∀ z ∈ Metric.closedBall (0 : ℂ) radius, ∀ v w : ℂ × ℂ,
      |b (u, z) v w| ≤ L * ‖v‖ * ‖w‖ ∧
      |b (u, z) v w - b (u, 0) v w| ≤ L * ‖z‖ * ‖v‖ * ‖w‖ := by
  classical
  choose C hC hCB using fun i k ↦ tubeCompactBound_09129439dc
    (hbase.prod (isCompact_closedBall (0 : ℂ) radius)) ((hb i k).continuousOn.abs.mono hsub)
  choose L hL hLB using fun i k ↦ tubeVerticalBound_09129439dc hbase hW hsub (hb i k)
  let total := ∑ i : Fin 4, ∑ k : Fin 4, (C i k + L i k)
  have htotal : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ add_nonneg (hC i k) (hL i k)
  have hle (i k : Fin 4) : C i k + L i k ≤ total :=
    (Finset.single_le_sum (fun k _ ↦ add_nonneg (hC i k) (hL i k)) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ add_nonneg (hC i k) (hL i k))
        (Finset.mem_univ i))
  refine ⟨16 * total, by positivity, fun u hu z hz v w ↦ ⟨?_, ?_⟩⟩
  · exact smoothDensity_bilinear_norm (fun i k ↦ (hCB i k (u, z) ⟨hu, hz⟩).trans
      ((le_add_of_nonneg_right (hL i k)).trans (hle i k))) v w
  · have hh : ∀ i k : Fin 4, |(b (u, z) - b (u, 0))
        (smoothDensity_productFrame i) (smoothDensity_productFrame k)| ≤ total * ‖z‖ := by
      intro i k
      simp only [LinearMap.sub_apply, ← Real.norm_eq_abs]
      have hp := hLB i k u hu z hz 0 (Metric.mem_closedBall_self hr.le)
      rw [sub_zero] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (hC i k)).trans (hle i k)) (norm_nonneg _))
    simpa only [LinearMap.sub_apply, mul_assoc] using smoothDensity_bilinear_norm hh v w

theorem smoothDensity_linear_norm {b : (ℂ × ℂ) →ₗ[ℝ] ℂ} {L : ℝ}
    (hb : ∀ i : Fin 4, ‖b (smoothDensity_productFrame i)‖ ≤ L) (v : ℂ × ℂ) :
    ‖b v‖ ≤ 4 * L * ‖v‖ := by
  have heq : b v = ∑ i, smoothDensity_productCoeff v i • b (smoothDensity_productFrame i) := by
    nth_rw 1 [← smoothDensity_product_decompose v]
    simp only [map_sum, map_smul]
  rw [heq]
  calc
    _ ≤ ∑ i : Fin 4, ‖smoothDensity_productCoeff v i • b (smoothDensity_productFrame i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖v‖ * L := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (smoothDensity_productCoeff_le _ _) (hb i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_pointDeriv (D : PoincareTubeCoordinates K j Ω) (p : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  letI := N.ambientCharts
  mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_regularForm (D : PoincareTubeCoordinates K j Ω) (p : ℂ × ℂ) :
    LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  let d := (smoothDensity_pointDeriv D p).toLinearMap
  (smoothDensity_regularBilin K j (D.point p)).comp d d

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_curvatureForm (D : PoincareTubeCoordinates K j Ω) (p : ℂ × ℂ) :
    LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  letI := N.ambientCharts
  letI := N.ambientReal
  let d := (smoothDensity_pointDeriv D p).toLinearMap
  (smoothDensity_formBilin (K.curvature j) (D.point p)).comp d d

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_heightLin (D : PoincareTubeCoordinates K j Ω) (p : ℂ × ℂ) :
    (ℂ × ℂ) →ₗ[ℝ] ℂ :=
  letI := N.ambientCharts
  (smoothDensity_heightLinear (smoothDensity_ambientHeight P j) (D.point p)).comp
    (smoothDensity_pointDeriv D p).toLinearMap

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_shell_metric_eval (D : PoincareTubeCoordinates K j Ω) {radius : ℝ}
    (hr : radius ≤ D.patchRadius)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < radius → D.point (u, z) ∈ range C.inclusion)
    {q : NormalTubeCylinder} (hq : q ∈ poincareTubeShell Ω radius) (i k : Fin 4) :
    letI := N.ambientCharts
    let p := normalTubeCylinderProjection q
    let vel : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, p.2), (0, p.2 * Complex.I)]
    let height := smoothDensity_ambientHeight P j (D.point p)
    D.shellMetric q i k = smoothDensity_regularForm D p (vel i) (vel k) +
      smoothDensity_complexDot (smoothDensity_heightLin D p (vel i))
        (smoothDensity_heightLin D p (vel k)) / height ^ 2 -
      smoothDensity_curvatureForm D p (vel i) (vel k) / height := by
  classical
  let := N.ambientCharts
  let := N.ambientReal
  let p := normalTubeCylinderProjection q
  let x := D.openPoint q
  let vel : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, p.2), (0, p.2 * Complex.I)]
  let d : NormalTubeCylinder →L[ℝ] E := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q
  let di : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion x
  have h (index : Fin 4) : di (d (poincareTubeFrame index)) = smoothDensity_pointDeriv D p (vel index) := by
    have hd := (smoothDensity_shell_chain D hr hinside hq (poincareTubeFrame index)).2
    have hvel := congrFun (smoothDensity_projection_frame q) index
    exact hd.trans (congrArg (smoothDensity_pointDeriv D p) hvel)
  have hy := (smoothDensity_shell_chain D hr hinside hq (poincareTubeFrame i)).1
  change K.openData.pair.metric.inner x (d (poincareTubeFrame i)) (d (poincareTubeFrame k)) = _
  let y := C.inclusion x
  let first := di (d (poincareTubeFrame i))
  let second := di (d (poincareTubeFrame k))
  have hformula : K.openData.pair.metric.inner x (d (poincareTubeFrame i)) (d (poincareTubeFrame k)) =
      K.openData.multiple * poincareTwoFormValue P.background y first (Complex.I • second) +
        ∑ index, (smoothDensity_complexDot
          (smoothDensity_heightVector (smoothDensity_ambientHeight P index) y first)
          (smoothDensity_heightVector (smoothDensity_ambientHeight P index) y second) /
            smoothDensity_ambientHeight P index y ^ 2 -
          poincareTwoFormValue (K.curvature index) y first (Complex.I • second) /
            smoothDensity_ambientHeight P index y) := smoothDensity_ambient_metric_formula K x _ _
  rw [hformula]
  dsimp only [y, first, second]
  rw [show C.inclusion x = D.point p from hy]
  simp only [h i, h k, smoothDensity_regularForm, LinearMap.BilinForm.comp_apply,
    ContinuousLinearMap.coe_coe, smoothDensity_regularBilin_apply, smoothDensity_ambientRegular,
    smoothDensity_heightLin, LinearMap.comp_apply, smoothDensity_heightLinear, LinearMap.coe_mk,
    AddHom.coe_mk, smoothDensity_curvatureForm, smoothDensity_formBilin, LinearMap.mk₂_apply,
    SmoothBundleForm.eval₂, poincareTwoFormValue]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  ring

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_goodProduct (D : PoincareTubeCoordinates K j Ω) {bound : ℝ} (hb : 0 < bound) :
    letI := N.ambientCharts
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ bound ∧ radius ≤ D.patchRadius ∧
    ∃ W : Set (ℂ × ℂ), IsOpen W ∧ closure Ω ×ˢ Metric.closedBall 0 radius ⊆ W ∧
      W ⊆ (smoothDensity_productChart D).source ∧
      (∀ p ∈ W, D.point p ∈ (P.sectionNorm j).line.domain D.frameIndex) ∧
      ∀ p ∈ W, ∀ index ≠ j, D.point p ∉ B.component index := by
  let := N.ambientCharts
  let := N.componentCharts j
  let others : Set C.analyticSpace := ⋃ index : {index : Fin B.numComponents // index ≠ j}, B.component index.1
  let good := (P.sectionNorm j).line.domain D.frameIndex ∩ othersᶜ
  let W := (smoothDensity_productChart D).source ∩ D.point ⁻¹' good
  have ho : IsOpen good := ((P.sectionNorm j).line.isOpen_domain _).inter
    (isClosed_iUnion_of_finite fun index : {index : Fin B.numComponents // index ≠ j} ↦
      B.component_closed index.1).isOpen_compl
  have hW : IsOpen W := (smoothDensity_productChart D).isOpen_inter_preimage ho
  have hbase : closure Ω ×ˢ ({0} : Set ℂ) ⊆ W := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    change z = 0 at hz
    subst z
    refine ⟨smoothDensity_product_source D ⟨hu, Metric.mem_ball_self zero_lt_one⟩,
      D.frame_covers (mem_image_of_mem _ ⟨hu, Metric.mem_closedBall_self D.patchRadius_pos.le⟩), ?_⟩
    have hval : D.point (u, 0) = (D.chart.symm u).val :=
      (N.tube j).zero_section _ _ (D.base_tube (mem_image_of_mem _ hu))
    rw [hval]
    intro h
    obtain ⟨index, hi⟩ := mem_iUnion.mp h
    exact (smoothDensity_base_closure D u hu : D.chart.symm u ∉ _) (mem_iUnion.mpr ⟨index, hi⟩)
  have hcompact := D.compact_base.prod (isCompact_singleton (x := (0 : ℂ)))
  obtain ⟨delta, hd, hs⟩ := hcompact.exists_thickening_subset_open hW hbase
  let radius := min (delta / 2) (min bound D.patchRadius)
  refine ⟨radius, lt_min (by positivity) (lt_min hb D.patchRadius_pos),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    W, hW, ?_, inter_subset_left, fun p hp ↦ hp.2.1, fun p hp index hne hi ↦
      hp.2.2 (mem_iUnion.mpr ⟨⟨index, hne⟩, hi⟩)⟩
  rintro ⟨u, z⟩ ⟨hu, hz⟩
  apply hs
  refine Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨hu, rfl⟩, ?_⟩
  have hz' : ‖z‖ ≤ radius := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hlt : ‖z‖ < delta := (hz'.trans (min_le_left _ _)).trans_lt (by linarith)
  simpa [Prod.dist_eq, dist_zero_right, max_eq_right (norm_nonneg z)] using hlt

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_smooth_bounds (D : PoincareTubeCoordinates K j Ω)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) {radius : ℝ} (hr : 0 < radius)
    (hsub : closure Ω ×ˢ Metric.closedBall 0 radius ⊆ W)
    (hsource : W ⊆ (smoothDensity_productChart D).source)
    (havoid : ∀ p ∈ W, ∀ index ≠ j, D.point p ∉ B.component index) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ closure Ω, ∀ z ∈ Metric.closedBall 0 radius, ∀ v w : ℂ × ℂ,
      |smoothDensity_regularForm D (u, z) v w| ≤ L * ‖v‖ * ‖w‖ ∧
      |smoothDensity_curvatureForm D (u, z) v w| ≤ L * ‖v‖ * ‖w‖ ∧
      |smoothDensity_regularForm D (u, z) v w - smoothDensity_regularForm D (u, 0) v w| ≤
        L * ‖z‖ * ‖v‖ * ‖w‖ ∧
      |smoothDensity_curvatureForm D (u, z) v w - smoothDensity_curvatureForm D (u, 0) v w| ≤
        L * ‖z‖ * ‖v‖ * ‖w‖ := by
  let := N.ambientCharts
  let := N.ambientReal
  let := N.ambientComplex
  have hreg (i k : Fin 4) : ContDiffOn ℝ ∞ (fun p ↦ smoothDensity_regularForm D p
      (smoothDensity_productFrame i) (smoothDensity_productFrame k)) W := by
    have heq (p : ℂ × ℂ) : smoothDensity_regularForm D p (smoothDensity_productFrame i)
        (smoothDensity_productFrame k) = smoothDensity_ambientRegular K j (D.point p)
          (smoothDensity_pointDeriv D p (smoothDensity_productFrame i))
          (smoothDensity_pointDeriv D p (smoothDensity_productFrame k)) :=
      smoothDensity_regularBilin_apply K j (D.point p) _ _
    simp only [heq]
    exact smoothDensity_regular_contDiff D hW hsource havoid
      (smoothDensity_productFrame i) (smoothDensity_productFrame k)
  have hcurv (i k : Fin 4) : ContDiffOn ℝ ∞ (fun p ↦ smoothDensity_curvatureForm D p
      (smoothDensity_productFrame i) (smoothDensity_productFrame k)) W :=
    smoothDensity_smoothTwoForm_pullback hW ((smoothDensity_point_smooth D).mono hsource) (K.curvature j) _ _
  obtain ⟨Lr, hLr, hrb⟩ := smoothDensity_bilinear_uniform hW hr D.compact_base hsub hreg
  obtain ⟨Lc, hLc, hcb⟩ := smoothDensity_bilinear_uniform hW hr D.compact_base hsub hcurv
  refine ⟨Lr + Lc, add_nonneg hLr hLc, fun u hu z hz v w ↦ ?_⟩
  have h₁ := hrb u hu z hz v w
  have h₂ := hcb u hu z hz v w
  have hreg' : Lr ≤ Lr + Lc := le_add_of_nonneg_right hLc
  have hcurv' : Lc ≤ Lr + Lc := le_add_of_nonneg_left hLr
  exact ⟨h₁.1.trans (by gcongr), h₂.1.trans (by gcongr), h₁.2.trans (by gcongr), h₂.2.trans (by gcongr)⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_height_bounds (D : PoincareTubeCoordinates K j Ω)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) {radius logRadius Lζ : ℝ} (hr : radius ≤ logRadius)
    (hsub : closure Ω ×ˢ Metric.closedBall 0 radius ⊆ W)
    (hsource : W ⊆ (smoothDensity_productChart D).source)
    (hframe : letI := N.ambientCharts
      ∀ p ∈ W, D.point p ∈ (P.sectionNorm j).line.domain D.frameIndex)
    (hlog : ∀ p ∈ Ω ×ˢ Metric.ball (0 : ℂ) logRadius, p.2 ≠ 0 →
      ∃ a b d e : ℂ, ‖a‖ ≤ Lζ ∧ ‖b‖ ≤ Lζ ∧ ‖d‖ ≤ Lζ ∧ ‖e‖ ≤ Lζ ∧
        ∀ v : ℂ × ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) D.zetaInCoordinates p v) /
          D.zetaInCoordinates p - v.2 / p.2 = a * v.1 + b * star v.1 + d * v.2 + e * star v.2)
    (hLζ : 0 ≤ Lζ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Ω, ∀ z : ℂ, ‖z‖ < radius → z ≠ 0 → D.point (u,z) ∈ range C.inclusion →
      ∀ v : ℂ × ℂ, ‖smoothDensity_heightLin D (u,z) v - v.2 / z‖ ≤ L * ‖v‖ := by
  let := N.ambientCharts
  let := N.ambientComplex
  let H := P.sectionNorm j
  let weight := Real.log ∘ H.weight D.frameIndex
  let wLin (p : ℂ × ℂ) := (smoothDensity_heightLinear weight (D.point p)).comp
    (smoothDensity_pointDeriv D p).toLinearMap
  have hweight (p) (hp : p ∈ W) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ weight (D.point p) :=
    ((Real.contDiffAt_log (n := ∞)).mpr (H.weight_pos _ _ (hframe p hp)).ne').contMDiffAt.comp _
      ((H.weight_smooth _).contMDiffAt ((H.line.isOpen_domain _).mem_nhds (hframe p hp)))
  have hderiv (i : Fin 4) (rotated : Bool) := smoothDensity_height_deriv hW
    ((smoothDensity_point_smooth D).mono hsource) hweight (smoothDensity_productFrame i) rotated
  have hc (i : Fin 4) : ContinuousOn (fun p ↦ ‖wLin p (smoothDensity_productFrame i)‖) W := by
    apply ContinuousOn.norm
    have hre := ((hderiv i false).neg.div_const 2).continuousOn
    have him := ((hderiv i true).div_const 2).continuousOn
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hre.prodMk him)
  choose Lw hLw hw using fun i ↦ tubeCompactBound_09129439dc
    (D.compact_base.prod (isCompact_closedBall (0 : ℂ) radius)) ((hc i).mono hsub)
  let total := ∑ i : Fin 4, Lw i
  have htot : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ hLw i
  refine ⟨4 * Lζ + 4 * total, by positivity, fun u hu z hz hzne hinside v ↦ ?_⟩
  let p := (u,z)
  have hmem : p ∈ closure Ω ×ˢ Metric.closedBall 0 radius :=
    ⟨subset_closure hu, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le⟩
  have hw' : ‖wLin p v‖ ≤ 4 * total * ‖v‖ := smoothDensity_linear_norm
    (fun i ↦ (hw i p hmem).trans (Finset.single_le_sum (fun i _ ↦ hLw i) (Finset.mem_univ i))) v
  have hp := hsub hmem
  have hneq : D.point p ∉ B.component j := by
    intro hm
    have hbad : D.point p ∈ C.boundary := by
      rw [B.boundary_eq]
      exact mem_iUnion.mpr ⟨j, hm⟩
    exact hbad hinside
  have hhs := smoothDensity_height_deriv_frame H P.c₀ (hframe p hp) hneq (smoothDensity_pointDeriv D p v)
  have hEq : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (H.equation D.frameIndex) (D.point p) := by
    simpa using (((H.reduced _).2.1.mdifferentiableAt ((H.line.isOpen_domain _).mem_nhds
      (hframe p hp))).restrictScalars ℝ)
  have hpt := (((smoothDensity_point_smooth D).mono hsource).contMDiffAt
    (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd : (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) D.zetaInCoordinates p v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (H.equation D.frameIndex) (D.point p)
        (smoothDensity_pointDeriv D p v) := mfderiv_comp_apply p hEq hpt v
  obtain ⟨a, b, d, e, ha, hb, hd', he, hf⟩ := hlog p
    ⟨hu, by simpa only [Metric.mem_ball, dist_zero_right] using hz.trans_le hr⟩ hzne
  have hf' : ‖(show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) D.zetaInCoordinates p v) /
      D.zetaInCoordinates p - v.2 / p.2‖ ≤ 4 * Lζ * ‖v‖ := by
    rw [hf v]
    calc
      _ ≤ ‖a * v.1‖ + ‖b * star v.1‖ + ‖d * v.2‖ + ‖e * star v.2‖ := by
        apply (norm_add_le _ _).trans
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        simp only [norm_mul, norm_star]
        have h₁ := mul_le_mul ha (norm_fst_le v) (norm_nonneg _) hLζ
        have h₂ := mul_le_mul hb (norm_fst_le v) (norm_nonneg _) hLζ
        have h₃ := mul_le_mul hd' (norm_snd_le v) (norm_nonneg _) hLζ
        have h₄ := mul_le_mul he (norm_snd_le v) (norm_nonneg _) hLζ
        linarith
  have hhs' : smoothDensity_heightLin D p v =
      (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) D.zetaInCoordinates p v) /
        D.zetaInCoordinates p - wLin p v := by
    rw [hd, show D.zetaInCoordinates p = H.equation D.frameIndex (D.point p) from rfl]
    let ξ := smoothDensity_pointDeriv D p v
    refine hhs.trans ?_
    rw [show wLin p v = smoothDensity_heightVector weight (D.point p) ξ from rfl]
    simp only [smoothDensity_heightVector]
    rw [sub_eq_add_neg]
    have hneg (real imag : ℝ) : (⟨real / 2, -imag / 2⟩ : ℂ) = -⟨-real / 2, imag / 2⟩ := by
      apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im] <;> ring
    rw [hneg] <;> rfl
  change ‖smoothDensity_heightLin D p v - v.2 / p.2‖ ≤ _
  rw [hhs']
  rw [sub_right_comm]
  exact (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add hf' hw')

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_model_finrank (N : C.NormalTubes B) (x : M) : Module.finrank ℝ E = 4 := by
  classical
  let := N.ambientCharts
  let incl := C.inclusion
  let inverse := Function.invFun incl
  have hincl := (smoothDensity_inclusion_holo (N := N)).mdifferentiableAt (x := x)
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) incl x := by
    simpa using hincl.restrictScalars ℝ
  have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) ∞ inverse (range incl) :=
    smoothDensity_inverseInterior_smooth (N := N)
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) inverse (incl x) :=
    (hs.contMDiffAt (C.interior_open.mem_nhds (mem_range_self x))).mdifferentiableAt (by simp)
  let first : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) incl x
  let second : (ℂ × ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) inverse (incl x)
  have hleft : inverse ∘ incl = id := Function.leftInverse_invFun C.interior_embedding.injective
      |>.comp_eq_id
  have hright : incl ∘ inverse =ᶠ[𝓝 (incl x)] id :=
    Filter.mem_of_superset (C.interior_open.mem_nhds (mem_range_self x))
      (fun _ hy ↦ Function.invFun_eq hy)
  have hleft' : Function.LeftInverse second first := by
    intro v
    have h := mfderiv_comp_apply x hg hf v
    rw [hleft, mfderiv_id] at h
    exact h.symm
  have hright' : Function.RightInverse second first := by
    intro v
    have hgx : inverse (incl x) = x := congrFun hleft x
    have h := mfderiv_comp_apply (incl x) (hgx ▸ hf) hg v
    rw [hright.mfderiv_eq, mfderiv_id, hgx] at h
    exact h.symm
  have hdim := (LinearEquiv.ofBijective first.toLinearMap
    ⟨hleft'.injective, hright'.surjective⟩).finrank_eq
  rw [hdim, Module.finrank_prod, Complex.finrank_real_complex]

section
open Riemannian.Tensor

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) 1 X]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, V) : X → Type _)]

variable (V) in
noncomputable def smoothDensity_jacobian {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [DecidableEq ι] (basis : Module.Basis ι ℝ F) (f : F → X) (point : F) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun index ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f point (basis index))).det

theorem smoothDensity_jacobian_coord {f : V → X} {point : V} {chartCenter : X}
    (hpoint : f point ∈ (chartAt V chartCenter).source) :
    smoothDensity_jacobian V (Module.finBasis ℝ V) f point =
      |(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) chartCenter) (f point) ∘L
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f point : V →L[ℝ] V).det| *
      chartVolumeDensity (I := 𝓘(ℝ, V)) chartCenter (f point) := by
  have hbase : f point ∈ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) chartCenter).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hpoint
  let basis := Module.finBasis ℝ V
  let chartBasis := (trivializationAt V (TangentSpace 𝓘(ℝ, V)) chartCenter).basisAt basis hbase
  let deriv : V →L[ℝ] TangentSpace 𝓘(ℝ, V) (f point) :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f point
  let coordinateDeriv : V →L[ℝ] V :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) chartCenter) (f point) ∘L deriv
  have hmat : LinearMap.toMatrix basis chartBasis deriv.toLinearMap =
      LinearMap.toMatrix basis basis coordinateDeriv.toLinearMap := by
    ext row col
    simp only [LinearMap.toMatrix_apply, chartBasis, Trivialization.basisAt,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbase,
      TangentBundle.continuousLinearMapAt_trivializationAt hpoint]
    rfl
  have hgram : Matrix.gram ℝ (fun index ↦ deriv (basis index)) =
      LinearMap.BilinForm.toMatrix basis
        (LinearMap.BilinForm.comp (innerₗ (TangentSpace 𝓘(ℝ, V) (f point)))
          deriv.toLinearMap deriv.toLinearMap) := by
    ext row col
    simp [Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
  have hdet : (Matrix.gram ℝ (fun index ↦ deriv (basis index))).det =
      coordinateDeriv.det ^ 2 * (chartGramMatrix (I := 𝓘(ℝ, V)) chartCenter (f point)).det := by
    rw [hgram, chartGramMatrix_eq_toMatrix chartCenter hbase,
      LinearMap.BilinForm.toMatrix_comp chartBasis basis, hmat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, ContinuousLinearMap.det]
    ring
  change Real.sqrt (Matrix.gram ℝ (fun index ↦ deriv (basis index))).det = _
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, chartVolumeDensity_def]

variable [IsContinuousRiemannianBundle V (TangentSpace 𝓘(ℝ, V) : X → Type _)]
  [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [MeasurableSpace V] [BorelSpace V]

theorem smoothDensity_volume_image_coord {f : V → X} {A : Set V} {center : X}
    (hA : MeasurableSet A) (himage : MeasurableSet (f '' A)) (hinj : InjOn f A)
    (hmap : MapsTo f A (chartAt V center).source)
    (hf : ∀ point ∈ A, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) f point) :
    riemannianVolume 𝓘(ℝ, V) X (f '' A) =
      ∫⁻ point in A, ENNReal.ofReal (smoothDensity_jacobian V (Module.finBasis ℝ V) f point)
        ∂(Module.finBasis ℝ V).addHaar := by
  obtain rfl : ‹MeasurableSpace V› = extChartAtMeasurableSpaceE := BorelSpace.measurable_eq
  letI : MeasurableSpace V := extChartAtMeasurableSpaceE
  let chart := extChartAt 𝓘(ℝ, V) center
  let g := chart ∘ f
  let deriv (point : V) : V →L[ℝ] V :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chart (f point) ∘L mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f point
  have hg (point : V) (hp : point ∈ A) : HasFDerivAt g (deriv point) point := by
    have h := (hf point hp).hasMFDerivAt.hasFDerivAt_extChartAt_comp (hmap hp)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (hmap hp)] at h
    exact h
  have hm : MapsTo f A chart.source := by
    simpa only [chart, extChartAt_source] using hmap
  have hinjg : InjOn g A := chart.injOn.comp hinj hm
  have him : g '' A = chart '' (f '' A) := image_comp _ _ _
  calc
    _ = ∫⁻ _ in f '' A, (1 : ENNReal) ∂riemannianVolume 𝓘(ℝ, V) X := by simp
    _ = ∫⁻ y in g '' A, ENNReal.ofReal
          (chartVolumeDensity (I := 𝓘(ℝ, V)) center (chart.symm y))
          ∂(Module.finBasis ℝ V).addHaar := by
        rw [setLIntegral_riemannianVolume_of_subset hmap.image_subset himage, him]
        simp only [mul_one]
        rfl
    _ = _ := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (Module.finBasis ℝ V).addHaar hA
        (fun point hp ↦ (hg point hp).hasFDerivWithinAt) hinjg]
      apply setLIntegral_congr_fun hA
      intro point hp
      dsimp only
      rw [smoothDensity_jacobian_coord (hmap hp), ENNReal.ofReal_mul (abs_nonneg _)]
      change _ * ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, V)) center
        (chart.symm (chart (f point)))) = _
      rw [chart.left_inv (hm hp)]

theorem smoothDensity_volume_image_model {f : V → X} {A : Set V} (hA : MeasurableSet A)
    (hinj : InjOn f A) (hf : ∀ point ∈ A, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) f point) :
    riemannianVolume 𝓘(ℝ, V) X (f '' A) =
      ∫⁻ point in A, ENNReal.ofReal (smoothDensity_jacobian V (Module.finBasis ℝ V) f point)
        ∂(Module.finBasis ℝ V).addHaar := by
  have : Nonempty X := ⟨f 0⟩
  have hc : ContinuousOn f A := fun point hp ↦ (hf point hp).continuousAt.continuousWithinAt
  obtain ⟨centers, hcenters⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x : X ↦ (chartAt V x).source) (fun x ↦ (chartAt V x).open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source V x⟩)
  let Ac (n : ℕ) : Set V := f ⁻¹' (chartAt V (centers n)).source ∩ A
  let pieces := disjointed Ac
  have hAc (n : ℕ) : MeasurableSet (Ac n) := by
    change MeasurableSet (f ⁻¹' (chartAt V (centers n)).source ∩ A)
    rw [inter_comm, ← Subtype.image_preimage_coe]
    apply (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr
    rw [← preimage_comp, ← domRestrict_eq]
    exact hc.domRestrict.measurable (chartAt V (centers n)).open_source.measurableSet
  have hpieces (n : ℕ) : MeasurableSet (pieces n) := MeasurableSet.disjointed hAc n
  have hsub (n : ℕ) : pieces n ⊆ A := (disjointed_subset Ac n).trans inter_subset_right
  have hmap (n : ℕ) : MapsTo f (pieces n) (chartAt V (centers n)).source :=
    fun _ hp ↦ (disjointed_subset Ac n hp).1
  have himage (n : ℕ) : MeasurableSet (f '' pieces n) :=
    (hpieces n).image_of_continuousOn_injOn_chartedSpace V V
      (hc.mono (hsub n)) (hinj.mono (hsub n))
  have hdisj : Pairwise (fun n k ↦ Disjoint (pieces n) (pieces k)) := disjoint_disjointed Ac
  have himdisj : Pairwise (fun n k ↦ Disjoint (f '' pieces n) (f '' pieces k)) :=
    fun n k hne ↦ (hdisj hne).image hinj (hsub n) (hsub k)
  have hUnion : ⋃ n, pieces n = A := by
    rw [show pieces = disjointed Ac from rfl, iUnion_disjointed]
    have hcover : ⋃ n, (chartAt V (centers n)).source = univ := eq_univ_of_univ_subset hcenters
    simp only [Ac, ← iUnion_inter, ← preimage_iUnion, hcover, preimage_univ, univ_inter]
  rw [← hUnion, image_iUnion, measure_iUnion himdisj himage,
    lintegral_iUnion hpieces hdisj]
  exact tsum_congr fun n ↦ smoothDensity_volume_image_coord (hpieces n) (himage n)
    (hinj.mono (hsub n)) (hmap n) (fun point hp ↦ hf point (hsub n hp))

theorem smoothDensity_volume_image_basis {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Fintype ι] [DecidableEq ι]
    (basis : Module.Basis ι ℝ F) (e : Fin (Module.finrank ℝ V) ≃ ι)
    {f : F → X} {A : Set F} (hA : MeasurableSet A) (hinj : InjOn f A)
    (hf : ∀ point ∈ A, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) f point) :
    riemannianVolume 𝓘(ℝ, V) X (f '' A) =
      ∫⁻ point in A, ENNReal.ofReal (smoothDensity_jacobian V basis f point) ∂basis.addHaar := by
  let b := Module.finBasis ℝ V
  let L : V ≃L[ℝ] F := (b.equiv basis e).toContinuousLinearEquiv
  let g := f ∘ L
  have hb (i) : L (b i) = basis (e i) := b.equiv_apply i basis e
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hg (point : V) (hp : point ∈ L ⁻¹' A) : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) g point :=
    (hf (L point) hp).comp point L.differentiableAt.mdifferentiableAt
  have him : g '' (L ⁻¹' A) = f '' A := by
    rw [show g = f ∘ L from rfl, image_comp, image_preimage_eq _ L.surjective]
  have hbase : b.map L.toLinearEquiv = basis.reindex e.symm := by
    ext index
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb index
  have hμ : Measure.map L b.addHaar = basis.addHaar := by
    rw [Module.Basis.map_addHaar, hbase, Module.Basis.addHaar_reindex]
  rw [← him, smoothDensity_volume_image_model (hA.preimage hme.measurable)
    (hinj.comp L.injective.injOn (fun _ hx ↦ hx)) hg, ← hμ, hme.restrict_map, hme.lintegral_map]
  apply setLIntegral_congr_fun (hA.preimage hme.measurable)
  intro point hp
  congr 1
  have hDf (index) : (show TangentSpace 𝓘(ℝ, V) (f (L point)) from
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g point (b index)) =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f (L point) (basis (e index)) := by
    refine (mfderiv_comp_apply point (hf (L point) hp)
      L.differentiableAt.mdifferentiableAt (b index)).trans ?_
    have hL : (show V →L[ℝ] F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) L point) =
        L.toContinuousLinearMap := (show _ = fderiv ℝ (L : V → F) point from mfderiv_eq_fderiv).trans L.fderiv
    exact congrArg (fun w : F ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f (L point) w)
      ((DFunLike.congr_fun hL (b index)).trans (hb index))
  have hmat : Matrix.gram ℝ (fun index ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g point (b index)) =
      (Matrix.gram ℝ (fun index ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f (L point) (basis index))).submatrix
        e e := by
    ext row col
    simp only [Matrix.gram_apply, Matrix.submatrix_apply, hDf]
  calc
    _ = ENNReal.ofReal (Real.sqrt ((Matrix.gram ℝ
        (fun index ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g point (b index))).det)) := rfl
    _ = _ := congrArg (fun M : Matrix _ _ ℝ ↦ ENNReal.ofReal (Real.sqrt M.det)) hmat |>.trans
      (congrArg (ENNReal.ofReal ∘ Real.sqrt) (Matrix.det_submatrix_equiv_self e _))

end

open scoped InnerProductSpace

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_shell_jacobian (D : PoincareTubeCoordinates K j Ω) (q : NormalTubeCylinder) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type) :=
      ⟨K.openData.pair.metric.toContinuousRiemannianMetric.toRiemannianMetric⟩
    smoothDensity_jacobian E (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis D.openPoint q =
      Real.sqrt (D.shellMetric q).det := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type) :=
    ⟨K.openData.pair.metric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let sign (index : Fin 4) : ℝ := if index = 2 then -1 else 1
  let d : NormalTubeCylinder →L[ℝ] TangentSpace 𝓘(ℝ, E) (D.openPoint q) :=
    mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q
  let G := Matrix.gram ℝ (fun index ↦ d (b index))
  have hframe (index : Fin 4) : poincareTubeFrame index = sign index • b index := by
    rw [show b index = EuclideanSpace.single index 1 from EuclideanSpace.basisFun_apply _ _ index]
    ext k
    by_cases h : k = index <;> by_cases h₂ : index = 2
    all_goals (simp only [poincareTubeFrame, sign, h₂, if_true, if_false,
      PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, h, if_pos, if_neg, mul_one, mul_zero] <;>
      split_ifs <;> ring)
  have heq : D.shellMetric q = Matrix.diagonal sign * G * Matrix.diagonal sign := by
    ext row col
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change ⟪d (poincareTubeFrame row), d (poincareTubeFrame col)⟫_ℝ =
      (sign row * ⟪d (b row), d (b col)⟫_ℝ) * sign col
    rw [hframe row, hframe col, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  change Real.sqrt G.det = Real.sqrt (D.shellMetric q).det
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num [sign]

theorem smoothDensity_shell_volume_density (D : PoincareTubeCoordinates K j Ω) {radius angle : ℝ}
    (hs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) ∞ D.openPoint
      (poincareTubeShellChart Ω radius angle))
    (hi : InjOn D.openPoint (poincareTubeShellChart Ω radius angle)) :
    ∀ᵐ q ∂(poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω radius angle),
      ((D.shellVolume radius angle).rnDeriv (poincareTubeReferenceMeasure Ω) q).toReal =
        Real.sqrt (D.shellMetric q).det := by
  classical
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type) :=
    ⟨K.openData.pair.metric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type) :=
    Bundle.instIsContinuousRiemannianBundle K.openData.pair.metric.toContinuousRiemannianMetric
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ := TauCeti.riemannianVolume 𝓘(ℝ, E) M
  let U := poincareTubeShellChart Ω radius angle
  let J (q : NormalTubeCylinder) : ℝ := Real.sqrt (D.shellMetric q).det
  let density := U.indicator (fun q ↦ ENNReal.ofReal (J q))
  have hU : IsOpen U := smoothDensity_shellChart_open D.isOpen_base radius angle
  have hJ : ContinuousOn J U := by
    have hG : ContinuousOn D.shellMetric U := by
      apply continuousOn_pi.mpr
      intro row
      apply continuousOn_pi.mpr
      intro col
      exact (smoothDensity_pullbackMetric_smooth K.openData.pair.metric hU hs
        (poincareTubeFrame row) (poincareTubeFrame col)).continuousOn
    have hdet : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) := continuous_id.matrix_det
    exact Real.continuous_sqrt.comp_continuousOn (hdet.comp_continuousOn hG)
  have hm : Measurable density := by
    rw [show density = U.piecewise (fun q ↦ ENNReal.ofReal (J q)) (fun _ ↦ 0) from
      (Set.piecewise_eq_indicator ..).symm]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hJ).measurable_piecewise
      continuousOn_const hU.measurableSet
  have hdom : U ⊆ normalTubeCylinderDomain Ω := fun _ hq ↦ hq.1.1
  have : T2Space M := C.interior_embedding.t2Space
  have hemb : MeasurableEmbedding (fun q : U ↦ D.openPoint q) :=
    hs.continuousOn.measurableEmbedding hU.measurableSet hi
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let equivalence := finCongr (smoothDensity_model_finrank N (D.openPoint 0))
  have hmeasure : D.shellVolume radius angle =
      (poincareTubeReferenceMeasure Ω).withDensity density := by
    ext A hA
    change (Measure.map Subtype.val (Measure.comap (fun q : U ↦ D.openPoint q) μ)) A = _
    rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply, withDensity_apply _ hA]
    have hsubimage : (fun q : U ↦ D.openPoint q) '' (Subtype.val ⁻¹' A) =
        D.openPoint '' (A ∩ U) := by
      ext y
      simp only [mem_image, mem_preimage, Subtype.exists, mem_inter_iff]
      aesop
    rw [hsubimage, smoothDensity_volume_image_basis b equivalence (hA.inter hU.measurableSet)
      (hi.mono inter_subset_right) (fun q hq ↦
        (hs.contMDiffAt (hU.mem_nhds hq.2)).mdifferentiableAt (by decide))]
    rw [show b.addHaar = volume from (EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    have hJac (q : NormalTubeCylinder) : smoothDensity_jacobian E b D.openPoint q = J q :=
      smoothDensity_shell_jacobian D q
    simp_rw [hJac]
    rw [show density = U.indicator (fun q ↦ ENNReal.ofReal (J q)) from rfl,
      lintegral_indicator hU.measurableSet, poincareTubeReferenceMeasure,
      Measure.restrict_restrict hA, Measure.restrict_restrict hU.measurableSet]
    rw [show U ∩ (A ∩ normalTubeCylinderDomain Ω) = A ∩ U from by
      ext q; exact ⟨fun hq ↦ ⟨hq.2.1, hq.1⟩, fun hq ↦ ⟨hq.2, hq.1, hdom hq.2⟩⟩]
  letI : SigmaFinite (poincareTubeReferenceMeasure Ω) := by
    unfold poincareTubeReferenceMeasure
    infer_instance
  have hae := ae_restrict_of_ae (Measure.rnDeriv_withDensity (poincareTubeReferenceMeasure Ω) hm)
    (s := U)
  filter_upwards [hae, ae_restrict_mem (μ := poincareTubeReferenceMeasure Ω) hU.measurableSet]
    with q hq hu
  rw [hmeasure, hq, show density q = ENNReal.ofReal (J q) from indicator_of_mem hu _,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem smoothDensity_young {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ v w, P v w = P w v)
    (hp : ∀ v, 0 ≤ P v v) (first second : V) {scale : ℝ} (hscale : 0 < scale) :
    |P first second| ≤ (scale * P first first + P second second / scale) / 2 := by
  have hplus := hp (scale • first + second)
  have hminus := hp (scale • first - second)
  simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hs second first] at hplus hminus
  rw [abs_le]
  have hscale' : 0 < 2 * scale := mul_pos (by norm_num) hscale
  have heq : (2 * scale) * ((scale * P first first + P second second / scale) / 2) =
      scale ^ 2 * P first first + P second second := by field_simp <;> ring
  constructor
  · apply le_of_mul_le_mul_left (a := 2 * scale) _ hscale'
    rw [mul_neg, heq]
    linarith [show 0 ≤ scale ^ 2 * P first first + 2 * scale * P first second + P second second by
      convert hplus using 1 <;> ring]
  · apply le_of_mul_le_mul_left (a := 2 * scale) _ hscale'
    rw [heq]
    linarith [show 0 ≤ scale ^ 2 * P first first - 2 * scale * P first second + P second second by
      convert hminus using 1 <;> ring]

theorem smoothDensity_trace_estimate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ v w, P v w = P w v)
    (hp : ∀ v, 0 ≤ P v v) (frame : Fin 4 → V) {x scale a : ℝ}
    (hscale : 1 ≤ scale) (hsmall : 16 * scale * x ^ 2 ≤ 1)
    (W : Matrix (Fin 4) (Fin 4) ℝ)
    (hW : ∀ i k, |W i k - (Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then x ^ 2 else a) i k| ≤
      if i.val < 2 ∧ k.val < 2 then scale * x ^ 4 else scale * x ^ 2) :
    let d i := P (frame i) (frame i)
    let tangential := d 0 + d 1
    let normal := d 2 + d 3
    let energy := Matrix.trace (W * Matrix.of (fun i k ↦ P (frame i) (frame k)))
    (a - 32 * scale ^ 2 * x ^ 2) * normal + x ^ 2 / 2 * tangential ≤ energy ∧
      energy ≤ (a + 32 * scale ^ 2 * x ^ 2) * normal + 32 * scale ^ 2 * x ^ 2 * tangential := by
  classical
  let d (i : Fin 4) := P (frame i) (frame i)
  let diag : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i ↦ if i.val < 2 then x ^ 2 else a
  let piTensor : Matrix (Fin 4) (Fin 4) ℝ := fun i k ↦ P (frame i) (frame k)
  let b (i : Fin 4) := if i.val < 2 then x ^ 2 / 16 else 4 * scale ^ 2 * x ^ 2
  have hpos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hd (i) : 0 ≤ d i := hp _
  have hbig : scale / 2 ≤ 4 * scale ^ 2 := by
    have := mul_le_mul_of_nonneg_left hscale hpos.le
    nlinarith
  have hsmall' : scale * x ^ 4 ≤ x ^ 2 / 16 := by
    have := mul_le_mul_of_nonneg_right hsmall (sq_nonneg x)
    nlinarith
  have hpair (i k : Fin 4) : |(W i k - diag i k) * piTensor k i| ≤ b i * d i + b k * d k := by
    rw [abs_mul]
    have hmono {bound : ℝ} (hw : |W i k - diag i k| ≤ bound) :
        |W i k - diag i k| * |piTensor k i| ≤ bound * |piTensor k i| :=
      mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    have hunweighted : |piTensor k i| ≤ (d i + d k) / 2 := by
      rw [show piTensor k i = P (frame i) (frame k) from hs _ _]
      simpa only [one_mul, div_one] using
        smoothDensity_young P hs hp (frame i) (frame k) (scale := 1) zero_lt_one
    have hmixed (tan norm : Fin 4) :
        |P (frame tan) (frame norm)| ≤ d tan / (16 * scale) + 4 * scale * d norm := by
      have hy := smoothDensity_young P hs hp (frame tan) (frame norm)
        (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 8) hpos))
      refine hy.trans_eq ?_
      change ((8 * scale)⁻¹ * d tan + d norm / (8 * scale)⁻¹) / 2 = _
      field_simp <;> ring
    have hscale2 : 0 ≤ scale * x ^ 2 := mul_nonneg hpos.le (sq_nonneg x)
    by_cases hit : i.val < 2 <;> by_cases hkt : k.val < 2
    · have hw := hmono (by simpa only [diag, hit, hkt, and_self, if_true] using hW i k)
      refine hw.trans ((mul_le_mul_of_nonneg_left hunweighted (by positivity)).trans ?_)
      simp only [b, hit, hkt, if_true]
      have hh := mul_le_mul_of_nonneg_right hsmall' (add_nonneg (hd i) (hd k))
      nlinarith [mul_nonneg (sq_nonneg x) (add_nonneg (hd i) (hd k))]
    · have hw := hmono (by simpa only [diag, hit, hkt, and_false, if_false] using hW i k)
      rw [show piTensor k i = P (frame i) (frame k) from hs _ _] at hw ⊢
      refine hw.trans ((mul_le_mul_of_nonneg_left (hmixed i k) hscale2).trans_eq ?_)
      simp only [b, hit, hkt, if_true, if_false]
      field_simp <;> ring
    · have hw := hmono (by simpa only [diag, hit, hkt, false_and, if_false] using hW i k)
      refine hw.trans ((mul_le_mul_of_nonneg_left (hmixed k i) hscale2).trans_eq ?_)
      simp only [b, hit, hkt, if_true, if_false]
      field_simp <;> ring
    · have hw := hmono (by simpa only [diag, hit, hkt, false_and, if_false] using hW i k)
      refine hw.trans ((mul_le_mul_of_nonneg_left hunweighted hscale2).trans ?_)
      simp only [b, hit, hkt, if_false]
      have hh := mul_le_mul_of_nonneg_right hbig
        (mul_nonneg (sq_nonneg x) (add_nonneg (hd i) (hd k)))
      convert hh using 1 <;> ring
  have herr : |Matrix.trace (W * piTensor) - Matrix.trace (diag * piTensor)| ≤
      x ^ 2 / 2 * (d 0 + d 1) + 32 * scale ^ 2 * x ^ 2 * (d 2 + d 3) := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    change |∑ i : Fin 4, ∑ k : Fin 4, (W i k - diag i k) * piTensor k i| ≤ _
    calc
      _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, |(W i k - diag i k) * piTensor k i| :=
        (Finset.abs_sum_le_sum_abs ..).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs ..)
      _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, (b i * d i + b k * d k) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hpair i k
      _ = _ := by simp only [Fin.sum_univ_four, b]; norm_num; ring
  have hdiag : Matrix.trace (diag * piTensor) = x ^ 2 * (d 0 + d 1) + a * (d 2 + d 3) := by
    simp only [diag, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
    change x ^ 2 * d 0 + x ^ 2 * d 1 + a * d 2 + a * d 3 = _
    ring
  rw [hdiag, abs_le] at herr
  change _ ≤ Matrix.trace (W * piTensor) ∧ Matrix.trace (W * piTensor) ≤ _
  have hlast := mul_le_mul_of_nonneg_right hbig
    (mul_nonneg (sq_nonneg x) (add_nonneg (hd 0) (hd 1)))
  have hscaleSquare : 1 ≤ scale ^ 2 := by nlinarith [sq_nonneg (scale - 1)]
  have hlast' := mul_le_mul_of_nonneg_right hscaleSquare
    (mul_nonneg (sq_nonneg x) (add_nonneg (hd 0) (hd 1)))
  constructor <;> nlinarith [herr.1, herr.2, mul_nonneg (sq_nonneg x) (add_nonneg (hd 0) (hd 1))]

section
open Asymptotics

variable {A ι : Type*} {l : Filter A} {scale error : A → ℝ}

theorem smoothDensity_product_bound [DecidableEq ι] {s : Finset ι} {f : ι → A → ℝ}
    (hf : ∀ i ∈ s, f i =O[l] fun _ ↦ (1 : ℝ)) {chosen : ι} (hc : chosen ∈ s)
    (hchosen : f chosen =O[l] error) : (fun q ↦ ∏ i ∈ s, f i q) =O[l] error := by
  have hrest : (fun q ↦ ∏ i ∈ s.erase chosen, f i q) =O[l] fun _ ↦ (1 : ℝ) := by
    simpa only [Finset.prod_const_one] using (IsBigO.finsetProd (s := s.erase chosen)
      (f := f) (g := fun _ _ ↦ (1 : ℝ)) fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))
  have hmul := hchosen.mul hrest
  simp only [mul_one] at hmul
  exact hmul.congr_left (fun q ↦ Finset.mul_prod_erase _ _ hc)

theorem smoothDensity_product_bound_two [DecidableEq ι] {s : Finset ι} {f : ι → A → ℝ}
    (hf : ∀ i ∈ s, f i =O[l] fun _ ↦ (1 : ℝ)) {first second : ι} (hfirst : first ∈ s)
    (hsecond : second ∈ s) (hne : second ≠ first) (h₁ : f first =O[l] scale)
    (h₂ : f second =O[l] scale) : (fun q ↦ ∏ i ∈ s, f i q) =O[l] fun q ↦ scale q ^ 2 := by
  have hrest := smoothDensity_product_bound (s := s.erase first)
    (fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)) (Finset.mem_erase.mpr ⟨hne, hsecond⟩) h₂
  rw [show (fun q ↦ scale q ^ 2) = (fun q ↦ scale q * scale q) from funext (fun _ ↦ pow_two _)]
  exact (h₁.mul hrest).congr_left (fun q ↦ Finset.mul_prod_erase _ _ hfirst)

theorem smoothDensity_product_sub_bound {s : Finset ι} {f g : ι → A → ℝ}
    (hf : ∀ i ∈ s, f i =O[l] fun _ ↦ (1 : ℝ)) (hg : ∀ i ∈ s, g i =O[l] fun _ ↦ (1 : ℝ))
    (hfg : ∀ i ∈ s, (fun q ↦ f i q - g i q) =O[l] error) :
    (fun q ↦ (∏ i ∈ s, f i q) - ∏ i ∈ s, g i q) =O[l] error := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, sub_self] using (isBigO_zero error l)
  | insert index s hindex ih =>
    have hfg' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hprod : (fun q ↦ ∏ i ∈ s, f i q) =O[l] fun _ ↦ (1 : ℝ) := by
      simpa only [Finset.prod_const_one] using (IsBigO.finsetProd (s := s)
        (f := f) (g := fun _ _ ↦ (1 : ℝ)) fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hleft := (hfg index (Finset.mem_insert_self _ _)).mul hprod
    have hright := (hg index (Finset.mem_insert_self _ _)).mul hfg'
    simp only [mul_one] at hleft
    simp only [one_mul] at hright
    have hbound := hleft.add hright
    exact hbound.congr_left fun q ↦ by
      simp only [Finset.prod_insert hindex]
      ring

theorem smoothDensity_det_bound [Fintype ι] [DecidableEq ι] {H : A → Matrix ι ι ℝ}
    {diag : A → ι → ℝ} (hH : ∀ i k, (fun q ↦ H q i k) =O[l] fun _ ↦ (1 : ℝ))
    (hdiag : ∀ i, (fun q ↦ diag q i) =O[l] fun _ ↦ (1 : ℝ))
    (hd : ∀ i, (fun q ↦ H q i i - diag q i) =O[l] fun q ↦ scale q ^ 2)
    (hoff : ∀ i k, i ≠ k → (fun q ↦ H q i k) =O[l] scale) :
    (fun q ↦ (H q).det - ∏ i, diag q i) =O[l] fun q ↦ scale q ^ 2 := by
  classical
  let term (σ : Equiv.Perm ι) (q : A) : ℝ :=
    (Equiv.Perm.sign σ : ℤ) • ∏ i, H q (σ i) i
  let correction (σ : Equiv.Perm ι) (q : A) : ℝ := if σ = 1 then ∏ i, diag q i else 0
  have heq : (fun q ↦ (H q).det - ∏ i, diag q i) =
      fun q ↦ ∑ σ, (term σ q - correction σ q) := by
    funext q
    rw [Finset.sum_sub_distrib, Matrix.det_apply']
    simp [term, correction, zsmul_eq_mul]
  rw [heq, show (fun q ↦ ∑ σ, (term σ q - correction σ q)) =
    ∑ σ, (fun q ↦ term σ q - correction σ q) from by funext q; simp]
  apply IsBigO.sum
  intro σ _
  by_cases hσ : σ = 1
  · subst σ
    simpa [term, correction] using (smoothDensity_product_sub_bound (s := Finset.univ)
      (f := fun i q ↦ H q i i) (g := fun i q ↦ diag q i)
      (fun i _ ↦ hH i i) (fun i _ ↦ hdiag i) (fun i _ ↦ hd i))
  · obtain ⟨first, hfirst⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hsecond : σ (σ first) ≠ σ first := fun he ↦ hfirst (σ.injective he)
    have hprod := smoothDensity_product_bound_two (s := Finset.univ)
      (f := fun i q ↦ H q (σ i) i) (fun i _ ↦ hH (σ i) i) (Finset.mem_univ first)
      (Finset.mem_univ (σ first)) hfirst (hoff _ _ hfirst) (hoff _ _ hsecond)
    simpa [term, correction, hσ, zsmul_eq_mul] using
      hprod.const_mul_left (↑(Equiv.Perm.sign σ : ℤ) : ℝ)

theorem smoothDensity_adjDiag_bound [Fintype ι] [DecidableEq ι] {H : A → Matrix ι ι ℝ}
    {diag : A → ι → ℝ} (hH : ∀ i k, (fun q ↦ H q i k) =O[l] fun _ ↦ (1 : ℝ))
    (hdiag : ∀ i, (fun q ↦ diag q i) =O[l] fun _ ↦ (1 : ℝ))
    (hd : ∀ i, (fun q ↦ H q i i - diag q i) =O[l] fun q ↦ scale q ^ 2)
    (hoff : ∀ i k, i ≠ k → (fun q ↦ H q i k) =O[l] scale) (row : ι) :
    (fun q ↦ (H q).adjugate row row - ∏ i ∈ Finset.univ.erase row, diag q i) =O[l]
      fun q ↦ scale q ^ 2 := by
  let part (q : A) := (H q).updateRow row (Pi.single row 1)
  let diag' (q : A) (i : ι) := if i = row then 1 else diag q i
  have hp (i k : ι) : (fun q ↦ part q i k) =O[l] fun _ ↦ (1 : ℝ) := by
    by_cases hi : i = row
    · subst i
      simpa only [part, Matrix.updateRow_self] using isBigO_const_one ℝ ((Pi.single row (1 : ℝ) : ι → ℝ) k) l
    · simpa only [part, Matrix.updateRow_ne hi] using hH i k
  have hpdiag (i : ι) : (fun q ↦ diag' q i) =O[l] fun _ ↦ (1 : ℝ) := by
    by_cases hi : i = row
    · simpa only [diag', hi, if_true] using isBigO_const_one ℝ (1 : ℝ) l
    · simpa only [diag', hi, if_false] using hdiag i
  have hpd (i : ι) : (fun q ↦ part q i i - diag' q i) =O[l] fun q ↦ scale q ^ 2 := by
    by_cases hi : i = row
    · subst i
      simpa [part, diag'] using (isBigO_zero (fun q ↦ scale q ^ 2) l)
    · simpa only [part, Matrix.updateRow_ne hi, diag', hi, if_false] using hd i
  have hpoff (i k : ι) (hik : i ≠ k) : (fun q ↦ part q i k) =O[l] scale := by
    by_cases hi : i = row
    · subst i
      simpa [part, Pi.single_eq_of_ne (Ne.symm hik)] using (isBigO_zero scale l)
    · simpa only [part, Matrix.updateRow_ne hi] using hoff i k hik
  apply (smoothDensity_det_bound hp hpdiag hpd hpoff).congr_left
  intro q
  have hprod : ∏ i, diag' q i = ∏ i ∈ Finset.univ.erase row, diag q i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ row)]
    simp only [diag', if_pos rfl, one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [Matrix.adjugate_apply, ← hprod]

theorem smoothDensity_adjOff_bound [Fintype ι] [DecidableEq ι] {H : A → Matrix ι ι ℝ}
    {same : ι → ι → Prop} [DecidableRel same]
    (hH : ∀ i k, (fun q ↦ H q i k) =O[l] fun _ ↦ (1 : ℝ))
    (hoff : ∀ i k, i ≠ k → (fun q ↦ H q i k) =O[l] scale)
    (hoff' : ∀ i k, i ≠ k → same i k → (fun q ↦ H q i k) =O[l] fun q ↦ scale q ^ 2)
    {row col : ι} (hne : row ≠ col) :
    (fun q ↦ (H q).adjugate row col) =O[l] (fun q ↦ if same row col then scale q ^ 2 else scale q) := by
  classical
  let part (q : A) := (H q).updateRow col (Pi.single row 1)
  let term (σ : Equiv.Perm ι) (q : A) := ∏ i, part q (σ i) i
  have hEq : (fun q ↦ (H q).adjugate row col) =
      fun q ↦ ∑ σ, (Equiv.Perm.sign σ : ℤ) • term σ q := by
    funext q
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    rfl
  rw [hEq, show (fun q ↦ ∑ σ, (Equiv.Perm.sign σ : ℤ) • term σ q) =
    ∑ σ, (fun q ↦ (Equiv.Perm.sign σ : ℤ) • term σ q) from by funext q; simp]
  apply IsBigO.sum
  intro σ _
  have hterm : term σ =O[l] fun q ↦ if same row col then scale q ^ 2 else scale q := by
    by_cases hσ : σ row = col
    swap
    · have hzero (q : A) : part q (σ (σ.symm col)) (σ.symm col) = 0 := by
        rw [σ.apply_symm_apply]
        have hne' : σ.symm col ≠ row := fun h ↦ hσ ((congrArg σ h).symm.trans (σ.apply_symm_apply col))
        simp only [part, Matrix.updateRow_self, Pi.single_eq_of_ne hne']
      have heq : term σ = 0 := by
        funext q
        exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm col)) (hzero q)
      rw [heq]
      exact isBigO_zero _ _
    let f := fun i q ↦ part q (σ i) i
    have hf (i : ι) (_ : i ∈ Finset.univ) : f i =O[l] fun _ ↦ (1 : ℝ) := by
      by_cases hi : σ i = col
      · simpa only [f, part, hi, Matrix.updateRow_self] using
          isBigO_const_one ℝ ((Pi.single row (1 : ℝ) : ι → ℝ) i) l
      · simpa only [f, part, Matrix.updateRow_ne hi] using hH (σ i) i
    have hσcol : σ col ≠ col := fun he ↦ hne (σ.injective (hσ.trans he.symm))
    have hcol : f col =O[l] scale := by
      simpa only [f, part, Matrix.updateRow_ne hσcol] using hoff (σ col) col hσcol
    by_cases hsame : same row col
    · simp only [hsame, if_true]
      by_cases hσ' : σ col = row
      · have hcol' : f col =O[l] fun q ↦ scale q ^ 2 := by
          simpa only [f, part, hσ', Matrix.updateRow_ne hne] using hoff' row col hne hsame
        exact smoothDensity_product_bound hf (Finset.mem_univ col) hcol'
      · let second := σ.symm row
        have hsec : σ second = row := σ.apply_symm_apply row
        have hsec_col : second ≠ col := fun he ↦ hσ' ((congrArg σ he).symm.trans hsec)
        have hsec_off : σ second ≠ second := fun he ↦ hne (by
          have hs' : second = row := he.symm.trans hsec
          simpa only [hs', hσ] using hsec.symm)
        have hsec' : f second =O[l] scale := by
          simpa only [f, part, Matrix.updateRow_ne (hsec ▸ hne)] using hoff (σ second) second hsec_off
        exact smoothDensity_product_bound_two hf (Finset.mem_univ col) (Finset.mem_univ second)
          hsec_col hcol hsec'
    · simpa only [hsame, if_false] using smoothDensity_product_bound hf (Finset.mem_univ col) hcol
  simpa only [zsmul_eq_mul] using hterm.const_mul_left (↑(Equiv.Perm.sign σ : ℤ) : ℝ)

end

section
open Asymptotics

variable {F : Type*} {l : Filter F} {x a : F → ℝ} {H : F → Matrix (Fin 4) (Fin 4) ℝ}

theorem smoothDensity_scaled_det_bound {lower upper : ℝ} (hlower : 0 < lower)
    (ha : ∀ᶠ q in l, lower ≤ a q ∧ a q ≤ upper) (hx : Tendsto x l (𝓝 0))
    (hH : ∀ i k, (fun q ↦ H q i k - Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then a q else 1) i k)
      =O[l] (fun q ↦ if (i.val < 2 ↔ k.val < 2) then x q ^ 2 else x q)) :
    (∀ᶠ q in l, 0 < (H q).det) ∧
    ∀ i k, (fun q ↦ (H q).adjugate i k / Real.sqrt (H q).det -
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else a q) i k)
      =O[l] (fun q ↦ if (i.val < 2 ↔ k.val < 2) then x q ^ 2 else x q) := by
  classical
  let diag (q : F) (i : Fin 4) := if i.val < 2 then a q else 1
  let dual (q : F) (i : Fin 4) := if i.val < 2 then 1 else a q
  let square (q : F) := x q ^ 2
  let sqdet (q : F) := Real.sqrt (H q).det
  have hb : (fun q ↦ a q) =O[l] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound upper ?_
    filter_upwards [ha] with q hq
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hlower.le.trans hq.1), norm_one, mul_one] using hq.2
  have hdiag (i : Fin 4) : (fun q ↦ diag q i) =O[l] fun _ ↦ (1 : ℝ) := by
    by_cases hi : i.val < 2 <;> simp only [diag, hi, if_true, if_false]
    · exact hb
    · exact isBigO_refl _ _
  have hdual (i : Fin 4) : (fun q ↦ dual q i) =O[l] fun _ ↦ (1 : ℝ) := by
    by_cases hi : i.val < 2 <;> simp only [dual, hi, if_true, if_false]
    · exact isBigO_refl _ _
    · exact hb
  have hx₂ : Tendsto square l (𝓝 0) := by simpa only [zero_pow (by decide : 2 ≠ 0)] using hx.pow 2
  have hsq_x : square =O[l] x := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [(tendsto_order.mp hx.norm).2 1 (by simp)] with q hq
    have hq' : ‖x q‖ ≤ 1 := hq.le
    simpa only [square, norm_pow, pow_two, norm_mul, one_mul] using
      mul_le_mul_of_nonneg_right hq' (norm_nonneg (x q))
  have hd (i : Fin 4) : (fun q ↦ H q i i - diag q i) =O[l] square := by
    simpa only [diag, Matrix.diagonal_apply_eq, iff_self, if_true] using hH i i
  have hoff (i k : Fin 4) (hne : i ≠ k) : (fun q ↦ H q i k) =O[l] x := by
    have hh := hH i k
    rw [show (fun q ↦ H q i k - Matrix.diagonal (diag q) i k) = (fun q ↦ H q i k) from
      funext fun q ↦ by rw [Matrix.diagonal_apply_ne _ hne, sub_zero]] at hh
    by_cases hsame : i.val < 2 ↔ k.val < 2
    · exact (show (fun q ↦ H q i k) =O[l] square from by simpa [square, hsame] using hh).trans hsq_x
    · simpa only [hsame, if_false] using hh
  have hoff' (i k : Fin 4) (hne : i ≠ k) (hsame : i.val < 2 ↔ k.val < 2) :
      (fun q ↦ H q i k) =O[l] square := by
    simpa only [square, Matrix.diagonal_apply_ne _ hne, sub_zero, hsame, if_true] using hH i k
  have hentries (i k : Fin 4) : (fun q ↦ H q i k) =O[l] fun _ ↦ (1 : ℝ) := by
    by_cases h : i = k
    · subst k
      exact (((hd i).trans (hx₂.isBigO_one ℝ)).add (hdiag i)).congr_left fun q ↦ sub_add_cancel _ _
    · exact (hoff i k h).trans (hx.isBigO_one ℝ)
  have hdet : (fun q ↦ (H q).det - a q ^ 2) =O[l] square := by
    have heq (q : F) : ∏ i, diag q i = a q ^ 2 := by
      simp only [Fin.prod_univ_four, diag]; norm_num; ring
    simpa only [heq] using smoothDensity_det_bound (scale := x) hentries hdiag hd hoff
  have hδ := (tendsto_order.mp (hdet.trans_tendsto hx₂).norm).2
    (lower ^ 2 / 2) (by positivity)
  have hdetlow : ∀ᶠ q in l, lower ^ 2 / 2 ≤ (H q).det := by
    filter_upwards [ha, hδ] with q hq hqδ
    rw [Real.norm_eq_abs, abs_lt] at hqδ
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.1) (add_nonneg hlower.le (hlower.le.trans hq.1))]
  have hpos : ∀ᶠ q in l, 0 < (H q).det :=
    hdetlow.mono fun q hq ↦ lt_of_lt_of_le (by positivity) hq
  have hinv : (fun q ↦ (sqdet q)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (2 / lower) ?_
    filter_upwards [hdetlow] with q hq
    have hsq : lower / 2 ≤ sqdet q := by
      change lower / 2 ≤ Real.sqrt (H q).det
      apply Real.le_sqrt (by positivity) (le_trans (by positivity : (0 : ℝ) ≤ lower ^ 2 / 2) hq) |>.mpr
      nlinarith [sq_nonneg lower]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_one, mul_one]
    simpa [one_div] using (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < lower / 2) hsq)
  have hroot : (fun q ↦ sqdet q - a q) =O[l] square := by
    obtain ⟨bound, hbnd, hbnd'⟩ := hdet.exists_pos
    refine IsBigO.of_bound (bound / lower) ?_
    filter_upwards [hbnd'.bound, ha, hpos] with q hm hqa hq
    have hss : sqdet q ^ 2 = (H q).det := Real.sq_sqrt hq.le
    have hp : 0 < sqdet q + a q := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hlower.trans_le hqa.1)
    have heq : (sqdet q - a q) * (sqdet q + a q) = (H q).det - a q ^ 2 := by nlinarith only [hss]
    rw [← heq, norm_mul, Real.norm_eq_abs (sqdet q + a q), abs_of_pos hp] at hm
    have hle : lower ≤ sqdet q + a q := by linarith [Real.sqrt_nonneg (H q).det, hqa.1]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlower]
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans hm
  refine ⟨hpos, fun i k ↦ ?_⟩
  by_cases hne : i = k
  · subst k
    simp only [Matrix.diagonal_apply_eq, iff_self, if_true]
    have hcof (q : F) : ∏ k ∈ Finset.univ.erase i, diag q k = dual q i * a q := by
      rw [← Finset.filter_ne', Finset.prod_filter, Fin.prod_univ_four]
      fin_cases i <;> norm_num [diag, dual] <;> ring
    have hcof' : (fun q ↦ (H q).adjugate i i - dual q i * a q) =O[l] square := by
      simpa only [hcof] using smoothDensity_adjDiag_bound (scale := x) hentries hdiag hd hoff i
    have hh := (hdual i).mul hroot
    simp only [one_mul] at hh
    have herr := hcof'.sub hh
    have hm := herr.mul hinv
    simp only [mul_one] at hm
    refine hm.congr' ?_ (EventuallyEq.rfl)
    filter_upwards [hpos] with q hq
    have hroot_ne : sqdet q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    change (_ - _ - _) * (sqdet q)⁻¹ = _ / sqdet q - dual q i
    field_simp
    ring
  · rw [show (fun q ↦ (H q).adjugate i k / sqdet q -
      Matrix.diagonal (dual q) i k) = (fun q ↦ (H q).adjugate i k * (sqdet q)⁻¹) from
        funext fun q ↦ by rw [Matrix.diagonal_apply_ne _ hne, sub_zero, div_eq_mul_inv]]
    have herr := smoothDensity_adjOff_bound (scale := x) (same := fun i k : Fin 4 ↦ i.val < 2 ↔ k.val < 2)
      hentries hoff hoff' hne
    simpa only [mul_one] using herr.mul hinv

theorem smoothDensity_scaled_inverse (H : Matrix (Fin 4) (Fin 4) ℝ) {x : ℝ}
    (hx : 0 < x) (hH : 0 < H.det) (i k : Fin 4) :
    let d : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else x
    let G := Matrix.diagonal d * H * Matrix.diagonal d
    Real.sqrt G.det * G⁻¹ i k = (x ^ 2 / (d i * d k)) * (H.adjugate i k / Real.sqrt H.det) := by
  classical
  let d : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else x
  let G := Matrix.diagonal d * H * Matrix.diagonal d
  have hd (i : Fin 4) : d i ≠ 0 := by
    by_cases hi : i.val < 2
    · exact (if_pos hi).trans_ne one_ne_zero
    · exact (if_neg hi).trans_ne hx.ne'
  have hdprod : ∏ i, d i = x ^ 2 := by simp only [Fin.prod_univ_four, d]; norm_num; ring
  have hdet : G.det = (x ^ 2) ^ 2 * H.det := by
    simp only [G, Matrix.det_mul, Matrix.det_diagonal, hdprod]; ring
  have hsqrt : Real.sqrt G.det = x ^ 2 * Real.sqrt H.det := by
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg x)]
  have hp := (Real.sqrt_pos.mpr hH).ne'
  let unit : (Fin 4 → ℝ)ˣ := MulEquiv.piUnits.symm (fun i ↦ Units.mk0 (d i) (hd i))
  have hdi : Ring.inverse d = (fun i ↦ (d i)⁻¹) := by
    rw [show d = (unit : Fin 4 → ℝ) from rfl, Ring.inverse_unit]
    rfl
  change Real.sqrt G.det * G⁻¹ i k = _
  rw [hsqrt, show G = Matrix.diagonal d * H * Matrix.diagonal d from rfl,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_diagonal, hdi, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    show H.det⁻¹ = (Real.sqrt H.det ^ 2)⁻¹ from congrArg Inv.inv (Real.sq_sqrt hH.le).symm]
  field_simp [hd, hp] <;> ring

end

def smoothDensity_near (Ω : Set ℂ) (radius : ℝ) : Filter NormalTubeCylinder :=
  comap (fun q : NormalTubeCylinder ↦ q 2) atTop ⊓ 𝓟 (poincareTubeShell Ω radius)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_ellAt (D : PoincareTubeCoordinates K j Ω) (q : NormalTubeCylinder) : ℝ :=
  D.ell (normalTubeCylinderProjection q).1 (q 2)

theorem smoothDensity_tendsto_depth (Ω : Set ℂ) (radius : ℝ) :
    Tendsto (fun q : NormalTubeCylinder ↦ q 2) (smoothDensity_near Ω radius) atTop :=
  (tendsto_comap).mono_left inf_le_left

theorem smoothDensity_eventually_shell (Ω : Set ℂ) (radius : ℝ) :
    ∀ᶠ q in smoothDensity_near Ω radius, q ∈ poincareTubeShell Ω radius :=
  Filter.Eventually.filter_mono inf_le_right (eventually_principal.mpr fun _ hq ↦ hq)

theorem smoothDensity_near_shrink {radius : ℝ} (hr : 0 < radius) {Q : NormalTubeCylinder → Prop}
    (hQ : ∀ᶠ q in smoothDensity_near Ω radius, Q q) :
    ∃ smaller : ℝ, 0 < smaller ∧ smaller ≤ radius ∧ ∀ q ∈ poincareTubeShell Ω smaller, Q q := by
  obtain ⟨s, hs, u, hu, hsu⟩ := mem_inf_iff_superset.mp hQ
  obtain ⟨t, ht, hts⟩ := mem_comap.mp hs
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp ht
  refine ⟨min radius (Real.exp (-cutoff)), lt_min hr (Real.exp_pos _), min_le_left _ _, fun q hq ↦ ?_⟩
  exact hsu ⟨hts (hcutoff _ (smoothDensity_shell_depth (min_le_right _ _) hq).le),
    hu ⟨hq.1, hq.2.1, hq.2.2.trans_le (min_le_left _ _)⟩⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_ell_near (D : PoincareTubeCoordinates K j Ω) (radius : ℝ) :
    Tendsto (smoothDensity_ellAt D) (smoothDensity_near Ω radius) atTop ∧
    (∀ᶠ q in smoothDensity_near Ω radius,
      1 ≤ smoothDensity_ellAt D q ∧
      ‖(normalTubeCylinderProjection q).2‖ ≤ ((smoothDensity_ellAt D q)⁻¹) ^ 4) := by
  obtain ⟨threshold, hthreshold⟩ := D.ell_bounds
  have ht := smoothDensity_tendsto_depth Ω radius
  have hmem := smoothDensity_eventually_shell Ω radius
  have hdepth (c : ℝ) := ht.eventually (eventually_ge_atTop (max threshold c))
  have hbounds : ∀ᶠ q in smoothDensity_near Ω radius,
      1 ≤ q 2 ∧ q 2 ≤ smoothDensity_ellAt D q ∧ smoothDensity_ellAt D q ≤ 3 * q 2 := by
    filter_upwards [hmem, hdepth 1] with q hq hc
    exact ⟨(le_max_right _ _).trans hc, hthreshold _ hq.1.1 (q 2) ((le_max_left _ _).trans hc)⟩
  refine ⟨tendsto_atTop.mpr fun c ↦ ?_, ?_⟩
  · filter_upwards [hbounds, ht.eventually (eventually_ge_atTop c)] with q hl hc
    exact hc.trans hl.2.1
  · have hsmall := (tendsto_order.mp ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ht)).2
      ((1 : ℝ) / 81) (by norm_num)
    filter_upwards [hbounds, hsmall] with q hq hs
    let ell := smoothDensity_ellAt D q
    have help : 1 ≤ ell := hq.1.trans hq.2.1
    have hpos : 0 < ell := zero_lt_one.trans_le help
    refine ⟨help, ?_⟩
    rw [smoothDensity_projection_norm, inv_pow, ← one_div, le_div_iff₀ (pow_pos hpos 4)]
    have hp : ell ^ 4 ≤ (3 * q 2) ^ 4 := pow_le_pow_left₀ hpos.le hq.2.2 4
    calc
      Real.exp (-q 2) * ell ^ 4 ≤ Real.exp (-q 2) * (3 * q 2) ^ 4 :=
        mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
      _ ≤ 1 := by
        change (q 2) ^ 4 * Real.exp (-(q 2)) < 1 / 81 at hs
        rw [mul_pow]
        nlinarith only [hs]

theorem smoothDensity_dot_abs (v w : ℂ) : |smoothDensity_complexDot v w| ≤ 2 * ‖v‖ * ‖w‖ := by
  unfold smoothDensity_complexDot
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  have hre := mul_le_mul (Complex.abs_re_le_norm v) (Complex.abs_re_le_norm w) (abs_nonneg _) (norm_nonneg _)
  have him := mul_le_mul (Complex.abs_im_le_norm v) (Complex.abs_im_le_norm w) (abs_nonneg _) (norm_nonneg _)
  linarith

noncomputable def smoothDensity_normalFrame : Fin 4 → ℂ := ![0, 0, 1, Complex.I]

theorem smoothDensity_normalFrame_abs (index : Fin 4) :
    ‖smoothDensity_normalFrame index‖ ≤ 1 := by
  fin_cases index <;> simp [smoothDensity_normalFrame]

theorem smoothDensity_normalFrame_dot (i k : Fin 4) :
    smoothDensity_complexDot (smoothDensity_normalFrame i) (smoothDensity_normalFrame k) =
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then (0 : ℝ) else 1) i k := by
  fin_cases i <;> fin_cases k <;> norm_num [smoothDensity_complexDot, smoothDensity_normalFrame, Matrix.diagonal]

theorem smoothDensity_singular_bound {x L : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hL : 1 ≤ L)
    {coef : Fin 4 → ℂ}
    (hcoef : ∀ i, if i.val < 2 then ‖coef i‖ ≤ 2 * L * x
      else ‖coef i - smoothDensity_normalFrame i‖ ≤ 4 * L * x ^ 2)
    (i k : Fin 4) :
    |smoothDensity_complexDot (coef i) (coef k) -
        smoothDensity_complexDot (smoothDensity_normalFrame i) (smoothDensity_normalFrame k)| ≤
      if (i.val < 2 ↔ k.val < 2) then 64 * (L + 1) ^ 2 * x ^ 2 else 64 * (L + 1) ^ 2 * x := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hsmall : x ^ 2 ≤ 1 := by nlinarith only [hx.le, hx1, mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  have htan (index : Fin 4) (hi : index.val < 2) : ‖coef index‖ ≤ 2 * L * x :=
    by simpa only [hi, if_true] using hcoef index
  have hnorm (index : Fin 4) (hi : ¬index.val < 2) : ‖coef index - smoothDensity_normalFrame index‖ ≤ 4 * L * x ^ 2 :=
    by simpa only [hi, if_false] using hcoef index
  have hbounded (index : Fin 4) (hi : ¬index.val < 2) : ‖coef index‖ ≤ 4 * L + 1 := by
    calc
      _ = ‖coef index - smoothDensity_normalFrame index + smoothDensity_normalFrame index‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((hnorm index hi).trans (by nlinarith only [mul_le_mul_of_nonneg_left hsmall hL0]))
        (smoothDensity_normalFrame_abs _))
  have hzero (index : Fin 4) (hi : index.val < 2) : smoothDensity_normalFrame index = 0 := by
    fin_cases index <;> first | rfl | (norm_num at hi)
  have hprod {first second : ℂ} {A B : ℝ} (hA : ‖first‖ ≤ A) (hB : ‖second‖ ≤ B)
      (_hB0 : 0 ≤ B) : |smoothDensity_complexDot first second| ≤ 2 * A * B := by
    have : 0 ≤ A := (norm_nonneg _).trans hA
    exact (smoothDensity_dot_abs _ _).trans (by gcongr)
  by_cases hi : i.val < 2 <;> by_cases hk : k.val < 2
  · simp only [hi, hk, iff_self, if_true, hzero i hi, hzero k hk]
    simp only [show smoothDensity_complexDot 0 0 = 0 by simp [smoothDensity_complexDot], sub_zero]
    refine (hprod (htan i hi) (htan k hk) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg x) hL0, sq_nonneg x, mul_nonneg (sq_nonneg L) (sq_nonneg x)]
  · simp only [hi, hk, iff_false, not_true_eq_false, if_false, hzero i hi]
    change |smoothDensity_complexDot (coef i) (coef k) - (0 * _ + 0 * _)| ≤ _
    rw [zero_mul, zero_mul, zero_add, sub_zero]
    refine (hprod (htan i hi) (hbounded k hk) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg L) hx.le, mul_nonneg hL0 hx.le, hx.le]
  · simp only [hi, hk, false_iff, not_true_eq_false, if_false, hzero k hk]
    change |smoothDensity_complexDot (coef i) (coef k) - (_ * 0 + _ * 0)| ≤ _
    rw [mul_zero, mul_zero, zero_add, sub_zero]
    refine (hprod (hbounded i hi) (htan k hk) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg L) hx.le, mul_nonneg hL0 hx.le, hx.le]
  · simp only [hi, hk, iff_self, if_true]
    have heq : smoothDensity_complexDot (coef i) (coef k) -
        smoothDensity_complexDot (smoothDensity_normalFrame i) (smoothDensity_normalFrame k) =
      smoothDensity_complexDot (coef i - smoothDensity_normalFrame i) (coef k) +
        smoothDensity_complexDot (smoothDensity_normalFrame i) (coef k - smoothDensity_normalFrame k) := by
      simp only [smoothDensity_complexDot, Complex.sub_re, Complex.sub_im]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add
      (hprod (hnorm i hi) (hbounded k hk) (by positivity))
      (hprod (smoothDensity_normalFrame_abs i) (hnorm k hk) (by positivity))).trans ?_)
    nlinarith only [mul_nonneg (sq_nonneg L) (sq_nonneg x), mul_nonneg hL0 (sq_nonneg x), sq_nonneg x]

theorem smoothDensity_height_scalar {ell T rho L : ℝ} (hell : 1 ≤ ell) (hellL : 2 * L ≤ ell)
    (hL : 0 ≤ L) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1) (hT : |T - ell| ≤ L * rho) :
    0 < T ∧ T⁻¹ ≤ 2 * ell⁻¹ ∧ |ell / T - 1| ≤ 2 * L * rho * ell⁻¹ ∧
      |T⁻¹ - ell⁻¹| ≤ 2 * L * rho * (ell⁻¹)^2 := by
  have hep : 0 < ell := zero_lt_one.trans_le hell
  have hlo : ell / 2 ≤ T := by
    have hd := (abs_le.mp hT).1
    nlinarith only [hd, mul_le_mul_of_nonneg_left hrho1 hL, hellL]
  have hp : 0 < T := (half_pos hep).trans_le hlo
  have ht1 : T⁻¹ ≤ 2 * ell⁻¹ := by
    have := inv_le_inv₀ hp (half_pos hep) |>.mpr hlo
    rw [inv_div] at this
    rwa [div_eq_mul_inv] at this
  have heq : ell / T - 1 = -(T - ell) * T⁻¹ := by
    field_simp [hp.ne']; ring
  have he := calc
    |ell / T - 1| = |T - ell| * T⁻¹ := by rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp)]
    _ ≤ (L * rho) * (2 * ell⁻¹) := mul_le_mul hT ht1 (inv_nonneg.mpr hp.le) (mul_nonneg hL hrho)
    _ = 2 * L * rho * ell⁻¹ := by ring
  refine ⟨hp, ht1, he, ?_⟩
  have heq' : T⁻¹ - ell⁻¹ = ell⁻¹ * (ell / T - 1) := by field_simp [hp.ne', hep.ne']
  rw [heq', abs_mul, abs_of_pos (inv_pos.mpr hep)]
  calc
    _ ≤ ell⁻¹ * (2 * L * rho * ell⁻¹) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hep.le)
    _ = _ := by ring

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
noncomputable def smoothDensity_normalizedMetric (D : PoincareTubeCoordinates K j Ω) (q : NormalTubeCylinder) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let d := Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then 1 else smoothDensity_ellAt D q
  d * D.shellMetric q * d

noncomputable def smoothDensity_logFrame (q : NormalTubeCylinder) : Fin 4 → ℂ × ℂ :=
  ![(1, 0), (Complex.I, 0), (0, (normalTubeCylinderProjection q).2),
    (0, (normalTubeCylinderProjection q).2 * Complex.I)]

theorem smoothDensity_logFrame_norm (q : NormalTubeCylinder) (i : Fin 4) :
    ‖smoothDensity_logFrame q i‖ = if i.val < 2 then 1 else ‖(normalTubeCylinderProjection q).2‖ := by
  fin_cases i <;> norm_num [smoothDensity_logFrame, Prod.norm_def, norm_mul]

theorem smoothDensity_logFrame_tan (q : NormalTubeCylinder) (i : Fin 4) (hi : i.val < 2) :
    (smoothDensity_logFrame q i).2 = 0 := by
  fin_cases i <;> first | rfl | (norm_num at hi)

theorem smoothDensity_logFrame_normDiv (q : NormalTubeCylinder) (i : Fin 4) :
    (smoothDensity_logFrame q i).2 / (normalTubeCylinderProjection q).2 = smoothDensity_normalFrame i := by
  have hne : (normalTubeCylinderProjection q).2 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [smoothDensity_projection_norm]
    exact Real.exp_pos _
  fin_cases i <;> simp [smoothDensity_logFrame, smoothDensity_normalFrame, hne, mul_div_cancel_left₀]

theorem smoothDensity_logFrame_tanDot (q : NormalTubeCylinder) (i k : Fin 4) (hi : i.val < 2)
    (hk : k.val < 2) :
    (star (smoothDensity_logFrame q i).1 * (smoothDensity_logFrame q k).1).re = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> (try norm_num at hi) <;> (try norm_num at hk) <;>
    norm_num [smoothDensity_logFrame, Complex.star_def, Complex.mul_re]

theorem smoothDensity_bilin_block_bound {q : NormalTubeCylinder} {ell rho L a : ℝ}
    (hell : 1 ≤ ell) (hrho : rho = ‖(normalTubeCylinderProjection q).2‖) (hsmall : rho ≤ (ell⁻¹)^4)
    (hL : 0 ≤ L) {b base : LinearMap.BilinForm ℝ (ℂ × ℂ)}
    (hb : ∀ v w, |b v w| ≤ L * ‖v‖ * ‖w‖)
    (hd : ∀ v w, |b v w - base v w| ≤ L * rho * ‖v‖ * ‖w‖)
    (hbase : ∀ i k : Fin 4, i.val < 2 → k.val < 2 →
      base (smoothDensity_logFrame q i) (smoothDensity_logFrame q k) = if i = k then a else 0)
    (i k : Fin 4) :
    let v (i : Fin 4) := (if i.val < 2 then 1 else ell) • smoothDensity_logFrame q i
    |b (v i) (v k) - Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then a else 0) i k| ≤
      L * (ell⁻¹)^2 := by
  let v (i : Fin 4) := (if i.val < 2 then 1 else ell) • smoothDensity_logFrame q i
  let dia := Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then a else 0)
  have hep : 0 < ell := zero_lt_one.trans_le hell
  have hx : 0 ≤ ell⁻¹ := inv_nonneg.mpr hep.le
  have hx1 : ell⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hell
  have hsquare : (ell⁻¹)^2 ≤ 1 := pow_le_one₀ hx hx1
  have hsmall' : rho ≤ (ell⁻¹)^2 := hsmall.trans (pow_le_pow_of_le_one hx hx1 (by norm_num))
  have hv (i : Fin 4) : ‖v i‖ = if i.val < 2 then 1 else ell * rho := by
    by_cases hi : i.val < 2 <;> simp only [v, norm_smul, smoothDensity_logFrame_norm, hi,
      if_true, if_false, norm_one, one_mul, Real.norm_of_nonneg hep.le, hrho]
  have hvn (i : Fin 4) (hi : ¬i.val < 2) : ‖v i‖ ≤ (ell⁻¹)^2 := by
    rw [hv, if_neg hi]
    refine (mul_le_mul_of_nonneg_left hsmall hep.le).trans ?_
    have heq : ell * (ell⁻¹)^4 = (ell⁻¹)^3 := by field_simp
    rw [heq]
    exact pow_le_pow_of_le_one hx hx1 (by norm_num)
  have hvan (i : Fin 4) : ‖v i‖ ≤ 1 := by
    by_cases hi : i.val < 2
    · rw [hv, if_pos hi]
    · exact (hvn i hi).trans hsquare
  change |b (v i) (v k) - dia i k| ≤ _
  by_cases hi : i.val < 2 <;> by_cases hk : k.val < 2
  · have heq : dia i k = base (smoothDensity_logFrame q i) (smoothDensity_logFrame q k) := by
      rw [hbase i k hi hk]
      by_cases he : i = k
      · subst k
        simp only [dia, Matrix.diagonal_apply_eq, hi, if_true]
      · rw [if_neg he]
        exact Matrix.diagonal_apply_ne _ he
    rw [heq]
    simp only [v, hi, hk, if_true, one_smul]
    refine (hd _ _).trans ?_
    simpa only [smoothDensity_logFrame_norm, hi, hk, if_true, mul_one] using
      mul_le_mul_of_nonneg_left hsmall' hL
  · have hne : i ≠ k := fun he ↦ hk (he ▸ hi)
    rw [show dia i k = 0 from Matrix.diagonal_apply_ne _ hne, sub_zero]
    refine (hb _ _).trans ?_
    have hh := mul_le_mul (hvan i) (hvn k hk) (norm_nonneg _) zero_le_one
    have hh' := mul_le_mul_of_nonneg_left hh hL
    linarith only [hh']
  · have hne : i ≠ k := fun he ↦ hi (he.symm ▸ hk)
    rw [show dia i k = 0 from Matrix.diagonal_apply_ne _ hne, sub_zero]
    refine (hb _ _).trans ?_
    have hh := mul_le_mul (hvn i hi) (hvan k) (norm_nonneg _) (sq_nonneg _)
    have hh' := mul_le_mul_of_nonneg_left hh hL
    linarith only [hh']
  · have heq : dia i k = 0 := by
      by_cases he : i = k
      · subst k
        simp only [dia, Matrix.diagonal_apply_eq, hi, if_false]
      · exact Matrix.diagonal_apply_ne _ he
    rw [heq, sub_zero]
    refine (hb _ _).trans ?_
    have hh := mul_le_mul (hvn i hi) (hvan k) (norm_nonneg _) (sq_nonneg _)
    have hh' := mul_le_mul_of_nonneg_left hh hL
    linarith only [hh']

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_normalized_bound (D : PoincareTubeCoordinates K j Ω) {q : NormalTubeCylinder}
    (hu : (normalTubeCylinderProjection q).1 ∈ Ω) {L : ℝ} (hL : 1 ≤ L)
    (hell : 1 ≤ smoothDensity_ellAt D q) (hellL : 2 * L ≤ smoothDensity_ellAt D q)
    (hsmall : ‖(normalTubeCylinderProjection q).2‖ ≤ (smoothDensity_ellAt D q)⁻¹ ^ 4)
    (hkap : |D.kappa (normalTubeCylinderProjection q).1| ≤ L)
    (hrg : let p := normalTubeCylinderProjection q
      ∀ v w : ℂ × ℂ, |smoothDensity_regularForm D p v w| ≤ L * ‖v‖ * ‖w‖ ∧
        |smoothDensity_curvatureForm D p v w| ≤ L * ‖v‖ * ‖w‖ ∧
        |smoothDensity_regularForm D p v w - smoothDensity_regularForm D (p.1, 0) v w| ≤ L * ‖p.2‖ * ‖v‖ * ‖w‖ ∧
        |smoothDensity_curvatureForm D p v w - smoothDensity_curvatureForm D (p.1, 0) v w| ≤ L * ‖p.2‖ * ‖v‖ * ‖w‖)
    (hh : let p := normalTubeCylinderProjection q
      ∀ v : ℂ × ℂ, ‖smoothDensity_heightLin D p v - v.2 / p.2‖ ≤ L * ‖v‖)
    (hT : |smoothDensity_ambientHeight P j (D.point (normalTubeCylinderProjection q)) -
      smoothDensity_ellAt D q| ≤ L * ‖(normalTubeCylinderProjection q).2‖)
    (hmetric : let p := normalTubeCylinderProjection q
      let vel := smoothDensity_logFrame q
      let T := smoothDensity_ambientHeight P j (D.point p)
      ∀ i k, D.shellMetric q i k = smoothDensity_regularForm D p (vel i) (vel k) +
        smoothDensity_complexDot (smoothDensity_heightLin D p (vel i)) (smoothDensity_heightLin D p (vel k)) / T ^ 2 -
        smoothDensity_curvatureForm D p (vel i) (vel k) / T)
    (i k : Fin 4) :
    let a := D.lambda (normalTubeCylinderProjection q).1 - D.kappa (normalTubeCylinderProjection q).1 /
      smoothDensity_ellAt D q
    let x := (smoothDensity_ellAt D q)⁻¹
    |smoothDensity_normalizedMetric D q i k - Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then a else 1) i k| ≤
      if (i.val < 2 ↔ k.val < 2) then 128 * (L + 1)^2 * x ^ 2 else 128 * (L + 1)^2 * x := by
  classical
  let p := normalTubeCylinderProjection q
  let ell := smoothDensity_ellAt D q
  let x := ell⁻¹
  let rho := ‖p.2‖
  let T := smoothDensity_ambientHeight P j (D.point p)
  let m (index : Fin 4) := if index.val < 2 then 1 else ell
  let vel := smoothDensity_logFrame q
  let v (index : Fin 4) := m index • vel index
  let hs := smoothDensity_heightLin D p
  let coef (index : Fin 4) := (m index / T) • hs (vel index)
  let S := smoothDensity_regularForm D p (v i) (v k)
  let C := smoothDensity_curvatureForm D p (v i) (v k)
  let R := smoothDensity_complexDot (coef i) (coef k)
  let tangent (a : ℝ) := Matrix.diagonal (fun index : Fin 4 ↦ if index.val < 2 then a else 0)
  let baseMetric := D.lambda p.1
  let κ₀ := D.kappa p.1
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hepos : 0 < ell := zero_lt_one.trans_le hell
  have hx : 0 < x := inv_pos.mpr hepos
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hell
  have hρx : rho ≤ x^2 := hsmall.trans (pow_le_pow_of_le_one hx.le hx1 (by norm_num))
  have hρ : rho ≤ 1 := hρx.trans (pow_le_one₀ hx.le hx1)
  obtain ⟨hTpos, hTinv, hratio, hInvErr⟩ := smoothDensity_height_scalar hell hellL hL₀ (norm_nonneg _) hρ hT
  have hvel (index : Fin 4) : ‖vel index‖ = if index.val < 2 then 1 else rho := smoothDensity_logFrame_norm _ _
  have hcoef (index : Fin 4) : if index.val < 2 then ‖coef index‖ ≤ 2 * L * x
      else ‖coef index - smoothDensity_normalFrame index‖ ≤ 4 * L * x ^ 2 := by
    have he := hh (vel index)
    change ‖hs (vel index) - (vel index).2 / p.2‖ ≤ L * ‖vel index‖ at he
    rw [smoothDensity_logFrame_normDiv, hvel] at he
    by_cases hi : index.val < 2
    · have hf : smoothDensity_normalFrame index = 0 := by fin_cases index <;> first | rfl | (norm_num at hi)
      simp only [hi, if_true, hf, sub_zero, mul_one] at he ⊢
      change ‖(m index / T) • hs (vel index)‖ ≤ _
      rw [show m index = 1 from if_pos hi]
      rw [norm_smul, one_div, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
      refine (mul_le_mul hTinv he (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · simp only [hi, if_false] at he ⊢
      have hc : coef index = (ell / T) • hs (vel index) := by simp only [coef, m, hi, if_false]
      have hn : 0 ≤ ell / T := div_nonneg hepos.le hTpos.le
      have htwo : ell / T ≤ 2 := by
        change T⁻¹ ≤ 2 * ell⁻¹ at hTinv
        rw [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_left hTinv hepos.le).trans_eq ?_
        field_simp
      have heq : coef index - smoothDensity_normalFrame index =
          (ell / T) • (hs (vel index) - smoothDensity_normalFrame index) +
          (ell / T - 1) • smoothDensity_normalFrame index := by rw [hc]; module
      rw [heq]
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hn, Real.norm_eq_abs]
      refine (add_le_add (mul_le_mul htwo he (norm_nonneg _) zero_le_two)
        (mul_le_mul hratio (smoothDensity_normalFrame_abs _) (norm_nonneg _) (by positivity))).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left hρx (by positivity : 0 ≤ 2 * L)
      have h₂ := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 2 * L * rho)
      nlinarith only [h₁, h₂]
  have hbase (i k : Fin 4) (hi : i.val < 2) (hk : k.val < 2) :
      smoothDensity_regularForm D (p.1, 0) (vel i) (vel k) = (if i = k then baseMetric else 0) ∧
      smoothDensity_curvatureForm D (p.1, 0) (vel i) (vel k) = (if i = k then κ₀ else 0) := by
    have h₁ := smoothDensity_logFrame_tan q i hi
    have h₂ := smoothDensity_logFrame_tan q k hk
    have h₃ : vel i = ((vel i).1, 0) := Prod.ext rfl h₁
    have h₄ : vel k = ((vel k).1, 0) := Prod.ext rfl h₂
    have h := smoothDensity_zeroBlocks D hu (vel i).1 (vel k).1
    rw [smoothDensity_logFrame_tanDot q i k hi hk] at h
    constructor
    · calc
        _ = smoothDensity_regularForm D (p.1, 0) ((vel i).1, 0) ((vel k).1, 0) :=
          congrArg₂ (fun v w ↦ smoothDensity_regularForm D (p.1, 0) v w) h₃ h₄
        _ = _ := (smoothDensity_regularBilin_apply K j (D.point (p.1, 0)) _ _).trans
          (h.1.trans (by
            by_cases hEq : i = k <;> simp only [baseMetric, hEq, if_true, if_false, mul_one, mul_zero] <;> rfl))
    · calc
        _ = smoothDensity_curvatureForm D (p.1, 0) ((vel i).1, 0) ((vel k).1, 0) :=
          congrArg₂ (fun v w ↦ smoothDensity_curvatureForm D (p.1, 0) v w) h₃ h₄
        _ = _ := h.2.trans (by
          by_cases hEq : i = k <;> simp only [κ₀, hEq, if_true, if_false, mul_one, mul_zero] <;> rfl)
  have hSb : |S - tangent baseMetric i k| ≤ L * x^2 := smoothDensity_bilin_block_bound hell rfl hsmall hL₀
    (fun v w ↦ (hrg v w).1) (fun v w ↦ (hrg v w).2.2.1) (fun i k hi hk ↦ (hbase i k hi hk).1) i k
  have hCb : |C - tangent κ₀ i k| ≤ L * x^2 := smoothDensity_bilin_block_bound hell rfl hsmall hL₀
    (fun v w ↦ (hrg v w).2.1) (fun v w ↦ (hrg v w).2.2.2) (fun i k hi hk ↦ (hbase i k hi hk).2) i k
  have hC₀ : |tangent κ₀ i k| ≤ L := by
    by_cases he : i = k
    · subst k
      by_cases hi : i.val < 2
      · simpa only [tangent, Matrix.diagonal_apply_eq, hi, if_true] using hkap
      · simp only [tangent, Matrix.diagonal_apply_eq, hi, if_false, abs_zero]; exact hL₀
    · rw [show tangent κ₀ i k = 0 from Matrix.diagonal_apply_ne _ he, abs_zero]
      exact hL₀
  have hCE : |C / T - tangent κ₀ i k * x| ≤ (2 * L + 2 * L ^ 2) * x ^ 2 := by
    have heq : C / T - tangent κ₀ i k * x =
        (C - tangent κ₀ i k) * T⁻¹ + tangent κ₀ i k * (T⁻¹ - x) := by rw [div_eq_mul_inv]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le)]
    have h₁ := mul_le_mul hCb hTinv (inv_nonneg.mpr hTpos.le) (by positivity)
    have h₂ := mul_le_mul hC₀ hInvErr (abs_nonneg _) hL₀
    have h₃ := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 2 * L * x ^ 2)
    have h₄ := mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 2 * L ^ 2 * x ^ 2)
    nlinarith only [h₁, h₂, h₃, h₄]
  have hsplit : smoothDensity_normalizedMetric D q i k = S + R - C / T := by
    change (Matrix.diagonal m * D.shellMetric q * Matrix.diagonal m) i k = _
    have hm : D.shellMetric q i k = smoothDensity_regularForm D p (vel i) (vel k) +
        smoothDensity_complexDot (hs (vel i)) (hs (vel k)) / T ^ 2 -
        smoothDensity_curvatureForm D p (vel i) (vel k) / T := hmetric i k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hm]
    simp only [S, C, R, v, coef, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hdot : smoothDensity_complexDot ((m i / T) • hs (vel i)) ((m k / T) • hs (vel k)) =
        (m i / T) * (m k / T) * smoothDensity_complexDot (hs (vel i)) (hs (vel k)) := by
      change smoothDensity_dotBilin _ _ = _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change _ * (_ * smoothDensity_complexDot (hs (vel i)) (hs (vel k))) = _
      ring
    rw [hdot]
    field_simp [hTpos.ne'] <;> ring
  have hdiag : Matrix.diagonal (fun index : Fin 4 ↦ if index.val < 2 then baseMetric - κ₀ * x else 1) i k =
      tangent baseMetric i k - tangent κ₀ i k * x +
        smoothDensity_complexDot (smoothDensity_normalFrame i) (smoothDensity_normalFrame k) := by
    rw [smoothDensity_normalFrame_dot]
    by_cases he : i = k
    · subst k
      by_cases hi : i.val < 2 <;>
        simp only [tangent, Matrix.diagonal_apply_eq, hi, if_true, if_false] <;> ring
    · simp only [tangent, Matrix.diagonal_apply_ne _ he] <;> ring
  change |smoothDensity_normalizedMetric D q i k - Matrix.diagonal
    (fun index : Fin 4 ↦ if index.val < 2 then baseMetric - κ₀ / ell else 1) i k| ≤
      if (i.val < 2 ↔ k.val < 2) then 128 * (L + 1) ^ 2 * x ^ 2 else 128 * (L + 1) ^ 2 * x
  rw [show κ₀ / ell = κ₀ * x from div_eq_mul_inv _ _, hsplit, hdiag]
  let R₀ := smoothDensity_complexDot (smoothDensity_normalFrame i) (smoothDensity_normalFrame k)
  have heq : S + R - C / T - (tangent baseMetric i k - tangent κ₀ i k * x + R₀) =
    (S - tangent baseMetric i k) - (C / T - tangent κ₀ i k * x) + (R - R₀) := by ring
  rw [heq]
  have htri (first second : ℝ) : |first - second| ≤ |first| + |second| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le first (-second)
  refine (abs_add_le ((S - tangent baseMetric i k) - (C / T - tangent κ₀ i k * x)) (R - R₀)).trans ?_
  refine (add_le_add (htri (S - tangent baseMetric i k) (C / T - tangent κ₀ i k * x))
    (le_refl |R - R₀|)).trans ?_
  have hRb := smoothDensity_singular_bound hx hx1 hL hcoef i k
  refine (add_le_add (add_le_add hSb hCE) hRb).trans ?_
  have hnx : x ^ 2 ≤ x := by nlinarith only [hx.le, hx1, mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  by_cases he : i.val < 2 ↔ k.val < 2
  · simp only [he, if_true]
    nlinarith only [sq_nonneg x, mul_nonneg hL₀ (sq_nonneg x), mul_nonneg (sq_nonneg L) (sq_nonneg x)]
  · simp only [he, if_false]
    have hh := mul_le_mul_of_nonneg_left hnx (by positivity : 0 ≤ 3 * L + 2 * L ^ 2)
    nlinarith only [hh, hx.le, mul_nonneg hL₀ hx.le, mul_nonneg (sq_nonneg L) hx.le]

open Asymptotics

theorem smoothDensity_weighted_bound {G H : Matrix (Fin 4) (Fin 4) ℝ} {x a scale : ℝ}
    (hx : 0 < x) (hdet : 0 < H.det)
    (hG : G = Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else x) * H *
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else x))
    (i k : Fin 4)
    (hb : |H.adjugate i k / Real.sqrt H.det -
        (Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then 1 else a) i k| ≤
        if (i.val < 2 ↔ k.val < 2) then scale * x ^ 2 else scale * x) :
    |Real.sqrt G.det * G⁻¹ i k - (Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then x ^ 2 else a) i k| ≤
      if i.val < 2 ∧ k.val < 2 then scale * x ^ 4 else scale * x ^ 2 := by
  classical
  let d (i : Fin 4) := if i.val < 2 then 1 else x
  let dual := Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else a)
  let target := Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then x ^ 2 else a)
  let factor := x ^ 2 / (d i * d k)
  have hentry : Real.sqrt G.det * G⁻¹ i k = factor * (H.adjugate i k / Real.sqrt H.det) := by
    rw [hG]
    exact smoothDensity_scaled_inverse H hx hdet i k
  have hpos (i : Fin 4) : 0 < d i := by by_cases hi : i.val < 2 <;> simp only [d, hi, if_true, if_false, hx, zero_lt_one]
  have hfac : 0 ≤ factor := div_nonneg (sq_nonneg _) (mul_nonneg (hpos i).le (hpos k).le)
  have htarget : target i k = factor * dual i k := by
    by_cases he : i = k
    · subst k
      by_cases hi : i.val < 2
      · simp only [target, dual, Matrix.diagonal_apply_eq, factor, d, hi, if_true, mul_one, div_one]
      · simp only [target, dual, Matrix.diagonal_apply_eq, factor, d, hi, if_false, ← pow_two,
          div_self (pow_ne_zero _ hx.ne'), one_mul]
    · simp only [target, dual, Matrix.diagonal_apply_ne _ he, mul_zero]
  change |Real.sqrt G.det * G⁻¹ i k - target i k| ≤ _
  rw [hentry, htarget, ← mul_sub, abs_mul, abs_of_nonneg hfac]
  refine (mul_le_mul_of_nonneg_left hb hfac).trans ?_
  by_cases hi : i.val < 2 <;> by_cases hk : k.val < 2 <;>
    simp only [factor, d, hi, hk, if_true, if_false, and_true, and_false, true_and, false_and,
      iff_true, iff_false, not_true_eq_false, iff_self, mul_one, one_mul, div_one] <;>
    field_simp [hx.ne'] <;> first | exact le_rfl | (ring_nf; exact le_rfl)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_undo_normalization (D : PoincareTubeCoordinates K j Ω) {q : NormalTubeCylinder}
    (hell : 0 < smoothDensity_ellAt D q) :
    let d := Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else (smoothDensity_ellAt D q)⁻¹)
    D.shellMetric q = d * smoothDensity_normalizedMetric D q * d := by
  classical
  ext i k
  simp only [smoothDensity_normalizedMetric, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.val < 2 <;> by_cases hk : k.val < 2 <;>
    simp only [hi, hk, if_true, if_false, one_mul, mul_one] <;> field_simp [hell.ne'] <;> ring

set_option maxHeartbeats 1000000 in
omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem smoothDensity_uniform_normalized (D : PoincareTubeCoordinates K j Ω) {R : ℝ} (hR : 0 < R) :
    ∃ radius lower L : ℝ, 0 < radius ∧ radius ≤ R ∧ radius ≤ D.patchRadius ∧
      (∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < radius → D.point (u, z) ∈ range C.inclusion) ∧
      0 < lower ∧ 1 ≤ L ∧ (∀ u ∈ Ω, lower ≤ D.lambda u ∧ |D.kappa u| ≤ L) ∧
      let l := smoothDensity_near Ω radius
      let x (q : NormalTubeCylinder) := (smoothDensity_ellAt D q)⁻¹
      let a (q : NormalTubeCylinder) := D.lambda (normalTubeCylinderProjection q).1 -
        D.kappa (normalTubeCylinderProjection q).1 / smoothDensity_ellAt D q
      Tendsto x l (𝓝 0) ∧ (∀ᶠ q in l, 0 < x q ∧ x q ≤ 1) ∧
      (∀ᶠ q in l, lower / 2 ≤ a q ∧ a q ≤ L + lower / 2) ∧
      ∀ i k, (fun q ↦ smoothDensity_normalizedMetric D q i k -
        Matrix.diagonal (fun index : Fin 4 ↦ if index.val < 2 then a q else 1) i k) =O[l]
        (fun q ↦ if (i.val < 2 ↔ k.val < 2) then x q ^ 2 else x q) := by
  classical
  obtain ⟨insideRadius, hinsideRadius, _, hinside⟩ := smoothDensity_small_product D
  obtain ⟨logRadius, Llog, hlogRadius, _, hLlog, hlog⟩ := D.logDeriv_bounded
  obtain ⟨expRadius, Lexp, hexpRadius, _, hLexp, hexp⟩ := D.height_expansion
  obtain ⟨lower, hlower, hlam⟩ := smoothDensity_lambda_lower D
  obtain ⟨Lkap, _, hkap⟩ := smoothDensity_kappa_bounded D
  let cap := min R (min insideRadius (min logRadius expRadius))
  have hcap : 0 < cap := lt_min hR (lt_min hinsideRadius (lt_min hlogRadius hexpRadius))
  obtain ⟨radius, hr, hrcap, hrpatch, W, hW, hsub, hsource, hframe, havoid⟩ :=
    smoothDensity_goodProduct D hcap
  have hrR : radius ≤ R := hrcap.trans (min_le_left _ _)
  have hrinside : radius ≤ insideRadius := hrcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrlog : radius ≤ logRadius := hrcap.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrexp : radius ≤ expRadius := hrcap.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpin : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < radius → D.point (u,z) ∈ range C.inclusion :=
    fun u hu z hz hzr ↦ hinside u hu z hz (hzr.trans_le hrinside)
  obtain ⟨Lreg, _, hreg⟩ := smoothDensity_smooth_bounds D hW hr hsub hsource havoid
  obtain ⟨Lh, _, hh⟩ := smoothDensity_height_bounds D hW hrlog hsub hsource hframe hlog hLlog
  let L := max 1 (max Lreg (max Lh (max Lexp Lkap)))
  have hL : 1 ≤ L := le_max_left _ _
  have hLreg : Lreg ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLh : Lh ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLexp' : Lexp ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hLkap : Lkap ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hlamUpper (u : ℂ) (hu : u ∈ Ω) : D.lambda u ≤ L := by
    let v : ℂ × ℂ := (1, 0)
    have hval : smoothDensity_regularForm D (u, 0) v v = D.lambda u := by
      refine (smoothDensity_regularBilin_apply K j (D.point (u, 0)) _ _).trans ?_
      have hb := (smoothDensity_zeroBlocks D hu 1 1).1
      rw [star_one, one_mul, Complex.one_re, mul_one] at hb
      exact hb
    have hnorm : ‖v‖ = 1 := by simp [v, Prod.norm_def]
    have hb := (hreg u (subset_closure hu) 0 (Metric.mem_closedBall_self hr.le) v v).1
    rw [hval, hnorm, mul_one, mul_one] at hb
    exact (le_abs_self _).trans (hb.trans hLreg)
  let l := smoothDensity_near Ω radius
  let x (q : NormalTubeCylinder) := (smoothDensity_ellAt D q)⁻¹
  let a (q : NormalTubeCylinder) := D.lambda (normalTubeCylinderProjection q).1 -
    D.kappa (normalTubeCylinderProjection q).1 / smoothDensity_ellAt D q
  obtain ⟨hell, hsmall⟩ := smoothDensity_ell_near D radius
  have hx : Tendsto x l (𝓝 0) := tendsto_inv_atTop_zero.comp hell
  have hmem := smoothDensity_eventually_shell Ω radius
  have hxpos : ∀ᶠ q in l, 0 < x q ∧ x q ≤ 1 := hsmall.mono fun q hq ↦
    ⟨inv_pos.mpr (zero_lt_one.trans_le hq.1), inv_le_one_of_one_le₀ hq.1⟩
  have hkap' (u : ℂ) (hu : u ∈ Ω) := (hkap u hu).trans hLkap
  refine ⟨radius, lower, L, hr, hrR, hrpatch, hpin, hlower, hL, fun u hu ↦ ⟨hlam u hu, hkap' u hu⟩,
    hx, hxpos, ?_, ?_⟩
  · change ∀ᶠ q in l, lower / 2 ≤ a q ∧ a q ≤ L + lower / 2
    filter_upwards [hmem, hsmall, hell.eventually (eventually_ge_atTop (2 * L / lower))] with q hq he hc
    have he' : 0 < smoothDensity_ellAt D q := zero_lt_one.trans_le he.1
    have hp := (div_le_iff₀ hlower).mp hc
    let u := (normalTubeCylinderProjection q).1
    let err := D.kappa u / smoothDensity_ellAt D q
    have hu : u ∈ Ω := hq.1.1
    have hdiv : |err| ≤ lower / 2 := by
      change |D.kappa u / smoothDensity_ellAt D q| ≤ lower / 2
      rw [abs_div, abs_of_pos he', div_le_iff₀ he']
      refine (hkap' u hu).trans ?_
      linarith only [hp]
    have hd := abs_le.mp hdiv
    change lower / 2 ≤ D.lambda u - err ∧ D.lambda u - err ≤ L + lower / 2
    exact ⟨by linarith only [hlam u hu, hd.2], by linarith only [hlamUpper u hu, hd.1]⟩
  · intro i k
    refine IsBigO.of_bound (128 * (L + 1) ^ 2) ?_
    filter_upwards [hmem, hsmall, hell.eventually (eventually_ge_atTop (2 * L))] with q hq he hc
    let p := normalTubeCylinderProjection q
    have hp : p.1 ∈ Ω := hq.1.1
    have hzr : ‖p.2‖ < radius := hq.2.2
    have hz : p.2 ≠ 0 := norm_pos_iff.mp hq.2.1
    have hy := (smoothDensity_shell_chain D hrpatch hpin hq (poincareTubeFrame i)).1
    have hT := hexp (D.openPoint q) p.1 p.2 hp hq.2.1 (hzr.trans_le hrexp) hy.symm
    have hT' : |smoothDensity_ambientHeight P j (D.point p) - smoothDensity_ellAt D q| ≤ L * ‖p.2‖ := by
      have hlog : poincareTubeLogRadius p.2 = q 2 := smoothDensity_projection_log q
      have hval : smoothDensity_ambientHeight P j (D.point p) = P.T j (D.openPoint q) :=
        congrArg (smoothDensity_ambientHeight P j) hy.symm
      change |smoothDensity_ambientHeight P j (D.point p) - D.ell p.1 (q 2)| ≤ _
      rw [hval, ← hlog]
      exact hT.trans (mul_le_mul_of_nonneg_right hLexp' (norm_nonneg _))
    have hb := smoothDensity_normalized_bound D hp hL he.1 hc he.2 (hkap' _ hp)
      (fun v w ↦ by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hreg p.1 (subset_closure hp) p.2
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using hzr.le) v w
        exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans (by gcongr), h₄.trans (by gcongr)⟩)
      (fun v ↦ (hh p.1 hp p.2 hzr hz (hpin p.1 (subset_closure hp) p.2 hz hzr) v).trans
        (mul_le_mul_of_nonneg_right hLh (norm_nonneg _))) hT'
      (fun i k ↦ smoothDensity_shell_metric_eval D hrpatch hpin hq i k) i k
    have hxp : 0 < x q := inv_pos.mpr (zero_lt_one.trans_le he.1)
    change ‖smoothDensity_normalizedMetric D q i k -
      Matrix.diagonal (fun index : Fin 4 ↦ if index.val < 2 then a q else 1) i k‖ ≤
      128 * (L + 1) ^ 2 * ‖if (i.val < 2 ↔ k.val < 2) then x q ^ 2 else x q‖
    by_cases hsame : i.val < 2 ↔ k.val < 2
    · simpa only [Real.norm_eq_abs, hsame, if_true, abs_of_nonneg (sq_nonneg (x q))] using hb
    · simpa only [Real.norm_eq_abs, hsame, if_false, abs_of_pos hxp] using hb

theorem smoothDensity_cylinder_volume_ac : (volume : Measure NormalTubeCylinder) ≪
    riemannianVolume 𝓘(ℝ, NormalTubeCylinder) NormalTubeCylinder := by
  intro A hA
  have hs : A ⊆ (extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).source := by
    rw [extChartAt_model_space_eq_id]
    exact subset_univ _
  have hn := (TauCeti.riemannianVolume_eq_zero_iff_image_of_subset hs volume).mp hA
  simpa [extChartAt_model_space_eq_id] using hn

theorem smoothDensity_frame_diag
    (tensor : NormalTubeCylinder →L[ℝ] NormalTubeCylinder →L[ℝ] ℝ) (i : Fin 4) :
    tensor (poincareTubeFrame i) (poincareTubeFrame i) =
      ksDirectionalEnergy tensor.toBilinForm (EuclideanSpace.single i 1) := by
  change tensor _ _ = tensor (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  by_cases hi : i = 2
  · simp only [poincareTubeFrame, hi, if_true, EuclideanSpace.single,
      PiLp.single_neg, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  · simp only [poincareTubeFrame, hi, if_false]

set_option maxHeartbeats 1000000 in
/-- Two-sided bounds for the Kähler energy density relative to the product
measure on the punctured shell. The angular charts cover the shell. -/
theorem PoincareTubeCoordinates.smooth_density
    (D : PoincareTubeCoordinates K j Ω) {R : ℝ} (hR : 0 < R) (hRmax : R ≤ 1 / 2) :
    ∃ r₀ c C₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧ 0 < c ∧ 0 < C₀ ∧
      (∀ q ∈ poincareTubeShell Ω r₀,
        let u := (normalTubeCylinderProjection q).1
        D.lambda u - D.kappa u / D.ell u (q 2) - C₀ / (D.ell u (q 2)) ^ 2 ≥ D.lambda u / 2) ∧
      ∀ {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
        {f : NormalTubeCylinderSection Ω Z}
        (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
        (θ₀ : ℝ),
        ∀ᵐ q ∂(poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω r₀ θ₀),
          let u := (normalTubeCylinderProjection q).1
          let ell := D.ell u (q 2)
          let e := D.shellEnergyDensity r₀ θ₀ hf q
          (D.lambda u - D.kappa u / ell - C₀ / ell ^ 2) * normalTubePerpEnergy hf q +
              (c / ell ^ 2) * normalTubeParallelEnergy hf q ≤ e ∧
            e ≤ (D.lambda u - D.kappa u / ell + C₀ / ell ^ 2) * normalTubePerpEnergy hf q +
              (C₀ / ell ^ 2) * normalTubeParallelEnergy hf q := by
  classical
  obtain ⟨radius, lower, L, hr, hrR, hrPatch, hinside, hlower, _, hbase, hx, hxpos, ha, hH⟩ :=
    smoothDensity_uniform_normalized D hR
  let l := smoothDensity_near Ω radius
  let x (q : NormalTubeCylinder) := (smoothDensity_ellAt D q)⁻¹
  let a (q : NormalTubeCylinder) := D.lambda (normalTubeCylinderProjection q).1 -
    D.kappa (normalTubeCylinderProjection q).1 / smoothDensity_ellAt D q
  let H := smoothDensity_normalizedMetric D
  obtain ⟨hdet, hadj⟩ := smoothDensity_scaled_det_bound (H := H) (a := a) (x := x) (half_pos hlower) ha hx hH
  choose bound hbound₀ hbound using fun i k ↦ (hadj i k).exists_nonneg
  let scale := max 1 (∑ i : Fin 4, ∑ k : Fin 4, bound i k)
  have hscale : 1 ≤ scale := le_max_left _ _
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hB (i k : Fin 4) : bound i k ≤ scale :=
    (Finset.single_le_sum (fun k _ ↦ hbound₀ i k) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hbound₀ i k)
        (Finset.mem_univ i)).trans (le_max_right _ _))
  have hentry (i k : Fin 4) : ∀ᶠ q in l, |(H q).adjugate i k / Real.sqrt (H q).det -
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else a q) i k| ≤
      if (i.val < 2 ↔ k.val < 2) then scale * x q ^ 2 else scale * x q := by
    filter_upwards [(hbound i k).bound, hxpos] with q hh hp
    change |(H q).adjugate i k / Real.sqrt (H q).det -
      Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then 1 else a q) i k| ≤
      bound i k * |if (i.val < 2 ↔ k.val < 2) then x q ^ 2 else x q| at hh
    by_cases he : i.val < 2 ↔ k.val < 2
    · simp only [he, if_true, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x q))] at hh ⊢
      exact hh.trans (mul_le_mul_of_nonneg_right (hB i k) (sq_nonneg _))
    · simp only [he, if_false] at hh ⊢
      have hp' : 0 < x q := hp.1
      rw [abs_of_pos hp'] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hB i k) hp'.le)
  let W (q : NormalTubeCylinder) : Matrix (Fin 4) (Fin 4) ℝ :=
    Real.sqrt (D.shellMetric q).det • (D.shellMetric q)⁻¹
  have hw : ∀ᶠ q in l, 0 < x q ∧ 16 * scale * x q ^ 2 ≤ 1 ∧
      ∀ i k, |W q i k - Matrix.diagonal (fun i : Fin 4 ↦ if i.val < 2 then x q ^ 2 else a q) i k| ≤
        if i.val < 2 ∧ k.val < 2 then scale * x q ^ 4 else scale * x q ^ 2 := by
    have hx₂ : Tendsto (fun q ↦ x q ^ 2) l (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hx.pow 2
    have hsmall := (tendsto_order.mp hx₂).2 (1 / (16 * scale)) (by positivity)
    have hall := Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ hentry i k
    filter_upwards [hxpos, hdet, hsmall, hall] with q hp hd hsmall hall
    have hs : 16 * scale * x q ^ 2 ≤ 1 := by
      have hc : 0 < 16 * scale := by positivity
      have hh := (le_div_iff₀ hc).mp hsmall.le
      linarith only [hh]
    refine ⟨hp.1, hs, fun i k ↦ ?_⟩
    have hell : 0 < smoothDensity_ellAt D q := inv_pos.mp hp.1
    exact smoothDensity_weighted_bound hp.1 hd (smoothDensity_undo_normalization D hell) i k (hall i k)
  obtain ⟨smaller, hsmaller, hsRadius, hweights⟩ := smoothDensity_near_shrink hr hw
  let constant := 32 * scale ^ 2
  have hc : 0 < constant := by dsimp [constant]; positivity
  obtain ⟨r₀, hr₀, hr₀smaller, hpositive⟩ := smoothDensity_chooseRadius D hsmaller hlower hc
    (fun u hu ↦ (hbase u hu).1) (fun u hu ↦ (hbase u hu).2)
  have hr₀radius := hr₀smaller.trans hsRadius
  refine ⟨r₀, 1 / 2, constant, hr₀, hr₀radius.trans hrR, by norm_num, hc, hpositive, ?_⟩
  intro Z _ _ _ f hf θ₀
  obtain ⟨hsmooth, hinj⟩ := smoothDensity_openPoint_smooth_injOn D (hr₀radius.trans hrPatch)
    (fun u hu z hn hz ↦ hinside u hu z hn (hz.trans_le hr₀radius)) θ₀
  have hvol := smoothDensity_shell_volume_density D (hsmooth.mono inter_subset_left) hinj
  let forms (q : NormalTubeCylinder) : LinearMap.BilinForm ℝ NormalTubeCylinder :=
    (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form q
  have hpos : ∀ᵐ q ∂poincareTubeReferenceMeasure Ω,
      (∀ v w, forms q v w = forms q w v) ∧ (∀ v, 0 ≤ forms q v v) :=
    (smoothDensity_cylinder_volume_ac.restrict (normalTubeCylinderDomain Ω)).ae_le
      (ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, NormalTubeCylinder) hf)
  have hpos' := hpos.filter_mono (ae_mono (Measure.restrict_le_self :
    (poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω r₀ θ₀) ≤ poincareTubeReferenceMeasure Ω))
  have hmem : ∀ᵐ q ∂(poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω r₀ θ₀),
      q ∈ poincareTubeShellChart Ω r₀ θ₀ :=
    ae_restrict_mem (smoothDensity_shellChart_open D.isOpen_base r₀ θ₀).measurableSet
  refine (hvol.and (hpos'.and hmem)).mono ?_
  rintro q ⟨hvol, hpos, hq⟩
  have hqsmall : q ∈ poincareTubeShell Ω smaller := ⟨hq.1.1, hq.1.2.1, hq.1.2.2.trans_le hr₀smaller⟩
  obtain ⟨_, hsmall, hb⟩ := hweights q hqsmall
  let tensor := (forms q).toContinuousBilinearMap
  have hs : ∀ v w, tensor v w = tensor w v := by
    simpa only [tensor, LinearMap.toContinuousBilinearMap_apply] using hpos.1
  have hp : ∀ v, 0 ≤ tensor v v := by
    simpa only [tensor, LinearMap.toContinuousBilinearMap_apply] using hpos.2
  let d (i : Fin 4) := tensor (poincareTubeFrame i) (poincareTubeFrame i)
  have he : Matrix.trace (W q * Matrix.of (fun i k ↦ tensor (poincareTubeFrame i) (poincareTubeFrame k))) =
      D.shellEnergyDensity r₀ θ₀ hf q := by
    unfold PoincareTubeCoordinates.shellEnergyDensity
    dsimp only
    rw [hvol]
    simp only [W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, hs (poincareTubeFrame k) (poincareTubeFrame i)] <;> rfl
  have ht : let energy := Matrix.trace (W q * Matrix.of (fun i k ↦
        tensor (poincareTubeFrame i) (poincareTubeFrame k)))
      (a q - 32 * scale ^ 2 * x q ^ 2) * (d 2 + d 3) + x q ^ 2 / 2 * (d 0 + d 1) ≤ energy ∧
        energy ≤ (a q + 32 * scale ^ 2 * x q ^ 2) * (d 2 + d 3) +
          32 * scale ^ 2 * x q ^ 2 * (d 0 + d 1) :=
    smoothDensity_trace_estimate tensor hs hp poincareTubeFrame hscale hsmall (W q) hb
  rw [he] at ht
  have hdiag (i : Fin 4) : d i = normalTubeDirectionalEnergy hf i q := smoothDensity_frame_diag tensor i
  have hperp : d 2 + d 3 = normalTubePerpEnergy hf q := congrArg₂ (· + ·) (hdiag 2) (hdiag 3)
  have hparallel : d 0 + d 1 = normalTubeParallelEnergy hf q := congrArg₂ (· + ·) (hdiag 0) (hdiag 1)
  have hhalf : x q ^ 2 / 2 = (1 / 2) / (smoothDensity_ellAt D q) ^ 2 := by
    simp only [x, inv_pow, div_eq_mul_inv, one_mul, mul_comm]
  have hconstant : 32 * scale ^ 2 * x q ^ 2 = constant / (smoothDensity_ellAt D q) ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]
  rw [hperp, hparallel, hhalf, hconstant] at ht
  exact ht