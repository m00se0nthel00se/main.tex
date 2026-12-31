-- lemma_prose_609c1e573e: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_609c1e573e_05f1df4f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped Manifold ENNReal Topology BigOperators

section KSHelpers
open scoped ContDiff

/-- A choice of mutually analytically compatible preferred charts on a surface. -/
structure KSChartChoice (Mt : Type*) [TopologicalSpace Mt] where
  chart : Mt → OpenPartialHomeomorph Mt ℂ
  mem_source : ∀ x, x ∈ (chart x).source
  compatible : ∀ x y, (chart x).symm ≫ₕ chart y ∈ contDiffGroupoid ω 𝓘(ℝ, ℂ)

/-- The same space with the chosen preferred charts. -/
def KSRecharted {Mt : Type*} [TopologicalSpace Mt] (_c : KSChartChoice Mt) : Type _ := Mt

section KSRechartedBasic

variable {Mt : Type*} [TopologicalSpace Mt] (c : KSChartChoice Mt)

instance KSRecharted.instTopologicalSpace : TopologicalSpace (KSRecharted c) := ‹TopologicalSpace Mt›

instance KSRecharted.instChartedSpace : ChartedSpace ℂ (KSRecharted c) where
  atlas := Set.range c.chart
  chartAt := c.chart
  mem_chart_source := c.mem_source
  chart_mem_atlas x := Set.mem_range_self x

instance KSRecharted.instIsManifoldOmega : IsManifold 𝓘(ℝ, ℂ) ω (KSRecharted c) where
  compatible := by
    rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
    exact c.compatible x y

instance KSRecharted.instIsManifoldInfty : IsManifold 𝓘(ℝ, ℂ) ∞ (KSRecharted c) := IsManifold.of_le (n := ω) le_top
instance KSRecharted.instIsManifoldOne : IsManifold 𝓘(ℝ, ℂ) 1 (KSRecharted c) := IsManifold.of_le (n := ω) le_top

instance KSRecharted.instT2Space [T2Space Mt] : T2Space (KSRecharted c) := ‹T2Space Mt›
instance KSRecharted.instT3Space [T3Space Mt] : T3Space (KSRecharted c) := ‹T3Space Mt›
instance KSRecharted.instSigmaCompactSpace [SigmaCompactSpace Mt] : SigmaCompactSpace (KSRecharted c) := ‹SigmaCompactSpace Mt›
instance KSRecharted.instSecondCountableTopology [SecondCountableTopology Mt] :
    SecondCountableTopology (KSRecharted c) :=
  ‹SecondCountableTopology Mt›

/-- An auxiliary continuous Riemannian metric on the recharted surface. -/
def KSRecharted.metric [T2Space Mt] [SigmaCompactSpace Mt] :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) (0 : ℕ∞) ℂ
      (fun x : KSRecharted c => TangentSpace 𝓘(ℝ, ℂ) x) :=
  Classical.choice nonempty_contMDiffRiemannianMetric

instance KSRecharted.instRiemannianBundle [T2Space Mt] [SigmaCompactSpace Mt] :
    RiemannianBundle (fun x : KSRecharted c => TangentSpace 𝓘(ℝ, ℂ) x) :=
  ⟨(KSRecharted.metric c).toContinuousRiemannianMetric.toRiemannianMetric⟩

instance KSRecharted.instIsContinuousRiemannianBundle [T2Space Mt] [SigmaCompactSpace Mt] :
    IsContinuousRiemannianBundle ℂ (fun x : KSRecharted c => TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContinuousRiemannianBundle (KSRecharted.metric c).toContinuousRiemannianMetric

instance KSRecharted.instEMetricSpace [T3Space Mt] [SigmaCompactSpace Mt] :
    EMetricSpace (KSRecharted c) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) (KSRecharted c)

instance KSRecharted.instIsRiemannianManifold [T3Space Mt] [SigmaCompactSpace Mt] :
    IsRiemannianManifold 𝓘(ℝ, ℂ) (KSRecharted c) := ⟨fun _ _ => rfl⟩

/-- The identity map to the original surface. -/
def KSRecharted.toBase : KSRecharted c → Mt := fun x => x

/-- The identity map from the original surface. -/
def KSRecharted.ofBase : Mt → KSRecharted c := fun x => x

instance KSRecharted.instMeasurableSpace : MeasurableSpace (KSRecharted c) := borel _
instance KSRecharted.instBorelSpace : BorelSpace (KSRecharted c) := ⟨rfl⟩


/-- Transfer of the pull-back tensor to the recharted surface. -/
theorem KSRecharted.form_transfer {Mt : Type*} [EMetricSpace Mt] [ChartedSpace ℂ Mt]
    [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
    [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt] [SigmaCompactSpace Mt]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (c : KSChartChoice Mt)
    (φ : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (KSRecharted c) Mt ⊤)
    {V : Set Mt} {f : Mt → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) V f) :
    ∃ hcomp : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (φ ⁻¹' V) (f ∘ φ),
      ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, ℂ) (KSRecharted c)).restrict (φ ⁻¹' V),
        ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
          (ksPullbackTensor 𝓘(ℝ, ℂ) hcomp).form x v w =
            (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form (φ x)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x w) :=
  ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) hf φ

end KSRechartedBasic

/-- The branch `z ↦ -log (z / z₀) - log z₀` of `-log` near `z₀ ≠ 0`. -/
def ksLogBranch (z₀ : ℂ) (h : z₀ ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  ((Homeomorph.mulLeft₀ z₀⁻¹ (inv_ne_zero h)).toOpenPartialHomeomorph ≫ₕ
    Complex.expOpenPartialHomeomorph.symm) ≫ₕ
    ((Homeomorph.neg ℂ).trans (Homeomorph.addRight (-Complex.log z₀))).toOpenPartialHomeomorph

theorem ksLogBranch_source (z₀ : ℂ) (h : z₀ ≠ 0) :
    (ksLogBranch z₀ h).source = {z | z₀⁻¹ * z ∈ Complex.slitPlane} := by
  ext z
  simp [ksLogBranch, Complex.expOpenPartialHomeomorph]

theorem ksLogBranch_apply (z₀ : ℂ) (h : z₀ ≠ 0) (z : ℂ) :
    ksLogBranch z₀ h z = -Complex.log (z₀⁻¹ * z) - Complex.log z₀ := by
  simp [ksLogBranch, Complex.expOpenPartialHomeomorph, sub_eq_add_neg]

theorem ksLogBranch_symm_apply (z₀ : ℂ) (h : z₀ ≠ 0) (ξ : ℂ) :
    (ksLogBranch z₀ h).symm ξ = Complex.exp (-ξ) := by
  simp [ksLogBranch, Complex.expOpenPartialHomeomorph]
  have h1 : (Homeomorph.addRight (-Complex.log z₀)).symm ξ = ξ + Complex.log z₀ := by
    simp [Homeomorph.addRight]
  rw [h1, neg_add, Complex.exp_add, Complex.exp_neg (Complex.log z₀), Complex.exp_log h]
  field_simp

theorem ksLogBranch_mem_source (z₀ : ℂ) (h : z₀ ≠ 0) : z₀ ∈ (ksLogBranch z₀ h).source := by
  rw [ksLogBranch_source]
  simp [inv_mul_cancel₀ h]

theorem ksLogBranch_exp (z₀ : ℂ) (h : z₀ ≠ 0) {z : ℂ} (hz : z ∈ (ksLogBranch z₀ h).source) :
    Complex.exp (-(ksLogBranch z₀ h z)) = z := by
  rw [← ksLogBranch_symm_apply z₀ h]
  exact (ksLogBranch z₀ h).left_inv hz

theorem ksLogBranch_differentiableOn (z₀ : ℂ) (h : z₀ ≠ 0) :
    DifferentiableOn ℂ (ksLogBranch z₀ h) (ksLogBranch z₀ h).source := by
  intro z hz
  rw [ksLogBranch_source] at hz
  have : DifferentiableAt ℂ (fun z => -Complex.log (z₀⁻¹ * z) - Complex.log z₀) z :=
    (((differentiableAt_id.const_mul z₀⁻¹).clog hz).neg).sub_const _
  exact (this.congr_of_eventuallyEq
    (Eventually.of_forall fun w => ksLogBranch_apply z₀ h w)).differentiableWithinAt

theorem ksLogBranch_symm_differentiable (z₀ : ℂ) (h : z₀ ≠ 0) :
    Differentiable ℂ (ksLogBranch z₀ h).symm := by
  have : ((ksLogBranch z₀ h).symm : ℂ → ℂ) = fun ξ => Complex.exp (-ξ) :=
    funext (ksLogBranch_symm_apply z₀ h)
  rw [this]
  fun_prop

/-- Total version of `ksLogBranch` (the identity at `z₀ = 0`). -/
def ksLogBranch' (z₀ : ℂ) : OpenPartialHomeomorph ℂ ℂ := by
  classical
  exact if h : z₀ ≠ 0 then ksLogBranch z₀ h else OpenPartialHomeomorph.refl ℂ

theorem ksLogBranch'_eq (z₀ : ℂ) (h : z₀ ≠ 0) : ksLogBranch' z₀ = ksLogBranch z₀ h := by
  simp [ksLogBranch', h]

section Bihol
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- A chart of a Riemann surface that is holomorphic with holomorphic inverse. -/
def IsKSBiholChart (κ : OpenPartialHomeomorph M ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ κ.source ∧
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ.symm κ.target

theorem isKSBiholChart_chartAt [IsManifold 𝓘(ℂ, ℂ) 1 M] (y : M) :
    IsKSBiholChart (chartAt ℂ y) :=
  ⟨mdifferentiableOn_atlas (chart_mem_atlas ℂ y), mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ y)⟩

theorem IsKSBiholChart.trans_logBranch {κ : OpenPartialHomeomorph M ℂ} (hκ : IsKSBiholChart κ)
    (z₀ : ℂ) (h : z₀ ≠ 0) : IsKSBiholChart (κ ≫ₕ ksLogBranch z₀ h) := by
  constructor
  · have h1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (ksLogBranch z₀ h) (ksLogBranch z₀ h).source :=
      (ksLogBranch_differentiableOn z₀ h).mdifferentiableOn
    exact h1.comp (hκ.1.mono Set.inter_subset_left) (fun x hx => hx.2)
  · have h1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (ksLogBranch z₀ h).symm (ksLogBranch z₀ h).target :=
      (ksLogBranch_symm_differentiable z₀ h).differentiableOn.mdifferentiableOn
    exact hκ.2.comp (h1.mono Set.inter_subset_left) (fun x hx => hx.2)

/-- Transition maps between biholomorphic charts are real analytic. -/
theorem IsKSBiholChart.contDiffOn_transition {κ₁ κ₂ : OpenPartialHomeomorph M ℂ}
    (h₁ : IsKSBiholChart κ₁) (h₂ : IsKSBiholChart κ₂) :
    ContDiffOn ℝ ω (κ₂ ∘ κ₁.symm) (κ₁.symm ≫ₕ κ₂).source := by
  have hmd : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (κ₂ ∘ κ₁.symm) (κ₁.symm ≫ₕ κ₂).source :=
    h₂.1.comp (h₁.2.mono Set.inter_subset_left) (fun x hx => hx.2)
  have hd : DifferentiableOn ℂ (κ₂ ∘ κ₁.symm) (κ₁.symm ≫ₕ κ₂).source :=
    mdifferentiableOn_iff_differentiableOn.mp hmd
  exact (hd.contDiffOn (κ₁.symm ≫ₕ κ₂).open_source).restrict_scalars ℝ

end Bihol

section ChartChoice
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}

/-- The branch of `-log z_j` normalised at `y`. -/
def PuncturedRiemannSurface.logChart (S : PuncturedRiemannSurface M n) (j : Fin n) (y : M) :
    OpenPartialHomeomorph M ℂ :=
  S.coordinate j ≫ₕ ksLogBranch' (S.coordinate j y)

/-- A holomorphic chart of `M` at `y`: a branch of `-log` of the puncture coordinate inside a
punctured coordinate disk, the preferred chart elsewhere. -/
def PuncturedRiemannSurface.adaptedChart (S : PuncturedRiemannSurface M n) (y : M) :
    OpenPartialHomeomorph M ℂ := by
  classical
  exact if h : ∃ j, y ∈ (S.coordinate j).source ∧ S.coordinate j y ≠ 0 then
    S.logChart h.choose y else chartAt ℂ y

theorem PuncturedRiemannSurface.adaptedChart_eq (S : PuncturedRiemannSurface M n) {y : M}
    {j : Fin n} (hy : y ∈ (S.coordinate j).source) (hy0 : S.coordinate j y ≠ 0) :
    S.adaptedChart y = S.logChart j y := by
  classical
  have h : ∃ j, y ∈ (S.coordinate j).source ∧ S.coordinate j y ≠ 0 := ⟨j, hy, hy0⟩
  have hj : h.choose = j := by
    by_contra hne
    exact Set.disjoint_left.mp (S.disjoint_sources hne) h.choose_spec.1 hy
  unfold PuncturedRiemannSurface.adaptedChart
  rw [dif_pos h, hj]

theorem PuncturedRiemannSurface.mem_adaptedChart_source (S : PuncturedRiemannSurface M n) (y : M) :
    y ∈ (S.adaptedChart y).source := by
  classical
  by_cases h : ∃ j, y ∈ (S.coordinate j).source ∧ S.coordinate j y ≠ 0
  · obtain ⟨j, hy, hy0⟩ := h
    rw [S.adaptedChart_eq hy hy0, PuncturedRiemannSurface.logChart, ksLogBranch'_eq _ hy0,
      OpenPartialHomeomorph.trans_source]
    exact ⟨hy, ksLogBranch_mem_source _ hy0⟩
  · unfold PuncturedRiemannSurface.adaptedChart
    rw [dif_neg h]
    exact mem_chart_source ℂ y

theorem PuncturedRiemannSurface.isKSBiholChart_adaptedChart (S : PuncturedRiemannSurface M n)
    (y : M) : IsKSBiholChart (S.adaptedChart y) := by
  classical
  have : IsManifold 𝓘(ℂ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
  by_cases h : ∃ j, y ∈ (S.coordinate j).source ∧ S.coordinate j y ≠ 0
  · obtain ⟨j, hy, hy0⟩ := h
    rw [S.adaptedChart_eq hy hy0, PuncturedRiemannSurface.logChart, ksLogBranch'_eq _ hy0]
    exact IsKSBiholChart.trans_logBranch ⟨S.holomorphic j, S.inverse_holomorphic j⟩ _ hy0
  · unfold PuncturedRiemannSurface.adaptedChart
    rw [dif_neg h]
    exact isKSBiholChart_chartAt y

/-- Inside the `j`-th punctured coordinate disk the adapted chart is a branch of `-log z_j`. -/
theorem PuncturedRiemannSurface.adaptedChart_log (S : PuncturedRiemannSurface M n) {y : M}
    {j : Fin n} (hy : y ∈ (S.coordinate j).source) (hy0 : S.coordinate j y ≠ 0) {m : M}
    (hm : m ∈ (S.adaptedChart y).source) :
    m ∈ (S.coordinate j).source ∧ Complex.exp (-(S.adaptedChart y m)) = S.coordinate j m := by
  rw [S.adaptedChart_eq hy hy0, PuncturedRiemannSurface.logChart, ksLogBranch'_eq _ hy0] at hm ⊢
  rw [OpenPartialHomeomorph.trans_source] at hm
  rw [OpenPartialHomeomorph.coe_trans]
  exact ⟨hm.1, ksLogBranch_exp _ hy0 hm.2⟩

end ChartChoice

section CoverCharts
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt]

/-- A local biholomorphism realising the projection near `x`. -/
def PuncturedSurfaceCover.localDiffeo (U : PuncturedSurfaceCover A Mt) (x : Mt) :
    PartialDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Mt M ⊤ :=
  (U.projection_localBiholomorph x).choose

theorem PuncturedSurfaceCover.mem_localDiffeo_source (U : PuncturedSurfaceCover A Mt) (x : Mt) :
    x ∈ (U.localDiffeo x).source :=
  (U.projection_localBiholomorph x).choose_spec.1

theorem PuncturedSurfaceCover.localDiffeo_eq (U : PuncturedSurfaceCover A Mt) (x : Mt) {y : Mt}
    (hy : y ∈ (U.localDiffeo x).source) : U.localDiffeo x y = (U.projection y : M) :=
  ((U.projection_localBiholomorph x).choose_spec.2 hy).symm

/-- The preferred chart at `x` of the recharted cover. -/
def PuncturedSurfaceCover.adaptedChart (U : PuncturedSurfaceCover A Mt) (x : Mt) :
    OpenPartialHomeomorph Mt ℂ :=
  (U.localDiffeo x).toOpenPartialHomeomorph ≫ₕ A.surface.adaptedChart (U.projection x : M)

theorem PuncturedSurfaceCover.mem_adaptedChart_source (U : PuncturedSurfaceCover A Mt) (x : Mt) :
    x ∈ (U.adaptedChart x).source := by
  rw [PuncturedSurfaceCover.adaptedChart, OpenPartialHomeomorph.trans_source]
  refine ⟨U.mem_localDiffeo_source x, ?_⟩
  have h : (U.localDiffeo x).toOpenPartialHomeomorph x = (U.projection x : M) :=
    U.localDiffeo_eq x (U.mem_localDiffeo_source x)
  rw [Set.mem_preimage, h]
  exact A.surface.mem_adaptedChart_source _

theorem PuncturedSurfaceCover.contDiffOn_adaptedChart_transition (U : PuncturedSurfaceCover A Mt)
    (x y : Mt) :
    ContDiffOn ℝ ω ((U.adaptedChart x).symm ≫ₕ U.adaptedChart y)
      ((U.adaptedChart x).symm ≫ₕ U.adaptedChart y).source := by
  set κx := A.surface.adaptedChart (U.projection x : M) with hκx
  set κy := A.surface.adaptedChart (U.projection y : M) with hκy
  set Φx := (U.localDiffeo x).toOpenPartialHomeomorph with hΦx
  set Φy := (U.localDiffeo y).toOpenPartialHomeomorph with hΦy
  have hkey : ∀ ξ ∈ ((U.adaptedChart x).symm ≫ₕ U.adaptedChart y).source,
      ξ ∈ (κx.symm ≫ₕ κy).source ∧
        ((U.adaptedChart x).symm ≫ₕ U.adaptedChart y) ξ = (κy ∘ κx.symm) ξ := by
    intro ξ hξ
    have h1 : ξ ∈ (U.adaptedChart x).target := hξ.1
    have h2 : (U.adaptedChart x).symm ξ ∈ (U.adaptedChart y).source := hξ.2
    have h1' : ξ ∈ κx.target ∧ κx.symm ξ ∈ Φx.target := by
      have := h1
      simp only [PuncturedSurfaceCover.adaptedChart, OpenPartialHomeomorph.trans_target] at this
      exact ⟨this.1, this.2⟩
    have hsymm : (U.adaptedChart x).symm ξ = Φx.symm (κx.symm ξ) := rfl
    set m := κx.symm ξ with hm
    set x' := Φx.symm m with hx'
    have hx'x : x' ∈ Φx.source := Φx.map_target h1'.2
    have hΦxx' : Φx x' = m := Φx.right_inv h1'.2
    have hq : (U.projection x' : M) = m := by
      rw [← hΦxx']
      exact (U.localDiffeo_eq x hx'x).symm
    have h2' : x' ∈ Φy.source ∧ Φy x' ∈ κy.source := by
      rw [hsymm] at h2
      exact ⟨h2.1, h2.2⟩
    have hΦyx' : Φy x' = m := by
      rw [← hq]
      exact U.localDiffeo_eq y h2'.1
    refine ⟨⟨h1'.1, ?_⟩, ?_⟩
    · change m ∈ κy.source
      rw [← hΦyx']
      exact h2'.2
    · change κy (Φy (Φx.symm (κx.symm ξ))) = κy (κx.symm ξ)
      rw [← hm, ← hx', hΦyx']
  refine ((A.surface.isKSBiholChart_adaptedChart _).contDiffOn_transition
    (A.surface.isKSBiholChart_adaptedChart _)).mono (fun ξ hξ => (hkey ξ hξ).1) |>.congr ?_
  intro ξ hξ
  exact (hkey ξ hξ).2

/-- The chart choice of the recharted cover. -/
def PuncturedSurfaceCover.chartChoice (U : PuncturedSurfaceCover A Mt) : KSChartChoice Mt where
  chart := U.adaptedChart
  mem_source := U.mem_adaptedChart_source
  compatible x y := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using U.contDiffOn_adaptedChart_transition x y
    · have h := U.contDiffOn_adaptedChart_transition y x
      have hs : ((U.adaptedChart x).symm ≫ₕ U.adaptedChart y).symm =
          (U.adaptedChart y).symm ≫ₕ U.adaptedChart x := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      have ht : ((U.adaptedChart x).symm ≫ₕ U.adaptedChart y).target =
          ((U.adaptedChart y).symm ≫ₕ U.adaptedChart x).source := by
        rw [← hs]; rfl
      simpa [contDiffPregroupoid, hs, ht] using h

end CoverCharts

section CoverDiffeo
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt]

theorem PuncturedSurfaceCover.contMDiff_toBase (U : PuncturedSurfaceCover A Mt) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (KSRecharted.toBase U.chartChoice) := by
  intro x'
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  set x : Mt := KSRecharted.toBase U.chartChoice x' with hx
  set Φ := U.localDiffeo x with hΦ
  set m : M := (U.projection x : M) with hm
  set κ := A.surface.adaptedChart m with hκ
  have hxs : x ∈ Φ.source := U.mem_localDiffeo_source x
  have hΦx : Φ x = m := U.localDiffeo_eq x hxs
  have hmt : m ∈ Φ.target := hΦx ▸ Φ.map_source hxs
  have hsymm : Φ.symm m = x := by rw [← hΦx]; exact Φ.left_inv hxs
  -- the inverse of the projection read in the preferred charts
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ Φ.symm m :=
    (Φ.contMDiffOn_invFun m hmt).contMDiffAt (Φ.open_target.mem_nhds hmt)
  rw [contMDiffAt_iff] at h1
  have h1' : ContDiffAt ℝ ω ((chartAt ℂ x) ∘ Φ.symm ∘ (chartAt ℂ m).symm) (chartAt ℂ m m) := by
    have := h1.2
    rw [hsymm] at this
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
      Set.range_id, contDiffWithinAt_univ, OpenPartialHomeomorph.coe_coe_symm] at this
    exact this.restrict_scalars ℝ
  have hmκ : m ∈ κ.source := A.surface.mem_adaptedChart_source m
  have hκm : κ m ∈ (κ.symm ≫ₕ chartAt ℂ m).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨κ.map_source hmκ, ?_⟩
    rw [Set.mem_preimage, κ.left_inv hmκ]
    exact mem_chart_source ℂ m
  have h2 : ContDiffAt ℝ ω ((chartAt ℂ m) ∘ κ.symm) (κ m) := by
    have : IsManifold 𝓘(ℂ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
    exact ((A.surface.isKSBiholChart_adaptedChart m).contDiffOn_transition
      (isKSBiholChart_chartAt m)).contDiffAt ((κ.symm ≫ₕ chartAt ℂ m).open_source.mem_nhds hκm)
  have h3 : ContDiffAt ℝ ω (((chartAt ℂ x) ∘ Φ.symm ∘ (chartAt ℂ m).symm) ∘ ((chartAt ℂ m) ∘ κ.symm))
      (κ m) := by
    refine ContDiffAt.comp (κ m) ?_ h2
    simpa [κ.left_inv hmκ] using h1'
  have hpt : (extChartAt 𝓘(ℝ, ℂ) x') x' = κ m := by
    change κ (Φ x) = κ m
    rw [hΦx]
  rw [hpt]
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  refine h3.congr_of_eventuallyEq ?_
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_coe_symm]
  filter_upwards [(κ.symm ≫ₕ chartAt ℂ m).open_source.mem_nhds hκm] with ξ hξ
  rw [OpenPartialHomeomorph.trans_source] at hξ
  simp only [Function.comp_apply]
  have e1 : (chartAt ℂ x').symm ξ = Φ.symm (κ.symm ξ) := rfl
  rw [(chartAt ℂ m).left_inv hξ.2]
  exact congrArg (⇑(chartAt ℂ x)) e1

theorem PuncturedSurfaceCover.contMDiff_ofBase (U : PuncturedSurfaceCover A Mt) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (KSRecharted.ofBase U.chartChoice) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  set Φ := U.localDiffeo x with hΦ
  set m : M := (U.projection x : M) with hm
  set κ := A.surface.adaptedChart m with hκ
  have hxs : x ∈ Φ.source := U.mem_localDiffeo_source x
  have hΦx : Φ x = m := U.localDiffeo_eq x hxs
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ Φ x :=
    (Φ.contMDiffOn_toFun x hxs).contMDiffAt (Φ.open_source.mem_nhds hxs)
  have hcont : ContinuousAt (Φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    refine ContinuousAt.comp ?_ ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x))
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact h1.continuousAt
  rw [contMDiffAt_iff] at h1
  have h1' : ContDiffAt ℝ ω ((chartAt ℂ m) ∘ Φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    have := h1.2
    rw [hΦx] at this
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe,
      Set.range_id, contDiffWithinAt_univ, OpenPartialHomeomorph.coe_coe_symm] at this
    exact this.restrict_scalars ℝ
  have hmκ : m ∈ κ.source := A.surface.mem_adaptedChart_source m
  have hc0 : chartAt ℂ m m ∈ ((chartAt ℂ m).symm ≫ₕ κ).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_chart_target ℂ m, ?_⟩
    rw [Set.mem_preimage, (chartAt ℂ m).left_inv (mem_chart_source ℂ m)]
    exact hmκ
  have h2 : ContDiffAt ℝ ω (κ ∘ (chartAt ℂ m).symm) (chartAt ℂ m m) := by
    have : IsManifold 𝓘(ℂ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
    exact ((isKSBiholChart_chartAt m).contDiffOn_transition
      (A.surface.isKSBiholChart_adaptedChart m)).contDiffAt
        (((chartAt ℂ m).symm ≫ₕ κ).open_source.mem_nhds hc0)
  have h3 : ContDiffAt ℝ ω ((κ ∘ (chartAt ℂ m).symm) ∘ ((chartAt ℂ m) ∘ Φ ∘ (chartAt ℂ x).symm))
      (chartAt ℂ x x) := by
    refine ContDiffAt.comp (chartAt ℂ x x) ?_ h1'
    simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), hΦx] using h2
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  have hpt : (extChartAt 𝓘(ℝ, ℂ) x) x = chartAt ℂ x x := rfl
  rw [hpt]
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ η in 𝓝 (chartAt ℂ x x), (Φ ∘ (chartAt ℂ x).symm) η ∈ (chartAt ℂ m).source := by
    refine hcont.preimage_mem_nhds ((chartAt ℂ m).open_source.mem_nhds ?_)
    rw [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), hΦx]
    exact mem_chart_source ℂ m
  filter_upwards [hev] with η hη
  simp only [Function.comp_apply] at hη ⊢
  rw [(chartAt ℂ m).left_inv hη]
  rfl

/-- The identity as a diffeomorphism from the recharted cover. -/
def PuncturedSurfaceCover.rechartDiffeo (U : PuncturedSurfaceCover A Mt) :
    Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (KSRecharted U.chartChoice) Mt ⊤ where
  toFun := KSRecharted.toBase U.chartChoice
  invFun := KSRecharted.ofBase U.chartChoice
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := U.contMDiff_toBase
  contMDiff_invFun := U.contMDiff_ofBase

end CoverDiffeo

section ChartTile
variable {N : Type*} [EMetricSpace N] [ChartedSpace ℂ N] [IsManifold (𝓘(ℝ, ℂ)) 1 N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun x : N => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : N => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) N]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

theorem ksChartSymm_jacobian_pos (a : N) {ξ : ℂ} (hξ : ξ ∈ (chartAt ℂ a).target) :
    0 < riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI (chartAt ℂ a).symm ξ := by
  rw [riemannianJacobian_eq_sqrt_det_gram]
  refine Real.sqrt_pos.mpr (Matrix.PosDef.det_pos ?_)
  refine Matrix.posDef_gram_of_linearIndependent ?_
  have hbij := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) a).symm.mfderiv_bijective
    (x := ξ) (by simpa using hξ)
  exact Complex.basisOneI.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hbij.1)

theorem ksChartSymm_jacobian_lower_bound (a : N) {B : Set ℂ} (hB : IsCompact B)
    (hBt : B ⊆ (chartAt ℂ a).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ B,
      δ ≤ riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI (chartAt ℂ a).symm ξ := by
  have hc : ContinuousOn
      (riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI (chartAt ℂ a).symm) B :=
    (continuousOn_riemannianJacobian Complex.basisOneI
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := 1) (x := a))
      (chartAt ℂ a).open_target).mono hBt
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨ξ₀, hξ₀, hmin⟩ := hB.exists_isMinOn hne hc
    exact ⟨_, ksChartSymm_jacobian_pos a (hBt hξ₀), fun ξ hξ => hmin hξ⟩

/-- The directional energy in the chart direction `I`, read in the chart at `a`. -/
def ksChartAngularEnergy {g : N → Z} (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) Set.univ g) (a : N)
    (ξ : ℂ) : ℝ :=
  (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form ((chartAt ℂ a).symm ξ)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a).symm ξ Complex.I)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a).symm ξ Complex.I)

/-- `L¹` convergence of the angular difference quotients on a compact tile of a chart,
with respect to Lebesgue measure in the chart. -/
theorem ksChart_angular_limit {g : N → Z} (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) Set.univ g)
    (a : N) {B : Set ℂ} (hB : IsCompact B) (hBt : B ⊆ (chartAt ℂ a).target) :
    Tendsto (fun t : ℝ => ∫⁻ ξ in B, ENNReal.ofReal
      |dist (g ((chartAt ℂ a).symm (ξ + t • Complex.I))) (g ((chartAt ℂ a).symm ξ)) ^ 2 / t ^ 2 -
        ksChartAngularEnergy hN a ξ|) (𝓝[>] 0) (𝓝 0) := by
  set e := chartAt ℂ a with he
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have hK : IsCompact (e.symm '' B) := hB.image_of_continuousOn (e.continuousOn_symm.mono hBt)
  have hKsub : e.symm '' B ⊆ Set.univ ∩ ((extChartAt 𝓘(ℝ, ℂ) a).source ∩
      (extChartAt 𝓘(ℝ, ℂ) a) ⁻¹' interior (extChartAt 𝓘(ℝ, ℂ) a).target) := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξt := hBt hξ
    refine ⟨trivial, ?_, ?_⟩
    · simpa using e.map_target hξt
    · simp only [Set.mem_preimage, extChartAt, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
        OpenPartialHomeomorph.toFun_eq_coe]
      rw [e.right_inv hξt, IsOpen.interior_eq (chartAt ℂ a).open_target]
      exact hξt
  have dl := (ksPullbackTensor 𝓘(ℝ, ℂ) hN).directional_limit a Complex.I (e.symm '' B) hK hKsub
  obtain ⟨δ, hδ, hδB⟩ := ksChartSymm_jacobian_lower_bound a hB hBt
  have hinj : Set.InjOn e.symm B := e.symm.injOn.mono (by simpa using hBt)
  have hmd : ∀ ξ ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ξ := fun ξ hξ =>
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) (hBt hξ)
  have hvol : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hbound : ∀ t : ℝ, (∫⁻ ξ in B, ENNReal.ofReal
      |dist (g (e.symm (ξ + t • Complex.I))) (g (e.symm ξ)) ^ 2 / t ^ 2 -
        ksChartAngularEnergy hN a ξ|) ≤ (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ x in e.symm '' B,
        (let e' := extChartAt 𝓘(ℝ, ℂ) a
         let V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e'.symm (e' x) Complex.I
         ENNReal.ofReal |dist (g (e'.symm (e' x + t • Complex.I))) (g x) ^ 2 / t ^ 2 -
            (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form x V V|) ∂riemannianVolume 𝓘(ℝ, ℂ) N := by
    intro t
    rw [Module.Basis.setLIntegral_riemannianVolume_image_of_injOn Complex.basisOneI
      (by simp) hBm hinj hmd, hvol]
    have hδ0 : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    refine (lintegral_const_mul_le _ _).trans ?_
    refine setLIntegral_mono' hBm fun ξ hξ => ?_
    have hξt := hBt hξ
    have hex : (extChartAt 𝓘(ℝ, ℂ) a) (e.symm ξ) = ξ := by
      simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe]
      exact e.right_inv hξt
    simp only [hex]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hδB ξ hξ)) (le_of_eq ?_)
    have key : ∀ η : ℂ, η = ξ →
        (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form (e.symm ξ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a).symm η Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a).symm η Complex.I) =
        ksChartAngularEnergy hN a ξ := by
      rintro η rfl
      rfl
    rw [key _ hex]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbound
  have := ENNReal.Tendsto.const_mul dl (Or.inr (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))))
  simpa using this

/-- Almost everywhere statements pull back along an injective differentiable parametrisation
whose Riemannian Jacobian is bounded below. -/
theorem ks_ae_pullback_of_jacobian {ψ : ℂ → N} {B : Set ℂ}
    (hBm : MeasurableSet B)
    (hinj : Set.InjOn ψ B) (hmd : ∀ ξ ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ξ)
    {δ : ℝ} (hδ : 0 < δ)
    (hδB : ∀ ξ ∈ B, δ ≤ riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI ψ ξ)
    {P : N → Prop} (hP : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) N, P x) :
    ∀ᵐ ξ ∂(volume : Measure ℂ).restrict B, P (ψ ξ) := by
  rw [ae_iff] at hP
  obtain ⟨Z', hZsub, hZm, hZ0⟩ := exists_measurable_superset_of_null hP
  set S := B ∩ ψ ⁻¹' Z' with hS
  have hSm : MeasurableSet S := by
    have hc : ContinuousOn ψ B := fun ξ hξ => (hmd ξ hξ).continuousAt.continuousWithinAt
    have hm : Measurable (B.restrict ψ) := (continuousOn_iff_continuous_restrict.mp hc).measurable
    have h3 := (MeasurableEmbedding.subtype_coe hBm).measurableSet_image.mpr (hm hZm)
    convert h3 using 1
    ext ξ
    simp [S, Set.restrict, and_comm]
  have hvol : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hcov := Module.Basis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓘(ℝ, ℂ))
    Complex.basisOneI (by simp) hSm (hinj.mono Set.inter_subset_left)
    (fun ξ hξ => hmd ξ hξ.1) (fun _ => (1 : ℝ≥0∞))
  have hL : ∫⁻ _ in ψ '' S, (1 : ℝ≥0∞) ∂riemannianVolume 𝓘(ℝ, ℂ) N = 0 := by
    rw [setLIntegral_one]
    refine measure_mono_null ?_ hZ0
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hξ.2
  rw [hL, hvol] at hcov
  have hS0 : (volume : Measure ℂ) S = 0 := by
    have h1 : ENNReal.ofReal δ * volume S ≤ ∫⁻ ξ in S,
        ENNReal.ofReal (riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI ψ ξ) * 1 := by
      calc ENNReal.ofReal δ * volume S = ∫⁻ _ in S, ENNReal.ofReal δ := by
            rw [setLIntegral_const]
        _ ≤ _ := setLIntegral_mono' hSm (fun ξ hξ => by
            simpa using ENNReal.ofReal_le_ofReal (hδB ξ hξ.1))
    rw [← hcov] at h1
    have h2 : ENNReal.ofReal δ * volume S = 0 := le_antisymm h1 bot_le
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    · exact h
  rw [ae_restrict_iff' hBm, ae_iff]
  refine measure_mono_null ?_ hS0
  intro ξ hξ
  simp only [Set.mem_setOf_eq, Classical.not_imp] at hξ
  exact ⟨hξ.1, hZsub hξ.2⟩

end ChartTile

section ConformalAlgebra
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem ksConformal_inner {D : ℂ →ₗ[ℝ] W} {lam : ℝ}
    (hD : ∀ u : ℂ, inner ℝ (D u) (D u) = lam * ‖u‖ ^ 2) (u v : ℂ) :
    inner ℝ (D u) (D v) = lam * inner ℝ u v := by
  have h1 := hD (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hD u, hD v,
    real_inner_comm (D u) (D v), norm_add_sq_real] at h1
  linarith

theorem ksConformal_sqrt_det_gram {D : ℂ →ₗ[ℝ] W} {lam : ℝ} (hlam : 0 < lam)
    (hD : ∀ u : ℂ, inner ℝ (D u) (D u) = lam * ‖u‖ ^ 2) :
    Real.sqrt (Matrix.gram ℝ (fun i => D (Complex.basisOneI i))).det = lam := by
  have hg : Matrix.gram ℝ (fun i => D (Complex.basisOneI i)) = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.gram_apply, ksConformal_inner hD]
    fin_cases i <;> fin_cases j <;> simp [Complex.basisOneI, Matrix.one_apply, Complex.inner]
  rw [hg, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, Real.sqrt_sq hlam.le]

theorem ksConformal_trace_ge [FiniteDimensional ℝ W] (hfin : Module.finrank ℝ W = 2) {D : ℂ →ₗ[ℝ] W} {lam : ℝ}
    (hlam : 0 < lam) (hD : ∀ u : ℂ, inner ℝ (D u) (D u) = lam * ‖u‖ ^ 2)
    (B : LinearMap.BilinForm ℝ W) (hB : ∀ v, 0 ≤ B v v) :
    B (D Complex.I) (D Complex.I) ≤ lam * bilinFormTrace B := by
  set s := (Real.sqrt lam)⁻¹ with hs
  have hs2 : s * s * lam = 1 := by
    rw [hs, ← mul_inv, Real.mul_self_sqrt hlam.le, inv_mul_cancel₀ hlam.ne']
  have hv : Orthonormal ℝ (fun i : Fin 2 => s • D (Complex.basisOneI i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, ksConformal_inner hD]
    fin_cases i <;> fin_cases j <;>
      simp [Complex.basisOneI, Complex.inner] <;> linarith
  have hb0 : (⇑(basisOfOrthonormalOfCardEqFinrank hv (by simp [hfin])) : Fin 2 → W) =
      fun i => s • D (Complex.basisOneI i) := coe_basisOfOrthonormalOfCardEqFinrank hv _
  let b : OrthonormalBasis (Fin 2) ℝ W := OrthonormalBasis.mk hv (by
    rw [← hb0]
    exact (basisOfOrthonormalOfCardEqFinrank hv (by simp [hfin])).span_eq.ge)
  have hb : ∀ i, b i = s • D (Complex.basisOneI i) := fun i => by
    simp [b]
  rw [bilinFormTrace_eq_sum B b, Fin.sum_univ_two, hb, hb]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h0 := hB (D (Complex.basisOneI 0))
  have e1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.basisOneI]
  rw [e1]
  have : lam * (s * (s * B (D (Complex.basisOneI 0)) (D (Complex.basisOneI 0))) +
      s * (s * B (D Complex.I) (D Complex.I))) =
      (s * s * lam) * (B (D (Complex.basisOneI 0)) (D (Complex.basisOneI 0)) +
        B (D Complex.I) (D Complex.I)) := by ring
  rw [this, hs2, one_mul]
  linarith

end ConformalAlgebra

theorem PuncturedRiemannSurface.coordinate_ne_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
    (S : PuncturedRiemannSurface M n) {j : Fin n} {y : M} (hy : y ∈ (S.coordinate j).source)
    (hreg : y ∈ S.regularSet) : S.coordinate j y ≠ 0 := by
  intro h0
  have h1 : S.coordinate j y = S.coordinate j (S.puncture j) := by rw [h0, S.centered j]
  have h2 : y = S.puncture j := (S.coordinate j).injOn hy (S.puncture_mem j) h1
  exact hreg ⟨j, h2.symm⟩

section CoverLocal
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- In a punctured coordinate disk the adapted chart of the cover is a branch of `-log z_j`. -/
theorem PuncturedSurfaceCover.adaptedChart_log (U : PuncturedSurfaceCover A Mt) {a : Mt} {j : Fin n}
    (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source) {y : Mt}
    (hy : y ∈ (U.adaptedChart a).source) :
    (U.projection y : M) ∈ (A.surface.coordinate j).source ∧
      Complex.exp (-(U.adaptedChart a y)) = A.surface.coordinate j (U.projection y : M) := by
  have ha0 := A.surface.coordinate_ne_zero ha (U.projection a).2
  rw [PuncturedSurfaceCover.adaptedChart, OpenPartialHomeomorph.trans_source] at hy
  have hΦ : (U.localDiffeo a).toOpenPartialHomeomorph y = (U.projection y : M) :=
    U.localDiffeo_eq a hy.1
  have hy2 : (U.projection y : M) ∈ (A.surface.adaptedChart (U.projection a : M)).source := by
    rw [← hΦ]; exact hy.2
  have h := A.surface.adaptedChart_log ha ha0 hy2
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  change Complex.exp (-(A.surface.adaptedChart (U.projection a : M)
    ((U.localDiffeo a).toOpenPartialHomeomorph y))) = _
  rw [hΦ]

theorem PuncturedSurfaceCover.mdifferentiableAt_adaptedChart_symm (U : PuncturedSurfaceCover A Mt)
    (a : Mt) {ξ : ℂ} (hξ : ξ ∈ (U.adaptedChart a).target) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((U.adaptedChart a).symm : ℂ → Mt) ξ := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      ((chartAt ℂ (KSRecharted.ofBase U.chartChoice a)).symm : ℂ → KSRecharted U.chartChoice) ξ :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) hξ
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (KSRecharted.toBase U.chartChoice)
      ((chartAt ℂ (KSRecharted.ofBase U.chartChoice a)).symm ξ) :=
    (U.contMDiff_toBase.mdifferentiable (by simp)).mdifferentiableAt
  exact h2.comp ξ h1

/-- The inverse adapted chart is conformal wherever the upstairs metric is conformal to the
puncture coordinate. -/
theorem PuncturedSurfaceCover.adaptedChart_symm_conformal (U : PuncturedSurfaceCover A Mt)
    {a : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    {ξ : ℂ} (hξ : ξ ∈ (U.adaptedChart a).target)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓘(ℝ, ℂ)) ((U.adaptedChart a).symm ξ),
      ‖(mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => A.surface.coordinate j (U.projection y : M))
          ((U.adaptedChart a).symm ξ) v : ℂ)‖ ^ 2 = c * inner ℝ v v) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ u : ℂ,
      inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((U.adaptedChart a).symm : ℂ → Mt) ξ u)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((U.adaptedChart a).symm : ℂ → Mt) ξ u) = lam * ‖u‖ ^ 2 := by
  obtain ⟨c, hc0, hcv⟩ := hc
  set e := U.adaptedChart a with he
  set y := e.symm ξ with hy
  set ζ : Mt → ℂ := fun y : Mt => A.surface.coordinate j (U.projection y : M) with hζ
  have hζd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ y := by
    by_contra hnot
    let one : TangentSpace (𝓘(ℝ, ℂ)) y := (1 : ℂ)
    have h0 := hcv one
    rw [mfderiv_zero_of_not_mdifferentiableAt hnot] at h0
    have h0' : c * inner ℝ one one = 0 := by
      rw [← h0]; simp
    have h1 : inner ℝ one one = 0 := by
      rcases mul_eq_zero.mp h0' with h | h
      · exact absurd h hc0.ne'
      · exact h
    have h2 : one = 0 := inner_self_eq_zero.mp h1
    exact one_ne_zero (α := ℂ) h2
  have hDm := U.mdifferentiableAt_adaptedChart_symm a hξ
  have hev : (ζ ∘ e.symm) =ᶠ[𝓝 ξ] fun η : ℂ => Complex.exp (-η) := by
    filter_upwards [e.open_target.mem_nhds hξ] with η hη
    have h := U.adaptedChart_log ha (e.map_target hη)
    simp only [Function.comp_apply, hζ]
    rw [← h.2, e.right_inv hη]
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ζ ∘ e.symm) ξ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ y).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ξ) :=
    mfderiv_comp ξ hζd hDm
  have hexp : HasDerivAt (fun η : ℂ => Complex.exp (-η)) (-Complex.exp (-ξ)) ξ := by
    have := (hasDerivAt_neg ξ).cexp
    convert this using 1
    ring
  have hfd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ζ ∘ e.symm) ξ =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-Complex.exp (-ξ))).restrictScalars ℝ := by
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
    exact (hexp.hasFDerivAt.restrictScalars ℝ).fderiv
  refine ⟨‖Complex.exp (-ξ)‖ ^ 2 / c,
    div_pos (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) 2) hc0, fun u => ?_⟩
  have h1 := hcv (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ξ u)
  have h2 : ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ξ u) : ℂ) =
      -(u * Complex.exp (-ξ)) := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) (hchain.symm.trans hfd)
    simp at this
    exact this
  have h3 : ‖((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ξ u) : ℂ)‖ =
      ‖u‖ * ‖Complex.exp (-ξ)‖ := by
    have hn : ‖(-(u * Complex.exp (-ξ)) : ℂ)‖ = ‖u‖ * ‖Complex.exp (-ξ)‖ := by
      rw [norm_neg, norm_mul]
    rw [norm_tangentSpace_vectorSpace]
    exact h2 ▸ hn
  rw [h3, mul_pow] at h1
  field_simp
  linarith

end CoverLocal

section CoverLocal2
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- Conformality of the upstairs metric over the `j`-th coordinate disk, in unfolded form. -/
def PuncturedSurfaceCover.IsConformalOver (U : PuncturedSurfaceCover A Mt) (j : Fin n) : Prop :=
  ∀ y : Mt, (U.projection y : M) ∈ (A.surface.coordinate j).source →
    ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓘(ℝ, ℂ)) y,
      ‖(mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => A.surface.coordinate j (U.projection y : M)) y v : ℂ)‖ ^ 2 =
          c * inner ℝ v v

/-- Jacobian and trace estimate for the inverse adapted chart. -/
theorem PuncturedSurfaceCover.adaptedChart_symm_jacobian (U : PuncturedSurfaceCover A Mt)
    {a : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    (hconf : U.IsConformalOver j) {ξ : ℂ} (hξ : ξ ∈ (U.adaptedChart a).target) :
    0 < riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI ((U.adaptedChart a).symm : ℂ → Mt) ξ ∧
    ∀ Bf : LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℂ)) ((U.adaptedChart a).symm ξ)),
      (∀ v, 0 ≤ Bf v v) →
      Bf (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((U.adaptedChart a).symm : ℂ → Mt) ξ Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((U.adaptedChart a).symm : ℂ → Mt) ξ Complex.I) ≤
      riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI ((U.adaptedChart a).symm : ℂ → Mt) ξ *
        bilinFormTrace Bf := by
  have hy := U.adaptedChart_log ha ((U.adaptedChart a).map_target hξ)
  obtain ⟨lam, hlam, hD⟩ := U.adaptedChart_symm_conformal ha hξ (hconf _ hy.1)
  set D : ℂ →ₗ[ℝ] TangentSpace (𝓘(ℝ, ℂ)) ((U.adaptedChart a).symm ξ) :=
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((U.adaptedChart a).symm : ℂ → Mt) ξ).toLinearMap with hDdef
  have hD' : ∀ u : ℂ, inner ℝ (D u) (D u) = lam * ‖u‖ ^ 2 := hD
  have hJ : riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI
      ((U.adaptedChart a).symm : ℂ → Mt) ξ = lam := by
    rw [riemannianJacobian_eq_sqrt_det_gram]
    exact ksConformal_sqrt_det_gram hlam hD'
  rw [hJ]
  refine ⟨hlam, fun Bf hBf => ?_⟩
  have hfin : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℂ)) ((U.adaptedChart a).symm ξ)) = 2 :=
    Complex.finrank_real_complex
  exact ksConformal_trace_ge hfin hlam hD' Bf hBf

theorem PuncturedSurfaceCover.adaptedChart_symm_jacobian_lower_bound (U : PuncturedSurfaceCover A Mt)
    {a : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    (hconf : U.IsConformalOver j) {B : Set ℂ} (hB : IsCompact B)
    (hBt : B ⊆ (U.adaptedChart a).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ B, δ ≤ riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI
      ((U.adaptedChart a).symm : ℂ → Mt) ξ := by
  have hcm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ((U.adaptedChart a).symm : ℂ → Mt)
      (U.adaptedChart a).target :=
    (U.contMDiff_toBase.of_le le_top).comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := 1) (x := KSRecharted.ofBase U.chartChoice a))
  have hc : ContinuousOn (riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI
      ((U.adaptedChart a).symm : ℂ → Mt)) B :=
    (continuousOn_riemannianJacobian Complex.basisOneI hcm (U.adaptedChart a).open_target).mono hBt
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨ξ₀, hξ₀, hmin⟩ := hB.exists_isMinOn hne hc
    exact ⟨_, (U.adaptedChart_symm_jacobian ha hconf (hBt hξ₀)).1, fun ξ hξ => hmin hξ⟩

/-- The local tile estimate: the angular energy read in an adapted chart is dominated by the
Korevaar–Schoen energy of the image tile. -/
theorem PuncturedSurfaceCover.tile_energy_le [SigmaCompactSpace Mt] (U : PuncturedSurfaceCover A Mt)
    {g : Mt → Z} (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) Set.univ g)
    (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (g ∘ KSRecharted.toBase U.chartChoice))
    {a : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    (hconf : U.IsConformalOver j) {B : Set ℂ} (hB : IsCompact B)
    (hBt : B ⊆ (U.adaptedChart a).target) {S : Set ℂ} (hS : MeasurableSet S) (hSB : S ⊆ B) :
    ∫⁻ ξ in S, ENNReal.ofReal (ksChartAngularEnergy hN (KSRecharted.ofBase U.chartChoice a) ξ) ≤
      ksEnergy 𝓘(ℝ, ℂ) hg ((U.adaptedChart a).symm '' S) := by
  set e := U.adaptedChart a with he
  set aN := KSRecharted.ofBase U.chartChoice a with haN
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  -- transfer of the tensor
  obtain ⟨hcomp, hae⟩ := KSRecharted.form_transfer U.chartChoice U.rechartDiffeo hg
  have hform : (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form = (ksPullbackTensor 𝓘(ℝ, ℂ) hcomp).form :=
    ksDescent_form_congr (by simp) rfl hN hcomp
  have hae' : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) (KSRecharted U.chartChoice),
      ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
        (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form x v w =
          (ksPullbackTensor 𝓘(ℝ, ℂ) hg).form (U.rechartDiffeo x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U.rechartDiffeo x v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U.rechartDiffeo x w) := by
    rw [hform]
    simpa using hae
  have hvol : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  -- pull back the almost everywhere statements to the chart
  obtain ⟨δN, hδN, hδNB⟩ := ksChartSymm_jacobian_lower_bound aN hB hBt
  have hinjN : Set.InjOn ((chartAt ℂ aN).symm) B :=
    (chartAt ℂ aN).symm.injOn.mono (fun ξ hξ => hBt hξ)
  have hmdN : ∀ ξ ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((chartAt ℂ aN).symm) ξ := fun ξ hξ =>
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ aN) (hBt hξ)
  have h1 := ks_ae_pullback_of_jacobian hBm hinjN hmdN hδN hδNB hae'
  obtain ⟨δM, hδM, hδMB⟩ := U.adaptedChart_symm_jacobian_lower_bound ha hconf hB hBt
  have hinjM : Set.InjOn (e.symm : ℂ → Mt) B := e.symm.injOn.mono (fun ξ hξ => hBt hξ)
  have hmdM : ∀ ξ ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm : ℂ → Mt) ξ := fun ξ hξ =>
    U.mdifferentiableAt_adaptedChart_symm a (hBt hξ)
  have hpsd := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, ℂ) hg
  rw [Measure.restrict_univ] at hpsd
  have h2 := ks_ae_pullback_of_jacobian hBm hinjM hmdM hδM hδMB hpsd
  have hpt : ∀ᵐ ξ ∂(volume : Measure ℂ).restrict S,
      ENNReal.ofReal (ksChartAngularEnergy hN aN ξ) ≤
        ENNReal.ofReal (riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI
          (e.symm : ℂ → Mt) ξ) * ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hg (e.symm ξ)) := by
    have h12 := ae_restrict_of_ae_restrict_of_subset hSB (h1.and h2)
    have hmem : ∀ᵐ ξ ∂(volume : Measure ℂ).restrict S, ξ ∈ S := ae_restrict_mem hS
    filter_upwards [h12, hmem] with ξ hξ12 hξS
    obtain ⟨hξ1, hξ2⟩ := hξ12
    have hξt := hBt (hSB hξS)
    rw [← ENNReal.ofReal_mul (riemannianJacobian_nonneg _ _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ := (U.adaptedChart_symm_jacobian ha hconf hξt).2
      ((ksPullbackTensor 𝓘(ℝ, ℂ) hg).form (e.symm ξ)) (fun v => hξ2.2 v)
    have hch : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm : ℂ → Mt) ξ =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U.rechartDiffeo ((chartAt ℂ aN).symm ξ)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((chartAt ℂ aN).symm) ξ) :=
      mfderiv_comp ξ (U.rechartDiffeo.mdifferentiable (by simp) _) (hmdN ξ (hSB hξS))
    have hE : ksChartAngularEnergy hN aN ξ =
        (ksPullbackTensor 𝓘(ℝ, ℂ) hg).form (e.symm ξ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm : ℂ → Mt) ξ Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm : ℂ → Mt) ξ Complex.I) := by
      unfold ksChartAngularEnergy
      refine (hξ1 _ _).trans ?_
      rw [hch]
      rfl
    rw [hE]
    exact hJ
  calc ∫⁻ ξ in S, ENNReal.ofReal (ksChartAngularEnergy hN aN ξ)
      ≤ ∫⁻ ξ in S, ENNReal.ofReal (riemannianJacobian (I := 𝓘(ℝ, ℂ)) Complex.basisOneI
          (e.symm : ℂ → Mt) ξ) * ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hg (e.symm ξ)) :=
        lintegral_mono_ae hpt
    _ = ∫⁻ y in e.symm '' S, ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hg y)
          ∂riemannianVolume 𝓘(ℝ, ℂ) Mt := by
        rw [Module.Basis.setLIntegral_riemannianVolume_image_of_injOn Complex.basisOneI
          (by simp) hS (hinjM.mono hSB) (fun ξ hξ => hmdM ξ (hSB hξ)), hvol]
    _ = ksEnergy 𝓘(ℝ, ℂ) hg (e.symm '' S) := rfl

end CoverLocal2

/-- Two branches of `-log ζ` have transition map with derivative the identity. -/
theorem ksBranch_fderiv_eq_id {X : Type*} [TopologicalSpace X] {ζ : X → ℂ}
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (h₁ : ∀ y ∈ e₁.source, Complex.exp (-(e₁ y)) = ζ y)
    (h₂ : ∀ y ∈ e₂.source, Complex.exp (-(e₂ y)) = ζ y)
    {x : X} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hd : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ x)) :
    fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) = ContinuousLinearMap.id ℝ ℂ := by
  set τ := e₂ ∘ e₁.symm with hτ
  set ξ := e₁ x with hξ
  have hτξ : τ ξ = e₂ x := by simp [hτ, hξ, e₁.left_inv hx₁]
  have hmem : ξ ∈ (e₁.symm ≫ₕ e₂).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e₁.map_source hx₁, ?_⟩
    rw [Set.mem_preimage, e₁.left_inv hx₁]
    exact hx₂
  have hev : (fun η => Complex.exp (-(τ η))) =ᶠ[𝓝 ξ] fun η => Complex.exp (-η) := by
    filter_upwards [(e₁.symm ≫ₕ e₂).open_source.mem_nhds hmem] with η hη
    rw [OpenPartialHomeomorph.trans_source] at hη
    have hy₁ : e₁.symm η ∈ e₁.source := e₁.map_target hη.1
    simp only [hτ, Function.comp_apply]
    rw [h₂ _ hη.2, ← h₁ _ hy₁, e₁.right_inv hη.1]
  have hL : HasFDerivAt (fun η => Complex.exp (-(τ η)))
      (Complex.exp (-(τ ξ)) • (-(fderiv ℝ τ ξ))) ξ := (hd.hasFDerivAt.neg).cexp
  have hR : HasFDerivAt (fun η : ℂ => Complex.exp (-η))
      (Complex.exp (-ξ) • (-(ContinuousLinearMap.id ℝ ℂ))) ξ :=
    ((hasFDerivAt_id ξ).neg).cexp
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  have hexp : Complex.exp (-(τ ξ)) = Complex.exp (-ξ) := by
    rw [hτξ, h₂ x hx₂, ← h₁ x hx₁]
  rw [hexp] at heq
  have hne : Complex.exp (-ξ) ≠ 0 := Complex.exp_ne_zero _
  have h3 : -(fderiv ℝ τ ξ) = -(ContinuousLinearMap.id ℝ ℂ) := by
    ext v
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) heq
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hne this
  exact neg_injective h3

section CoverField
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- Transition maps between adapted charts inside one punctured disk have identity derivative. -/
theorem PuncturedSurfaceCover.fderiv_adaptedChart_transition (U : PuncturedSurfaceCover A Mt)
    {a b x : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    (hb : (U.projection b : M) ∈ (A.surface.coordinate j).source)
    (hxa : x ∈ (U.adaptedChart a).source) (hxb : x ∈ (U.adaptedChart b).source) :
    fderiv ℝ ((U.adaptedChart b) ∘ (U.adaptedChart a).symm) (U.adaptedChart a x) =
      ContinuousLinearMap.id ℝ ℂ := by
  refine ksBranch_fderiv_eq_id (ζ := fun y : Mt => A.surface.coordinate j (U.projection y : M))
    (fun y hy => (U.adaptedChart_log ha hy).2) (fun y hy => (U.adaptedChart_log hb hy).2)
    hxa hxb ?_
  have hmem : U.adaptedChart a x ∈ ((U.adaptedChart a).symm ≫ₕ U.adaptedChart b).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(U.adaptedChart a).map_source hxa, ?_⟩
    rw [Set.mem_preimage, (U.adaptedChart a).left_inv hxa]
    exact hxb
  exact ((U.contDiffOn_adaptedChart_transition a b).differentiableOn (by simp)).differentiableAt
    (((U.adaptedChart a).symm ≫ₕ U.adaptedChart b).open_source.mem_nhds hmem)

/-- In the canonical trivialisation of the recharted cover, the chart direction `I` of an
adapted chart is the constant vector `I`. -/
theorem PuncturedSurfaceCover.mfderiv_chartSymm_I (U : PuncturedSurfaceCover A Mt)
    {a x : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    (hx : x ∈ (U.adaptedChart a).source) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (KSRecharted.ofBase U.chartChoice a)).symm
      (U.adaptedChart a x) Complex.I : ℂ) = Complex.I := by
  set aN := KSRecharted.ofBase U.chartChoice a with haN
  set ξ := U.adaptedChart a x with hξ
  have hξt : ξ ∈ (U.adaptedChart a).target := (U.adaptedChart a).map_source hx
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) aN).symm ξ :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ aN) hξt
  have hxb := (U.adaptedChart_log ha hx).1
  have hfd := U.fderiv_adaptedChart_transition ha hxb hx (U.mem_adaptedChart_source x)
  rw [hmd.mfderiv]
  have hpt : (extChartAt 𝓘(ℝ, ℂ) aN).symm ξ = KSRecharted.ofBase U.chartChoice x :=
    (U.adaptedChart a).left_inv hx
  have hfun : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ξ (extChartAt 𝓘(ℝ, ℂ) aN).symm =
      (U.adaptedChart x) ∘ (U.adaptedChart a).symm := by
    unfold writtenInExtChartAt
    rw [hpt]
    rfl
  rw [hfun]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hpt2 : (extChartAt 𝓘(ℝ, ℂ) ξ) ξ = ξ := rfl
  rw [hpt2, hfd]
  rfl

/-- The lift of the `j`-th coordinate disk to the recharted cover. -/
def PuncturedSurfaceCover.diskN (U : PuncturedSurfaceCover A Mt) (j : Fin n) :
    Set (KSRecharted U.chartChoice) :=
  {x | (U.projection (KSRecharted.toBase U.chartChoice x) : M) ∈ (A.surface.coordinate j).source}

theorem PuncturedSurfaceCover.isLocallyLipschitz_angularField [SigmaCompactSpace Mt]
    (U : PuncturedSurfaceCover A Mt) (j : Fin n) :
    IsLocallyLipschitzKSVectorField 𝓘(ℝ, ℂ) (U.diskN j)
      (fun _ : KSRecharted U.chartChoice => (Complex.I : ℂ)) := by
  intro b s y hy
  set eb := U.adaptedChart (KSRecharted.toBase U.chartChoice b) with heb
  have hyt : y ∈ eb.target := by
    have h := hy.1
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl] at h
    exact h
  set x0 : Mt := eb.symm y with hx0
  have hx0j : (U.projection x0 : M) ∈ (A.surface.coordinate j).source := hy.2
  set ea := U.adaptedChart x0 with hea
  set T : ℂ → ℂ := eb ∘ ea.symm with hT
  set G : ℂ → ℂ := fun y' => fderiv ℝ T (ea (eb.symm y')) Complex.I with hG
  have hTc : ContDiffOn ℝ ω T (ea.symm ≫ₕ eb).source := U.contDiffOn_adaptedChart_transition x0 _
  have hσc : ContDiffOn ℝ ω (ea ∘ eb.symm) (eb.symm ≫ₕ ea).source :=
    U.contDiffOn_adaptedChart_transition _ x0
  have hymem : y ∈ (eb.symm ≫ₕ ea).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hyt, U.mem_adaptedChart_source x0⟩
  have hmaps : Set.MapsTo (ea ∘ eb.symm) (eb.symm ≫ₕ ea).source (ea.symm ≫ₕ eb).source := by
    intro y' hy'
    rw [OpenPartialHomeomorph.trans_source] at hy' ⊢
    refine ⟨ea.map_source hy'.2, ?_⟩
    rw [Set.mem_preimage, Function.comp_apply, ea.left_inv hy'.2]
    exact eb.map_target hy'.1
  have hGc : ContDiffAt ℝ 1 G y := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ T) (ea.symm ≫ₕ eb).source :=
      hTc.fderiv_of_isOpen (ea.symm ≫ₕ eb).open_source (by simp)
    have h2 : ContDiffOn ℝ 1 (fun η => fderiv ℝ T η Complex.I) (ea.symm ≫ₕ eb).source :=
      h1.clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ 1 G (eb.symm ≫ₕ ea).source :=
      h2.comp (hσc.of_le le_top) hmaps
    exact h3.contDiffAt ((eb.symm ≫ₕ ea).open_source.mem_nhds hymem)
  have hFG : ∀ y' ∈ (eb.symm ≫ₕ ea).source,
      ksVectorFieldInChart 𝓘(ℝ, ℂ) b (fun _ : KSRecharted U.chartChoice => (Complex.I : ℂ)) y' =
        G y' := by
    intro y' hy'
    rw [OpenPartialHomeomorph.trans_source] at hy'
    set x : Mt := eb.symm y' with hx
    have hxb : x ∈ eb.source := eb.map_target hy'.1
    have hxa : x ∈ ea.source := hy'.2
    have hxj := (U.adaptedChart_log hx0j hxa).1
    set ex := U.adaptedChart x with hex
    have hxx : x ∈ ex.source := U.mem_adaptedChart_source x
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) b)
        (KSRecharted.ofBase U.chartChoice x) :=
      mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ b) hxb
    have hσid := U.fderiv_adaptedChart_transition hxj hx0j hxx hxa
    have hev : (eb ∘ ex.symm) =ᶠ[𝓝 (ex x)] T ∘ (ea ∘ ex.symm) := by
      have hmem : ex x ∈ (ex.symm ≫ₕ ea).source := by
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨ex.map_source hxx, ?_⟩
        rw [Set.mem_preimage, ex.left_inv hxx]
        exact hxa
      filter_upwards [(ex.symm ≫ₕ ea).open_source.mem_nhds hmem] with η hη
      rw [OpenPartialHomeomorph.trans_source] at hη
      simp only [hT, Function.comp_apply]
      rw [ea.left_inv hη.2]
    have hTd : DifferentiableAt ℝ T ((ea ∘ ex.symm) (ex x)) := by
      have hmem : (ea ∘ ex.symm) (ex x) ∈ (ea.symm ≫ₕ eb).source := by
        rw [Function.comp_apply, ex.left_inv hxx, OpenPartialHomeomorph.trans_source]
        refine ⟨ea.map_source hxa, ?_⟩
        rw [Set.mem_preimage, ea.left_inv hxa]
        exact hxb
      exact (hTc.differentiableOn (by simp)).differentiableAt
        ((ea.symm ≫ₕ eb).open_source.mem_nhds hmem)
    have hσd : DifferentiableAt ℝ (ea ∘ ex.symm) (ex x) := by
      have hmem : ex x ∈ (ex.symm ≫ₕ ea).source := by
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨ex.map_source hxx, ?_⟩
        rw [Set.mem_preimage, ex.left_inv hxx]
        exact hxa
      exact ((U.contDiffOn_adaptedChart_transition x x0).differentiableOn (by simp)).differentiableAt
        ((ex.symm ≫ₕ ea).open_source.mem_nhds hmem)
    have hval : ksVectorFieldInChart 𝓘(ℝ, ℂ) b
        (fun _ : KSRecharted U.chartChoice => (Complex.I : ℂ)) y' =
        fderiv ℝ (eb ∘ ex.symm) (ex x) Complex.I := by
      unfold ksVectorFieldInChart
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) b)
        (KSRecharted.ofBase U.chartChoice x) Complex.I = _
      rw [hmd.mfderiv]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    rw [hval, hev.fderiv_eq, fderiv_comp _ hTd hσd, hσid]
    simp only [hG, Function.comp_apply, ex.left_inv hxx]
    rfl
  obtain ⟨K, t, ht, hK⟩ := hGc.exists_lipschitzOnWith
  refine ⟨t ∩ (eb.symm ≫ₕ ea).source, mem_nhdsWithin_of_mem_nhds
    (inter_mem ht ((eb.symm ≫ₕ ea).open_source.mem_nhds hymem)), K, ?_⟩
  intro u hu v hv
  rw [hFG u hu.2, hFG v hv.2]
  exact hK hu.1 hv.1

/-- The angular directional energy as a function on the cover. -/
def PuncturedSurfaceCover.angularEnergy [SigmaCompactSpace Mt] (U : PuncturedSurfaceCover A Mt)
    {g : Mt → Z}
    (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (g ∘ KSRecharted.toBase U.chartChoice)) (x : Mt) : ℝ :=
  (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form (KSRecharted.ofBase U.chartChoice x)
    (Complex.I : ℂ) (Complex.I : ℂ)

theorem PuncturedSurfaceCover.chartAngularEnergy_eq [SigmaCompactSpace Mt]
    (U : PuncturedSurfaceCover A Mt) {g : Mt → Z}
    (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (g ∘ KSRecharted.toBase U.chartChoice))
    {a : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    {ξ : ℂ} (hξ : ξ ∈ (U.adaptedChart a).target) :
    ksChartAngularEnergy hN (KSRecharted.ofBase U.chartChoice a) ξ =
      U.angularEnergy hN ((U.adaptedChart a).symm ξ) := by
  have hx : (U.adaptedChart a).symm ξ ∈ (U.adaptedChart a).source :=
    (U.adaptedChart a).map_target hξ
  have hI := U.mfderiv_chartSymm_I ha hx
  rw [(U.adaptedChart a).right_inv hξ] at hI
  unfold ksChartAngularEnergy PuncturedSurfaceCover.angularEnergy
  rw [hI]
  rfl

theorem PuncturedSurfaceCover.isOpen_diskN (U : PuncturedSurfaceCover A Mt) (j : Fin n) :
    IsOpen (U.diskN j) :=
  (A.surface.coordinate j).open_source.preimage
    (continuous_subtype_val.comp U.quotientCover.continuous)

theorem PuncturedSurfaceCover.aemeasurable_angularEnergy [SigmaCompactSpace Mt]
    (U : PuncturedSurfaceCover A Mt) {g : Mt → Z}
    (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (g ∘ KSRecharted.toBase U.chartChoice))
    {a : Mt} {j : Fin n} (ha : (U.projection a : M) ∈ (A.surface.coordinate j).source)
    {B : Set ℂ} (hB : IsCompact B) (hBt : B ⊆ (U.adaptedChart a).target) :
    AEMeasurable (fun ξ => U.angularEnergy hN ((U.adaptedChart a).symm ξ))
      ((volume : Measure ℂ).restrict B) := by
  set e := U.adaptedChart a with he
  set aN := KSRecharted.ofBase U.chartChoice a with haN
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  set K : Set (KSRecharted U.chartChoice) := (chartAt ℂ aN).symm '' B with hK
  have hKc : IsCompact K := hB.image_of_continuousOn
    ((chartAt ℂ aN).continuousOn_symm.mono (fun ξ hξ => hBt hξ))
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKsub : K ⊆ U.diskN j := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (U.adaptedChart_log ha (e.map_target (hBt hξ))).1
  obtain ⟨hVf, hres⟩ := ksPullbackTensor_restrict_open 𝓘(ℝ, ℂ) hN (U.isOpen_diskN j)
    (Set.subset_univ _) (f' := g ∘ KSRecharted.toBase U.chartChoice) (fun x _ => rfl)
  have hint := ksPullbackTensor_integrableOn_compact 𝓘(ℝ, ℂ) hVf
    (fun _ : KSRecharted U.chartChoice => (Complex.I : ℂ))
    (fun _ : KSRecharted U.chartChoice => (Complex.I : ℂ))
    (U.isLocallyLipschitz_angularField j) (U.isLocallyLipschitz_angularField j) hKc hKsub
  set h0 : KSRecharted U.chartChoice → ℝ := fun x =>
    (ksPullbackTensor 𝓘(ℝ, ℂ) hN).form x (Complex.I : ℂ) (Complex.I : ℂ) with hh0
  have hm : AEMeasurable h0 ((riemannianVolume 𝓘(ℝ, ℂ) (KSRecharted U.chartChoice)).restrict K) := by
    refine hint.aestronglyMeasurable.aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKsub hres] with x hx
    simp only [hh0, hx]
  set h' := hm.mk h0 with hh'
  have hh'm : Measurable h' := hm.measurable_mk
  have hae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) (KSRecharted U.chartChoice), x ∈ K → h0 x = h' x :=
    (ae_restrict_iff' hKm).mp hm.ae_eq_mk
  obtain ⟨δN, hδN, hδNB⟩ := ksChartSymm_jacobian_lower_bound aN hB hBt
  have hinjN : Set.InjOn ((chartAt ℂ aN).symm) B :=
    (chartAt ℂ aN).symm.injOn.mono (fun ξ hξ => hBt hξ)
  have hmdN : ∀ ξ ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((chartAt ℂ aN).symm) ξ := fun ξ hξ =>
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ aN) (hBt hξ)
  have h1 := ks_ae_pullback_of_jacobian hBm hinjN hmdN hδN hδNB hae
  have hc : ContinuousOn ((chartAt ℂ aN).symm) B :=
    (chartAt ℂ aN).continuousOn_symm.mono (fun ξ hξ => hBt hξ)
  have h2 : AEMeasurable (fun ξ => h' ((chartAt ℂ aN).symm ξ)) ((volume : Measure ℂ).restrict B) :=
    hh'm.comp_aemeasurable (hc.aemeasurable hBm)
  refine h2.congr ?_
  filter_upwards [h1, ae_restrict_mem hBm] with ξ hξ hξB
  exact (hξ ⟨ξ, hξB, rfl⟩).symm

end CoverField

section CoverLift
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- The lifted logarithmic coordinate of the `j`-th disk, extended to all of `ℂ`. -/
def PuncturedSurfaceCover.liftMap (U : PuncturedSurfaceCover A Mt) (j : Fin n) (ξ : ℂ) : Mt := by
  classical
  exact if h : ξ ∈ diskHalfCylinder 1 then U.diskLift j ⟨ξ, h⟩ else U.diskLift j curveDiskBaseLift

theorem ks_mem_diskHalfCylinder_one {ξ : ℂ} : ξ ∈ diskHalfCylinder 1 ↔ 0 < ξ.re := by
  simp [diskHalfCylinder, diskLogRadius]

theorem ks_isOpen_diskHalfCylinder_one : IsOpen (diskHalfCylinder 1) := by
  have : diskHalfCylinder 1 = {ξ : ℂ | 0 < ξ.re} := Set.ext fun ξ => ks_mem_diskHalfCylinder_one
  rw [this]
  exact isOpen_lt continuous_const Complex.continuous_re

theorem PuncturedSurfaceCover.continuousOn_liftMap (U : PuncturedSurfaceCover A Mt) (j : Fin n) :
    ContinuousOn (U.liftMap j) (diskHalfCylinder 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (diskHalfCylinder 1).domRestrict (U.liftMap j) = U.diskLift j := by
    funext x
    simp [Set.domRestrict, PuncturedSurfaceCover.liftMap, x.2]
  rw [this]
  exact (U.diskLift j).continuous

theorem PuncturedSurfaceCover.liftMap_proj (U : PuncturedSurfaceCover A Mt) (j : Fin n) {ξ : ℂ}
    (hξ : ξ ∈ diskHalfCylinder 1) :
    (U.projection (U.liftMap j ξ) : M) ∈ (A.surface.coordinate j).source ∧
      A.surface.coordinate j (U.projection (U.liftMap j ξ) : M) = Complex.exp (-ξ) := by
  have h1 : U.liftMap j ξ = U.diskLift j ⟨ξ, hξ⟩ := by
    simp [PuncturedSurfaceCover.liftMap, hξ]
  have h2 : (U.projection (U.liftMap j ξ) : M) =
      (A.surface.coordinate j).symm (Complex.exp (-ξ)) := by
    rw [h1, U.diskLift_projects j ⟨ξ, hξ⟩]
    rfl
  have ht : Complex.exp (-ξ) ∈ (A.surface.coordinate j).target := by
    rw [A.surface.target_eq j, Metric.mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re]
    have := ks_mem_diskHalfCylinder_one.mp hξ
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [h2]
  exact ⟨(A.surface.coordinate j).map_target ht, (A.surface.coordinate j).right_inv ht⟩

/-- The angular period. -/
def ksPeriod : ℂ := ⟨0, 2 * Real.pi⟩

theorem ks_add_period_mem {ξ : ℂ} (hξ : ξ ∈ diskHalfCylinder 1) :
    ξ + ksPeriod ∈ diskHalfCylinder 1 := by
  rw [ks_mem_diskHalfCylinder_one] at hξ ⊢
  simpa [ksPeriod] using hξ

theorem PuncturedSurfaceCover.liftMap_period (U : PuncturedSurfaceCover A Mt) (j : Fin n) {ξ : ℂ}
    (hξ : ξ ∈ diskHalfCylinder 1) :
    U.liftMap j (ξ + ksPeriod) = A.peripheralLoop j • U.liftMap j ξ := by
  have h1 : U.liftMap j ξ = U.diskLift j ⟨ξ, hξ⟩ := by
    simp [PuncturedSurfaceCover.liftMap, hξ]
  have h2 : U.liftMap j (ξ + ksPeriod) = U.diskLift j ⟨ξ + ksPeriod, ks_add_period_mem hξ⟩ := by
    simp [PuncturedSurfaceCover.liftMap, ks_add_period_mem hξ]
  rw [h1, h2, ← U.diskLift_period j ⟨ξ, hξ⟩]
  rfl

theorem PuncturedSurfaceCover.projection_smul (U : PuncturedSurfaceCover A Mt)
    (g : FundamentalGroup A.surface.carrier A.basepoint) (x : Mt) :
    U.projection (g • x) = U.projection x :=
  U.quotientCover.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩

/-- Near a point of an orbit of the lift, the inverse adapted chart is a translate of the lift. -/
theorem PuncturedSurfaceCover.exists_tile (U : PuncturedSurfaceCover A Mt) (j : Fin n)
    (g : FundamentalGroup A.surface.carrier A.basepoint) {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ diskHalfCylinder 1) :
    (U.projection (g • U.liftMap j ξ₀) : M) ∈ (A.surface.coordinate j).source ∧
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall ξ₀ (2 * r) ⊆ diskHalfCylinder 1 ∧
      Metric.closedBall (U.adaptedChart (g • U.liftMap j ξ₀) (g • U.liftMap j ξ₀)) (2 * r) ⊆
        (U.adaptedChart (g • U.liftMap j ξ₀)).target ∧
      ∀ η ∈ Metric.closedBall ξ₀ (2 * r),
        (U.adaptedChart (g • U.liftMap j ξ₀)).symm
          (η + (U.adaptedChart (g • U.liftMap j ξ₀) (g • U.liftMap j ξ₀) - ξ₀)) =
          g • U.liftMap j η := by
  set a := g • U.liftMap j ξ₀ with ha
  set e := U.adaptedChart a with he
  set c := e a - ξ₀ with hc
  have hproj : ∀ η ∈ diskHalfCylinder 1,
      (U.projection (g • U.liftMap j η) : M) ∈ (A.surface.coordinate j).source ∧
        A.surface.coordinate j (U.projection (g • U.liftMap j η) : M) = Complex.exp (-η) := by
    intro η hη
    rw [U.projection_smul]
    exact U.liftMap_proj j hη
  have haj := (hproj ξ₀ hξ₀).1
  refine ⟨haj, ?_⟩
  have has : a ∈ e.source := U.mem_adaptedChart_source a
  have hexpc : Complex.exp (-c) = 1 := by
    have h1 := (U.adaptedChart_log haj has).2
    rw [(hproj ξ₀ hξ₀).2] at h1
    have h1' : Complex.exp (-(e a)) = Complex.exp (-ξ₀) := h1
    have h2 : -c = -(e a) + ξ₀ := by rw [hc]; ring
    rw [h2, Complex.exp_add, h1', ← Complex.exp_add]
    simp
  set Φ := U.localDiffeo a with hΦ
  have haΦ : a ∈ Φ.source := U.mem_localDiffeo_source a
  have : ContinuousConstSMul (FundamentalGroup A.surface.carrier A.basepoint) Mt :=
    U.quotientCover.toContinuousConstSMul
  have hc1 : ContinuousAt (fun η : ℂ => e.symm (η + c)) ξ₀ := by
    have : ContinuousAt e.symm (ξ₀ + c) := by
      have h : ξ₀ + c = e a := by rw [hc]; ring
      rw [h]
      exact e.continuousAt_symm (e.map_source has)
    exact ContinuousAt.comp (f := fun η : ℂ => η + c) this (by fun_prop)
  have hc2 : ContinuousAt (fun η : ℂ => g • U.liftMap j η) ξ₀ :=
    ((U.continuousOn_liftMap j).continuousAt
      (ks_isOpen_diskHalfCylinder_one.mem_nhds hξ₀)).const_smul g
  have hv1 : e.symm (ξ₀ + c) = a := by
    have h : ξ₀ + c = e a := by rw [hc]; ring
    rw [h, e.left_inv has]
  have hev : ∀ᶠ η in 𝓝 ξ₀, η ∈ diskHalfCylinder 1 ∧ η + c ∈ e.target ∧
      e.symm (η + c) = g • U.liftMap j η := by
    have h1 : ∀ᶠ η in 𝓝 ξ₀, η ∈ diskHalfCylinder 1 :=
      ks_isOpen_diskHalfCylinder_one.mem_nhds hξ₀
    have h2 : ∀ᶠ η in 𝓝 ξ₀, η + c ∈ e.target := by
      have hcont : ContinuousAt (fun η : ℂ => η + c) ξ₀ := by fun_prop
      refine hcont.preimage_mem_nhds (e.open_target.mem_nhds ?_)
      have h : ξ₀ + c = e a := by rw [hc]; ring
      rw [h]
      exact e.map_source has
    have h3 : ∀ᶠ η in 𝓝 ξ₀, e.symm (η + c) ∈ Φ.source :=
      hc1.preimage_mem_nhds (Φ.open_source.mem_nhds (by rw [hv1]; exact haΦ))
    have h4 : ∀ᶠ η in 𝓝 ξ₀, g • U.liftMap j η ∈ Φ.source :=
      hc2.preimage_mem_nhds (Φ.open_source.mem_nhds haΦ)
    filter_upwards [h1, h2, h3, h4] with η hη1 hη2 hη3 hη4
    refine ⟨hη1, hη2, ?_⟩
    have hs1 := U.adaptedChart_log haj (e.map_target hη2)
    rw [e.right_inv hη2, neg_add, Complex.exp_add, hexpc, mul_one] at hs1
    have hs2 := hproj η hη1
    have hM : (U.projection (e.symm (η + c)) : M) = (U.projection (g • U.liftMap j η) : M) :=
      (A.surface.coordinate j).injOn hs1.1 hs2.1 (hs1.2.symm.trans hs2.2.symm)
    have hΦeq : Φ (e.symm (η + c)) = Φ (g • U.liftMap j η) := by
      rw [U.localDiffeo_eq a hη3, U.localDiffeo_eq a hη4, hM]
    exact Φ.toOpenPartialHomeomorph.injOn hη3 hη4 hΦeq
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hev
  refine ⟨ρ / 2, by positivity, ?_, ?_, ?_⟩
  · intro η hη
    exact (hρsub (by simpa [mul_div_cancel₀] using hη)).1
  · intro ξ hξ
    have hη : ξ - c ∈ Metric.closedBall ξ₀ ρ := by
      have h : e a = ξ₀ + c := by rw [hc]; ring
      rw [h] at hξ
      simp only [Metric.mem_closedBall, dist_eq_norm] at hξ ⊢
      have : ξ - c - ξ₀ = ξ - (ξ₀ + c) := by ring
      rw [this]
      simpa [mul_div_cancel₀] using hξ
    have := (hρsub hη).2.1
    simpa using this
  · intro η hη
    exact (hρsub (by simpa [mul_div_cancel₀] using hη)).2.2

end CoverLift

section CoverTiles
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- A tile: a closed ball in the logarithmic coordinate on which all local statements hold
for the translate `g • liftMap`. -/
structure PuncturedSurfaceCover.IsTile [SigmaCompactSpace Mt] (U : PuncturedSurfaceCover A Mt)
    (j : Fin n) (f : PuncturedSurfaceSection U)
    (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice))
    (g : FundamentalGroup A.surface.carrier A.basepoint) (ξ₀ : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  sub : Metric.closedBall ξ₀ (2 * r) ⊆ diskHalfCylinder 1
  limit : Tendsto (fun t : ℝ => ∫⁻ η in Metric.closedBall ξ₀ r, ENNReal.ofReal
      |dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2 -
        U.angularEnergy hN (g • U.liftMap j η)|) (𝓝[>] 0) (𝓝 0)
  energy : ∀ S : Set ℂ, MeasurableSet S → S ⊆ Metric.closedBall ξ₀ r →
    ∫⁻ η in S, ENNReal.ofReal (U.angularEnergy hN (g • U.liftMap j η)) ≤
      ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy ((fun η => g • U.liftMap j η) '' S)
  meas : AEMeasurable (fun η => U.angularEnergy hN (g • U.liftMap j η))
    ((volume : Measure ℂ).restrict (Metric.closedBall ξ₀ r))
  null : ∀ P : Mt → Prop, (∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) Mt, P x) →
    ∀ᵐ η ∂(volume : Measure ℂ).restrict (Metric.closedBall ξ₀ r), P (g • U.liftMap j η)

theorem PuncturedSurfaceCover.exists_isTile [SigmaCompactSpace Mt] (U : PuncturedSurfaceCover A Mt)
    (j : Fin n) (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U)
    (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice))
    (g : FundamentalGroup A.surface.carrier A.basepoint) {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ diskHalfCylinder 1) :
    ∃ r : ℝ, U.IsTile j f hN g ξ₀ r := by
  obtain ⟨haj, r, hr, hsubH, hsubT, heq⟩ := U.exists_tile j g hξ₀
  set a := g • U.liftMap j ξ₀ with ha
  set e := U.adaptedChart a with he
  set c := e a - ξ₀ with hc
  set aN := KSRecharted.ofBase U.chartChoice a with haN
  set Bc := Metric.closedBall (e a) r with hBc
  set B0 := Metric.closedBall ξ₀ r with hB0
  have hBcc : IsCompact Bc := isCompact_closedBall _ _
  have hBct : Bc ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsubT
  have hB02 : B0 ⊆ Metric.closedBall ξ₀ (2 * r) := Metric.closedBall_subset_closedBall (by linarith)
  have hea : e a = ξ₀ + c := by rw [hc]; ring
  have hpre : (fun η : ℂ => η + c) ⁻¹' Bc = B0 := by
    ext η
    simp only [Set.mem_preimage, hBc, hB0, Metric.mem_closedBall, hea, dist_add_right]
  have hMP : MeasurePreserving (fun η : ℂ => η + c) volume volume :=
    measurePreserving_add_right volume c
  have hemb : MeasurableEmbedding (fun η : ℂ => η + c) :=
    (MeasurableEquiv.addRight c).measurableEmbedding
  have hQMP : QuasiMeasurePreserving (fun η : ℂ => η + c)
      ((volume : Measure ℂ).restrict B0) ((volume : Measure ℂ).restrict Bc) := by
    have := (hMP.restrict_preimage_emb hemb Bc).quasiMeasurePreserving
    rwa [hpre] at this
  have hB0m : MeasurableSet B0 := Metric.isClosed_closedBall.measurableSet
  have hsymm : ∀ η ∈ B0, e.symm (η + c) = g • U.liftMap j η := fun η hη => heq η (hB02 hη)
  have hEeq : ∀ η ∈ B0, ksChartAngularEnergy hN aN (η + c) =
      U.angularEnergy hN (g • U.liftMap j η) := by
    intro η hη
    have hmem : η + c ∈ e.target := hBct (by rw [← hpre] at hη; exact hη)
    rw [U.chartAngularEnergy_eq hN haj hmem, hsymm η hη]
  refine ⟨r, hr, hsubH, ?_, ?_, ?_, ?_⟩
  · -- the limit
    have L1 := ksChart_angular_limit hN aN hBcc hBct
    refine L1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    rw [← hMP.setLIntegral_comp_preimage_emb hemb _ Bc, hpre]
    refine setLIntegral_congr_fun hB0m fun η hη => ?_
    have hη2 : η + t • Complex.I ∈ Metric.closedBall ξ₀ (2 * r) := by
      have h1 : dist η ξ₀ ≤ r := hη
      rw [Metric.mem_closedBall]
      calc dist (η + t • Complex.I) ξ₀ ≤ dist (η + t • Complex.I) η + dist η ξ₀ := dist_triangle _ _ _
        _ ≤ t + r := by
            refine add_le_add ?_ h1
            rw [dist_eq_norm]
            simp [norm_smul, abs_of_pos ht.1]
        _ ≤ 2 * r := by linarith [ht.2]
    have e1 : (chartAt ℂ aN).symm (η + c + t • Complex.I) = g • U.liftMap j (η + t • Complex.I) := by
      have := heq (η + t • Complex.I) hη2
      rw [← this]
      congr 1
      ring
    have e2 : (chartAt ℂ aN).symm (η + c) = g • U.liftMap j η := hsymm η hη
    simp only [Function.comp_apply]
    rw [e1, e2, hEeq η hη]
    have e3 : ∀ x : Mt, (KSRecharted.toBase U.chartChoice (g • x)) = g • x := fun _ => rfl
    have e4 : ∀ u v : Mt, dist (f.toFun (g • u)) (f.toFun (g • v)) = dist (f.toFun u) (f.toFun v) := by
      intro u v
      rw [f.equivariant, f.equivariant]
      exact (A.rho g).dist_eq _ _
    change ENNReal.ofReal |dist (f.toFun (g • U.liftMap j (η + t • Complex.I)))
      (f.toFun (g • U.liftMap j η)) ^ 2 / t ^ 2 - _| = _
    rw [e4]
  · -- the energy bound
    intro S hS hSB
    set S' : Set ℂ := (fun ξ : ℂ => ξ - c) ⁻¹' S with hS'
    have hS'm : MeasurableSet S' := (measurable_sub_const c) hS
    have hS'B : S' ⊆ Bc := by
      intro ξ hξ
      have h1 : ξ - c ∈ B0 := hSB hξ
      rw [← hpre] at h1
      simpa using h1
    have hpre' : (fun η : ℂ => η + c) ⁻¹' S' = S := by
      ext η
      simp [hS']
    have hT := U.tile_energy_le f.locallyFiniteEnergy hN haj hconf hBcc hBct hS'm hS'B
    have himg : (U.adaptedChart a).symm '' S' = (fun η => g • U.liftMap j η) '' S := by
      ext x
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        refine ⟨ξ - c, hξ, ?_⟩
        have := hsymm (ξ - c) (hSB hξ)
        simp only [sub_add_cancel] at this
        exact this.symm
      · rintro ⟨η, hη, rfl⟩
        refine ⟨η + c, by simpa [hS'] using hη, hsymm η (hSB hη)⟩
    rw [himg] at hT
    refine le_trans (le_of_eq ?_) hT
    rw [← hMP.setLIntegral_comp_preimage_emb hemb _ S', hpre']
    refine setLIntegral_congr_fun hS fun η hη => ?_
    rw [hEeq η (hSB hη)]
  · -- measurability
    have h1 := (U.aemeasurable_angularEnergy hN haj hBcc hBct).comp_quasiMeasurePreserving hQMP
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hB0m] with η hη
    simp only [Function.comp_apply]
    rw [hsymm η hη]
  · -- null sets
    intro P hP
    obtain ⟨δM, hδM, hδMB⟩ := U.adaptedChart_symm_jacobian_lower_bound haj hconf hBcc hBct
    have hinjM : Set.InjOn (e.symm : ℂ → Mt) Bc := e.symm.injOn.mono (fun ξ hξ => hBct hξ)
    have hmdM : ∀ ξ ∈ Bc, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.symm : ℂ → Mt) ξ := fun ξ hξ =>
      U.mdifferentiableAt_adaptedChart_symm a (hBct hξ)
    have h1 := ks_ae_pullback_of_jacobian hBcc.isClosed.measurableSet hinjM hmdM hδM hδMB hP
    have h2 := hQMP.ae h1
    filter_upwards [h2, ae_restrict_mem hB0m] with η hη hηB
    rw [← hsymm η hηB]
    exact hη

end CoverTiles

theorem ks_exists_countable_cover {H : Set ℂ} (ρ : ℂ → ℝ) (hρ : ∀ ξ ∈ H, 0 < ρ ξ) :
    ∃ T : Set ℂ, T.Countable ∧ T ⊆ H ∧ H ⊆ ⋃ ξ ∈ T, Metric.ball ξ (ρ ξ) := by
  obtain ⟨T', hT', hT'eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun ξ : H => Metric.ball (ξ : ℂ) (ρ ξ)) (fun _ => Metric.isOpen_ball)
  refine ⟨Subtype.val '' T', hT'.image _, ?_, ?_⟩
  · rintro _ ⟨ξ, _, rfl⟩
    exact ξ.2
  · intro η hη
    have h1 : η ∈ ⋃ ξ : H, Metric.ball (ξ : ℂ) (ρ ξ) :=
      Set.mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hρ η hη)⟩
    rw [← hT'eq] at h1
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp h1
    obtain ⟨hξT, hηξ⟩ := Set.mem_iUnion.mp hξ
    exact Set.mem_iUnion₂.mpr ⟨ξ, ⟨ξ, hξT, rfl⟩, hηξ⟩

theorem ks_ae_restrict_of_local {H : Set ℂ} {p : ℂ → Prop}
    (h : ∀ ξ ∈ H, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ η ∂(volume : Measure ℂ).restrict (Metric.closedBall ξ r), p η) :
    ∀ᵐ η ∂(volume : Measure ℂ).restrict H, p η := by
  classical
  set ρ : ℂ → ℝ := fun ξ => if hξ : ξ ∈ H then (h ξ hξ).choose else 1 with hρdef
  have hρ : ∀ ξ ∈ H, 0 < ρ ξ ∧ ∀ᵐ η ∂(volume : Measure ℂ).restrict (Metric.closedBall ξ (ρ ξ)), p η := by
    intro ξ hξ
    simp only [hρdef, dif_pos hξ]
    exact (h ξ hξ).choose_spec
  obtain ⟨T, hT, hTH, hcov⟩ := ks_exists_countable_cover ρ (fun ξ hξ => (hρ ξ hξ).1)
  refine ae_restrict_of_ae_restrict_of_subset hcov ?_
  refine (ae_restrict_biUnion_iff _ hT _).mpr fun ξ hξ => ?_
  exact ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall (hρ ξ (hTH hξ)).2

theorem ks_aemeasurable_restrict_of_local {H : Set ℂ} {β : Type*} [MeasurableSpace β] {f : ℂ → β}
    (h : ∀ ξ ∈ H, ∃ r : ℝ, 0 < r ∧
      AEMeasurable f ((volume : Measure ℂ).restrict (Metric.closedBall ξ r))) :
    AEMeasurable f ((volume : Measure ℂ).restrict H) := by
  classical
  set ρ : ℂ → ℝ := fun ξ => if hξ : ξ ∈ H then (h ξ hξ).choose else 1 with hρdef
  have hρ : ∀ ξ ∈ H, 0 < ρ ξ ∧
      AEMeasurable f ((volume : Measure ℂ).restrict (Metric.closedBall ξ (ρ ξ))) := by
    intro ξ hξ
    simp only [hρdef, dif_pos hξ]
    exact (h ξ hξ).choose_spec
  obtain ⟨T, hT, hTH, hcov⟩ := ks_exists_countable_cover ρ (fun ξ hξ => (hρ ξ hξ).1)
  have : Countable T := hT.to_subtype
  have h1 : AEMeasurable f ((volume : Measure ℂ).restrict (⋃ ξ : T, Metric.closedBall (ξ : ℂ) (ρ ξ))) :=
    aemeasurable_iUnion_iff.mpr fun ξ => (hρ ξ (hTH ξ.2)).2
  refine h1.mono_set ?_
  intro η hη
  obtain ⟨ξ, hξT, hηξ⟩ := Set.mem_iUnion₂.mp (hcov hη)
  exact Set.mem_iUnion.mpr ⟨⟨ξ, hξT⟩, Metric.ball_subset_closedBall hηξ⟩

section CoverGlobal
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt] [SigmaCompactSpace Mt]
  {U : PuncturedSurfaceCover A Mt} {j : Fin n}

theorem PuncturedSurfaceCover.liftMap_ae (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) (g : FundamentalGroup A.surface.carrier A.basepoint) {P : Mt → Prop}
    (hP : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) Mt, P x) :
    ∀ᵐ η ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1), P (g • U.liftMap j η) := by
  refine ks_ae_restrict_of_local fun ξ hξ => ?_
  obtain ⟨r, hr⟩ := U.exists_isTile j hconf f hN g hξ
  exact ⟨r, hr.pos, hr.null P hP⟩

theorem PuncturedSurfaceCover.aemeasurable_angularEnergy_liftMap (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) (g : FundamentalGroup A.surface.carrier A.basepoint) :
    AEMeasurable (fun η => U.angularEnergy hN (g • U.liftMap j η))
      ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) := by
  refine ks_aemeasurable_restrict_of_local fun ξ hξ => ?_
  obtain ⟨r, hr⟩ := U.exists_isTile j hconf f hN g hξ
  exact ⟨r, hr.pos, hr.meas⟩

theorem PuncturedSurfaceCover.aestronglyMeasurable_section_liftMap (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) :
    AEStronglyMeasurable (fun η => f.toFun (U.liftMap j η))
      ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) := by
  have hfm : AEStronglyMeasurable f.toFun (riemannianVolume 𝓘(ℝ, ℂ) Mt) := by
    have := f.locallyFiniteEnergy.2.1
    simpa using this
  have hae := U.liftMap_ae hconf f hN 1 hfm.ae_eq_mk
  have hΨ : AEMeasurable (U.liftMap j) ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) :=
    (U.continuousOn_liftMap j).aemeasurable ks_isOpen_diskHalfCylinder_one.measurableSet
  have hsm : StronglyMeasurable (hfm.mk f.toFun ∘ hΨ.mk (U.liftMap j)) :=
    hfm.stronglyMeasurable_mk.comp_measurable hΨ.measurable_mk
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hae, hΨ.ae_eq_mk] with η h1 h2
  simp only [one_smul] at h1
  simp only [Function.comp_apply, ← h2, h1]

theorem PuncturedSurfaceCover.liftMap_limit (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) (g : FundamentalGroup A.surface.carrier A.basepoint) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ diskHalfCylinder 1) :
    Tendsto (fun t : ℝ => ∫⁻ η in K, ENNReal.ofReal
      |dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2 -
        U.angularEnergy hN (g • U.liftMap j η)|) (𝓝[>] 0) (𝓝 0) := by
  classical
  set F : ℝ → ℂ → ℝ≥0∞ := fun t η => ENNReal.ofReal
      |dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2 -
        U.angularEnergy hN (g • U.liftMap j η)| with hF
  set ρ : ℂ → ℝ := fun ξ => if hξ : ξ ∈ diskHalfCylinder 1 then
    (U.exists_isTile j hconf f hN g hξ).choose else 1 with hρdef
  have hρ : ∀ ξ ∈ diskHalfCylinder 1, U.IsTile j f hN g ξ (ρ ξ) := by
    intro ξ hξ
    simp only [hρdef, dif_pos hξ]
    exact (U.exists_isTile j hconf f hN g hξ).choose_spec
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun ξ => Metric.closedBall ξ (ρ ξ))
    (fun ξ hξ => Metric.closedBall_mem_nhds ξ (hρ ξ (hKH hξ)).pos)
  have hle : ∀ τ : ℝ, ∫⁻ η in K, F τ η ≤ ∑ ξ ∈ t, ∫⁻ η in Metric.closedBall ξ (ρ ξ), F τ η := by
    intro τ
    calc ∫⁻ η in K, F τ η ≤ ∫⁻ η in ⋃ ξ : (t : Set ℂ), Metric.closedBall (ξ : ℂ) (ρ ξ), F τ η := by
          refine lintegral_mono_set ?_
          intro η hη
          obtain ⟨ξ, hξt, hηξ⟩ := Set.mem_iUnion₂.mp (hcov hη)
          exact Set.mem_iUnion.mpr ⟨⟨ξ, hξt⟩, hηξ⟩
      _ ≤ ∑' ξ : (t : Set ℂ), ∫⁻ η in Metric.closedBall (ξ : ℂ) (ρ ξ), F τ η :=
          lintegral_iUnion_le _ _
      _ = ∑ ξ ∈ t, ∫⁻ η in Metric.closedBall ξ (ρ ξ), F τ η := by
          rw [tsum_fintype]
          exact Finset.sum_coe_sort t (fun ξ => ∫⁻ η in Metric.closedBall ξ (ρ ξ), F τ η)
  have hsum : Tendsto (fun τ : ℝ => ∑ ξ ∈ t, ∫⁻ η in Metric.closedBall ξ (ρ ξ), F τ η)
      (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum t (fun ξ hξ => (hρ ξ (hKH (htK ξ hξ))).limit)
    rw [Finset.sum_const_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) hle

theorem PuncturedSurfaceCover.liftMap_energy_le (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) (g : FundamentalGroup A.surface.carrier A.basepoint) {S : Set ℂ} (hS : MeasurableSet S)
    (hSH : S ⊆ diskHalfCylinder 1) (hinj : Set.InjOn (U.liftMap j) S) :
    ∫⁻ η in S, ENNReal.ofReal (U.angularEnergy hN (g • U.liftMap j η)) ≤
      ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy ((fun η => g • U.liftMap j η) '' S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set ρ : ℂ → ℝ := fun ξ => if hξ : ξ ∈ diskHalfCylinder 1 then
    (U.exists_isTile j hconf f hN g hξ).choose else 1 with hρdef
  have hρ : ∀ ξ ∈ diskHalfCylinder 1, U.IsTile j f hN g ξ (ρ ξ) := by
    intro ξ hξ
    simp only [hρdef, dif_pos hξ]
    exact (U.exists_isTile j hconf f hN g hξ).choose_spec
  obtain ⟨T, hT, hTH, hcov⟩ := ks_exists_countable_cover ρ (fun ξ hξ => (hρ ξ hξ).pos)
  have hTne : T.Nonempty := by
    obtain ⟨η, hη⟩ := hne
    obtain ⟨ξ, hξT, _⟩ := Set.mem_iUnion₂.mp (hcov (hSH hη))
    exact ⟨ξ, hξT⟩
  obtain ⟨en, hen⟩ := hT.exists_eq_range hTne
  have henH : ∀ m, en m ∈ diskHalfCylinder 1 := fun m => hTH (hen ▸ Set.mem_range_self m)
  set B : ℕ → Set ℂ := fun m => Metric.closedBall (en m) (ρ (en m)) with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m => Metric.isClosed_closedBall.measurableSet
  set Sm : ℕ → Set ℂ := fun m => S ∩ disjointed B m with hSm
  have hSmm : ∀ m, MeasurableSet (Sm m) := fun m => hS.inter (MeasurableSet.disjointed hBm m)
  have hSmdisj : Pairwise (Function.onFun Disjoint Sm) := fun m k hmk =>
    ((disjoint_disjointed B) hmk).mono Set.inter_subset_right Set.inter_subset_right
  have hSmB : ∀ m, Sm m ⊆ B m := fun m => Set.inter_subset_right.trans (disjointed_subset B m)
  have hSmS : ∀ m, Sm m ⊆ S := fun m => Set.inter_subset_left
  have hunion : ⋃ m, Sm m = S := by
    rw [hSm, ← Set.inter_iUnion, iUnion_disjointed]
    refine Set.inter_eq_left.mpr ?_
    intro η hη
    obtain ⟨ξ, hξT, hηξ⟩ := Set.mem_iUnion₂.mp (hcov (hSH hη))
    rw [hen] at hξT
    obtain ⟨m, rfl⟩ := hξT
    exact Set.mem_iUnion.mpr ⟨m, Metric.ball_subset_closedBall hηξ⟩
  set ψ : ℂ → Mt := fun η => g • U.liftMap j η with hψ
  have : ContinuousConstSMul (FundamentalGroup A.surface.carrier A.basepoint) Mt :=
    U.quotientCover.toContinuousConstSMul
  have hψc : ContinuousOn ψ S := ((U.continuousOn_liftMap j).mono hSH).const_smul g
  have hψinj : Set.InjOn ψ S := by
    intro a ha b hb hab
    exact hinj ha hb (smul_left_cancel g hab)
  have himgm : ∀ m, MeasurableSet (ψ '' Sm m) := fun m =>
    (hSmm m).image_of_continuousOn_injOn (hψc.mono (hSmS m)) (hψinj.mono (hSmS m))
  have himgdisj : Pairwise (Function.onFun Disjoint fun m => ψ '' Sm m) := by
    intro m k hmk
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have : b = a := hψinj (hSmS k hb) (hSmS m ha) hab
    subst this
    exact Set.disjoint_left.mp (hSmdisj hmk) ha hb
  have himg : ψ '' S = ⋃ m, ψ '' Sm m := by
    rw [← Set.image_iUnion, hunion]
  rw [ksEnergy_union, himg, lintegral_iUnion himgm himgdisj]
  conv_lhs => rw [← hunion]
  rw [lintegral_iUnion hSmm hSmdisj]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have := (hρ (en m) (henH m)).energy (Sm m) (hSmm m) (hSmB m)
  rw [ksEnergy_union] at this
  exact this

end CoverGlobal

section CoverInvariance
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt] [SigmaCompactSpace Mt]
  {U : PuncturedSurfaceCover A Mt} {j : Fin n}

/-- Measurability of the angular difference quotients on sets whose translate stays in the
half cylinder. -/
theorem PuncturedSurfaceCover.aemeasurable_quotient (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) {B : Set ℂ} (v : ℂ) (t : ℝ)
    (hBH : B ⊆ diskHalfCylinder 1) (hBv : B ⊆ (fun η : ℂ => η + v) ⁻¹' diskHalfCylinder 1) :
    AEMeasurable (fun η => dist (f.toFun (U.liftMap j (η + v))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2)
      ((volume : Measure ℂ).restrict B) := by
  have hfΨ := U.aestronglyMeasurable_section_liftMap hconf f hN
  have hMP : MeasurePreserving (fun η : ℂ => η + v) volume volume :=
    measurePreserving_add_right volume v
  have hemb : MeasurableEmbedding (fun η : ℂ => η + v) :=
    (MeasurableEquiv.addRight v).measurableEmbedding
  have hQMP : QuasiMeasurePreserving (fun η : ℂ => η + v)
      ((volume : Measure ℂ).restrict B) ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) :=
    (hMP.restrict_preimage_emb hemb (diskHalfCylinder 1)).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hBv le_rfl))
  have h1 : AEStronglyMeasurable (fun η => f.toFun (U.liftMap j (η + v)))
      ((volume : Measure ℂ).restrict B) := hfΨ.comp_quasiMeasurePreserving hQMP
  have h2 : AEStronglyMeasurable (fun η => f.toFun (U.liftMap j η))
      ((volume : Measure ℂ).restrict B) := hfΨ.mono_set hBH
  exact ((h1.dist h2).aemeasurable.pow_const 2).div_const _

/-- The angular energy is invariant under the deck group along the lift, almost everywhere. -/
theorem PuncturedSurfaceCover.angularEnergy_smul_ae (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) (g : FundamentalGroup A.surface.carrier A.basepoint) :
    ∀ᵐ η ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1),
      U.angularEnergy hN (g • U.liftMap j η) = U.angularEnergy hN (U.liftMap j η) := by
  refine ks_ae_restrict_of_local fun ξ₀ hξ₀ => ?_
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ks_isOpen_diskHalfCylinder_one.mem_nhds hξ₀)
  refine ⟨ρ / 2, by positivity, ?_⟩
  set B := Metric.closedBall ξ₀ (ρ / 2) with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBH : B ⊆ diskHalfCylinder 1 :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hρsub
  set a : ℂ → ℝ := fun η => U.angularEnergy hN (g • U.liftMap j η) with ha
  set b : ℂ → ℝ := fun η => U.angularEnergy hN ((1 : FundamentalGroup A.surface.carrier A.basepoint) •
    U.liftMap j η) with hb
  have La := U.liftMap_limit hconf f hN g hBc hBH
  have Lb := U.liftMap_limit hconf f hN 1 hBc hBH
  have ham : AEMeasurable a ((volume : Measure ℂ).restrict B) :=
    (U.aemeasurable_angularEnergy_liftMap hconf f hN g).mono_set hBH
  have hbm : AEMeasurable b ((volume : Measure ℂ).restrict B) :=
    (U.aemeasurable_angularEnergy_liftMap hconf f hN 1).mono_set hBH
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫⁻ η in B, ENNReal.ofReal |a η - b η| ≤
      (∫⁻ η in B, ENNReal.ofReal
        |dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2 -
          a η|) + ∫⁻ η in B, ENNReal.ofReal
        |dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2 -
          b η| := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 2 by positivity)] with t ht
    have hBv : B ⊆ (fun η : ℂ => η + t • Complex.I) ⁻¹' diskHalfCylinder 1 := by
      intro η hη
      show η + t • Complex.I ∈ diskHalfCylinder 1
      refine hρsub ?_
      have h1 : dist η ξ₀ ≤ ρ / 2 := hη
      rw [Metric.mem_closedBall]
      calc dist (η + t • Complex.I) ξ₀ ≤ dist (η + t • Complex.I) η + dist η ξ₀ := dist_triangle _ _ _
        _ ≤ t + ρ / 2 := by
            refine add_le_add ?_ h1
            rw [dist_eq_norm]
            simp [abs_of_pos ht.1]
        _ ≤ ρ := by linarith [ht.2]
    have hQ := U.aemeasurable_quotient hconf f hN (t • Complex.I) t hBH hBv
    have hmeas : AEMeasurable (fun η => ENNReal.ofReal
        |dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2 -
          a η|) ((volume : Measure ℂ).restrict B) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (continuous_abs.measurable.comp_aemeasurable (hQ.sub ham))
    rw [← lintegral_add_left' hmeas]
    refine lintegral_mono fun η => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := abs_sub_le (a η)
      (dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2) (b η)
    rw [abs_sub_comm (a η)
      (dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2)] at h3
    exact h3
  have hzero : ∫⁻ η in B, ENNReal.ofReal |a η - b η| = 0 := by
    have hlim := La.add Lb
    rw [add_zero] at hlim
    exact le_antisymm (ge_of_tendsto hlim hbound) bot_le
  have hae : (fun η => ENNReal.ofReal |a η - b η|) =ᵐ[(volume : Measure ℂ).restrict B] 0 :=
    (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (ham.sub hbm)))).mp hzero
  filter_upwards [hae] with η hη
  have h0 : |a η - b η| ≤ 0 := ENNReal.ofReal_eq_zero.mp hη
  have h1 : a η = b η := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
  simpa [ha, hb] using h1

end CoverInvariance

/-- The fundamental rectangle `s₁ ≤ re ≤ s₂`, `0 ≤ im < 2π` in the logarithmic coordinate. -/
def ksRect (s₁ s₂ : ℝ) : Set ℂ :=
  {η | s₁ ≤ η.re ∧ η.re ≤ s₂ ∧ 0 ≤ η.im ∧ η.im < 2 * Real.pi}

theorem ks_measurableSet_ksRect (s₁ s₂ : ℝ) : MeasurableSet (ksRect s₁ s₂) := by
  have h1 : MeasurableSet {η : ℂ | s₁ ≤ η.re} := measurableSet_le measurable_const Complex.measurable_re
  have h2 : MeasurableSet {η : ℂ | η.re ≤ s₂} := measurableSet_le Complex.measurable_re measurable_const
  have h3 : MeasurableSet {η : ℂ | 0 ≤ η.im} := measurableSet_le measurable_const Complex.measurable_im
  have h4 : MeasurableSet {η : ℂ | η.im < 2 * Real.pi} :=
    measurableSet_lt Complex.measurable_im measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem ks_volume_ksRect {s₁ s₂ : ℝ} :
    (volume : Measure ℂ) (ksRect s₁ s₂) = ENNReal.ofReal (s₂ - s₁) * ENNReal.ofReal (2 * Real.pi) := by
  have h : ksRect s₁ s₂ = Complex.measurableEquivRealProd ⁻¹'
      (Set.Icc s₁ s₂ ×ˢ Set.Ico 0 (2 * Real.pi)) := by
    ext η
    simp [ksRect, Complex.measurableEquivRealProd, and_assoc]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Ico).nullMeasurableSet), Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Ico, sub_zero]

/-- Integrals of a `2πi`-periodic function over vertically shifted fundamental rectangles
agree. -/
theorem ks_lintegral_shift {G : ℂ → ℝ≥0∞} {s₁ s₂ τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 * Real.pi)
    (hper : ∀ η : ℂ, s₁ ≤ η.re → η.re ≤ s₂ → G (η + ksPeriod) = G η) :
    ∫⁻ η in ksRect s₁ s₂, G (η + τ • Complex.I) = ∫⁻ η in ksRect s₁ s₂, G η := by
  set R := ksRect s₁ s₂ with hR
  set C1 : Set ℂ := {η | η.im < 2 * Real.pi - τ} with hC1
  set C2 : Set ℂ := {η | τ ≤ η.im} with hC2
  have hC1m : MeasurableSet C1 := measurableSet_lt Complex.measurable_im measurable_const
  have hC2m : MeasurableSet C2 := measurableSet_le measurable_const Complex.measurable_im
  rw [← lintegral_inter_add_diff (fun η => G (η + τ • Complex.I)) R hC1m,
    ← lintegral_inter_add_diff G R hC2m]
  congr 1
  · -- the part that does not wrap around
    have hMP : MeasurePreserving (fun η : ℂ => η + τ • Complex.I) volume volume :=
      measurePreserving_add_right volume _
    have hemb : MeasurableEmbedding (fun η : ℂ => η + τ • Complex.I) :=
      (MeasurableEquiv.addRight _).measurableEmbedding
    have hpre : (fun η : ℂ => η + τ • Complex.I) ⁻¹' (R ∩ C2) = R ∩ C1 := by
      ext η
      simp only [Set.mem_preimage, Set.mem_inter_iff, hR, ksRect, hC1, hC2, Set.mem_setOf_eq,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re,
        Complex.I_im, smul_eq_mul, mul_zero, mul_one, add_zero]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, by linarith⟩
    rw [← hpre]
    exact hMP.setLIntegral_comp_preimage_emb hemb G (R ∩ C2)
  · -- the part that wraps around
    have hMP : MeasurePreserving (fun η : ℂ => η + (τ • Complex.I - ksPeriod)) volume volume :=
      measurePreserving_add_right volume _
    have hemb : MeasurableEmbedding (fun η : ℂ => η + (τ • Complex.I - ksPeriod)) :=
      (MeasurableEquiv.addRight _).measurableEmbedding
    have hpre : (fun η : ℂ => η + (τ • Complex.I - ksPeriod)) ⁻¹' (R \ C2) = R \ C1 := by
      ext η
      simp only [Set.mem_preimage, Set.mem_diff, hR, ksRect, hC1, hC2, Set.mem_setOf_eq,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
        Complex.smul_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one, ksPeriod,
        sub_zero, add_zero, not_le, not_lt]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, by linarith⟩
    rw [← hpre, ← hMP.setLIntegral_comp_preimage_emb hemb G (R \ C2), hpre]
    refine setLIntegral_congr_fun ((ks_measurableSet_ksRect s₁ s₂).diff hC1m) fun η hη => ?_
    have h := hper (η + (τ • Complex.I - ksPeriod))
      (by simpa [ksPeriod] using hη.1.1) (by simpa [ksPeriod] using hη.1.2.1)
    rw [← h]
    congr 1
    ring

section CoverTelescope
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt] [SigmaCompactSpace Mt]
  {U : PuncturedSurfaceCover A Mt} {j : Fin n}

theorem PuncturedSurfaceCover.aemeasurable_quotient₂ (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) {B : Set ℂ} (v w : ℂ) (t : ℝ)
    (hBv : B ⊆ (fun η : ℂ => η + v) ⁻¹' diskHalfCylinder 1)
    (hBw : B ⊆ (fun η : ℂ => η + w) ⁻¹' diskHalfCylinder 1) :
    AEMeasurable (fun η => dist (f.toFun (U.liftMap j (η + v))) (f.toFun (U.liftMap j (η + w))) ^ 2 /
      t ^ 2) ((volume : Measure ℂ).restrict B) := by
  have hfΨ := U.aestronglyMeasurable_section_liftMap hconf f hN
  have hQMP : ∀ u : ℂ, B ⊆ (fun η : ℂ => η + u) ⁻¹' diskHalfCylinder 1 →
      QuasiMeasurePreserving (fun η : ℂ => η + u)
      ((volume : Measure ℂ).restrict B) ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) :=
    fun u hu =>
    ((measurePreserving_add_right volume u).restrict_preimage_emb
      (MeasurableEquiv.addRight u).measurableEmbedding
      (diskHalfCylinder 1)).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hu le_rfl))
  have h1 : AEStronglyMeasurable (fun η => f.toFun (U.liftMap j (η + v)))
      ((volume : Measure ℂ).restrict B) := hfΨ.comp_quasiMeasurePreserving (hQMP v hBv)
  have h2 : AEStronglyMeasurable (fun η => f.toFun (U.liftMap j (η + w)))
      ((volume : Measure ℂ).restrict B) := hfΨ.comp_quasiMeasurePreserving (hQMP w hBw)
  exact ((h1.dist h2).aemeasurable.pow_const 2).div_const _

theorem PuncturedSurfaceCover.section_liftMap_period (f : PuncturedSurfaceSection U) (η : ℂ) (hη : η ∈ diskHalfCylinder 1) :
    f.toFun (U.liftMap j (η + ksPeriod)) = A.peripheral j (f.toFun (U.liftMap j η)) := by
  rw [U.liftMap_period j hη]
  exact f.equivariant (A.peripheralLoop j) (U.liftMap j η)

/-- The telescoping estimate along a lifted circle. -/
theorem PuncturedSurfaceCover.telescope (f : PuncturedSurfaceSection U) (η : ℂ) (hη : η ∈ diskHalfCylinder 1) (N : ℕ) (hN0 : 0 < N) :
    Metric.translationLength (A.peripheral j) ^ 2 / N ≤
      ∑ k ∈ Finset.range N,
        dist (f.toFun (U.liftMap j (η + ((k : ℝ) * (2 * Real.pi / N)) • Complex.I +
          (2 * Real.pi / N) • Complex.I)))
          (f.toFun (U.liftMap j (η + ((k : ℝ) * (2 * Real.pi / N)) • Complex.I))) ^ 2 := by
  set t : ℝ := 2 * Real.pi / N with ht
  set P : ℕ → Z := fun k => f.toFun (U.liftMap j (η + ((k : ℝ) * t) • Complex.I)) with hP
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have h0 : P 0 = f.toFun (U.liftMap j η) := by simp [hP]
  have hNt : ((N : ℝ) * t) • Complex.I = ksPeriod := by
    have : (N : ℝ) * t = 2 * Real.pi := by rw [ht]; field_simp
    rw [this]
    apply Complex.ext <;> simp [ksPeriod]
  have hPN : P N = A.peripheral j (f.toFun (U.liftMap j η)) := by
    simp only [hP]
    rw [hNt]
    exact PuncturedSurfaceCover.section_liftMap_period f η hη
  have hL : Metric.translationLength (A.peripheral j) ≤ dist (P 0) (P N) := by
    rw [h0, hPN]
    exact csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩ ⟨_, rfl⟩
  have hL0 : 0 ≤ Metric.translationLength (A.peripheral j) :=
    Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact dist_nonneg)
  have hsum := dist_le_range_sum_dist P N
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun k => dist (P k) (P (k + 1)))
  rw [Finset.card_range] at hcs
  have h1 : Metric.translationLength (A.peripheral j) ^ 2 ≤
      N * ∑ k ∈ Finset.range N, dist (P k) (P (k + 1)) ^ 2 :=
    (pow_le_pow_left₀ hL0 (hL.trans hsum) 2).trans hcs
  have h2 : ∀ k : ℕ, dist (f.toFun (U.liftMap j (η + ((k : ℝ) * t) • Complex.I + t • Complex.I)))
      (f.toFun (U.liftMap j (η + ((k : ℝ) * t) • Complex.I))) = dist (P k) (P (k + 1)) := by
    intro k
    rw [dist_comm]
    simp only [hP]
    congr 3
    push_cast
    rw [add_mul, one_mul, add_smul, add_assoc]
  simp only [h2]
  rw [div_le_iff₀ hNpos]
  linarith

/-- Circle lower bound for the angular energy over a fundamental rectangle. -/
theorem PuncturedSurfaceCover.rect_energy_ge (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    ENNReal.ofReal ((s₂ - s₁) * A.energy j) ≤
      ∫⁻ η in ksRect s₁ s₂, ENNReal.ofReal (U.angularEnergy hN (U.liftMap j η)) := by
  set R := ksRect s₁ s₂ with hR
  have hRm : MeasurableSet R := ks_measurableSet_ksRect s₁ s₂
  have hRH : R ⊆ diskHalfCylinder 1 := fun η hη =>
    ks_mem_diskHalfCylinder_one.mpr (lt_of_lt_of_le hs₁ hη.1)
  set K : Set ℂ := Set.Icc s₁ s₂ ×ℂ Set.Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKH : K ⊆ diskHalfCylinder 1 := fun η hη =>
    ks_mem_diskHalfCylinder_one.mpr (lt_of_lt_of_le hs₁ (Complex.mem_reProdIm.mp hη).1.1)
  have hRK : R ⊆ K := fun η hη =>
    Complex.mem_reProdIm.mpr ⟨⟨hη.1, hη.2.1⟩, ⟨hη.2.2.1, hη.2.2.2.le⟩⟩
  have Lim := U.liftMap_limit hconf f hN 1 hKc hKH
  simp only [one_smul] at Lim
  set L := Metric.translationLength (A.peripheral j) with hL
  set X : ℝ := (s₂ - s₁) * A.energy j with hX
  have hℰm : AEMeasurable (fun η => ENNReal.ofReal (U.angularEnergy hN (U.liftMap j η)))
      ((volume : Measure ℂ).restrict R) := by
    have := (U.aemeasurable_angularEnergy_liftMap hconf f hN 1).mono_set hRH
    simp only [one_smul] at this
    exact ENNReal.measurable_ofReal.comp_aemeasurable this
  -- the key estimate for the difference quotients at step `2π / (N + 1)`
  have hkey : ∀ N : ℕ, ENNReal.ofReal X ≤ ∫⁻ η in R, ENNReal.ofReal
      (dist (f.toFun (U.liftMap j (η + (2 * Real.pi / (N + 1 : ℕ)) • Complex.I)))
        (f.toFun (U.liftMap j η)) ^ 2 / (2 * Real.pi / (N + 1 : ℕ)) ^ 2) := by
    intro N
    set N' : ℕ := N + 1 with hN'
    have hN'pos : (0 : ℝ) < N' := by positivity
    set t : ℝ := 2 * Real.pi / N' with ht
    have htpos : 0 < t := by positivity
    set G : ℂ → ℝ≥0∞ := fun η => ENNReal.ofReal
      (dist (f.toFun (U.liftMap j (η + t • Complex.I))) (f.toFun (U.liftMap j η)) ^ 2 / t ^ 2) with hG
    have hmemH : ∀ η : ℂ, s₁ ≤ η.re → ∀ τ : ℝ, η + τ • Complex.I ∈ diskHalfCylinder 1 := by
      intro η hη τ
      rw [ks_mem_diskHalfCylinder_one]
      simpa using lt_of_lt_of_le hs₁ hη
    have hper : ∀ η : ℂ, s₁ ≤ η.re → η.re ≤ s₂ → G (η + ksPeriod) = G η := by
      intro η hη1 _
      have hηH : η ∈ diskHalfCylinder 1 := ks_mem_diskHalfCylinder_one.mpr (lt_of_lt_of_le hs₁ hη1)
      simp only [hG]
      have e1 : η + ksPeriod + t • Complex.I = η + t • Complex.I + ksPeriod := by ring
      rw [e1, PuncturedSurfaceCover.section_liftMap_period f _ (hmemH η hη1 t),
        PuncturedSurfaceCover.section_liftMap_period f η hηH, (A.peripheral j).dist_eq]
    have hshift : ∀ k ∈ Finset.range N', ∫⁻ η in R, G (η + ((k : ℝ) * t) • Complex.I) =
        ∫⁻ η in R, G η := by
      intro k hk
      have hk' : (k : ℝ) ≤ N' := by exact_mod_cast (Finset.mem_range.mp hk).le
      refine ks_lintegral_shift (by positivity) ?_ hper
      calc (k : ℝ) * t ≤ N' * t := by gcongr
        _ = 2 * Real.pi := by rw [ht]; field_simp
    have hmeas : ∀ k ∈ Finset.range N', AEMeasurable (fun η => G (η + ((k : ℝ) * t) • Complex.I))
        ((volume : Measure ℂ).restrict R) := by
      intro k _
      have h := U.aemeasurable_quotient₂ hconf f hN (B := R)
        (((k : ℝ) * t) • Complex.I + t • Complex.I) (((k : ℝ) * t) • Complex.I) t
        (fun η hη => by
          have := hmemH (η + ((k : ℝ) * t) • Complex.I) (by simpa using hη.1) t
          simpa [add_assoc] using this)
        (fun η hη => hmemH η hη.1 _)
      have h2 := ENNReal.measurable_ofReal.comp_aemeasurable h
      refine h2.congr (Eventually.of_forall fun η => ?_)
      simp only [hG, Function.comp_apply, add_assoc]
    have hsum : (N' : ℝ≥0∞) * ∫⁻ η in R, G η =
        ∫⁻ η in R, ∑ k ∈ Finset.range N', G (η + ((k : ℝ) * t) • Complex.I) := by
      rw [lintegral_finsetSum' _ hmeas, Finset.sum_congr rfl hshift, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hpt : ∀ η ∈ R, ENNReal.ofReal (L ^ 2 / N' / t ^ 2) ≤
        ∑ k ∈ Finset.range N', G (η + ((k : ℝ) * t) • Complex.I) := by
      intro η hη
      simp only [hG]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← Finset.sum_div]
      refine ENNReal.ofReal_le_ofReal ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact PuncturedSurfaceCover.telescope f η (hRH hη) N' (by positivity)
    have h1 : ENNReal.ofReal (L ^ 2 / N' / t ^ 2) * volume R ≤ (N' : ℝ≥0∞) * ∫⁻ η in R, G η := by
      rw [hsum, ← setLIntegral_const]
      exact setLIntegral_mono' hRm hpt
    rw [ks_volume_ksRect, ← ENNReal.ofReal_mul (sub_nonneg.mpr hs),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : L ^ 2 / N' / t ^ 2 * ((s₂ - s₁) * (2 * Real.pi)) = N' * X := by
      rw [hX, A.energy_eq j, ht, ← hL]
      field_simp
    rw [h2, ENNReal.ofReal_mul hN'pos.le, ENNReal.ofReal_natCast] at h1
    have hN0 : (N' : ℝ≥0∞) ≠ 0 := by simp [hN']
    have hNt : (N' : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N'
    calc ENNReal.ofReal X = (N' : ℝ≥0∞)⁻¹ * ((N' : ℝ≥0∞) * ENNReal.ofReal X) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
      _ ≤ (N' : ℝ≥0∞)⁻¹ * ((N' : ℝ≥0∞) * ∫⁻ η in R, G η) := by gcongr
      _ = ∫⁻ η in R, G η := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]
  -- pass to the limit
  have hu : Tendsto (fun N : ℕ => 2 * Real.pi / (N + 1 : ℕ)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => ?_⟩
    · exact (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
    · exact Set.mem_Ioi.mpr (by positivity)
  have hlim := (tendsto_const_nhds (x := ∫⁻ η in R, ENNReal.ofReal
    (U.angularEnergy hN (U.liftMap j η)))).add (Lim.comp hu)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  refine (hkey N).trans ?_
  simp only [Function.comp_apply]
  refine le_trans ?_ (add_le_add_right (lintegral_mono_set hRK) _)
  rw [← lintegral_add_left' hℰm]
  refine lintegral_mono fun η => ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [le_abs_self (dist (f.toFun (U.liftMap j (η + (2 * Real.pi / ((N + 1 : ℕ) : ℝ)) • Complex.I)))
    (f.toFun (U.liftMap j η)) ^ 2 / (2 * Real.pi / ((N + 1 : ℕ) : ℝ)) ^ 2 -
      U.angularEnergy hN (U.liftMap j η))]

end CoverTelescope

theorem ks_measurableSet_inter_preimage {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {ψ : ℂ → β} {B : Set ℂ} (hBm : MeasurableSet B) (hc : ContinuousOn ψ B)
    {Z : Set β} (hZ : MeasurableSet Z) : MeasurableSet (B ∩ ψ ⁻¹' Z) := by
  have hm : Measurable (B.domRestrict ψ) := (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have h3 := (MeasurableEmbedding.subtype_coe hBm).measurableSet_image.mpr (hm hZ)
  convert h3 using 1
  ext ξ
  simp [Set.domRestrict, and_comm]

theorem ks_exp_neg_injOn_ksRect {s₁ s₂ : ℝ} {η η' : ℂ} (hη : η ∈ ksRect s₁ s₂)
    (hη' : η' ∈ ksRect s₁ s₂) (h : Complex.exp (-η) = Complex.exp (-η')) : η = η' := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hm
  simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    zero_add] at him
  have h1 := hη.2.2.1
  have h2 := hη.2.2.2
  have h3 := hη'.2.2.1
  have h4 := hη'.2.2.2
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    have hlt : ((m : ℝ)) * (2 * Real.pi) < 1 * (2 * Real.pi) := by nlinarith
    have hgt : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by nlinarith
    have hm1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right hlt (by positivity)
    have hm2 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right hgt (by positivity)
    have hm1' : m < 1 := by exact_mod_cast hm1
    have hm2' : -1 < m := by exact_mod_cast hm2
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  exact neg_injective hm

section CoverFinal
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt] [SigmaCompactSpace Mt]
  {U : PuncturedSurfaceCover A Mt} {j : Fin n}

theorem PuncturedSurfaceCover.smul_eq_self_imp (U : PuncturedSurfaceCover A Mt)
    {g : FundamentalGroup A.surface.carrier A.basepoint} {x : Mt} (h : g • x = x) : g = 1 := by
  obtain ⟨W, hW, hWg⟩ := U.quotientCover.disjoint x
  exact hWg g ⟨x, ⟨x, mem_of_mem_nhds hW, h⟩, mem_of_mem_nhds hW⟩

/-- The angular energy over a fundamental rectangle is dominated by the energy of the section
over any region of the base containing the image of the rectangle, measured on any fundamental
domain. -/
theorem PuncturedSurfaceCover.rect_energy_le_fundamentalDomain (hconf : U.IsConformalOver j) (f : PuncturedSurfaceSection U) (hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice)) {F : Set Mt}
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) {V : Set M}
    (hV : ∀ η ∈ ksRect s₁ s₂, (U.projection (U.liftMap j η) : M) ∈ V) :
    ∫⁻ η in ksRect s₁ s₂, ENNReal.ofReal (U.angularEnergy hN (U.liftMap j η)) ≤
      ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy
        ((fun x : Mt => (U.projection x : M)) ⁻¹' V ∩ F) := by
  have hcount : Countable (FundamentalGroup A.surface.carrier A.basepoint) :=
    ksDescent_countableGroup U.quotientCover (U.liftMap j 0)
  have hsmul : ContinuousConstSMul (FundamentalGroup A.surface.carrier A.basepoint) Mt :=
    U.quotientCover.toContinuousConstSMul
  set R := ksRect s₁ s₂ with hR
  have hRm : MeasurableSet R := ks_measurableSet_ksRect s₁ s₂
  have hRH : R ⊆ diskHalfCylinder 1 := fun η hη =>
    ks_mem_diskHalfCylinder_one.mpr (lt_of_lt_of_le hs₁ hη.1)
  have hΨinj : Set.InjOn (U.liftMap j) R := by
    intro η hη η' hη' h
    refine ks_exp_neg_injOn_ksRect hη hη' ?_
    rw [← (U.liftMap_proj j (hRH hη)).2, ← (U.liftMap_proj j (hRH hη')).2, h]
  obtain ⟨F₀, hF₀F, hF₀m, hF₀ae⟩ := hF.nullMeasurableSet.exists_measurable_subset_ae_eq
  set ψ : FundamentalGroup A.surface.carrier A.basepoint → ℂ → Mt :=
    fun g η => g • U.liftMap j η with hψ
  have hψc : ∀ g, ContinuousOn (ψ g) R := fun g =>
    ((U.continuousOn_liftMap j).mono hRH).const_smul g
  set Ag : FundamentalGroup A.surface.carrier A.basepoint → Set ℂ :=
    fun g => R ∩ ψ g ⁻¹' F₀ with hAg
  have hAgm : ∀ g, MeasurableSet (Ag g) := fun g =>
    ks_measurableSet_inter_preimage hRm (hψc g) hF₀m
  have hAgR : ∀ g, Ag g ⊆ R := fun g => Set.inter_subset_left
  have hψinj : ∀ g, Set.InjOn (ψ g) R := by
    intro g a ha b hb hab
    exact hΨinj ha hb (smul_left_cancel g hab)
  have himgm : ∀ g, MeasurableSet (ψ g '' Ag g) := fun g =>
    (hAgm g).image_of_continuousOn_injOn ((hψc g).mono (hAgR g)) ((hψinj g).mono (hAgR g))
  have himgdisj : Pairwise (Function.onFun Disjoint fun g => ψ g '' Ag g) := by
    intro g g' hgg'
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨η, hη, rfl⟩ ⟨η', hη', hηη'⟩
    have hηR := hAgR g hη
    have hη'R := hAgR g' hη'
    have hproj : (U.projection (ψ g' η') : M) = (U.projection (ψ g η) : M) := by rw [hηη']
    simp only [hψ, U.projection_smul] at hproj
    have hexp : Complex.exp (-η') = Complex.exp (-η) := by
      rw [← (U.liftMap_proj j (hRH hη'R)).2, ← (U.liftMap_proj j (hRH hηR)).2, hproj]
    have heq : η' = η := ks_exp_neg_injOn_ksRect hη'R hηR hexp
    subst heq
    have h1 : (g⁻¹ * g') • U.liftMap j η' = U.liftMap j η' := by
      rw [mul_smul]
      simp only [hψ] at hηη'
      rw [hηη', inv_smul_smul]
    have h2 := U.smul_eq_self_imp h1
    exact hgg' (inv_mul_eq_one.mp h2)
  have hsub : (⋃ g, ψ g '' Ag g) ⊆ (fun x : Mt => (U.projection x : M)) ⁻¹' V ∩ F := by
    intro x hx
    obtain ⟨g, η, hη, rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨?_, hF₀F hη.2⟩
    simp only [Set.mem_preimage, hψ, U.projection_smul]
    exact hV η hη.1
  -- the union of the `Ag g` is conull in the rectangle
  have hcov : ∀ᵐ η ∂(volume : Measure ℂ).restrict R, ∃ g, η ∈ Ag g := by
    have h1 := U.liftMap_ae hconf f hN 1 hF.ae_covers
    have h2 : ∀ g : FundamentalGroup A.surface.carrier A.basepoint,
        ∀ᵐ η ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1),
          g • U.liftMap j η ∈ F → g • U.liftMap j η ∈ F₀ := fun g =>
      U.liftMap_ae hconf f hN g (hF₀ae.mem_iff.mono fun x hx => hx.mpr)
    have h3 := ae_all_iff.mpr h2
    have h4 := ae_restrict_of_ae_restrict_of_subset hRH (h1.and h3)
    filter_upwards [h4, ae_restrict_mem hRm] with η hη hηR
    obtain ⟨⟨g, hg⟩, hall⟩ := hη
    rw [one_smul] at hg
    exact ⟨g, hηR, hall g hg⟩
  have hRle : R ≤ᵐ[(volume : Measure ℂ)] ⋃ g, Ag g := by
    have := (ae_restrict_iff' hRm).mp hcov
    filter_upwards [this] with η hη hηR
    exact Set.mem_iUnion.mpr (hη hηR)
  have hS2 := fun g => U.angularEnergy_smul_ae hconf f hN g
  calc ∫⁻ η in R, ENNReal.ofReal (U.angularEnergy hN (U.liftMap j η))
      ≤ ∫⁻ η in ⋃ g, Ag g, ENNReal.ofReal (U.angularEnergy hN (U.liftMap j η)) :=
        lintegral_mono_set' hRle
    _ ≤ ∑' g, ∫⁻ η in Ag g, ENNReal.ofReal (U.angularEnergy hN (U.liftMap j η)) :=
        lintegral_iUnion_le _ _
    _ = ∑' g, ∫⁻ η in Ag g, ENNReal.ofReal (U.angularEnergy hN (g • U.liftMap j η)) := by
        refine tsum_congr fun g => ?_
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset ((hAgR g).trans hRH) (hS2 g)] with η hη
        rw [hη]
    _ ≤ ∑' g, ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy (ψ g '' Ag g) :=
        ENNReal.tsum_le_tsum fun g =>
          U.liftMap_energy_le hconf f hN g (hAgm g) ((hAgR g).trans hRH) (hΨinj.mono (hAgR g))
    _ = ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy (⋃ g, ψ g '' Ag g) := by
        rw [ksEnergy_union, lintegral_iUnion himgm himgdisj]
        rfl
    _ ≤ ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy
          ((fun x : Mt => (U.projection x : M)) ⁻¹' V ∩ F) := by
        rw [ksEnergy_union, ksEnergy_union]
        exact lintegral_mono_set hsub

end CoverFinal

end KSHelpers

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt} {F : Set Mt}

/-- The upstairs metric is in the chart conformal class over each puncture disk. -/
def PuncturedSurfaceCover.IsConformalOnPunctureDisks (U : PuncturedSurfaceCover A Mt) : Prop :=
  ∀ (j : Fin n) (x : Mt), (U.projection x : M) ∈ A.surface.disk j 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓘(ℝ, ℂ)) x,
      ‖(mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Mt => A.surface.coordinate j (U.projection y : M)) x v : ℂ)‖ ^ 2 =
          c * inner ℝ v v

/-- Core energy with the peripheral circle energies subtracted in logarithmic radius. -/
noncomputable def PuncturedSurfaceSection.modifiedEnergy (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (T : ℝ) : EReal :=
  (f.coreEnergy hF (Real.exp (-T)) : EReal) - ((T * ∑ j : Fin n, A.energy j : ℝ) : EReal)

/-- The open coordinate annulus `r₂ < |z_j| < r₁` about the `j`-th puncture. -/
def PuncturedRiemannSurface.coordAnnulus (S : PuncturedRiemannSurface M n) (j : Fin n)
    (r₂ r₁ : ℝ) : Set M :=
  (S.coordinate j).source ∩ (S.coordinate j) ⁻¹' {z : ℂ | r₂ < ‖z‖ ∧ ‖z‖ < r₁}

theorem PuncturedRiemannSurface.isOpen_coordAnnulus (S : PuncturedRiemannSurface M n) (j : Fin n)
    (r₂ r₁ : ℝ) : IsOpen (S.coordAnnulus j r₂ r₁) :=
  (S.coordinate j).continuousOn.isOpen_inter_preimage (S.coordinate j).open_source
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

/-- Per-puncture annular lower bound (the analytic heart of the node): the energy of the
section over the coordinate annulus `e^{-T₂} < |z_j| < e^{-T₁}` is at least the circle energy
times the logarithmic width. -/
theorem PuncturedSurfaceSection.annulusEnergy_ge (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (_hconf : U.IsConformalOnPunctureDisks)
    (j : Fin n) {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂) :
    ENNReal.ofReal ((T₂ - T₁) * A.energy j) ≤
      ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy
        ((fun x : Mt => (U.projection x : M)) ⁻¹'
          (A.surface.coordAnnulus j (Real.exp (-T₂)) (Real.exp (-T₁))) ∩ F) := by
  rcases h₁₂.eq_or_lt with heq | hlt
  · subst heq
    simp
  haveI : LocallyCompactSpace Mt := ChartedSpace.locallyCompactSpace ℂ Mt
  haveI : SigmaCompactSpace Mt := inferInstance
  have hconf' : U.IsConformalOver j := by
    intro y hy
    refine _hconf j y ⟨hy, ?_⟩
    have := (A.surface.coordinate j).map_source hy
    rw [A.surface.target_eq j] at this
    exact this
  obtain ⟨hcomp, _⟩ :=
    KSRecharted.form_transfer U.chartChoice U.rechartDiffeo f.locallyFiniteEnergy
  have hN : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Set.univ : Set (KSRecharted U.chartChoice))
      (f.toFun ∘ KSRecharted.toBase U.chartChoice) := by
    rw [Set.preimage_univ] at hcomp
    exact hcomp
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) ((T₂ - T₁) / 2),
      ENNReal.ofReal ((T₂ - T₁ - 2 * ε) * A.energy j) ≤
        ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy
          ((fun x : Mt => (U.projection x : M)) ⁻¹'
            (A.surface.coordAnnulus j (Real.exp (-T₂)) (Real.exp (-T₁))) ∩ F) := by
    intro ε hε
    have hs₁ : 0 < T₁ + ε := by linarith [hε.1]
    have hs : T₁ + ε ≤ T₂ - ε := by linarith [hε.2]
    have h1 := U.rect_energy_ge hconf' f hN hs₁ hs
    have h2 := U.rect_energy_le_fundamentalDomain hconf' f hN hF hs₁ (s₂ := T₂ - ε)
      (V := A.surface.coordAnnulus j (Real.exp (-T₂)) (Real.exp (-T₁))) (by
        intro η hη
        have hηH : η ∈ diskHalfCylinder 1 :=
          ks_mem_diskHalfCylinder_one.mpr (lt_of_lt_of_le hs₁ hη.1)
        obtain ⟨hsrc, hval⟩ := U.liftMap_proj j hηH
        refine ⟨hsrc, ?_⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, hval, Complex.norm_exp, Complex.neg_re]
        constructor <;> apply Real.exp_lt_exp.mpr <;> linarith [hη.1, hη.2.1, hε.1])
    have h3 : T₂ - ε - (T₁ + ε) = T₂ - T₁ - 2 * ε := by ring
    rw [h3] at h1
    exact h1.trans h2
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((T₂ - T₁ - 2 * ε) * A.energy j)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((T₂ - T₁) * A.energy j))) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((T₂ - T₁ - 2 * ε) * A.energy j)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h0 := hc.tendsto 0
    simp only [mul_zero, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (T₂ - T₁) / 2 by linarith)] with ε hε
  exact hbound ε hε

/-- Key annular lower bound: the energy gained between two truncation radii dominates
the peripheral circle energies times the logarithmic width. -/
theorem PuncturedSurfaceSection.coreEnergy_add_le (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (_hconf : U.IsConformalOnPunctureDisks)
    {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂) :
    f.coreEnergy hF (Real.exp (-T₁)) + ENNReal.ofReal ((T₂ - T₁) * ∑ j : Fin n, A.energy j) ≤
      f.coreEnergy hF (Real.exp (-T₂)) := by
  classical
  set q : Mt → M := fun x => (U.projection x : M) with hq
  have hqc : Continuous q := continuous_subtype_val.comp U.quotientCover.continuous
  set r₁ := Real.exp (-T₁) with hr₁
  set r₂ := Real.exp (-T₂) with hr₂
  have hr₂pos : 0 < r₂ := Real.exp_pos _
  have hr21 : r₂ ≤ r₁ := Real.exp_le_exp.mpr (by linarith)
  set μ := (riemannianVolume 𝓘(ℝ, ℂ) Mt).restrict F with hμ
  set d : Mt → ℝ≥0∞ := fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) f.locallyFiniteEnergy x)
  -- preimages of cores are closed
  have hcore : ∀ r : ℝ, q ⁻¹' (A.surface.core r) = (⋃ i, q ⁻¹' (A.surface.disk i r))ᶜ := by
    intro r
    ext x
    simp only [PuncturedRiemannSurface.core, PuncturedRiemannSurface.puncturedDisk,
      Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      not_exists, not_and, hq]
    constructor
    · intro h i hi
      exact h.2 i hi h.1
    · intro h
      exact ⟨(U.projection x).2, fun i hi _ => h i hi⟩
  have hdiskOpen : ∀ (i : Fin n) (r : ℝ), IsOpen (A.surface.disk i r) := fun i r =>
    (A.surface.coordinate i).continuousOn.isOpen_inter_preimage
      (A.surface.coordinate i).open_source Metric.isOpen_ball
  have hcoreMeas : ∀ r : ℝ, MeasurableSet (q ⁻¹' (A.surface.core r)) := by
    intro r
    rw [hcore r]
    exact (isOpen_iUnion fun i => (hdiskOpen i r).preimage hqc).measurableSet.compl
  set B : Fin n → Set Mt := fun j => q ⁻¹' (A.surface.coordAnnulus j r₂ r₁) with hB
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j =>
    ((A.surface.isOpen_coordAnnulus j r₂ r₁).preimage hqc).measurableSet
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact Set.disjoint_left.mp (A.surface.disjoint_sources hij) hx.1 hx'.1
  have hBcore₁ : Disjoint (q ⁻¹' (A.surface.core r₁)) (⋃ j, B j) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    rw [hcore r₁] at hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    refine hx (Set.mem_iUnion.mpr ⟨j, ?_⟩)
    exact ⟨hj.1, by simpa [Metric.mem_ball, dist_zero_right] using hj.2.2⟩
  have hsub : q ⁻¹' (A.surface.core r₁) ∪ ⋃ j, B j ⊆ q ⁻¹' (A.surface.core r₂) := by
    rintro x (hx | hx)
    · exact A.surface.isCompact_core hr21 hx
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      rw [hcore r₂]
      intro hx2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx2
      by_cases hij : i = j
      · subst hij
        have h1 : ‖A.surface.coordinate i (q x)‖ < r₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using hi.2
        exact absurd hj.2.1 (not_lt.mpr h1.le)
      · exact Set.disjoint_left.mp (A.surface.disjoint_sources hij) hi.1 hj.1
  have hE : ∀ V : Set M, MeasurableSet (q ⁻¹' V) →
      ksEnergy 𝓘(ℝ, ℂ) f.locallyFiniteEnergy (q ⁻¹' V ∩ F) = ∫⁻ x in q ⁻¹' V, d x ∂μ := by
    intro V hV
    rw [hμ, Measure.restrict_restrict hV]
    rfl
  have hS : ENNReal.ofReal ((T₂ - T₁) * ∑ j : Fin n, A.energy j) ≤
      ∫⁻ x in ⋃ j, B j, d x ∂μ := by
    rw [lintegral_iUnion hBmeas hBdisj, tsum_fintype, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun j _ => ?_
      have := f.annulusEnergy_ge hF _hconf j h₁ h₁₂
      rw [hE _ (hBmeas j)] at this
      exact this
    · intro j _
      refine mul_nonneg (sub_nonneg.mpr h₁₂) ?_
      rw [A.energy_eq j]
      exact div_nonneg (sq_nonneg _) (by positivity)
  calc f.coreEnergy hF r₁ + ENNReal.ofReal ((T₂ - T₁) * ∑ j : Fin n, A.energy j)
      ≤ (∫⁻ x in q ⁻¹' (A.surface.core r₁), d x ∂μ) + ∫⁻ x in ⋃ j, B j, d x ∂μ := by
        refine add_le_add (le_of_eq ?_) hS
        exact hE _ (hcoreMeas r₁)
    _ = ∫⁻ x in q ⁻¹' (A.surface.core r₁) ∪ ⋃ j, B j, d x ∂μ :=
        (lintegral_union (MeasurableSet.iUnion hBmeas) hBcore₁).symm
    _ ≤ ∫⁻ x in q ⁻¹' (A.surface.core r₂), d x ∂μ := lintegral_mono_set hsub
    _ = f.coreEnergy hF r₂ := (hE _ (hcoreMeas r₂)).symm

theorem PuncturedSurfaceSection.monotoneOn_modifiedEnergy (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (_hconf : U.IsConformalOnPunctureDisks) :
    MonotoneOn (f.modifiedEnergy hF) (Set.Ici 0) := by
  intro T₁ h₁ T₂ _ h₁₂
  have key := f.coreEnergy_add_le hF _hconf (Set.mem_Ici.mp h₁) h₁₂
  have hS : 0 ≤ ∑ j : Fin n, A.energy j :=
    Finset.sum_nonneg fun j _ => by
      rw [A.energy_eq j]
      exact div_nonneg (sq_nonneg _) (by positivity)
  unfold PuncturedSurfaceSection.modifiedEnergy
  by_cases hb : f.coreEnergy hF (Real.exp (-T₂)) = ⊤
  · rw [hb]
    simp only [EReal.coe_ennreal_top]
    rw [EReal.top_sub_coe]
    exact le_top
  · have ha : f.coreEnergy hF (Real.exp (-T₁)) ≠ ⊤ := by
      intro h
      rw [h, top_add] at key
      exact hb (top_le_iff.mp key)
    have hreal : (f.coreEnergy hF (Real.exp (-T₁))).toReal + (T₂ - T₁) * ∑ j : Fin n, A.energy j ≤
        (f.coreEnergy hF (Real.exp (-T₂))).toReal := by
      have h2 := ENNReal.toReal_mono hb key
      rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h₁₂) hS)] at h2
      exact h2
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
      EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith

theorem PuncturedSurfaceSection.tendsto_modifiedEnergy (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (_hconf : U.IsConformalOnPunctureDisks) :
    Tendsto (f.modifiedEnergy hF) atTop (𝓝 (f.renormalizedEnergy hF)) := by
  have hmono := f.monotoneOn_modifiedEnergy hF _hconf
  set g := f.modifiedEnergy hF with hg
  have hg'mono : Monotone fun T : ℝ => g (max T 0) := fun a b hab =>
    hmono (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _))
      (max_le_max hab le_rfl)
  have hlim : Tendsto g atTop (𝓝 (⨆ T : ℝ, g (max T 0))) := by
    refine (tendsto_atTop_iSup hg'mono).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [max_eq_left hT]
  have hlog : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hex : Tendsto (f.coreEnergyExcess hF) (𝓝[>] (0 : ℝ)) (𝓝 (⨆ T : ℝ, g (max T 0))) := by
    refine (hlim.comp hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    simp only [Function.comp_apply, hg, PuncturedSurfaceSection.modifiedEnergy,
      PuncturedSurfaceSection.coreEnergyExcess, neg_neg, Real.exp_log hr0]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div, Real.log_inv]
    ring
  have : f.renormalizedEnergy hF = ⨆ T : ℝ, g (max T 0) := hex.liminf_eq
  rw [this]
  exact hlim