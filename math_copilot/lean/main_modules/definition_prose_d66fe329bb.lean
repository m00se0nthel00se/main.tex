-- definition_prose_d66fe329bb: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_d66fe329bb_15dc22d3) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set TauCeti Manifold
open scoped Manifold

attribute [local instance] IsometryEquiv.instMulAction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} (T : C.NormalTubes B)
  {X G Z : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
  [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {π : X → M} {ρ : G →* (Z ≃ᵢ Z)} (k : FlatBundleSection ρ X)

/-- A lift of a closed normal disk product to the deck covering, on a base patch
away from the crossings. The unit-circle trace is read on the same lift. -/
structure PrototypeNormalChart where
  component : Fin B.numComponents
  center : B.component component
  base : TopologicalSpace.Opens (B.component component)
  liftPoint : base → ℂ → X
  continuous_lift : ContinuousOn (fun q : base × ℂ => liftPoint q.1 q.2)
    {q | diskLogRadius 1 ≤ q.2.re}
  projection_eq : ∀ (p : base) (w : ℂ), diskLogRadius 1 ≤ w.re →
    letI := T.ambientCharts
    letI := T.componentCharts component
    (p.1 ∈ (T.tube component).base center) ∧
    C.inclusion (π (liftPoint p w)) =
      (T.tube component).extendedChart center (p.1, ksLogPolarPoint w.re w.im)
  meridian : G
  shift : ∀ (p : base) (w : ℂ), diskLogRadius 1 ≤ w.re →
    liftPoint p (w + ⟨0, 2 * Real.pi⟩) = meridian • liftPoint p w
  traceSection : ∀ p : base, DiskSection 1 (ρ meridian)
  traceExtension : ∀ p : base, (traceSection p).IsLocallyLipschitzExtension
    (fun w => k (liftPoint p w))
  semisimple : Metric.IsSemisimple (ρ meridian)

/-- The away-from-crossings local model, obtained by solving independently on
 each normal disk with outer data from the fixed section. -/
noncomputable def PrototypeNormalChart.diskModel {T : C.NormalTubes B} {k : FlatBundleSection ρ X} (P : PrototypeNormalChart (π := π) T k)
    (p : P.base) : DiskSection 1 (ρ P.meridian) :=
  Classical.choose (diskSection_dirichlet P.semisimple (P.traceSection p) _ (P.traceExtension p))

/-- An angular model on the logarithmic cover of a crossing bidisk, in a lift
of that cover to the universal cover of the complement. -/
structure PrototypeCrossingModel (b : B.crossings) where
  liftPoint : ℂ × ℂ → X
  meridian₁ : G
  meridian₂ : G
  commute : Commute (ρ meridian₁) (ρ meridian₂)
  angular : ℝ × ℝ → Z
  equivariant : ∀ (m n : ℤ) (θ φ : ℝ),
    angular (θ + (2 * Real.pi) * (m : ℝ), φ + (2 * Real.pi) * (n : ℝ)) =
      ((ρ meridian₁) ^ m * (ρ meridian₂) ^ n) (angular (θ, φ))
  flat : ∀ p q : ℝ × ℝ,
    IsGeodesicSegment (fun t : ℝ => angular ((1 - t) • p + t • q)) (angular p) (angular q)
  speed₁ : ∀ x x' y : ℝ, dist (angular (x, y)) (angular (x', y)) =
    Metric.translationLength (ρ meridian₁) * |x - x'| / (2 * Real.pi)
  speed₂ : ∀ x y y' : ℝ, dist (angular (x, y)) (angular (x, y')) =
    Metric.translationLength (ρ meridian₂) * |y - y'| / (2 * Real.pi)
  continuous_lift : ContinuousOn liftPoint (letI := T.ambientCharts
    {w | diskLogRadius (T.crossingChart b).firstRadius < w.1.re ∧
         diskLogRadius (T.crossingChart b).secondRadius < w.2.re})
  projection_eq : letI := T.ambientCharts
    ∀ w : ℂ × ℂ, diskLogRadius (T.crossingChart b).firstRadius < w.1.re →
      diskLogRadius (T.crossingChart b).secondRadius < w.2.re →
      C.inclusion (π (liftPoint w)) = (T.crossingChart b).chart.symm
        (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im)
  shifts : letI := T.ambientCharts
    ∀ w : ℂ × ℂ, diskLogRadius (T.crossingChart b).firstRadius < w.1.re →
      diskLogRadius (T.crossingChart b).secondRadius < w.2.re →
      liftPoint (w.1 + ⟨0, 2 * Real.pi⟩, w.2) = meridian₁ • liftPoint w ∧
      liftPoint (w.1, w.2 + ⟨0, 2 * Real.pi⟩) = meridian₂ • liftPoint w

/-- The crossing lift is independent of both logarithmic radii. -/
def PrototypeCrossingModel.value {T : C.NormalTubes B} {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) (w : ℂ × ℂ) : Z :=
  H.angular (w.1.im, w.2.im)

/-- The complement of the chosen crossing charts, downstairs on the open surface. -/
def prototypeAwayFromCrossings : Set M :=
  letI := T.ambientCharts
  {x | ∀ b : B.crossings, C.inclusion x ∉ (T.crossingChart b).chart.source}

/-- Normalized tangential radius for the wing along the axis `a` of a crossing. -/
noncomputable def prototypeTangentialRadius (b : B.crossings) (a : Bool) (w : ℂ × ℂ) : ℝ :=
  letI := T.ambientCharts
  if a then Real.exp (-w.1.re) / (T.crossingChart b).firstRadius
  else Real.exp (-w.2.re) / (T.crossingChart b).secondRadius

/-- Local constructions and gluing specification of the prototype. The intermediate
section is used only where the global collar cutoff is nonzero. Wing charts use
parameter `χ` on the normalized tangential coordinate; the same normal disk
models are used outside the crossing charts. -/
structure PrototypeSectionData where
  normalCharts : Set (PrototypeNormalChart (π := π) T k)
  crossing : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b
  innerRadius : ℝ
  inner_pos : 0 < innerRadius
  modelRadius : ℝ
  inner_small : innerRadius < modelRadius
  model_small : modelRadius ≤ normalTubeCutoffRadius
  model_small_crossing : letI := T.ambientCharts
    ∀ b : B.crossings, modelRadius < (T.crossingChart b).firstRadius / 2 ∧
      modelRadius < (T.crossingChart b).secondRadius / 2
  χ : ℝ → ℝ
  χ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  χ_range : ∀ r, χ r ∈ Icc (0 : ℝ) 1
  χ_zero : ∀ r ≤ 1 / 2, χ r = 0
  χ_one : ∀ r ≥ 3 / 4, χ r = 1
  cutoff : M → ℝ
  cutoff_range : ∀ x, cutoff x ∈ Icc (0 : ℝ) 1
  cutoff_smooth : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) cutoff
  cutoff_one : ∀ x ∈ T.openTubeUnion innerRadius, cutoff x = 1
  collar : Set M
  collar_compact : IsCompact collar
  collar_contains_transition : {x | cutoff x ≠ 0 ∧ cutoff x ≠ 1} ⊆ collar
  cutoff_zero : ∀ x ∈ T.truncatedManifold modelRadius, cutoff x = 0
  joined : FlatBundleSection ρ X
  sectionMap : FlatBundleSection ρ X
  collar_formula : ∀ x : X,
    sectionMap x = catZeroGeodesic (k x) (joined x) (cutoff (π x))
  away_model : ∀ x : X, π x ∈ prototypeAwayFromCrossings T →
    π x ∈ T.openTubeUnion modelRadius →
    ∃ (P : PrototypeNormalChart (π := π) T k) (_ : P ∈ normalCharts)
      (p : P.base) (w : diskHalfCylinder 1) (g : G),
      x = g • P.liftPoint p w.1 ∧ joined x = ρ g ((P.diskModel p).toFun w)
  crossing_core : letI := T.ambientCharts
    ∀ (b : B.crossings) (w : ℂ × ℂ),
      Real.exp (-w.1.re) ≤ (T.crossingChart b).firstRadius / 2 →
      Real.exp (-w.2.re) ≤ (T.crossingChart b).secondRadius / 2 →
      π ((crossing b).liftPoint w) ∈ T.openTubeUnion modelRadius →
      joined ((crossing b).liftPoint w) = (crossing b).value w
  crossing_wing : letI := T.ambientCharts
    ∀ (b : B.crossings) (w : ℂ × ℂ) (a : Bool),
      diskLogRadius (T.crossingChart b).firstRadius < w.1.re →
      diskLogRadius (T.crossingChart b).secondRadius < w.2.re →
      prototypeTangentialRadius T b a w ∈ Ioo (1 / 2 : ℝ) 1 →
      (if a then Real.exp (-w.2.re) else Real.exp (-w.1.re)) < modelRadius →
      ∃ (P : PrototypeNormalChart (π := π) T k) (_ : P ∈ normalCharts)
        (p : P.base) (u : diskHalfCylinder 1) (g : G),
        (∃ j : {j : Fin B.numComponents // b.1 ∈ B.component j},
          j.1 = P.component ∧ (T.crossingChart b).axis j = a) ∧
        (crossing b).liftPoint w = g • P.liftPoint p u.1 ∧
        joined ((crossing b).liftPoint w) = catZeroGeodesic ((crossing b).value w)
          (ρ g ((P.diskModel p).toFun u)) (χ (prototypeTangentialRadius T b a w))

/-- Semisimplicity of the holonomy of positive meridian loops: a lifted
normal circle with endpoint `g` times its initial point has semisimple image. -/
def PrototypePeripheralSemisimple (π : X → M) (ρ : G →* (Z ≃ᵢ Z)) : Prop :=
  letI := T.ambientCharts
  ∀ (j : Fin B.numComponents),
    letI := T.componentCharts j
    ∀ (a p : B.component j), p ∈ (T.tube j).base a →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (θ : ℝ) (l : ℝ → X) (g : G),
        ContinuousOn l (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, C.inclusion (π (l t)) =
          (T.tube j).extendedChart a (p, ksLogPolarPoint (diskLogRadius r) (θ + 2 * Real.pi * t))) →
        l 1 = g • l 0 → Metric.IsSemisimple (ρ g)

/-- Local Lipschitz regularity on the covering for the lifted smooth structure,
tested in coordinate charts pulled back on sheets of the covering. -/
def PrototypeLocallyLipschitz (E : Type) [NormedAddCommGroup E] [ChartedSpace E M]
    (π : X → M) (f : X → Z) : Prop :=
  ∀ x : X, ∃ U ∈ nhds x, ∃ L : NNReal,
    Set.MapsTo π U (chartAt E (π x)).source ∧
    ∀ y ∈ U, ∀ z ∈ U,
      dist (f y) (f z) ≤ (L : ℝ) * dist (chartAt E (π x) (π y)) (chartAt E (π x) (π z))

section ProtoHelpers

/-! general lemmas -/

theorem protoAux_lift_exists {A X M G : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] [TopologicalSpace X] [TopologicalSpace M] [Group G]
    [MulAction G X] {π : X → M} (hπ : IsQuotientCoveringMap π G) (f : A → M)
    (hf : Continuous f) : ∃ F : A → X, Continuous F ∧ ∀ a, π (F a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := hπ.surjective (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hπ.isCoveringMap.existsUnique_continuousMap_lifts ⟨f, hf⟩ a₀ e₀ he₀
  exact ⟨F, F.continuous, fun a => congrFun hF a⟩

theorem protoAux_lift_deck {A X M G : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [Nonempty A] [TopologicalSpace X] [TopologicalSpace M] [Group G]
    [MulAction G X] {π : X → M} (hπ : IsQuotientCoveringMap π G) {F F' : A → X}
    (hF : Continuous F) (hF' : Continuous F') (h : ∀ a, π (F' a) = π (F a)) :
    ∃ g : G, ∀ a, F' a = g • F a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.mp (h a₀)
  have := hπ.toContinuousConstSMul
  refine ⟨g, fun a => ?_⟩
  have := hπ.isCoveringMap.eq_of_comp_eq hF' (hF.const_smul g)
    (funext fun a => by simp only [Function.comp_apply, Pi.smul_apply]; rw [hπ.map_smul, h a]) a₀ hg.symm
  exact congrFun this a

theorem protoAux_smul_cancel {X M G : Type*} [TopologicalSpace X] [TopologicalSpace M] [Group G]
    [MulAction G X] {π : X → M} (hπ : IsQuotientCoveringMap π G) {g h : G} {x : X}
    (e : g • x = h • x) : g = h := by
  have := hπ.isCancelSMul
  exact IsCancelSMul.right_cancel _ _ x e

/-- Orbitwise choice of an equivariant section satisfying an equivariant pointwise condition. -/
theorem protoAux_select {X M G Z : Type*} [TopologicalSpace X] [TopologicalSpace M] [Group G]
    [MulAction G X] [MetricSpace Z] {π : X → M} (hπ : IsQuotientCoveringMap π G)
    (ρ : G →* (Z ≃ᵢ Z)) (Adm : X → Z → Prop) (hex : ∀ x, ∃ z, Adm x z)
    (hequi : ∀ (g : G) (x : X) (z : Z), Adm x z → Adm (g • x) (ρ g z)) :
    ∃ f : X → Z, (∀ (g : G) (x : X), f (g • x) = ρ g (f x)) ∧ ∀ x, Adm x (f x) := by
  choose s hs using hπ.surjective
  choose v hv using hex
  have horb : ∀ x : X, ∃ g : G, g • s (π x) = x := fun x =>
    hπ.apply_eq_iff_mem_orbit.mp (hs (π x)).symm
  choose γ hγ using horb
  refine ⟨fun x => ρ (γ x) (v (s (π x))), fun g x => ?_, fun x => ?_⟩
  · have h1 : γ (g • x) = g * γ x := by
      apply protoAux_smul_cancel hπ (x := s (π x))
      rw [mul_smul, hγ x]
      have := hγ (g • x)
      rwa [hπ.map_smul] at this
    simp only [h1, hπ.map_smul, map_mul]
    rfl
  · have := hequi (γ x) _ _ (hv (s (π x)))
    rwa [hγ x] at this

theorem protoAux_diskChart {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (p : D)
    (U : Set D) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ e : OpenPartialHomeomorph D ℂ, p ∈ e.source ∧ e.source ⊆ U ∧ e.target = univ := by
  set c := chartAt ℂ p
  have h1 : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c p) := by
    apply (c.symm.isOpen_inter_preimage hU).mem_nhds
    refine ⟨c.map_source (mem_chart_source ℂ p), ?_⟩
    simpa [c] using hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h1
  refine ⟨c.trans (OpenPartialHomeomorph.univBall (c p) r).symm, ?_, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.univBall_target _ hr, mem_inter_iff, mem_preimage]
    exact ⟨mem_chart_source ℂ p, Metric.mem_ball_self hr⟩
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.univBall_target _ hr, mem_inter_iff, mem_preimage] at hx
    have := (hball hx.2).2
    rwa [mem_preimage, c.left_inv hx.1] at this
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.univBall_source, OpenPartialHomeomorph.symm_symm, univ_inter]
    refine eq_univ_of_forall fun z => (hball ?_).1
    rw [← OpenPartialHomeomorph.univBall_target (c p) hr]
    exact (OpenPartialHomeomorph.univBall (c p) r).map_source (by simp)

theorem protoAux_logPolar_norm (t θ : ℝ) : ‖ksLogPolarPoint t θ‖ = Real.exp (-t) := by
  simp [ksLogPolarPoint, Complex.norm_exp]

theorem protoAux_logPolar_ne (t θ : ℝ) : ksLogPolarPoint t θ ≠ 0 := Complex.exp_ne_zero _

theorem protoAux_logPolar_add (t θ : ℝ) (n : ℤ) :
    ksLogPolarPoint t (θ + (2 * Real.pi) * (n : ℝ)) = ksLogPolarPoint t θ := by
  unfold ksLogPolarPoint
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem protoAux_logPolar_add_one (t θ : ℝ) :
    ksLogPolarPoint t (θ + 2 * Real.pi) = ksLogPolarPoint t θ := by
  simpa using protoAux_logPolar_add t θ 1

theorem protoAux_logPolar_eq {w w' : ℂ}
    (h : ksLogPolarPoint w.re w.im = ksLogPolarPoint w'.re w'.im) :
    ∃ n : ℤ, w = ⟨w'.re, w'.im + (2 * Real.pi) * (n : ℝ)⟩ := by
  unfold ksLogPolarPoint at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, Complex.ext ?_ ?_⟩
  · have := congrArg Complex.re hn
    simpa using this
  · have := congrArg Complex.im hn
    simp at this
    simp only [this]
    ring

theorem protoAux_logPolar_surj {z : ℂ} (hz : z ≠ 0) :
    ∃ w : ℂ, ksLogPolarPoint w.re w.im = z ∧ Real.exp (-w.re) = ‖z‖ := by
  refine ⟨⟨-Real.log ‖z‖, z.arg⟩, ?_, ?_⟩
  · unfold ksLogPolarPoint
    have : -((-Real.log ‖z‖ : ℝ) : ℂ) + (z.arg : ℂ) * Complex.I = Complex.log z := by
      rw [Complex.log]; push_cast; ring
    simp only [this]
    exact Complex.exp_log hz
  · simp [Real.exp_log (norm_pos_iff.mpr hz)]

theorem protoAux_logPolar_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => ksLogPolarPoint w.re w.im) := by
  unfold ksLogPolarPoint
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => (w.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => (w.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  exact (h1.neg.add (h2.mul contDiff_const)).cexp

theorem protoAux_logRadius_lt {R t : ℝ} (hR : 0 < R) : diskLogRadius R < t ↔ Real.exp (-t) < R := by
  unfold diskLogRadius
  rw [one_div, Real.log_inv, neg_lt, ← Real.lt_log_iff_exp_lt hR]

theorem protoAux_logRadius_one : diskLogRadius 1 = 0 := by simp [diskLogRadius]

/-! tube lemmas -/
section ProtoTube
variable {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A] {D : Set A}
  [ChartedSpace ℂ D] (t : UnitaryNormalTube D)

theorem protoTube_ext_source {x b : D} (hb : b ∈ t.base x) {z : ℂ}
    (hz : ‖z‖ < t.extensionRadius) : ((b, z) : D × ℂ) ∈ (t.extendedChart x).source := by
  rw [t.extended_source_eq]
  exact ⟨hb, by simpa using hz⟩

theorem protoTube_prod_source {x b : D} (hb : b ∈ t.base x) {z : ℂ}
    (hz : ‖z‖ < 1) : ((b, z) : D × ℂ) ∈ (t.productChart x).source := by
  rw [t.source_eq]
  exact ⟨hb, by simpa using hz⟩

theorem protoTube_agrees {x b : D} (hb : b ∈ t.base x) {z : ℂ} (hz : ‖z‖ < 1) :
    t.extendedChart x (b, z) = t.productChart x (b, z) :=
  t.extended_agrees x (protoTube_prod_source t hb hz)

theorem protoTube_ext_proj {x b : D} (hb : b ∈ t.base x) {z : ℂ}
    (hz : ‖z‖ < t.extensionRadius) :
    ∃ h : t.extendedChart x (b, z) ∈ t.extendedRegion, t.extendedProjection ⟨_, h⟩ = b := by
  have hs := protoTube_ext_source t hb hz
  have ht := (t.extendedChart x).map_source hs
  have ht' := ht
  rw [t.extended_target_eq] at ht'
  obtain ⟨y, hy, -⟩ := ht'
  have h1 := t.extended_projection_eq x y (by rw [hy]; exact ht)
  rw [hy, (t.extendedChart x).left_inv hs] at h1
  refine ⟨by rw [← hy]; exact y.2, ?_⟩
  have : (⟨t.extendedChart x (b, z), by rw [← hy]; exact y.2⟩ : t.extendedRegion) = y :=
    Subtype.ext hy.symm
  rw [this, ← h1]

theorem protoTube_prod_proj {x b : D} (hb : b ∈ t.base x) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ h : t.extendedChart x (b, z) ∈ t.region, t.projection ⟨_, h⟩ = b := by
  have hs := protoTube_prod_source t hb hz
  have ht := (t.productChart x).map_source hs
  have ht' := ht
  rw [t.target_eq] at ht'
  obtain ⟨y, hy, -⟩ := ht'
  have h1 := t.projection_eq x y (by rw [hy]; exact ht)
  rw [hy, (t.productChart x).left_inv hs] at h1
  rw [protoTube_agrees t hb hz]
  refine ⟨by rw [← hy]; exact y.2, ?_⟩
  have : (⟨t.productChart x (b, z), by rw [← hy]; exact y.2⟩ : t.region) = y :=
    Subtype.ext hy.symm
  rw [this, ← h1]

theorem protoTube_ext_pos : 0 < t.extensionRadius := one_pos.trans t.one_lt_extensionRadius

theorem protoTube_zero {x b : D} (hb : b ∈ t.base x) : t.extendedChart x (b, 0) = (b : A) := by
  rw [protoTube_agrees t hb (by simp), t.zero_section x b hb]

/-- The component meets the extended normal disks in the zero section only. -/
theorem protoTube_mem_component {x b : D} (hb : b ∈ t.base x) {z : ℂ}
    (hz : ‖z‖ < t.extensionRadius) (h : t.extendedChart x (b, z) ∈ D) : z = 0 := by
  set c : D := ⟨_, h⟩ with hc
  obtain ⟨h1, h2⟩ := protoTube_ext_proj t (t.base_mem c) (z := 0)
    (by simpa using protoTube_ext_pos t)
  obtain ⟨h3, h4⟩ := protoTube_ext_proj t hb hz
  have h0 : t.extendedChart c (c, 0) = t.extendedChart x (b, z) := protoTube_zero t (t.base_mem c)
  have h5 : c = b := by
    rw [← h2, ← h4]
    exact congrArg _ (Subtype.ext h0)
  have h6 : t.extendedChart x (b, z) = t.extendedChart x (b, 0) :=
    (h0.symm.trans (protoTube_zero t (t.base_mem c))).trans
      ((congrArg Subtype.val h5).trans (protoTube_zero t hb).symm)
  have h7 := (t.extendedChart x).injOn (protoTube_ext_source t hb hz)
    (protoTube_ext_source t hb (by simpa using protoTube_ext_pos t)) h6
  exact (Prod.ext_iff.mp h7).2

theorem protoTube_change {x x' b : D} (hb : b ∈ t.base x) (hb' : b ∈ t.base x') :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < t.extensionRadius →
      t.extendedChart x (b, z) = t.extendedChart x' (b, u * z) := by
  set L := (t.frame x ⟨b, hb⟩).trans (t.frame x' ⟨b, hb'⟩).symm with hL
  have hnorm : ∀ z, ‖L z‖ = ‖z‖ := by
    intro z
    have h1 := t.normSq_frame x' ⟨b, hb'⟩ (L z)
    have h2 := t.normSq_frame x ⟨b, hb⟩ z
    have h3 : t.frame x' ⟨b, hb'⟩ (L z) = t.frame x ⟨b, hb⟩ z := by
      simp only [hL, LinearEquiv.trans_apply]
      exact (t.frame x' ⟨b, hb'⟩).apply_symm_apply _
    rw [h3] at h1
    have h4 : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := h1.symm.trans h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h4
  refine ⟨L 1, by simpa using hnorm 1, fun z hz => ?_⟩
  rw [t.extended_transition x x' b hb hb' z hz]
  have : L z = L 1 * z := by
    have := L.map_smul z 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  rw [← this]
  rfl

theorem protoTube_mem_open_of {x b : D} (hb : b ∈ t.base x) {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ}
    (hs : ‖z‖ < s) : t.extendedChart x (b, z) ∈ t.openRegionAtRadius s := by
  refine mem_iUnion.mpr ⟨x, ?_⟩
  have h := protoTube_prod_source t hb hz
  rw [protoTube_agrees t hb hz]
  refine ⟨(t.productChart x).map_source h, ?_⟩
  simpa [UnitaryNormalTube.normalCoordinate, (t.productChart x).left_inv h] using hs

theorem protoTube_mem_open {s : ℝ} {y : A} :
    y ∈ t.openRegionAtRadius s ↔
      ∃ (b : D) (z : ℂ), ‖z‖ < 1 ∧ ‖z‖ < s ∧ t.extendedChart b (b, z) = y := by
  constructor
  · intro h
    obtain ⟨x, hy, hs⟩ := mem_iUnion.mp h
    have h1 := (t.productChart x).map_target hy
    rw [t.source_eq] at h1
    obtain ⟨h2, h3⟩ := h1
    have h3' : ‖((t.productChart x).symm y).2‖ < 1 := by simpa using h3
    obtain ⟨u, hu, hu'⟩ := protoTube_change t h2 (t.base_mem ((t.productChart x).symm y).1)
    refine ⟨((t.productChart x).symm y).1, u * ((t.productChart x).symm y).2, ?_, ?_, ?_⟩
    · rw [norm_mul, hu, one_mul]; exact h3'
    · rw [norm_mul, hu, one_mul]; exact hs
    · rw [← hu' _ (h3'.trans t.one_lt_extensionRadius), protoTube_agrees t h2 h3']
      exact (t.productChart x).right_inv hy
  · rintro ⟨b, z, hz, hs, rfl⟩
    exact protoTube_mem_open_of t (t.base_mem b) hz hs

theorem protoTube_isOpen (s : ℝ) : IsOpen (t.openRegionAtRadius s) := by
  refine isOpen_iUnion fun x => ?_
  have : {y : A | ∃ hy : y ∈ (t.productChart x).target, ‖t.normalCoordinate x ⟨y, hy⟩‖ < s} =
      (t.productChart x).target ∩ (t.productChart x).symm ⁻¹' {q | ‖q.2‖ < s} := by
    ext y
    simp [UnitaryNormalTube.normalCoordinate]
  rw [this]
  exact (t.productChart x).isOpen_inter_preimage_symm (isOpen_lt (by fun_prop) continuous_const)

theorem protoTube_component_subset {s : ℝ} (hs : 0 < s) : D ⊆ t.openRegionAtRadius s := by
  intro y hy
  exact (protoTube_mem_open t).mpr ⟨⟨y, hy⟩, 0, by simp, by simpa using hs,
    protoTube_zero t (t.base_mem _)⟩

theorem protoTube_closure [T2Space A] [CompactSpace D] {s s' : ℝ} (hs : s < 1) (hs' : s < s') :
    closure (t.openRegionAtRadius s) ⊆ t.openRegionAtRadius s' := by
  have hcpt : ∃ K : Set A, IsCompact K ∧ t.openRegionAtRadius s ⊆ K ∧
      K ⊆ t.openRegionAtRadius s' := by
    have hN : ∀ b : D, ∃ N ∈ 𝓝 b, N ⊆ (t.base b : Set D) ∧ IsCompact N := fun b =>
      local_compact_nhds ((t.base b).isOpen.mem_nhds (t.base_mem b))
    choose N hN1 hN2 hN3 using hN
    obtain ⟨F, hF⟩ := isCompact_univ.elim_nhds_subcover N (fun b _ => hN1 b)
    refine ⟨⋃ b ∈ F, t.extendedChart b '' (N b ×ˢ Metric.closedBall (0 : ℂ) s), ?_, ?_, ?_⟩
    · refine F.isCompact_biUnion fun b _ => ?_
      refine ((hN3 b).prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((t.extendedChart b).continuousOn.mono ?_)
      rintro ⟨c, z⟩ ⟨hc, hz⟩
      exact protoTube_ext_source t (hN2 b hc)
        (((by simpa using hz : ‖z‖ ≤ s).trans_lt hs).trans t.one_lt_extensionRadius)
    · intro y hy
      obtain ⟨b, z, hz, hzs, rfl⟩ := (protoTube_mem_open t).mp hy
      obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.mp (hF.2 (mem_univ b))
      obtain ⟨u, hu, hu'⟩ := protoTube_change t (t.base_mem b) (hN2 c hbc)
      refine mem_iUnion₂.mpr ⟨c, hc, (b, u * z), ⟨hbc, ?_⟩, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, hu, one_mul]
        exact hzs.le
      · exact (hu' z (hz.trans t.one_lt_extensionRadius)).symm
    · intro y hy
      obtain ⟨c, hc, ⟨b, z⟩, ⟨hb, hz⟩, rfl⟩ := mem_iUnion₂.mp hy
      have hz' : ‖z‖ ≤ s := by simpa using hz
      exact protoTube_mem_open_of t (hN2 c hb) (hz'.trans_lt hs) (hz'.trans_lt hs')
  obtain ⟨K, hK, h1, h2⟩ := hcpt
  exact (closure_minimal h1 hK.isClosed).trans h2

end ProtoTube

/-! interface -/
/-- The extended product chart of the tube of the component `j`, with the charts of `T`. -/
def protoExt (j : Fin B.numComponents) (x : B.component j) :
    OpenPartialHomeomorph (B.component j × ℂ) C.analyticSpace :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  (T.tube j).extendedChart x

/-- The base patch of the product chart of the tube of the component `j`. -/
def protoBase (j : Fin B.numComponents) (x : B.component j) :
    TopologicalSpace.Opens (B.component j) :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  (T.tube j).base x

/-- The open tube of radius `s` around the component `j`. -/
def protoOpen (j : Fin B.numComponents) (s : ℝ) : Set C.analyticSpace :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  (T.tube j).openRegionAtRadius s

/-- The crossing chart at `b`. -/
def protoCross (b : B.crossings) : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ) :=
  letI := T.ambientCharts
  (T.crossingChart b).chart

/-- The two radii of the crossing chart at `b`. -/
def protoRad₁ (b : B.crossings) : ℝ :=
  letI := T.ambientCharts
  (T.crossingChart b).firstRadius

/-- The second radius of the crossing chart at `b`. -/
def protoRad₂ (b : B.crossings) : ℝ :=
  letI := T.ambientCharts
  (T.crossingChart b).secondRadius

/-- The coordinate axis on which an incident component lies. -/
def protoAxis (b : B.crossings) : {j : Fin B.numComponents // b.1 ∈ B.component j} ≃ Bool :=
  letI := T.ambientCharts
  (T.crossingChart b).axis

/-- The coordinate normal to the axis `a`. -/
def protoNrm (a : Bool) (z : ℂ × ℂ) : ℂ := if a then z.2 else z.1

/-- The coordinate along the axis `a`. -/
def protoTan (a : Bool) (z : ℂ × ℂ) : ℂ := if a then z.1 else z.2

/-- The point of the axis `a` with the given tangential coordinate. -/
def protoOnAxis (a : Bool) (τ : ℂ) : ℂ × ℂ := if a then (τ, 0) else (0, τ)

theorem protoRad₁_pos (b : B.crossings) : 0 < protoRad₁ T b :=
  letI := T.ambientCharts
  (T.crossingChart b).firstRadius_pos

theorem protoRad₂_pos (b : B.crossings) : 0 < protoRad₂ T b :=
  letI := T.ambientCharts
  (T.crossingChart b).secondRadius_pos

theorem protoCross_target (b : B.crossings) : (protoCross T b).target =
    Metric.ball (0 : ℂ) (protoRad₁ T b) ×ˢ Metric.ball (0 : ℂ) (protoRad₂ T b) :=
  letI := T.ambientCharts
  (T.crossingChart b).target_eq

theorem protoBase_self (j : Fin B.numComponents) (x : B.component j) : x ∈ protoBase T j x :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  (T.tube j).base_mem x

variable {T}

theorem protoExt_source {j : Fin B.numComponents} {x p : B.component j}
    (hp : p ∈ protoBase T j x) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((p, z) : B.component j × ℂ) ∈ (protoExt T j x).source :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_ext_source (T.tube j) hp (hz.trans_lt (T.tube j).one_lt_extensionRadius)

theorem protoExt_zero {j : Fin B.numComponents} {x p : B.component j}
    (hp : p ∈ protoBase T j x) : protoExt T j x (p, 0) = (p : C.analyticSpace) :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_zero (T.tube j) hp

theorem protoExt_mem_component {j : Fin B.numComponents} {x p : B.component j}
    (hp : p ∈ protoBase T j x) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : protoExt T j x (p, z) ∈ B.component j) : z = 0 :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_mem_component (T.tube j) hp (hz.trans_lt (T.tube j).one_lt_extensionRadius) h

theorem protoExt_change {j : Fin B.numComponents} {x x' p : B.component j}
    (hp : p ∈ protoBase T j x) (hp' : p ∈ protoBase T j x') :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      protoExt T j x (p, z) = protoExt T j x' (p, u * z) := by
  let := T.ambientCharts
  let := T.componentCharts j
  obtain ⟨u, hu, h⟩ := protoTube_change (T.tube j) hp hp'
  exact ⟨u, hu, fun z hz => h z (hz.trans_lt (T.tube j).one_lt_extensionRadius)⟩

theorem protoExt_base_inj {j : Fin B.numComponents} {x x' p p' : B.component j}
    (hp : p ∈ protoBase T j x) (hp' : p' ∈ protoBase T j x') {z z' : ℂ} (hz : ‖z‖ ≤ 1)
    (hz' : ‖z'‖ ≤ 1) (h : protoExt T j x (p, z) = protoExt T j x' (p', z')) : p = p' := by
  let := T.ambientCharts
  let := T.componentCharts j
  obtain ⟨h1, h2⟩ := protoTube_ext_proj (T.tube j) hp
    (hz.trans_lt (T.tube j).one_lt_extensionRadius)
  obtain ⟨h3, h4⟩ := protoTube_ext_proj (T.tube j) hp'
    (hz'.trans_lt (T.tube j).one_lt_extensionRadius)
  rw [← h2, ← h4]
  exact congrArg _ (Subtype.ext h)

theorem protoOpen_iff {j : Fin B.numComponents} {s : ℝ} {y : C.analyticSpace} :
    y ∈ protoOpen T j s ↔ ∃ (p : B.component j) (z : ℂ), ‖z‖ < 1 ∧ ‖z‖ < s ∧
      protoExt T j p (p, z) = y :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_mem_open (T.tube j)

theorem protoOpen_of {j : Fin B.numComponents} {x p : B.component j}
    (hp : p ∈ protoBase T j x) {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ} (hs : ‖z‖ < s) :
    protoExt T j x (p, z) ∈ protoOpen T j s :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_mem_open_of (T.tube j) hp hz hs

variable (T) in
theorem protoOpen_isOpen (j : Fin B.numComponents) (s : ℝ) : IsOpen (protoOpen T j s) :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_isOpen (T.tube j) s

variable (T) in
theorem protoOpen_component (j : Fin B.numComponents) {s : ℝ} (hs : 0 < s) :
    B.component j ⊆ protoOpen T j s :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  protoTube_component_subset (T.tube j) hs

variable (T) in
theorem protoOpen_closure (j : Fin B.numComponents) {s s' : ℝ} (hs : s < 1) (hs' : s < s') :
    closure (protoOpen T j s) ⊆ protoOpen T j s' :=
  letI := T.ambientCharts
  letI := T.componentCharts j
  haveI : CompactSpace (B.component j) :=
    isCompact_iff_compactSpace.mp (B.component_closed j).isCompact
  protoTube_closure (T.tube j) hs hs'

theorem protoOpen_region {j : Fin B.numComponents} {s : ℝ} {y : C.analyticSpace}
    (hy : y ∈ protoOpen T j s) :
    letI := T.ambientCharts
    letI := T.componentCharts j
    y ∈ (T.tube j).region := by
  let := T.ambientCharts
  let := T.componentCharts j
  obtain ⟨p, z, hz, -, rfl⟩ := protoOpen_iff.mp hy
  exact (protoTube_prod_proj (T.tube j) ((T.tube j).base_mem p) hz).1

theorem protoOpen_overlap {i j : Fin B.numComponents} (hij : i ≠ j) {s s' : ℝ}
    {y : C.analyticSpace} (hi : y ∈ protoOpen T i s) (hj : y ∈ protoOpen T j s') :
    ∃ b : B.crossings, b.1 ∈ B.component i ∧ b.1 ∈ B.component j ∧
      y ∈ (protoCross T b).source := by
  have h := T.tube_overlap i j hij ⟨protoOpen_region hi, protoOpen_region hj⟩
  obtain ⟨⟨b, hb⟩, h⟩ := mem_iUnion.mp h
  exact ⟨b, hb.1, hb.2, h⟩

theorem protoCross_disjoint {b b' : B.crossings} {y : C.analyticSpace}
    (hy : y ∈ (protoCross T b).source) (hy' : y ∈ (protoCross T b').source) : b = b' := by
  by_contra h
  exact (Set.disjoint_left.mp (T.crossing_disjoint b b' h)) hy hy'

theorem protoCross_center (b : B.crossings) :
    b.1 ∈ (protoCross T b).source ∧ protoCross T b b.1 = 0 :=
  letI := T.ambientCharts
  ⟨(T.crossingChart b).center_mem, (T.crossingChart b).center_eq⟩

theorem protoCross_component (b : B.crossings)
    (j : {j : Fin B.numComponents // b.1 ∈ B.component j}) {y : C.analyticSpace}
    (hy : y ∈ (protoCross T b).source) :
    y ∈ B.component j.1 ↔ protoNrm (protoAxis T b j) (protoCross T b y) = 0 :=
  letI := T.ambientCharts
  (T.crossingChart b).component_eq j ⟨y, hy⟩

theorem protoCross_absent {b : B.crossings} {j : Fin B.numComponents}
    (hb : b.1 ∉ B.component j) {y : C.analyticSpace} (hy : y ∈ (protoCross T b).source) :
    y ∉ B.component j := fun h =>
  letI := T.ambientCharts
  (Set.disjoint_left.mp ((T.crossingChart b).absent j hb)) h hy

theorem protoCross_tube_iff (b : B.crossings)
    (j : {j : Fin B.numComponents // b.1 ∈ B.component j}) {y : C.analyticSpace}
    (hy : y ∈ (protoCross T b).source) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    y ∈ protoOpen T j.1 s ↔ ‖protoNrm (protoAxis T b j) (protoCross T b y)‖ < s := by
  let := T.ambientCharts
  let := T.componentCharts
  have h := (T.crossingChart_radialDisks b s hs hs1).1 j
  have h1 : y ∈ protoOpen T j.1 s ∩ (protoCross T b).source ↔
      y ∈ (protoCross T b).source ∧ ‖protoNrm (protoAxis T b j) (protoCross T b y)‖ < s :=
    Set.ext_iff.mp h y
  constructor
  · intro h2; exact (h1.mp ⟨h2, hy⟩).2
  · intro h2; exact (h1.mpr ⟨hy, h2⟩).1

/-- In a crossing chart, the tube of an incident component is the coordinate product. -/
theorem protoCross_decomp (b : B.crossings)
    (j : {j : Fin B.numComponents // b.1 ∈ B.component j}) :
    ∃ x : B.component j.1, ∀ y ∈ (protoCross T b).source,
      ‖protoNrm (protoAxis T b j) (protoCross T b y)‖ < 1 →
      ∃ p ∈ protoBase T j.1 x,
        protoExt T j.1 x (p, protoNrm (protoAxis T b j) (protoCross T b y)) = y ∧
        (p : C.analyticSpace) = (protoCross T b).symm
          (protoOnAxis (protoAxis T b j) (protoTan (protoAxis T b j) (protoCross T b y))) := by
  let := T.ambientCharts
  let := T.componentCharts j.1
  refine ⟨T.crossingProductBase b j, fun y hy hn => ?_⟩
  have hr := protoOpen_region ((protoCross_tube_iff b j hy one_pos le_rfl).mpr hn)
  have h1 := T.crossing_product_mem b j ⟨y, hy⟩ hr
  obtain ⟨h2, h3⟩ := T.crossing_product b j ⟨y, hy⟩ hr
  have h4 := ((T.tube j.1).productChart (T.crossingProductBase b j)).map_target h1
  rw [(T.tube j.1).source_eq] at h4
  refine ⟨(((T.tube j.1).productChart (T.crossingProductBase b j)).symm y).1, h4.1, ?_, ?_⟩
  · have h5 : (((T.tube j.1).productChart (T.crossingProductBase b j)).symm y).2 =
        protoNrm (protoAxis T b j) (protoCross T b y) := h2
    have h6 := protoTube_agrees (T.tube j.1) h4.1 (z := _) hn
    refine (show _ = _ from h6).trans ?_
    rw [← h5]
    exact ((T.tube j.1).productChart (T.crossingProductBase b j)).right_inv h1
  · refine h3.trans ?_
    unfold protoOnAxis protoTan protoAxis protoCross
    dsimp only
    cases (T.crossingChart b).axis j <;> rfl

theorem protoTubeUnion_iff {r : ℝ} {m : M} :
    m ∈ T.openTubeUnion r ↔ ∃ j, C.inclusion m ∈ protoOpen T j r :=
  mem_iUnion

theorem protoAway_iff {m : M} :
    m ∈ prototypeAwayFromCrossings T ↔ ∀ b, C.inclusion m ∉ (protoCross T b).source :=
  Iff.rfl

theorem protoIncl_embedding : Topology.IsEmbedding C.inclusion := C.interior_embedding

theorem protoIncl_range : IsOpen (range C.inclusion) := C.interior_open

theorem protoIncl_range_iff {y : C.analyticSpace} :
    y ∈ range C.inclusion ↔ ∀ j, y ∉ B.component j := by
  have h : (range C.inclusion)ᶜ = ⋃ j, B.component j := B.boundary_eq
  have h2 := Set.ext_iff.mp h y
  rw [mem_compl_iff, mem_iUnion] at h2
  constructor
  · intro h3 j hj
    exact h2.mpr ⟨j, hj⟩ h3
  · intro h3
    by_contra h4
    obtain ⟨j, hj⟩ := h2.mp h4
    exact h3 j hj

/-! geometry of the normal disks -/
theorem protoNrm_eq_tan {a a' : Bool} (h : a ≠ a') (w : ℂ × ℂ) : protoNrm a w = protoTan a' w := by
  cases a <;> cases a' <;> simp_all [protoNrm, protoTan]

theorem protoTan_onAxis (a : Bool) (τ : ℂ) : protoTan a (protoOnAxis a τ) = τ := by
  cases a <;> simp [protoTan, protoOnAxis]

theorem protoOnAxis_continuous (a : Bool) : Continuous (protoOnAxis a) := by
  cases a
  · exact (by fun_prop : Continuous fun τ : ℂ => ((0, τ) : ℂ × ℂ))
  · exact (by fun_prop : Continuous fun τ : ℂ => ((τ, 0) : ℂ × ℂ))

theorem protoOnAxis_mem {b : B.crossings} {a : Bool} {w : ℂ × ℂ}
    (hw : w ∈ (protoCross T b).target) :
    protoOnAxis a (protoTan a w) ∈ (protoCross T b).target := by
  rw [protoCross_target] at hw ⊢
  have h1 := protoRad₁_pos T b
  have h2 := protoRad₂_pos T b
  obtain ⟨h3, h4⟩ := hw
  cases a
  · exact ⟨by simpa [protoOnAxis] using h1, by simpa [protoOnAxis, protoTan] using h4⟩
  · exact ⟨by simpa [protoOnAxis, protoTan] using h3, by simpa [protoOnAxis] using h2⟩

/-- In a crossing chart the foot point of a normal disk is the tangential projection. -/
theorem protoGeo_foot (b : B.crossings) {j : Fin B.numComponents} (hj : b.1 ∈ B.component j)
    {x p : B.component j} (hp : p ∈ protoBase T j x) {z : ℂ} (hz : ‖z‖ < 1)
    (hy : protoExt T j x (p, z) ∈ (protoCross T b).source) :
    (p : C.analyticSpace) ∈ (protoCross T b).source ∧
      protoCross T b p = protoOnAxis (protoAxis T b ⟨j, hj⟩)
        (protoTan (protoAxis T b ⟨j, hj⟩) (protoCross T b (protoExt T j x (p, z)))) := by
  have h1 := (protoCross_tube_iff b ⟨j, hj⟩ hy one_pos le_rfl).mp (protoOpen_of hp hz hz)
  obtain ⟨x', hx'⟩ := protoCross_decomp (T := T) b ⟨j, hj⟩
  obtain ⟨p', hp', h2, h3⟩ := hx' _ hy h1
  have h4 : p' = p := protoExt_base_inj hp' hp h1.le hz.le h2
  subst h4
  have h5 := protoOnAxis_mem (a := protoAxis T b ⟨j, hj⟩) ((protoCross T b).map_source hy)
  rw [h3]
  exact ⟨(protoCross T b).map_target h5, (protoCross T b).right_inv h5⟩

theorem protoGeo_overlap {i j : Fin B.numComponents} (hij : i ≠ j) {x p : B.component j}
    (hp : p ∈ protoBase T j x) {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : protoExt T j x (p, z) ∈ protoOpen T i s) :
    ∃ (b : B.crossings) (hj : b.1 ∈ B.component j),
      (p : C.analyticSpace) ∈ (protoCross T b).source ∧
      ‖protoTan (protoAxis T b ⟨j, hj⟩) (protoCross T b p)‖ < s := by
  obtain ⟨b, hi, hj, hb⟩ := protoOpen_overlap hij hy (protoOpen_of hp hz hz)
  obtain ⟨h1, h2⟩ := protoGeo_foot b hj hp hz hb
  refine ⟨b, hj, h1, ?_⟩
  have h3 := (protoCross_tube_iff b ⟨i, hi⟩ hb hs hs1).mp hy
  have h4 : protoAxis T b ⟨i, hi⟩ ≠ protoAxis T b ⟨j, hj⟩ := fun h =>
    hij (congrArg Subtype.val ((protoAxis T b).injective h))
  rw [protoNrm_eq_tan h4] at h3
  rwa [h2, protoTan_onAxis]

theorem protoGeo_center {b : B.crossings} {j : Fin B.numComponents} (hj : b.1 ∈ B.component j)
    {y : C.analyticSpace} (hy : y ∈ B.component j) (hyb : y ∈ (protoCross T b).source)
    (h : protoTan (protoAxis T b ⟨j, hj⟩) (protoCross T b y) = 0) : y = b.1 := by
  have h1 := (protoCross_component b ⟨j, hj⟩ hyb).mp hy
  obtain ⟨h2, h3⟩ := protoCross_center (T := T) b
  refine (protoCross T b).injOn hyb h2 ?_
  rw [h3]
  revert h h1
  cases protoAxis T b ⟨j, hj⟩ <;> simp only [protoTan, protoNrm] <;> intro h h1 <;>
    exact Prod.ext (by simp_all) (by simp_all)

/-- The closed punctured normal disk over a point which is not a crossing lies in the
open surface. -/
theorem protoGeo_fiber {j : Fin B.numComponents} {x p : B.component j}
    (hp : p ∈ protoBase T j x) (hpc : (p : C.analyticSpace) ∉ B.crossings) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) : protoExt T j x (p, z) ∈ range C.inclusion := by
  rw [protoIncl_range_iff]
  intro i hi
  by_cases hij : i = j
  · subst hij
    exact hz0 (protoExt_mem_component hp hz hi)
  have hcont : ContinuousAt (fun r : ℝ => protoExt T j x (p, (r : ℂ) * z)) 1 := by
    have h1 : ContinuousAt (protoExt T j x) (p, ((1 : ℝ) : ℂ) * z) := by
      apply (protoExt T j x).continuousAt
      apply protoExt_source hp
      simpa using hz
    exact ContinuousAt.comp (f := fun r : ℝ => (p, (r : ℂ) * z)) h1 (by fun_prop)
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ (b : B.crossings) (hj : b.1 ∈ B.component j),
      (p : C.analyticSpace) ∈ (protoCross T b).source ∧
      ‖protoTan (protoAxis T b ⟨j, hj⟩) (protoCross T b p)‖ < s := by
    intro s hs hs1
    have h1 : ∀ᶠ r : ℝ in 𝓝 1, protoExt T j x (p, (r : ℂ) * z) ∈ protoOpen T i s := by
      apply hcont.eventually_mem
      apply (protoOpen_isOpen T i s).mem_nhds
      simpa using protoOpen_component T i hs hi
    have h2 : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨r, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
    refine protoGeo_overlap hij hp ?_ hs hs1 h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4.1.le]
    calc r * ‖z‖ ≤ r * 1 := by gcongr; exact h4.1.le
      _ < 1 := by linarith [h4.2]
  obtain ⟨b, hj, h1, -⟩ := key 1 one_pos le_rfl
  have h2 : 0 < ‖protoTan (protoAxis T b ⟨j, hj⟩) (protoCross T b p)‖ := by
    rw [norm_pos_iff]
    intro h
    apply hpc
    rw [protoGeo_center hj p.2 h1 h]
    exact b.2
  obtain ⟨b', hj', h3, h4⟩ := key _ (lt_min h2 one_pos) (min_le_right _ _)
  obtain rfl := protoCross_disjoint h1 h3
  exact absurd (h4.trans_le (min_le_left _ _)) (lt_irrefl _)

/-- A small normal disk over a crossing lies in the crossing chart. -/
theorem protoGeo_crossing_disk (b : B.crossings) {j : Fin B.numComponents}
    (hj : b.1 ∈ B.component j) {x : B.component j} (hb : ⟨b.1, hj⟩ ∈ protoBase T j x) {z : ℂ}
    (hz : ‖z‖ < 1) (hz₁ : ‖z‖ < protoRad₁ T b) (hz₂ : ‖z‖ < protoRad₂ T b) :
    protoExt T j x (⟨b.1, hj⟩, z) ∈ (protoCross T b).source := by
  set a := protoAxis T b ⟨j, hj⟩ with ha
  set c := protoCross T b with hc
  set q : unitInterval → C.analyticSpace := fun r =>
    protoExt T j x (⟨b.1, hj⟩, ((r : ℝ) : ℂ) * z) with hq
  have hnorm : ∀ r : unitInterval, ‖((r : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
    intro r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) r.2.2
  have hqc : Continuous q := by
    refine (protoExt T j x).continuousOn.comp_continuous (by fun_prop) fun r => ?_
    exact protoExt_source hb ((hnorm r).trans hz.le)
  set K : Set C.analyticSpace := c.symm '' (protoOnAxis (!a) '' Metric.closedBall 0 ‖z‖) with hK
  have hKt : protoOnAxis (!a) '' Metric.closedBall 0 ‖z‖ ⊆ c.target := by
    rintro - ⟨ζ, hζ, rfl⟩
    have hζ' : ‖ζ‖ ≤ ‖z‖ := by simpa using hζ
    rw [hc, protoCross_target]
    have h1 := protoRad₁_pos T b
    have h2 := protoRad₂_pos T b
    cases a <;> simp only [protoOnAxis, Bool.not_true, Bool.not_false, ite_true] <;>
      constructor <;> simp <;> first | exact h1 | exact h2 | linarith
  have hKc : IsClosed K := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ (c.symm.continuousOn.mono hKt))
    exact (isCompact_closedBall _ _).image (protoOnAxis_continuous _)
  have hW : q ⁻¹' c.source = q ⁻¹' K := by
    ext r
    simp only [mem_preimage]
    constructor
    · intro hr
      have hr1 : ‖((r : ℝ) : ℂ) * z‖ < 1 := (hnorm r).trans_lt hz
      obtain ⟨h1, h2⟩ := protoGeo_foot b hj hb hr1 hr
      rw [(protoCross_center b).2] at h2
      have h3 : protoTan a (c (q r)) = 0 := by
        have := congrArg (protoTan a) h2
        rw [protoTan_onAxis] at this
        rw [← this]
        cases a <;> simp [protoTan]
      have h4 : ‖protoNrm a (c (q r))‖ ≤ ‖z‖ := by
        by_contra h5
        push Not at h5
        have h6 := (protoCross_tube_iff b ⟨j, hj⟩ hr (norm_pos_iff.mpr (norm_pos_iff.mp
          ((norm_nonneg z).trans_lt h5))) ((protoCross_tube_iff b ⟨j, hj⟩ hr one_pos le_rfl).mp
          (protoOpen_of hb hr1 hr1)).le).mp (protoOpen_of hb hr1 ((hnorm r).trans_lt h5))
        exact lt_irrefl _ h6
      refine ⟨c (q r), ⟨protoNrm a (c (q r)), by simpa using h4, ?_⟩, c.left_inv hr⟩
      revert h3
      cases a <;> simp only [protoOnAxis, protoNrm, protoTan, Bool.not_true, Bool.not_false,
        ite_true] <;> intro h3 <;> exact Prod.ext (by simp_all) (by simp_all)
    · rintro ⟨w, hw, hw'⟩
      rw [← hw']
      exact c.map_target (hKt hw)
  have hclopen : IsClopen (q ⁻¹' c.source) :=
    ⟨by rw [hW]; exact hKc.preimage hqc, c.open_source.preimage hqc⟩
  have hne : (q ⁻¹' c.source).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [mem_preimage, hq]
    have : protoExt T j x (⟨b.1, hj⟩, (((0 : unitInterval) : ℝ) : ℂ) * z) = b.1 := by
      simpa using protoExt_zero hb
    rw [this]
    exact (protoCross_center b).1
  have h1 : (1 : unitInterval) ∈ q ⁻¹' c.source := by
    rw [(isClopen_iff.mp hclopen).resolve_left hne.ne_empty]
    exact mem_univ _
  simpa [hq] using h1

theorem protoGeo_away {m : M} (hm : m ∈ prototypeAwayFromCrossings T) {r : ℝ}
    (hr : ∀ b, r ≤ protoRad₁ T b ∧ r ≤ protoRad₂ T b) (hmr : m ∈ T.openTubeUnion r) :
    ∃ (j : Fin B.numComponents) (p : B.component j) (z : ℂ),
      (p : C.analyticSpace) ∉ B.crossings ∧ z ≠ 0 ∧ ‖z‖ < 1 ∧
      protoExt T j p (p, z) = C.inclusion m := by
  obtain ⟨j, hj⟩ := protoTubeUnion_iff.mp hmr
  obtain ⟨p, z, h1, h2, h3⟩ := protoOpen_iff.mp hj
  refine ⟨j, p, z, fun hc => ?_, ?_, h1, h3⟩
  · obtain ⟨p, hp⟩ := p
    have h4 := hr ⟨p, hc⟩
    apply hm ⟨p, hc⟩
    have := protoGeo_crossing_disk (T := T) ⟨p, hc⟩ hp (protoBase_self T j _) h1 (h2.trans_le h4.1)
      (h2.trans_le h4.2)
    rw [← h3]
    exact this
  · rintro rfl
    rw [protoExt_zero (protoBase_self T j p)] at h3
    have hrange : ∀ i, C.inclusion m ∉ B.component i := protoIncl_range_iff.mp ⟨m, rfl⟩
    exact hrange j (h3 ▸ p.2)

theorem protoGeo_wing (b : B.crossings) (j : {j : Fin B.numComponents // b.1 ∈ B.component j})
    {m : M} (hm : C.inclusion m ∈ (protoCross T b).source)
    (hn : ‖protoNrm (protoAxis T b j) (protoCross T b (C.inclusion m))‖ < 1) :
    ∃ (x p : B.component j.1) (z : ℂ), p ∈ protoBase T j.1 x ∧
      (p : C.analyticSpace) ∉ B.crossings ∧ z ≠ 0 ∧ ‖z‖ < 1 ∧
      protoExt T j.1 x (p, z) = C.inclusion m := by
  obtain ⟨x, hx⟩ := protoCross_decomp (T := T) b j
  obtain ⟨p, h1, h2, h3⟩ := hx _ hm hn
  have hrange : ∀ i, C.inclusion m ∉ B.component i := protoIncl_range_iff.mp ⟨m, rfl⟩
  refine ⟨x, p, _, h1, fun hc => ?_, fun h0 => ?_, hn, h2⟩
  · have h4 := protoOnAxis_mem (a := protoAxis T b j) ((protoCross T b).map_source hm)
    have h5 : (p : C.analyticSpace) ∈ (protoCross T b).source := by
      rw [h3]; exact (protoCross T b).map_target h4
    have h6 : b = ⟨p, hc⟩ := protoCross_disjoint h5 (protoCross_center (T := T) ⟨p, hc⟩).1
    have h7 : protoCross T b p = 0 := by
      have h6' : (p : C.analyticSpace) = b.1 := (congrArg Subtype.val h6).symm
      rw [h6']
      exact (protoCross_center (T := T) b).2
    have h8 : protoTan (protoAxis T b j) (protoCross T b (C.inclusion m)) = 0 := by
      rw [h3, (protoCross T b).right_inv h4] at h7
      have := congrArg (protoTan (protoAxis T b j)) h7
      rw [protoTan_onAxis] at this
      rw [this]
      cases protoAxis T b j <;> simp [protoTan]
    set i := (protoAxis T b).symm (!protoAxis T b j) with hi
    apply hrange i.1
    rw [protoCross_component b i hm, protoNrm_eq_tan (a' := protoAxis T b j), h8]
    rw [hi, Equiv.apply_symm_apply]
    simp
  · exact hrange j.1 ((protoCross_component b j hm).mpr h0)

/-! smoothness of the inverse of the inclusion, and Lipschitz control of lifted disks -/
theorem protoReal_manifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] :
    IsManifold (modelWithCornersSelf ℝ E) (⊤ : ℕ∞) M :=
  IsManifold.restrictScalars_of_ne_zero (E := E) (M := M) (m := ⊤) _ (by simp) inferInstance

variable (T) in
theorem protoIncl_inv_smooth : ∃ g : C.analyticSpace → M, (∀ m, g (C.inclusion m) = m) ∧
    letI := T.ambientCharts
    ∀ y ∈ range C.inclusion,
      ContMDiffAt (modelWithCornersSelf ℝ (ℂ × ℂ)) (modelWithCornersSelf ℝ E) (⊤ : ℕ∞) g y := by
  let := T.ambientCharts
  have := T.ambientComplex
  have := T.ambientReal
  let V : TopologicalSpace.Opens C.analyticSpace := ⟨range C.inclusion, protoIncl_range⟩
  let g := Function.invFun C.inclusion
  have hg : ∀ m, g (C.inclusion m) = m :=
    Function.leftInverse_invFun protoIncl_embedding.injective
  refine ⟨g, hg, ?_⟩
  have h1 : MDifferentiable (modelWithCornersSelf ℂ (ℂ × ℂ)) (modelWithCornersSelf ℂ (ℂ × ℂ))
      (Subtype.val : V → C.analyticSpace) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have h2 := (T.analytic_compatibility (Subtype.val : V → C.analyticSpace)).mp h1
  have h3 : MDifferentiable (modelWithCornersSelf ℂ (ℂ × ℂ)) (modelWithCornersSelf ℂ E)
      (fun y : V => g y) := by
    rw [C.interior_test_holomorphic]
    have : (fun y : V => (C.kappa (qpCompactificationInteriorPoint C.denseCompactification
        (S.iota (g y)))).val) = C.ambientMap ∘ (Subtype.val : V → C.analyticSpace) := by
      funext y
      obtain ⟨m, hm⟩ := y.2
      have : C.inclusion (g y) = y := by rw [← hm, hg]
      exact congrArg Subtype.val this
    rw [this]
    exact h2
  have h4 : ContMDiff (modelWithCornersSelf ℂ (ℂ × ℂ)) (modelWithCornersSelf ℂ E) (⊤ : ℕ∞)
      (fun y : V => g y) := h3.contMDiff
  have h5 : ContMDiff (modelWithCornersSelf ℝ (ℂ × ℂ)) (modelWithCornersSelf ℝ E) (⊤ : ℕ∞)
      (fun y : V => g y) := h4.restrictScalars (𝕜 := ℝ)
  intro y hy
  exact contMDiffAt_subtype_iff.mp (h5 ⟨y, hy⟩)

theorem protoExt_lipschitz {j : Fin B.numComponents} {x p : B.component j}
    (hp : p ∈ protoBase T j x) {w₀ : ℂ} (hw₀ : 0 ≤ w₀.re) {m₀ : M}
    (hm₀ : C.inclusion m₀ = protoExt T j x (p, ksLogPolarPoint w₀.re w₀.im)) :
    ∃ U ∈ 𝓝 w₀, ∃ K : NNReal, ∀ w ∈ U, ∀ w' ∈ U, ∀ m m' : M,
      C.inclusion m = protoExt T j x (p, ksLogPolarPoint w.re w.im) →
      C.inclusion m' = protoExt T j x (p, ksLogPolarPoint w'.re w'.im) →
      dist (chartAt E m₀ m) (chartAt E m₀ m') ≤ K * dist w w' := by
  let := T.ambientCharts
  let := T.componentCharts j
  have := protoReal_manifold E M
  obtain ⟨g, hg, hgs⟩ := protoIncl_inv_smooth T
  have h1 : ContMDiffAt (modelWithCornersSelf ℝ ℂ)
      ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ)) (⊤ : ℕ∞)
      (fun w : ℂ => ((p, ksLogPolarPoint w.re w.im) : B.component j × ℂ)) w₀ :=
    contMDiffAt_const.prodMk protoAux_logPolar_contDiff.contMDiff.contMDiffAt
  have hsrc : ((p, ksLogPolarPoint w₀.re w₀.im) : B.component j × ℂ) ∈
      ((T.tube j).extendedChart x).source := by
    apply protoExt_source hp
    rw [protoAux_logPolar_norm]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h2 : ContMDiffAt ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
      (modelWithCornersSelf ℝ (ℂ × ℂ)) (⊤ : ℕ∞) ((T.tube j).extendedChart x)
      (p, ksLogPolarPoint w₀.re w₀.im) :=
    ((T.tube j).extended_smooth x).contMDiffAt
      (((T.tube j).extendedChart x).open_source.mem_nhds hsrc)
  have hm₀' : C.inclusion m₀ = (T.tube j).extendedChart x (p, ksLogPolarPoint w₀.re w₀.im) := hm₀
  have h3 : ContMDiffAt (modelWithCornersSelf ℝ (ℂ × ℂ)) (modelWithCornersSelf ℝ E) (⊤ : ℕ∞) g
      ((T.tube j).extendedChart x (p, ksLogPolarPoint w₀.re w₀.im)) :=
    hgs _ ⟨m₀, hm₀'⟩
  have h4 : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) (⊤ : ℕ∞)
      (chartAt E m₀) (g ((T.tube j).extendedChart x (p, ksLogPolarPoint w₀.re w₀.im))) := by
    rw [← hm₀', hg]
    exact contMDiffOn_chart.contMDiffAt ((chartAt E m₀).open_source.mem_nhds
      (mem_chart_source E m₀))
  have h5 : ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) (⊤ : ℕ∞)
      (fun w : ℂ => chartAt E m₀ (g ((T.tube j).extendedChart x
        (p, ksLogPolarPoint w.re w.im)))) w₀ :=
    h4.comp w₀ (h3.comp w₀ (h2.comp w₀ h1))
  have h6 := (contMDiffAt_iff_contDiffAt.mp h5).of_le (m := 1) (by exact_mod_cast le_top)
  obtain ⟨K, U, hU, hK⟩ := h6.exists_lipschitzOnWith
  refine ⟨U, hU, K, fun w hw w' hw' m m' hm hm' => ?_⟩
  have h7 := hK.dist_le_mul w hw w' hw'
  have e1 : g ((T.tube j).extendedChart x (p, ksLogPolarPoint w.re w.im)) = m := by
    rw [← hg m, hm]; rfl
  have e2 : g ((T.tube j).extendedChart x (p, ksLogPolarPoint w'.re w'.im)) = m' := by
    rw [← hg m', hm']; rfl
  simp only [e1, e2] at h7
  exact h7

/-! normal charts through points which are not crossings -/
theorem protoCrossings_closed : IsClosed B.crossings := by
  have h : B.crossings = ⋃ i : Fin B.numComponents, ⋃ j : Fin B.numComponents, ⋃ _ : i ≠ j,
      (B.component i ∩ B.component j) := by
    ext x
    simp only [QPCompactification.SNCBoundary.crossings, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      exists_prop]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => (B.component_closed i).inter (B.component_closed j)

theorem protoAux_shift_eq (w : ℂ) :
    ksLogPolarPoint (w + ⟨0, 2 * Real.pi⟩).re (w + ⟨0, 2 * Real.pi⟩).im =
      ksLogPolarPoint w.re w.im := by
  have h1 : (w + ⟨0, 2 * Real.pi⟩).re = w.re := by simp
  have h2 : (w + ⟨0, 2 * Real.pi⟩).im = w.im + 2 * Real.pi := by simp
  rw [h1, h2, protoAux_logPolar_add_one]

variable (T) in
/-- Lifting the closed punctured normal disks over a small base patch to the covering. -/
theorem protoNormal_data (hπ : IsQuotientCoveringMap π G) {j : Fin B.numComponents}
    (p₀ : B.component j) (hp₀ : (p₀ : C.analyticSpace) ∉ B.crossings) :
    ∃ (base : TopologicalSpace.Opens (B.component j)) (lift : base → ℂ → X) (m : G),
      p₀ ∈ base ∧ (∀ p ∈ base, p ∈ protoBase T j p₀) ∧
      Continuous (fun q : base × ℂ => lift q.1 q.2) ∧
      (∀ (p : base) (w : ℂ), 0 ≤ w.re →
        C.inclusion (π (lift p w)) = protoExt T j p₀ (p.1, ksLogPolarPoint w.re w.im)) ∧
      ∀ (p : base) (w : ℂ), lift p (w + ⟨0, 2 * Real.pi⟩) = m • lift p w := by
  let := T.componentCharts j
  obtain ⟨e, he1, he2, he3⟩ := protoAux_diskChart p₀
    ((protoBase T j p₀ : Set (B.component j)) ∩ {p | (p : C.analyticSpace) ∉ B.crossings})
    ((protoBase T j p₀).isOpen.inter
      (protoCrossings_closed.isOpen_compl.preimage continuous_subtype_val))
    ⟨protoBase_self T j p₀, hp₀⟩
  have hsymm : ∀ z, e.symm z ∈ e.source := fun z => e.map_target (by rw [he3]; exact mem_univ z)
  have hnorm : ∀ w : ℂ, ‖ksLogPolarPoint (max 0 w.re) w.im‖ ≤ 1 := by
    intro w
    rw [protoAux_logPolar_norm, Real.exp_le_one_iff]
    linarith [le_max_left 0 w.re]
  set F₀ : ℂ × ℂ → C.analyticSpace := fun q =>
    protoExt T j p₀ (e.symm q.1, ksLogPolarPoint (max 0 q.2.re) q.2.im) with hF₀
  have hF₀r : ∀ q, ∃ m, C.inclusion m = F₀ q := fun q =>
    protoGeo_fiber (he2 (hsymm q.1)).1 (he2 (hsymm q.1)).2 (protoAux_logPolar_ne _ _) (hnorm q.2)
  choose f hf using hF₀r
  have hF₀c : Continuous F₀ := by
    refine (protoExt T j p₀).continuousOn.comp_continuous ?_ fun q =>
      protoExt_source (he2 (hsymm q.1)).1 (hnorm q.2)
    have h1 : Continuous e.symm := by
      have := e.continuousOn_symm
      rw [he3] at this
      exact continuousOn_univ.mp this
    have h2 : Continuous (fun w : ℂ => ksLogPolarPoint (max 0 w.re) w.im) := by
      unfold ksLogPolarPoint
      fun_prop
    exact (h1.comp continuous_fst).prodMk (h2.comp continuous_snd)
  have hfc : Continuous f := by
    rw [(protoIncl_embedding (C := C)).continuous_iff]
    have : C.inclusion ∘ f = F₀ := funext hf
    rw [this]
    exact hF₀c
  obtain ⟨F, hFc, hF⟩ := protoAux_lift_exists hπ f hfc
  obtain ⟨m, hm⟩ := protoAux_lift_deck hπ hFc
    (F' := fun q : ℂ × ℂ => F (q.1, q.2 + ⟨0, 2 * Real.pi⟩)) (by fun_prop) (by
      intro q
      rw [hF, hF]
      apply (protoIncl_embedding (C := C)).injective
      rw [hf, hf]
      simp only [hF₀]
      have h1 : (q.2 + ⟨0, 2 * Real.pi⟩).re = q.2.re := by simp
      have h2 : (q.2 + ⟨0, 2 * Real.pi⟩).im = q.2.im + 2 * Real.pi := by simp
      rw [h1, h2, protoAux_logPolar_add_one])
  refine ⟨⟨e.source, e.open_source⟩, fun p w => F (e p.1, w), m, he1,
    fun p hp => (he2 hp).1, ?_, ?_, ?_⟩
  · refine hFc.comp (Continuous.prodMk ?_ continuous_snd)
    exact (e.continuousOn.comp_continuous continuous_subtype_val fun p => p.2).comp continuous_fst
  · intro p w hw
    rw [hF, hf]
    simp only [hF₀]
    rw [max_eq_right hw, e.left_inv p.2]
  · intro p w
    exact hm (e p.1, w)

variable {k}

/-- The fixed section is locally Lipschitz along each lifted closed normal disk. -/
theorem protoNormal_lipschitz (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    {j : Fin B.numComponents} {x p : B.component j} (hp : p ∈ protoBase T j x) {l : ℂ → X}
    (hl : ContinuousOn l {w : ℂ | 0 ≤ w.re})
    (hproj : ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (l w)) = protoExt T j x (p, ksLogPolarPoint w.re w.im))
    {w₀ : ℂ} (hw₀ : 0 ≤ w₀.re) :
    ∃ U ∈ 𝓝 w₀, ∃ K : NNReal, LipschitzOnWith K (fun w => k (l w)) ({w : ℂ | 0 ≤ w.re} ∩ U) := by
  obtain ⟨U₁, hU₁, L, -, hL⟩ := hk (l w₀)
  obtain ⟨U₂, hU₂, K, hK⟩ := protoExt_lipschitz hp hw₀ (hproj w₀ hw₀)
  obtain ⟨U₃, hU₃, h3⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((hl w₀ hw₀) hU₁)
  refine ⟨U₂ ∩ U₃, Filter.inter_mem hU₂ hU₃, L * K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro w ⟨hw, hw2, hw3⟩ w' ⟨hw', hw2', hw3'⟩
  have h1 := hL (l w) (h3 ⟨hw3, hw⟩) (l w') (h3 ⟨hw3', hw'⟩)
  have h2 := hK w hw2 w' hw2' _ _ (hproj w hw) (hproj w' hw')
  calc dist (k (l w)) (k (l w')) ≤ L * _ := h1
    _ ≤ L * (K * dist w w') := by gcongr
    _ = ((L * K : NNReal) : ℝ) * dist w w' := by push_cast; ring

variable (k) in
/-- A normal chart exists around every point of a component which is not a crossing, and it
parametrizes the lifts of the punctured normal disks over its base. -/
theorem protoNormal_chart (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) {j : Fin B.numComponents}
    {x p₀ : B.component j} (hp : p₀ ∈ protoBase T j x)
    (hp₀ : (p₀ : C.analyticSpace) ∉ B.crossings) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) {y : X}
    (hy : protoExt T j x (p₀, z) = C.inclusion (π y)) :
    ∃ (P : PrototypeNormalChart (π := π) T k) (p : P.base) (w : diskHalfCylinder 1) (g : G),
      P.component = j ∧ y = g • P.liftPoint p w.1 := by
  obtain ⟨base, lift, m, h1, h2, h3, h4, h5⟩ := protoNormal_data T hπ p₀ hp₀
  have hz1 : diskLogRadius 1 = 0 := protoAux_logRadius_one
  let P : PrototypeNormalChart (π := π) T k :=
    { component := j
      center := p₀
      base := base
      liftPoint := lift
      continuous_lift := h3.continuousOn
      projection_eq := fun p w hw => ⟨h2 p.1 p.2, h4 p w (hz1 ▸ hw)⟩
      meridian := m
      shift := fun p w _ => h5 p w
      traceSection := fun p => ⟨fun w => k (lift p w.1), fun w => by
        have := k.map_smul' m (lift p w.1)
        rw [← h5 p w.1] at this
        exact this⟩
      traceExtension := fun p => by
        refine ⟨fun w hw => ?_, fun w _ => ?_, fun w hw => ?_⟩
        · rw [diskProto_ambient_eq _ hw]
        · have := k.map_smul' m (lift p w)
          rw [← h5 p w] at this
          exact this
        · have hS : {q : ℂ | diskLogRadius 1 ≤ q.re} = {q : ℂ | 0 ≤ q.re} := by rw [hz1]
          rw [hS] at hw ⊢
          exact protoNormal_lipschitz hk (h2 p.1 p.2) (l := lift p)
            (h3.comp (by fun_prop : Continuous fun w : ℂ => (p, w))).continuousOn (h4 p) hw
      semisimple := by
        refine hsemisimple j p₀ p₀ (protoBase_self T j p₀) 1 one_pos le_rfl 0
          (fun r => lift ⟨p₀, h1⟩ ⟨0, 2 * Real.pi * r⟩) m ?_ ?_ ?_
        · refine Continuous.continuousOn (h3.comp (Continuous.prodMk continuous_const ?_))
          have : (fun r : ℝ => (⟨0, 2 * Real.pi * r⟩ : ℂ)) =
              fun r : ℝ => ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
            funext r
            apply Complex.ext <;> simp
          rw [this]
          fun_prop
        · intro r _
          rw [hz1]
          have := h4 ⟨p₀, h1⟩ ⟨0, 2 * Real.pi * r⟩ le_rfl
          simp only at this
          rw [zero_add]
          exact this
        · have := h5 ⟨p₀, h1⟩ 0
          have e1 : (0 : ℂ) + ⟨0, 2 * Real.pi⟩ = ⟨0, 2 * Real.pi * 1⟩ := by
            apply Complex.ext <;> simp
          have e2 : (0 : ℂ) = ⟨0, 2 * Real.pi * 0⟩ := by
            apply Complex.ext <;> simp
          rw [e1] at this
          rw [this, ← e2] }
  obtain ⟨u, hu, hu'⟩ := protoExt_change hp (protoBase_self T j p₀)
  have hu0 : u * z ≠ 0 := mul_ne_zero (norm_pos_iff.mp (by rw [hu]; exact one_pos)) hz0
  obtain ⟨w, hw1, hw2⟩ := protoAux_logPolar_surj hu0
  have hw0 : 0 < w.re := by
    rw [norm_mul, hu, one_mul] at hw2
    rw [← hw2, Real.exp_lt_one_iff] at hz
    linarith
  have hw3 : C.inclusion (π (lift ⟨p₀, h1⟩ w)) = C.inclusion (π y) := by
    rw [h4 _ _ hw0.le, hw1, ← hu' z hz.le, hy]
  obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.mp (protoIncl_embedding.injective hw3).symm
  exact ⟨P, ⟨p₀, h1⟩, ⟨w, by simpa [diskHalfCylinder, hz1] using hw0⟩, g, rfl, hg.symm⟩

/-! crossing models -/
theorem protoAux_zpow {G X : Type*} [Group G] [MulAction G X] (m : G) (φ : ℤ → X)
    (h : ∀ n, φ (n + 1) = m • φ n) (n : ℤ) : φ n = m ^ n • φ 0 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [h, ih, smul_smul, ← zpow_one_add, add_comm]
  | pred i ih =>
    have h1 := h (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    rw [eq_inv_smul_iff.mpr h1.symm, smul_smul]
    congr 1
    group

/-- The point with the given coordinates normal to and along the axis `a`. -/
def protoPt (a : Bool) (ν τ : ℂ) : ℂ × ℂ := if a then (τ, ν) else (ν, τ)

theorem protoNrm_pt (a : Bool) (ν τ : ℂ) : protoNrm a (protoPt a ν τ) = ν := by
  cases a <;> simp [protoNrm, protoPt]

theorem protoTan_pt (a : Bool) (ν τ : ℂ) : protoTan a (protoPt a ν τ) = τ := by
  cases a <;> simp [protoTan, protoPt]

theorem protoCross_range (b : B.crossings) {z : ℂ × ℂ} (hz : z ∈ (protoCross T b).target)
    (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) : (protoCross T b).symm z ∈ range C.inclusion := by
  rw [protoIncl_range_iff (B := B)]
  intro i hi
  have hs := (protoCross T b).map_target hz
  by_cases hb : b.1 ∈ B.component i
  · have h3 := (protoCross_component b ⟨i, hb⟩ hs).mp hi
    rw [(protoCross T b).right_inv hz] at h3
    revert h3
    cases protoAxis T b ⟨i, hb⟩ <;> simp [protoNrm, h1, h2]
  · exact protoCross_absent hb hs hi

/-- The holonomy of a small loop around either axis of a crossing is semisimple. -/
theorem protoCrossing_semisimple (hsemisimple : PrototypePeripheralSemisimple T π ρ)
    (b : B.crossings) (a : Bool) {s θ : ℝ} (hs : 0 < s) {τ : ℂ} {l : ℝ → X} {g : G}
    (hl : ContinuousOn l (Icc 0 1))
    (htar : ∀ r : ℝ, protoPt a (ksLogPolarPoint s (θ + 2 * Real.pi * r)) τ ∈
      (protoCross T b).target)
    (hproj : ∀ r ∈ Icc (0 : ℝ) 1, C.inclusion (π (l r)) = (protoCross T b).symm
      (protoPt a (ksLogPolarPoint s (θ + 2 * Real.pi * r)) τ))
    (hend : l 1 = g • l 0) : Metric.IsSemisimple (ρ g) := by
  obtain ⟨x, hx⟩ := protoCross_decomp (T := T) b ((protoAxis T b).symm a)
  rw [Equiv.apply_symm_apply] at hx
  have key : ∀ r : ℝ, ∃ p ∈ protoBase T ((protoAxis T b).symm a).1 x,
      protoExt T ((protoAxis T b).symm a).1 x (p, ksLogPolarPoint s (θ + 2 * Real.pi * r)) =
        (protoCross T b).symm (protoPt a (ksLogPolarPoint s (θ + 2 * Real.pi * r)) τ) ∧
      (p : C.analyticSpace) = (protoCross T b).symm (protoOnAxis a τ) := by
    intro r
    have h1 := hx _ ((protoCross T b).map_target (htar r))
    rw [(protoCross T b).right_inv (htar r), protoNrm_pt, protoTan_pt] at h1
    apply h1
    rw [protoAux_logPolar_norm, Real.exp_lt_one_iff]
    linarith
  obtain ⟨p, hp, -, hp2⟩ := key 0
  have hrad : diskLogRadius (Real.exp (-s)) = s := by simp [diskLogRadius]
  refine hsemisimple ((protoAxis T b).symm a).1 x p hp (Real.exp (-s)) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith)) θ l g hl (fun r hr => ?_) hend
  obtain ⟨p', hp', h1, h2⟩ := key r
  have h3 : p' = p := Subtype.ext (h2.trans hp2.symm)
  rw [h3] at h1
  rw [hproj r hr, hrad]
  exact h1.symm

variable (T) in
/-- The domain of logarithmic coordinates over the crossing bidisk. -/
def protoDom (b : B.crossings) : Set (ℂ × ℂ) :=
  {w | diskLogRadius (protoRad₁ T b) < w.1.re ∧ diskLogRadius (protoRad₂ T b) < w.2.re}

theorem protoDom_target {b : B.crossings} {w : ℂ × ℂ} (hw : w ∈ protoDom T b) :
    (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im) ∈ (protoCross T b).target := by
  rw [protoCross_target]
  constructor
  · simpa [protoAux_logPolar_norm] using (protoAux_logRadius_lt (protoRad₁_pos T b)).mp hw.1
  · simpa [protoAux_logPolar_norm] using (protoAux_logRadius_lt (protoRad₂_pos T b)).mp hw.2

/-- Reparametrization of the real line onto the half line above `s`, on real parts. -/
def protoAux_E (s : ℝ) (z : ℂ) : ℂ := ⟨s + Real.exp z.re, z.im⟩

/-- The inverse reparametrization. -/
def protoAux_L (s : ℝ) (w : ℂ) : ℂ := ⟨Real.log (w.re - s), w.im⟩

theorem protoAux_E_re (s : ℝ) (z : ℂ) : s < (protoAux_E s z).re := by
  simp only [protoAux_E]
  linarith [Real.exp_pos z.re]

theorem protoAux_E_continuous (s : ℝ) : Continuous (protoAux_E s) := by
  have : protoAux_E s = fun z : ℂ => ((s + Real.exp z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [protoAux_E, Complex.exp_ofReal_re]
  rw [this]
  fun_prop

theorem protoAux_L_continuousOn (s : ℝ) : ContinuousOn (protoAux_L s) {w | s < w.re} := by
  have : protoAux_L s =
      fun w : ℂ => ((Real.log (w.re - s) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [protoAux_L]
  rw [this]
  have h1 : ContinuousOn (fun w : ℂ => Real.log (w.re - s)) {w | s < w.re} :=
    ContinuousOn.log (by fun_prop) fun w hw => (sub_pos.mpr hw).ne'
  exact (Complex.continuous_ofReal.comp_continuousOn h1).add (by fun_prop)

theorem protoAux_E_L {s : ℝ} {w : ℂ} (hw : s < w.re) : protoAux_E s (protoAux_L s w) = w := by
  apply Complex.ext
  · simp only [protoAux_E, protoAux_L]
    rw [Real.exp_log (by linarith)]
    ring
  · simp [protoAux_E, protoAux_L]

theorem protoAux_E_shift (s : ℝ) (z : ℂ) :
    protoAux_E s (z + ⟨0, 2 * Real.pi⟩) = protoAux_E s z + ⟨0, 2 * Real.pi⟩ := by
  apply Complex.ext <;> simp [protoAux_E]

theorem protoAux_L_shift (s : ℝ) (w : ℂ) :
    protoAux_L s (w + ⟨0, 2 * Real.pi⟩) = protoAux_L s w + ⟨0, 2 * Real.pi⟩ := by
  apply Complex.ext <;> simp [protoAux_L]

variable (T) in
theorem protoCrossing_chart_lift (b : B.crossings) :
    ∃ f : ℂ × ℂ → M, Continuous f ∧ ∀ q, C.inclusion (f q) = (protoCross T b).symm
      (ksLogPolarPoint (protoAux_E (diskLogRadius (protoRad₁ T b)) q.1).re
          (protoAux_E (diskLogRadius (protoRad₁ T b)) q.1).im,
        ksLogPolarPoint (protoAux_E (diskLogRadius (protoRad₂ T b)) q.2).re
          (protoAux_E (diskLogRadius (protoRad₂ T b)) q.2).im) := by
  have hdom : ∀ q : ℂ × ℂ, (protoAux_E (diskLogRadius (protoRad₁ T b)) q.1,
      protoAux_E (diskLogRadius (protoRad₂ T b)) q.2) ∈ protoDom T b := fun q =>
    ⟨protoAux_E_re _ _, protoAux_E_re _ _⟩
  have hF₀r := fun q => protoCross_range b (protoDom_target (hdom q)) (protoAux_logPolar_ne _ _)
      (protoAux_logPolar_ne _ _)
  choose f hf using hF₀r
  refine ⟨f, ?_, hf⟩
  rw [(protoIncl_embedding (C := C)).continuous_iff]
  refine Continuous.congr ?_ fun q => (hf q).symm
  refine (protoCross T b).symm.continuousOn.comp_continuous ?_ fun q => protoDom_target (hdom q)
  exact ((protoAux_logPolar_contDiff.continuous.comp (protoAux_E_continuous _)).comp
    continuous_fst).prodMk
    ((protoAux_logPolar_contDiff.continuous.comp (protoAux_E_continuous _)).comp continuous_snd)

variable (T) in
/-- Lifting the punctured crossing bidisk to the covering, in logarithmic coordinates. -/
theorem protoCrossing_data (hπ : IsQuotientCoveringMap π G) (b : B.crossings) :
    ∃ (lift : ℂ × ℂ → X) (m₁ m₂ : G), ContinuousOn lift (protoDom T b) ∧
      (∀ w ∈ protoDom T b, C.inclusion (π (lift w)) = (protoCross T b).symm
        (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im)) ∧
      ∀ w ∈ protoDom T b, lift (w.1 + ⟨0, 2 * Real.pi⟩, w.2) = m₁ • lift w ∧
        lift (w.1, w.2 + ⟨0, 2 * Real.pi⟩) = m₂ • lift w := by
  obtain ⟨f, hfc, hf⟩ := protoCrossing_chart_lift T b
  obtain ⟨F, hFc, hF⟩ := protoAux_lift_exists hπ f hfc
  obtain ⟨m₁, hm₁⟩ := protoAux_lift_deck hπ hFc
    (F' := fun q : ℂ × ℂ => F (q.1 + ⟨0, 2 * Real.pi⟩, q.2)) (by fun_prop) (by
      intro q
      rw [hF, hF]
      apply (protoIncl_embedding (C := C)).injective
      rw [hf, hf]
      simp only
      rw [protoAux_E_shift, protoAux_shift_eq])
  obtain ⟨m₂, hm₂⟩ := protoAux_lift_deck hπ hFc
    (F' := fun q : ℂ × ℂ => F (q.1, q.2 + ⟨0, 2 * Real.pi⟩)) (by fun_prop) (by
      intro q
      rw [hF, hF]
      apply (protoIncl_embedding (C := C)).injective
      rw [hf, hf]
      simp only
      rw [protoAux_E_shift, protoAux_shift_eq])
  refine ⟨fun w => F (protoAux_L (diskLogRadius (protoRad₁ T b)) w.1,
    protoAux_L (diskLogRadius (protoRad₂ T b)) w.2), m₁, m₂, ?_, ?_, ?_⟩
  · refine hFc.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (protoAux_L_continuousOn _).comp continuousOn_fst fun w hw => hw.1
    · exact (protoAux_L_continuousOn _).comp continuousOn_snd fun w hw => hw.2
  · intro w hw
    rw [hF, hf]
    simp only
    rw [protoAux_E_L hw.1, protoAux_E_L hw.2]
  · intro w hw
    simp only
    rw [protoAux_L_shift, protoAux_L_shift]
    exact ⟨hm₁ (protoAux_L (diskLogRadius (protoRad₁ T b)) w.1,
      protoAux_L (diskLogRadius (protoRad₂ T b)) w.2),
      hm₂ (protoAux_L (diskLogRadius (protoRad₁ T b)) w.1,
        protoAux_L (diskLogRadius (protoRad₂ T b)) w.2)⟩

theorem protoPt_false (ν τ : ℂ) : protoPt false ν τ = (ν, τ) := rfl

theorem protoPt_true (ν τ : ℂ) : protoPt true ν τ = (τ, ν) := rfl

theorem protoAux_vertical (s : ℝ) : Continuous fun r : ℝ => (⟨s, 0 + 2 * Real.pi * r⟩ : ℂ) := by
  have : (fun r : ℝ => (⟨s, 0 + 2 * Real.pi * r⟩ : ℂ)) =
      fun r : ℝ => (s : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    funext r
    apply Complex.ext <;> simp
  rw [this]
  fun_prop

theorem protoAux_turn (s : ℝ) : (⟨s, 0 + 2 * Real.pi * 1⟩ : ℂ) =
    ⟨s, 0 + 2 * Real.pi * 0⟩ + ⟨0, 2 * Real.pi⟩ := by
  apply Complex.ext <;> simp

/-- Both meridians of a crossing have semisimple holonomy. -/
theorem protoCrossing_meridians (hsemisimple : PrototypePeripheralSemisimple T π ρ)
    (b : B.crossings) {lift : ℂ × ℂ → X} {m₁ m₂ : G} (h1 : ContinuousOn lift (protoDom T b))
    (h2 : ∀ w ∈ protoDom T b, C.inclusion (π (lift w)) = (protoCross T b).symm
        (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im))
    (h3 : ∀ w ∈ protoDom T b, lift (w.1 + ⟨0, 2 * Real.pi⟩, w.2) = m₁ • lift w ∧
        lift (w.1, w.2 + ⟨0, 2 * Real.pi⟩) = m₂ • lift w) :
    Metric.IsSemisimple (ρ m₁) ∧ Metric.IsSemisimple (ρ m₂) := by
  obtain ⟨s₁, h10, h11⟩ : ∃ s : ℝ, 0 < s ∧ diskLogRadius (protoRad₁ T b) < s :=
    ⟨max (diskLogRadius (protoRad₁ T b)) 0 + 1,
      by linarith [le_max_right (diskLogRadius (protoRad₁ T b)) 0],
      by linarith [le_max_left (diskLogRadius (protoRad₁ T b)) 0]⟩
  obtain ⟨s₂, h20, h21⟩ : ∃ s : ℝ, 0 < s ∧ diskLogRadius (protoRad₂ T b) < s :=
    ⟨max (diskLogRadius (protoRad₂ T b)) 0 + 1,
      by linarith [le_max_right (diskLogRadius (protoRad₂ T b)) 0],
      by linarith [le_max_left (diskLogRadius (protoRad₂ T b)) 0]⟩
  have hdom : ∀ r r' : ℝ, ((⟨s₁, r⟩, ⟨s₂, r'⟩) : ℂ × ℂ) ∈ protoDom T b := fun r r' => ⟨h11, h21⟩
  constructor
  · refine protoCrossing_semisimple hsemisimple b false (s := s₁) (θ := 0) h10
      (τ := ksLogPolarPoint s₂ 0) (l := fun r => lift (⟨s₁, 0 + 2 * Real.pi * r⟩, ⟨s₂, 0⟩))
      (g := m₁) ?_ (fun r => ?_) (fun r _ => ?_) ?_
    · exact h1.comp ((protoAux_vertical s₁).prodMk continuous_const).continuousOn
        fun r _ => hdom _ _
    · rw [protoPt_false]
      have h := protoDom_target (hdom (0 + 2 * Real.pi * r) 0)
      exact h
    · rw [protoPt_false]
      have h := h2 _ (hdom (0 + 2 * Real.pi * r) 0)
      exact h
    · rw [protoAux_turn]
      exact (h3 _ (hdom (0 + 2 * Real.pi * 0) 0)).1
  · refine protoCrossing_semisimple hsemisimple b true (s := s₂) (θ := 0) h20
      (τ := ksLogPolarPoint s₁ 0) (l := fun r => lift (⟨s₁, 0⟩, ⟨s₂, 0 + 2 * Real.pi * r⟩))
      (g := m₂) ?_ (fun r => ?_) (fun r _ => ?_) ?_
    · exact h1.comp (continuous_const.prodMk (protoAux_vertical s₂)).continuousOn
        fun r _ => hdom _ _
    · rw [protoPt_true]
      have h := protoDom_target (hdom 0 (0 + 2 * Real.pi * r))
      exact h
    · rw [protoPt_true]
      have h := h2 _ (hdom 0 (0 + 2 * Real.pi * r))
      exact h
    · rw [protoAux_turn]
      exact (h3 _ (hdom 0 (0 + 2 * Real.pi * 0))).2

/-- The two meridians of a crossing commute. -/
theorem protoCrossing_commute (hπ : IsQuotientCoveringMap π G)
    (b : B.crossings) {lift : ℂ × ℂ → X} {m₁ m₂ : G}
    (h3 : ∀ w ∈ protoDom T b, lift (w.1 + ⟨0, 2 * Real.pi⟩, w.2) = m₁ • lift w ∧
        lift (w.1, w.2 + ⟨0, 2 * Real.pi⟩) = m₂ • lift w) : Commute m₁ m₂ := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ × ℂ, w ∈ protoDom T b :=
    ⟨(⟨diskLogRadius (protoRad₁ T b) + 1, 0⟩, ⟨diskLogRadius (protoRad₂ T b) + 1, 0⟩),
      lt_add_one _, lt_add_one _⟩
  have hw1 : (w.1 + ⟨0, 2 * Real.pi⟩, w.2) ∈ protoDom T b :=
    ⟨by simpa using hw.1, hw.2⟩
  have hw2 : (w.1, w.2 + ⟨0, 2 * Real.pi⟩) ∈ protoDom T b :=
    ⟨hw.1, by simpa using hw.2⟩
  have e1 := (h3 _ hw).1
  have e2 := (h3 _ hw).2
  have e3 := (h3 _ hw1).2
  have e4 := (h3 _ hw2).1
  refine protoAux_smul_cancel hπ (x := lift w) ?_
  rw [mul_smul, mul_smul, ← e1, ← e2]
  exact e4.symm.trans e3

/-- The flat torus model over a crossing, read on a lift of the punctured bidisk. -/
theorem protoCrossing_model (hπ : IsQuotientCoveringMap π G)
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) (b : B.crossings) :
    Nonempty (PrototypeCrossingModel (π := π) (ρ := ρ) T b) := by
  obtain ⟨lift, m₁, m₂, h1, h2, h3⟩ := protoCrossing_data T hπ b
  have hcomm := protoCrossing_commute hπ b h3
  obtain ⟨hss₁, hss₂⟩ := protoCrossing_meridians hsemisimple b h1 h2 h3
  obtain ⟨h, e1, e2, e3, e4⟩ := exists_equivariant_flat_torus_map (hcomm.map ρ) hss₁ hss₂
  exact ⟨{
    liftPoint := lift
    meridian₁ := m₁
    meridian₂ := m₂
    commute := hcomm.map ρ
    angular := h
    equivariant := e1
    flat := e2
    speed₁ := e3
    speed₂ := e4
    continuous_lift := h1
    projection_eq := fun w hw1 hw2 => h2 w ⟨hw1, hw2⟩
    shifts := fun w hw1 hw2 => h3 w ⟨hw1, hw2⟩ }⟩

theorem protoCrossing_proj {b : B.crossings} (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b)
    {w : ℂ × ℂ} (hw : w ∈ protoDom T b) : C.inclusion (π (H.liftPoint w)) =
      (protoCross T b).symm (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im) :=
  H.projection_eq w hw.1 hw.2

/-- The angular model is a well-defined equivariant function on the lifts of the bidisk. -/
theorem protoCrossing_consistent (hπ : IsQuotientCoveringMap π G) {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) {w w' : ℂ × ℂ} (hw : w ∈ protoDom T b)
    (hw' : w' ∈ protoDom T b) {g g' : G} (h : g • H.liftPoint w = g' • H.liftPoint w') :
    w.1.re = w'.1.re ∧ w.2.re = w'.2.re ∧ ρ g (H.value w) = ρ g' (H.value w') := by
  have h1 : π (H.liftPoint w) = π (H.liftPoint w') := by
    rw [← hπ.map_smul g, h, hπ.map_smul]
  have h2 := congrArg C.inclusion h1
  rw [protoCrossing_proj H hw, protoCrossing_proj H hw'] at h2
  have h3 := (protoCross T b).symm.injOn (protoDom_target hw) (protoDom_target hw') h2
  obtain ⟨n₁, hn₁⟩ := protoAux_logPolar_eq (Prod.ext_iff.mp h3).1
  obtain ⟨n₂, hn₂⟩ := protoAux_logPolar_eq (Prod.ext_iff.mp h3).2
  have r1 : w.1.re = w'.1.re := by rw [hn₁]
  have r2 : w.2.re = w'.2.re := by rw [hn₂]
  refine ⟨r1, r2, ?_⟩
  have h4 := protoAux_zpow H.meridian₁
    (fun n : ℤ => H.liftPoint (⟨w'.1.re, w'.1.im + 2 * Real.pi * (n : ℝ)⟩, w.2)) (fun n => by
      have := (H.shifts (⟨w'.1.re, w'.1.im + 2 * Real.pi * (n : ℝ)⟩, w.2) hw'.1 hw.2).1
      simp only at this
      rw [← this]
      congr 2
      apply Complex.ext <;> simp
      ring) n₁
  have h5 := protoAux_zpow H.meridian₂
    (fun n : ℤ => H.liftPoint (w'.1, ⟨w'.2.re, w'.2.im + 2 * Real.pi * (n : ℝ)⟩)) (fun n => by
      have := (H.shifts (w'.1, ⟨w'.2.re, w'.2.im + 2 * Real.pi * (n : ℝ)⟩) hw'.1 hw'.2).2
      simp only at this
      rw [← this]
      congr 2
      apply Complex.ext <;> simp
      ring) n₂
  simp only [Int.cast_zero, mul_zero, add_zero] at h4 h5
  rw [← hn₁] at h4
  rw [← hn₂] at h5
  have h6 : H.liftPoint w = (H.meridian₁ ^ n₁ * H.meridian₂ ^ n₂) • H.liftPoint w' := by
    rw [mul_smul]
    exact h4.trans (congrArg _ h5)
  rw [h6, smul_smul] at h
  have h7 := protoAux_smul_cancel hπ h
  have h8 : H.value w = ((ρ H.meridian₁) ^ n₁ * (ρ H.meridian₂) ^ n₂) (H.value w') := by
    have := H.equivariant n₁ n₂ w'.1.im w'.2.im
    unfold PrototypeCrossingModel.value
    rw [← this]
    congr 2
    · rw [hn₁]
    · rw [hn₂]
  rw [h8, ← h7, map_mul, map_mul, map_zpow, map_zpow]
  rfl

/-! radii, cutoffs and the collar -/
theorem protoCrossings_finite (N : C.NormalTubes B) : B.crossings.Finite := by
  refine protoCrossings_closed.isCompact.finite ⟨discreteTopology_subtype_iff'.mpr fun y hy => ?_⟩
  refine ⟨(protoCross N ⟨y, hy⟩).source, (protoCross N ⟨y, hy⟩).open_source, ?_⟩
  ext y'
  constructor
  · rintro ⟨h1, h2⟩
    exact (congrArg Subtype.val (protoCross_disjoint h1 (protoCross_center (T := N) ⟨y', h2⟩).1)).symm
  · rintro rfl
    exact ⟨(protoCross_center (T := N) ⟨y', hy⟩).1, hy⟩

variable (T) in
/-- A radius below the fixed cutoff radius and below half of all crossing radii. -/
theorem protoModelRadius_exists : ∃ r : ℝ, 0 < r ∧ r ≤ normalTubeCutoffRadius ∧
    ∀ b : B.crossings, r < protoRad₁ T b / 2 ∧ r < protoRad₂ T b / 2 := by
  have := (protoCrossings_finite T).to_subtype
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 normalTubeCutoffRadius :=
    Ioo_mem_nhdsGT (by norm_num [normalTubeCutoffRadius])
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b : B.crossings,
      r < protoRad₁ T b / 2 ∧ r < protoRad₂ T b / 2 := by
    rw [Filter.eventually_all]
    intro b
    filter_upwards [Ioo_mem_nhdsGT (half_pos (protoRad₁_pos T b)),
      Ioo_mem_nhdsGT (half_pos (protoRad₂_pos T b))] with r hr hr'
    exact ⟨hr.2, hr'.2⟩
  obtain ⟨r, hr, hr'⟩ := (h1.and h2).exists
  exact ⟨r, hr.1, hr.2.le, hr'⟩

theorem protoTubeUnion_eq (r : ℝ) :
    T.openTubeUnion r = C.inclusion ⁻¹' ⋃ j, protoOpen T j r := rfl

theorem protoTruncated_eq (r : ℝ) :
    T.truncatedManifold r = C.inclusion ⁻¹' (⋃ j, protoOpen T j r)ᶜ := rfl

variable (T) in
/-- The complement of the open tubes is compact in the open surface. -/
theorem protoTruncated_compact {r : ℝ} (hr : 0 < r) : IsCompact (T.truncatedManifold r) := by
  rw [protoTruncated_eq]
  refine (protoIncl_embedding (C := C)).toIsInducing.isCompact_preimage'
    (isOpen_iUnion fun j => protoOpen_isOpen T j r).isClosed_compl.isCompact fun y hy => ?_
  rw [protoIncl_range_iff (B := B)]
  exact fun j hj => hy (mem_iUnion.mpr ⟨j, protoOpen_component T j hr hj⟩)

variable (T) in
theorem protoTubeUnion_closure {r r' : ℝ} (hr : r < 1) (h : r < r') :
    closure (T.openTubeUnion r) ⊆ T.openTubeUnion r' := by
  rw [protoTubeUnion_eq, protoTubeUnion_eq]
  refine ((protoIncl_embedding (C := C)).continuous.closure_preimage_subset _).trans ?_
  refine preimage_mono ?_
  rw [closure_iUnion_of_finite]
  exact iUnion_mono fun j => protoOpen_closure T j hr h

variable (T) in
/-- A smooth cutoff equal to one on the smaller tubes and to zero off the larger tubes. -/
theorem protoCutoff_exists {r r' : ℝ} (hr : r < 1) (h : r < r') :
    ∃ f : M → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) f ∧
      (∀ x ∈ T.openTubeUnion r, f x = 1) ∧ ∀ x ∈ T.truncatedManifold r', f x = 0 := by
  have := protoReal_manifold E M
  have : T2Space M := (protoIncl_embedding (C := C)).t2Space
  have : SecondCountableTopology M := (protoIncl_embedding (C := C)).secondCountableTopology
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hcl : IsClosed (T.truncatedManifold r') := by
    rw [protoTruncated_eq]
    exact (isOpen_iUnion fun j => protoOpen_isOpen T j r').isClosed_compl.preimage
      (protoIncl_embedding (C := C)).continuous
  have hdisj : Disjoint (T.truncatedManifold r') (closure (T.openTubeUnion r)) := by
    rw [disjoint_left]
    exact fun x hx hx' => hx (protoTubeUnion_closure T hr h hx')
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) hcl isClosed_closure hdisj
  exact ⟨f, hf, f.contMDiff, fun x hx => hf1 (subset_closure hx), fun x hx => hf0 hx⟩

/-- The profile used for joining along the wings of the crossing charts. -/
def protoChi (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 2)

theorem protoChi_contDiff : ContDiff ℝ (⊤ : ℕ∞) protoChi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem protoChi_range (r : ℝ) : protoChi r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem protoChi_zero : ∀ r ≤ (1 / 2 : ℝ), protoChi r = 0 := fun r hr =>
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem protoChi_one : ∀ r ≥ (3 / 4 : ℝ), protoChi r = 1 := fun r hr =>
  Real.smoothTransition.one_of_one_le (by linarith)

/-! the joined section -/
theorem protoTanRad_true (b : B.crossings) (w : ℂ × ℂ) :
    prototypeTangentialRadius T b true w = Real.exp (-w.1.re) / protoRad₁ T b := rfl

theorem protoTanRad_false (b : B.crossings) (w : ℂ × ℂ) :
    prototypeTangentialRadius T b false w = Real.exp (-w.2.re) / protoRad₂ T b := rfl

/-- The admissible values of the joined section at a point of the covering: the disk model
away from the crossings, the flat torus model at a crossing, the geodesic interpolation of the
two on the wings, and the fixed section off the tubes. -/
def protoAdm (k : FlatBundleSection ρ X) (R : ℝ)
    (H : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b)
    (χ : ℝ → ℝ) (x : X) (z : Z) : Prop :=
  (π x ∈ prototypeAwayFromCrossings T → π x ∈ T.openTubeUnion R →
    ∃ (P : PrototypeNormalChart (π := π) T k) (p : P.base) (w : diskHalfCylinder 1) (g : G),
      x = g • P.liftPoint p w.1 ∧ z = ρ g ((P.diskModel p).toFun w)) ∧
  (∀ (b : B.crossings) (w : ℂ × ℂ) (g : G), w ∈ protoDom T b → x = g • (H b).liftPoint w →
    Real.exp (-w.1.re) ≤ protoRad₁ T b / 2 → Real.exp (-w.2.re) ≤ protoRad₂ T b / 2 →
    π x ∈ T.openTubeUnion R → z = ρ g ((H b).value w)) ∧
  (∀ (b : B.crossings) (w : ℂ × ℂ) (a : Bool) (g : G), w ∈ protoDom T b →
    x = g • (H b).liftPoint w → prototypeTangentialRadius T b a w ∈ Ioo (1 / 2 : ℝ) 1 →
    (if a then Real.exp (-w.2.re) else Real.exp (-w.1.re)) < R →
    ∃ (P : PrototypeNormalChart (π := π) T k) (p : P.base) (u : diskHalfCylinder 1) (g' : G),
      (∃ j : {j : Fin B.numComponents // b.1 ∈ B.component j},
        j.1 = P.component ∧ protoAxis T b j = a) ∧
      (H b).liftPoint w = g' • P.liftPoint p u.1 ∧
      z = ρ g (catZeroGeodesic ((H b).value w) (ρ g' ((P.diskModel p).toFun u))
        (χ (prototypeTangentialRadius T b a w)))) ∧
  (π x ∉ T.openTubeUnion R → z = k x)

theorem protoAdm_smul (hπ : IsQuotientCoveringMap π G) {R : ℝ}
    {H : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b} {χ : ℝ → ℝ}
    (g₀ : G) (x : X) (z : Z) (h : protoAdm k R H χ x z) :
    protoAdm k R H χ (g₀ • x) (ρ g₀ z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmul : ∀ (g g' : G) (y : Z), ρ g (ρ g' y) = ρ (g * g') y := by
    intro g g' y
    rw [map_mul]
    rfl
  have hback : ∀ (g : G) (y : X), g₀ • x = g • y → x = (g₀⁻¹ * g) • y := by
    intro g y h
    rw [mul_smul, ← h, inv_smul_smul]
  refine ⟨fun ha ht => ?_, fun b w g hw hx hc1 hc2 ht => ?_, fun b w a g hw hx hr hn => ?_,
    fun ht => ?_⟩
  · rw [hπ.map_smul] at ha ht
    obtain ⟨P, p, w, g, hx, hz⟩ := h1 ha ht
    exact ⟨P, p, w, g₀ * g, by rw [mul_smul, ← hx], by rw [hz, hmul]⟩
  · rw [hπ.map_smul] at ht
    rw [h2 b w _ hw (hback g _ hx) hc1 hc2 ht, hmul, mul_inv_cancel_left]
  · obtain ⟨P, p, u, g', hj, hl, hz⟩ := h3 b w a _ hw (hback g _ hx) hr hn
    exact ⟨P, p, u, g', hj, hl, by rw [hz, hmul, mul_inv_cancel_left]⟩
  · rw [hπ.map_smul] at ht
    rw [h4 ht]
    exact (k.map_smul' g₀ x).symm

theorem protoCrossing_mem_source {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) {w : ℂ × ℂ} (hw : w ∈ protoDom T b) :
    C.inclusion (π (H.liftPoint w)) ∈ (protoCross T b).source ∧
      protoCross T b (C.inclusion (π (H.liftPoint w))) =
        (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im) := by
  rw [protoCrossing_proj H hw]
  exact ⟨(protoCross T b).map_target (protoDom_target hw),
    (protoCross T b).right_inv (protoDom_target hw)⟩

theorem protoCrossing_nrm {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) {w : ℂ × ℂ} (hw : w ∈ protoDom T b)
    (a : Bool) : ‖protoNrm a (protoCross T b (C.inclusion (π (H.liftPoint w))))‖ =
      if a then Real.exp (-w.2.re) else Real.exp (-w.1.re) := by
  rw [(protoCrossing_mem_source H hw).2]
  cases a <;> simp [protoNrm, protoAux_logPolar_norm]

/-- The wing of a crossing lies in the tube of the corresponding component. -/
theorem protoCrossing_mem_tube {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) {w : ℂ × ℂ} (hw : w ∈ protoDom T b)
    {a : Bool} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (h : (if a then Real.exp (-w.2.re) else Real.exp (-w.1.re)) < R) :
    π (H.liftPoint w) ∈ T.openTubeUnion R := by
  rw [protoTubeUnion_iff]
  refine ⟨((protoAxis T b).symm a).1, ?_⟩
  rw [protoCross_tube_iff b _ (protoCrossing_mem_source H hw).1 hR hR1, Equiv.apply_symm_apply,
    protoCrossing_nrm H hw]
  exact h

/-- Every point over the crossing chart is a translate of a point of the logarithmic lift. -/
theorem protoCrossing_reach (hπ : IsQuotientCoveringMap π G) {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) {x : X}
    (hx : C.inclusion (π x) ∈ (protoCross T b).source) :
    ∃ w ∈ protoDom T b, ∃ g : G, x = g • H.liftPoint w := by
  have hrange : ∀ i, C.inclusion (π x) ∉ B.component i := protoIncl_range_iff.mp ⟨π x, rfl⟩
  have hne : ∀ a, protoNrm a (protoCross T b (C.inclusion (π x))) ≠ 0 := by
    intro a h
    apply hrange ((protoAxis T b).symm a).1
    rw [protoCross_component b _ hx, Equiv.apply_symm_apply]
    exact h
  have h1 : (protoCross T b (C.inclusion (π x))).1 ≠ 0 := by simpa [protoNrm] using hne false
  have h2 : (protoCross T b (C.inclusion (π x))).2 ≠ 0 := by simpa [protoNrm] using hne true
  obtain ⟨w₁, hw₁, hw₁'⟩ := protoAux_logPolar_surj h1
  obtain ⟨w₂, hw₂, hw₂'⟩ := protoAux_logPolar_surj h2
  have ht := (protoCross T b).map_source hx
  rw [protoCross_target] at ht
  have hw : (w₁, w₂) ∈ protoDom T b := by
    constructor
    · rw [protoAux_logRadius_lt (protoRad₁_pos T b)]
      rw [hw₁']
      simpa using ht.1
    · rw [protoAux_logRadius_lt (protoRad₂_pos T b)]
      rw [hw₂']
      simpa using ht.2
  refine ⟨(w₁, w₂), hw, ?_⟩
  have h3 : C.inclusion (π (H.liftPoint (w₁, w₂))) = C.inclusion (π x) := by
    rw [protoCrossing_proj H hw]
    simp only [hw₁, hw₂, Prod.mk.eta]
    exact (protoCross T b).left_inv hx
  obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.mp ((protoIncl_embedding (C := C)).injective h3).symm
  exact ⟨g, hg.symm⟩

/-- On a wing the value is prescribed by geodesic interpolation towards a disk model. -/
theorem protoAdm_wing (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) {w : ℂ × ℂ} (hw : w ∈ protoDom T b)
    {a : Bool} (h : (if a then Real.exp (-w.2.re) else Real.exp (-w.1.re)) < 1) :
    ∃ (P : PrototypeNormalChart (π := π) T k) (p : P.base) (u : diskHalfCylinder 1) (g' : G),
      (∃ j : {j : Fin B.numComponents // b.1 ∈ B.component j},
        j.1 = P.component ∧ protoAxis T b j = a) ∧
      H.liftPoint w = g' • P.liftPoint p u.1 := by
  obtain ⟨x, p, z, h1, h2, h3, h4, h5⟩ := protoGeo_wing b ((protoAxis T b).symm a)
    (protoCrossing_mem_source H hw).1 (by
      rw [Equiv.apply_symm_apply, protoCrossing_nrm H hw]
      exact h)
  obtain ⟨P, p', u, g, hP, hy⟩ := protoNormal_chart k hπ hk hsemisimple h1 h2 h3 h4 h5
  exact ⟨P, p', u, g, ⟨(protoAxis T b).symm a, hP.symm, Equiv.apply_symm_apply _ _⟩, hy⟩

/-- Existence of an admissible value over the source of a crossing chart. -/
theorem protoAdm_exists_crossing (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) {R : ℝ} (hR1 : R ≤ 1)
    (hR : ∀ b : B.crossings, R < protoRad₁ T b / 2 ∧ R < protoRad₂ T b / 2)
    (H : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b) (χ : ℝ → ℝ)
    (x : X) (hx : π x ∈ T.openTubeUnion R) {b : B.crossings}
    (hb : C.inclusion (π x) ∈ (protoCross T b).source) :
    ∃ z, protoAdm k R H χ x z := by
  have hR1' := protoRad₁_pos T b
  have hR2' := protoRad₂_pos T b
  have hnot : π x ∉ prototypeAwayFromCrossings T := fun h => protoAway_iff.mp h b hb
  have huniq : ∀ {b' : B.crossings} {w : ℂ × ℂ} {g : G}, w ∈ protoDom T b' →
      x = g • (H b').liftPoint w → b' = b := by
    intro b' w g hw hx
    refine protoCross_disjoint (protoCrossing_mem_source (H b') hw).1 ?_
    rw [hx, hπ.map_smul] at hb
    exact hb
  obtain ⟨w₀, hw₀, g₀, hxw₀⟩ := protoCrossing_reach hπ (H b) hb
  by_cases hcore : Real.exp (-w₀.1.re) ≤ protoRad₁ T b / 2 ∧
      Real.exp (-w₀.2.re) ≤ protoRad₂ T b / 2
  · refine ⟨ρ g₀ ((H b).value w₀), fun ha _ => absurd ha hnot, ?_, ?_, fun h => absurd hx h⟩
    · intro b' w g hw hxw _ _ _
      obtain rfl := huniq hw hxw
      exact (protoCrossing_consistent hπ (H b') hw₀ hw (hxw₀.symm.trans hxw)).2.2
    · intro b' w a g hw hxw hr _
      obtain rfl := huniq hw hxw
      obtain ⟨r1, r2, -⟩ := protoCrossing_consistent hπ (H b') hw₀ hw (hxw₀.symm.trans hxw)
      exfalso
      cases a
      · rw [protoTanRad_false, ← r2] at hr
        have := (lt_div_iff₀ hR2').mp hr.1
        linarith [hcore.2]
      · rw [protoTanRad_true, ← r1] at hr
        have := (lt_div_iff₀ hR1').mp hr.1
        linarith [hcore.1]
  · by_cases hwing : ∃ a : Bool, prototypeTangentialRadius T b a w₀ ∈ Ioo (1 / 2 : ℝ) 1 ∧
        (if a then Real.exp (-w₀.2.re) else Real.exp (-w₀.1.re)) < R
    · obtain ⟨a, hr, hn⟩ := hwing
      obtain ⟨P, p, u, g', hj, hl⟩ :=
        protoAdm_wing hπ hk hsemisimple (H b) hw₀ (hn.trans_le hR1)
      refine ⟨ρ g₀ (catZeroGeodesic ((H b).value w₀) (ρ g' ((P.diskModel p).toFun u))
        (χ (prototypeTangentialRadius T b a w₀))), fun ha _ => absurd ha hnot, ?_, ?_,
        fun h => absurd hx h⟩
      · intro b' w g hw hxw hc1 hc2 _
        obtain rfl := huniq hw hxw
        obtain ⟨r1, r2, -⟩ := protoCrossing_consistent hπ (H b') hw₀ hw (hxw₀.symm.trans hxw)
        exact absurd ⟨by rw [r1]; exact hc1, by rw [r2]; exact hc2⟩ hcore
      · intro b' w a' g hw hxw hr' hn'
        obtain rfl := huniq hw hxw
        obtain ⟨r1, r2, r3⟩ := protoCrossing_consistent hπ (H b') hw₀ hw (hxw₀.symm.trans hxw)
        have haa : a' = a := by
          by_contra hne
          have h1 := hR b'
          cases a <;> cases a'
          · exact hne rfl
          · rw [protoTanRad_true, ← r1] at hr'
            have := (lt_div_iff₀ hR1').mp hr'.1
            simp only [Bool.false_eq_true, ite_false] at hn
            linarith [h1.1]
          · rw [protoTanRad_false, ← r2] at hr'
            have := (lt_div_iff₀ hR2').mp hr'.1
            simp only [ite_true] at hn
            linarith [h1.2]
          · exact hne rfl
        subst haa
        have hrad : prototypeTangentialRadius T b' a' w = prototypeTangentialRadius T b' a' w₀ := by
          cases a'
          · rw [protoTanRad_false, protoTanRad_false, r2]
          · rw [protoTanRad_true, protoTanRad_true, r1]
        refine ⟨P, p, u, g⁻¹ * g₀ * g', hj, ?_, ?_⟩
        · rw [mul_smul, ← hl, mul_smul, ← hxw₀, hxw, inv_smul_smul]
        · rw [Metric.catZeroGeodesic_isometryEquiv, Metric.catZeroGeodesic_isometryEquiv, r3, hrad]
          congr 1
          have : ∀ (g g' : G) (y : Z), ρ g (ρ g' y) = ρ (g * g') y := by
            intro g g' y
            rw [map_mul]
            rfl
          rw [this, this]
          congr 2
          group
    · refine ⟨k x, fun ha _ => absurd ha hnot, ?_, ?_, fun _ => rfl⟩
      · intro b' w g hw hxw hc1 hc2 _
        obtain rfl := huniq hw hxw
        obtain ⟨r1, r2, -⟩ := protoCrossing_consistent hπ (H b') hw₀ hw (hxw₀.symm.trans hxw)
        exact absurd ⟨by rw [r1]; exact hc1, by rw [r2]; exact hc2⟩ hcore
      · intro b' w a g hw hxw hr hn
        obtain rfl := huniq hw hxw
        obtain ⟨r1, r2, -⟩ := protoCrossing_consistent hπ (H b') hw₀ hw (hxw₀.symm.trans hxw)
        refine absurd ⟨a, ?_, ?_⟩ hwing
        · cases a
          · rw [protoTanRad_false] at hr ⊢
            rw [r2]
            exact hr
          · rw [protoTanRad_true] at hr ⊢
            rw [r1]
            exact hr
        · rw [r1, r2]
          exact hn

/-- Every point of the covering has an admissible value for the joined section. -/
theorem protoAdm_exists (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hR : ∀ b : B.crossings, R < protoRad₁ T b / 2 ∧ R < protoRad₂ T b / 2)
    (H : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b) (χ : ℝ → ℝ)
    (x : X) : ∃ z, protoAdm k R H χ x z := by
  by_cases hx : π x ∈ T.openTubeUnion R
  · by_cases ha : π x ∈ prototypeAwayFromCrossings T
    · obtain ⟨j, p, z, h1, h2, h3, h4⟩ := protoGeo_away ha (r := R) (fun b =>
        ⟨by linarith [(hR b).1, protoRad₁_pos T b], by linarith [(hR b).2, protoRad₂_pos T b]⟩) hx
      obtain ⟨P, p', w, g, -, hy⟩ :=
        protoNormal_chart k hπ hk hsemisimple (protoBase_self T j p) h1 h2 h3 h4
      have hno : ∀ {b : B.crossings} {w : ℂ × ℂ} {g : G}, w ∈ protoDom T b →
          x = g • (H b).liftPoint w → False := by
        intro b w g hw hxw
        have := (protoCrossing_mem_source (H b) hw).1
        rw [← hπ.map_smul g, ← hxw] at this
        exact protoAway_iff.mp ha b this
      exact ⟨ρ g ((P.diskModel p').toFun w), fun _ _ => ⟨P, p', w, g, hy, rfl⟩,
        fun b w g hw hxw => (hno hw hxw).elim, fun b w a g hw hxw => (hno hw hxw).elim,
        fun h => absurd hx h⟩
    · rw [protoAway_iff] at ha
      push Not at ha
      obtain ⟨b, hb⟩ := ha
      exact protoAdm_exists_crossing hπ hk hsemisimple hR1 hR H χ x hx hb
  · refine ⟨k x, fun _ h => absurd h hx, fun b w g _ _ _ _ h => absurd h hx, ?_, fun _ => rfl⟩
    intro b w a g hw hxw _ hn
    refine absurd ?_ hx
    rw [hxw, hπ.map_smul]
    exact protoCrossing_mem_tube (H b) hw hR0 hR1 hn

variable (k) in
/-- The joined section: an equivariant map with admissible values everywhere. -/
theorem protoJoined_exists (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hR : ∀ b : B.crossings, R < protoRad₁ T b / 2 ∧ R < protoRad₂ T b / 2)
    (H : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b) (χ : ℝ → ℝ) :
    ∃ f : FlatBundleSection ρ X, ∀ x, protoAdm k R H χ x (f x) := by
  obtain ⟨f, hf1, hf2⟩ := protoAux_select hπ ρ (protoAdm k R H χ)
    (protoAdm_exists hπ hk hsemisimple hR0 hR1 hR H χ) (fun g x z h => protoAdm_smul hπ g x z h)
  exact ⟨⟨f, hf1⟩, hf2⟩

/-! the fields of the prototype -/
variable (k) in
/-- The section obtained by geodesic interpolation from `k` towards `f` with the parameter
`cutoff`, which is constant on the fibers of the covering. -/
def protoCollarSection (hπ : IsQuotientCoveringMap π G) (f : FlatBundleSection ρ X)
    (cutoff : M → ℝ) : FlatBundleSection ρ X :=
  ⟨fun x => catZeroGeodesic (k x) (f x) (cutoff (π x)), fun g x => by
    have h1 : k (g • x) = ρ g (k x) := k.map_smul' g x
    have h2 : f (g • x) = ρ g (f x) := f.map_smul' g x
    rw [hπ.map_smul, h1, h2, ← Metric.catZeroGeodesic_isometryEquiv]
    rfl⟩

theorem protoDom_of_core {b : B.crossings} {w : ℂ × ℂ}
    (h1 : Real.exp (-w.1.re) ≤ protoRad₁ T b / 2) (h2 : Real.exp (-w.2.re) ≤ protoRad₂ T b / 2) :
    w ∈ protoDom T b :=
  ⟨(protoAux_logRadius_lt (protoRad₁_pos T b)).mpr (by linarith [protoRad₁_pos T b]),
    (protoAux_logRadius_lt (protoRad₂_pos T b)).mpr (by linarith [protoRad₂_pos T b])⟩

theorem protoCutoffRadius_le : normalTubeCutoffRadius ≤ 1 := by norm_num [normalTubeCutoffRadius]

end ProtoHelpers

/-- The surface prototype, constructed from the disk Dirichlet and flat torus
models and joined by geodesic interpolation. -/
noncomputable def buildPrototypeSection (hπ : IsQuotientCoveringMap π G)
    [SimplyConnectedSpace X] (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hsemisimple : PrototypePeripheralSemisimple T π ρ) :
    PrototypeSectionData (π := π) T k :=
  -- the model radius `R`, below the cutoff radius and half of all crossing radii
  let R : ℝ := Classical.choose (protoModelRadius_exists T)
  have hR := Classical.choose_spec (protoModelRadius_exists T)
  have hR1 : R ≤ 1 := hR.2.1.trans protoCutoffRadius_le
  -- the flat torus models at the crossings
  let H : ∀ b : B.crossings, PrototypeCrossingModel (π := π) (ρ := ρ) T b := fun b =>
    Classical.choice (protoCrossing_model hπ hsemisimple b)
  -- the disk models and the torus models, joined along the wings
  let J : FlatBundleSection ρ X := Classical.choose
    (protoJoined_exists k hπ hk hsemisimple hR.1 hR1 hR.2.2 H protoChi)
  have hJ := Classical.choose_spec
    (protoJoined_exists k hπ hk hsemisimple hR.1 hR1 hR.2.2 H protoChi)
  -- the global cutoff
  let c : M → ℝ := Classical.choose
    (protoCutoff_exists T (r := R / 2) (r' := R) (by linarith [hR.1]) (half_lt_self hR.1))
  have hc := Classical.choose_spec
    (protoCutoff_exists T (r := R / 2) (r' := R) (by linarith [hR.1]) (half_lt_self hR.1))
  { normalCharts := Set.univ
    crossing := H
    innerRadius := R / 2
    inner_pos := half_pos hR.1
    modelRadius := R
    inner_small := half_lt_self hR.1
    model_small := hR.2.1
    model_small_crossing := hR.2.2
    χ := protoChi
    χ_smooth := protoChi_contDiff
    χ_range := protoChi_range
    χ_zero := protoChi_zero
    χ_one := protoChi_one
    cutoff := c
    cutoff_range := hc.1
    cutoff_smooth := hc.2.1
    cutoff_one := hc.2.2.1
    collar := T.truncatedManifold (R / 2)
    collar_compact := protoTruncated_compact T (half_pos hR.1)
    collar_contains_transition := fun x hx hx' => hx.2 (hc.2.2.1 x hx')
    cutoff_zero := hc.2.2.2
    joined := J
    sectionMap := protoCollarSection k hπ J c
    collar_formula := fun _ => rfl
    away_model := fun x ha hx => by
      obtain ⟨P, p, w, g, h1, h2⟩ := (hJ x).1 ha hx
      exact ⟨P, mem_univ P, p, w, g, h1, h2⟩
    crossing_core := fun b w h1 h2 hx => by
      have h := (hJ ((H b).liftPoint w)).2.1 b w 1 (protoDom_of_core h1 h2)
        (one_smul G _).symm h1 h2 hx
      rw [map_one] at h
      exact h
    crossing_wing := fun b w a h1 h2 hr hn => by
      obtain ⟨P, p, u, g, h3, h4, h5⟩ := (hJ ((H b).liftPoint w)).2.2.1 b w a 1 ⟨h1, h2⟩
        (one_smul G _).symm hr hn
      rw [map_one] at h5
      exact ⟨P, mem_univ P, p, u, g, h3, h4, h5⟩ }

/-- The global equivariant lift of the prototype section. -/
def prototypeSection (V : PrototypeSectionData (π := π) T k) : FlatBundleSection ρ X :=
  V.sectionMap

variable {T k}

 theorem prototypeSection_equivariant (V : PrototypeSectionData (π := π) T k)
    (g : G) (x : X) : prototypeSection T k V (g • x) = ρ g (prototypeSection T k V x) :=
  V.sectionMap.map_smul' g x

 theorem prototypeSection_agrees_models (V : PrototypeSectionData (π := π) T k) :
    (letI := T.ambientCharts
     ∀ (b : B.crossings) (w : ℂ × ℂ),
      Real.exp (-w.1.re) ≤ (T.crossingChart b).firstRadius / 2 →
      Real.exp (-w.2.re) ≤ (T.crossingChart b).secondRadius / 2 →
      π ((V.crossing b).liftPoint w) ∈ T.openTubeUnion V.innerRadius →
      prototypeSection T k V ((V.crossing b).liftPoint w) = (V.crossing b).value w) ∧
    (∀ x : X, π x ∈ prototypeAwayFromCrossings T → π x ∈ T.openTubeUnion V.innerRadius →
      ∃ (P : PrototypeNormalChart (π := π) T k) (_ : P ∈ V.normalCharts)
        (p : P.base) (w : diskHalfCylinder 1) (g : G),
        x = g • P.liftPoint p w.1 ∧
        prototypeSection T k V x = ρ g ((P.diskModel p).toFun w)) := by
  constructor
  · intro b w h₁ h₂ hx
    rw [prototypeSection, V.collar_formula, V.cutoff_one _ hx, catZeroGeodesic_one]
    letI := T.ambientCharts
    exact V.crossing_core b w h₁ h₂
      (normalTubeOpenUnion_mono (charts := T.componentCharts) T.tube C.inclusion V.inner_small.le hx)
  · intro x haway hx
    letI := T.ambientCharts
    have hx' : π x ∈ T.openTubeUnion V.modelRadius :=
      normalTubeOpenUnion_mono (charts := T.componentCharts) T.tube C.inclusion V.inner_small.le hx
    obtain ⟨P, hP, p, w, g, heq, hj⟩ := V.away_model x haway hx'
    refine ⟨P, hP, p, w, g, heq, ?_⟩
    rw [prototypeSection, V.collar_formula, V.cutoff_one _ hx, catZeroGeodesic_one, hj]

 theorem prototypeSection_agrees_fixed (V : PrototypeSectionData (π := π) T k)
    (x : X) (hx : V.cutoff (π x) = 0) : prototypeSection T k V x = k x := by
  rw [prototypeSection, V.collar_formula, hx, catZeroGeodesic_zero]