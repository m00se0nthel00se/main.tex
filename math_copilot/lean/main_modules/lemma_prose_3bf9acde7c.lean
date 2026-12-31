-- lemma_prose_3bf9acde7c: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3bf9acde7c_ddfd55ef) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti Topology MulOpposite
open scoped Manifold Bundle

attribute [local instance] IsometryEquiv.instMulAction

theorem curveOrbitQuotientCover {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) :
    IsQuotientCoveringMap (growthProjection G X) G := by
  refine ⟨isQuotientMap_quotient_mk', hp.toContinuousConstSMul, ?_, hp.disjoint⟩
  intro a b
  exact ⟨fun h => MulAction.orbitRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (MulAction.orbitRel_apply.mpr h)⟩

/-- Descend the covering projection to the orbit quotient used in the disk test. -/
def curveOrbitQuotientDescend {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) : C(GrowthQuotient G X, Y) where
  toFun := Quotient.lift p (fun _ _ h =>
    hp.apply_eq_iff_mem_orbit.mpr (MulAction.orbitRel_apply.mp h))
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr hp.toIsQuotientMap.continuous

/-- Identify the covering in the original and orbit-quotient base coordinates. -/
noncomputable def curveOrbitQuotientCoverHomeomorph {G X Y : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) : X ≃ₜ p.Pullback (curveOrbitQuotientDescend hp) := by
  letI := hp.toContinuousConstSMul
  exact (MulActionHom.id G).orbitRelQuotientPullbackHomeomorph p
    (curveOrbitQuotientDescend hp) (fun _ => rfl) continuous_id hp
    (curveOrbitQuotientDescend hp).continuous

theorem curveOrbitQuotientCoverHomeomorph_val {G X Y : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) (x : X) :
    (curveOrbitQuotientCoverHomeomorph hp x).val = (x, growthProjection G X x) := by
  letI := hp.toContinuousConstSMul
  unfold curveOrbitQuotientCoverHomeomorph
  change (((MulActionHom.id G : X →[G] X).orbitRelQuotientPullbackHomeomorph p
    (curveOrbitQuotientDescend hp) (fun _ => rfl) continuous_id hp
    (curveOrbitQuotientDescend hp).continuous x).val) = _
  exact (congrArg Subtype.val (MulActionHom.orbitRelQuotientPullbackHomeomorph_apply
    (MulActionHom.id G : X →[G] X) p (curveOrbitQuotientDescend hp) (fun _ => rfl)
    continuous_id hp (curveOrbitQuotientDescend hp).continuous x)).trans
    (MulActionHom.orbitRelQuotientPullback_val (MulActionHom.id G : X →[G] X) p
      (curveOrbitQuotientDescend hp) (fun _ => rfl) x)

/-- In a native principal-bundle presentation of the covering, compare the
associated pullback with the disk section in exponential lift coordinates. -/
theorem PuncturedDiskLift.associatedPullback_eval
    {G Z : Type*} {X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] [MulAction G X] [MetricSpace Z]
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (ρ : G →* (Z ≃ᵢ Z)) {u : X → Z} (hu : IsRhoEquivariant ρ u)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (L : PuncturedDiskLift f)
    {P : GrowthQuotient G X → Type*}
    [TopologicalSpace (TotalSpace G P)] [(b : GrowthQuotient G X) → TopologicalSpace (P b)]
    [FiberBundle G P] (hne : ∀ b, Nonempty (P b))
    [(b : GrowthQuotient G X) → MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    (e : TotalSpace G P ≃ₜ X)
    (_he : ∀ a, growthProjection G X (e a) = a.proj)
    (ha : ∀ b (p : P b) (g : G), e ⟨b, op g • p⟩ = g⁻¹ • e ⟨b, p⟩) :
    letI := hne
    letI : MulAction G Z := MulAction.compHom Z ρ
    letI : ContinuousSMul G Z := ⟨continuous_prod_of_discrete_left.mpr
      (fun g => (ρ g).isometry.continuous)⟩
    let s : ∀ b, AssociatedBundle G P Z b := AssociatedBundle.sectionEquiv.symm
      ⟨fun a => u (e a), fun b p g => (congrArg u (ha b p g)).trans (hu g⁻¹ (e ⟨b, p⟩))⟩
    let t (b : LocalMonodromyDisc 1) :
        AssociatedBundle G ((f : LocalMonodromyDisc 1 → GrowthQuotient G X) *ᵖ P) Z b :=
      ((AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := Z) f).symm
        ⟨b, s (f b)⟩).2
    ∀ (z : diskHalfCylinder 1),
      let b := localMonodromyExp 1 zero_lt_one (growthDiskLogCoordinate z)
      ∀ (p : P (f b)),
        e ⟨f b, p⟩ = L.toContinuousMap (growthDiskLogCoordinate z) →
        (AssociatedBundle.sectionEquiv t).val ⟨b, p⟩ = (L.pullbackSection hp ρ hu).toFun z := by
  letI := hne
  letI : MulAction G Z := MulAction.compHom Z ρ
  letI : ContinuousSMul G Z := ⟨continuous_prod_of_discrete_left.mpr
    (fun g => (ρ g).isometry.continuous)⟩
  intro sec pull z b p h
  let data : {v : TotalSpace G P → Z // ∀ b (p : P b) (g : G),
      v ⟨b, op g • p⟩ = g⁻¹ • v ⟨b, p⟩} :=
    ⟨fun a => u (e a), fun b p g => (congrArg u (ha b p g)).trans (hu g⁻¹ (e ⟨b, p⟩))⟩
  change AssociatedBundle.sectionFunction (fun b =>
    ((AssociatedBundle.pullbackHomeomorph (G := G) (P := P) (F := Z) f).symm
      ⟨b, AssociatedBundle.sectionEquiv.symm data (f b)⟩).2)
      ⟨b, p⟩ = u (L.toContinuousMap (growthDiskLogCoordinate z))
  apply (AssociatedBundle.sectionFunction_eq_iff _ _ _).2
  rw [AssociatedBundle.sectionEquiv_symm_apply data p, AssociatedBundle.pullbackHomeomorph_symm_mk]
  exact congrArg (AssociatedBundle.mk G p) (congrArg u h.symm)

/-- The holomorphic disk test uses the connected orbit-quotient base of the
simply connected covering, not a connectedness assumption on the disk pullback. -/
theorem curveGrowthQuotient_connected {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [SimplyConnectedSpace X] : ConnectedSpace (GrowthQuotient G X) :=
  Quotient.instConnectedSpace

theorem curveOrbitDescend_isHomeomorph {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) : IsHomeomorph (curveOrbitQuotientDescend hp) := by
  refine isHomeomorph_iff_isQuotientMap_injective.mpr ⟨?_, ?_⟩
  · exact isQuotientMap_quotient_mk'.of_comp_iff.mp hp.toIsQuotientMap
  · intro a b
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    exact fun h => Quotient.sound (MulAction.orbitRel_apply.mpr (hp.apply_eq_iff_mem_orbit.mp h))

open Filter Asymptotics

theorem curveDiskGrowth_pos (z : diskHalfCylinder 1) : 0 < z.1.re := by
  simpa [diskHalfCylinder, diskLogRadius] using z.2

theorem curveDiskGrowth_iff_bound {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z}
    (s : DiskSection 1 I) (base : Z) : s.IsSublogarithmicAt base ↔
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ z : diskHalfCylinder 1, T ≤ z.1.re →
        z ∈ diskSector 1 → dist (s.toFun z) base ≤ ε * z.1.re := by
  simp only [DiskSection.IsSublogarithmicAt, isLittleO_iff, eventually_inf_principal,
    eventually_comap, eventually_atTop, Real.norm_of_nonneg dist_nonneg,
    Real.norm_of_nonneg (curveDiskGrowth_pos _).le]
  constructor
  · intro h ε hε
    obtain ⟨T, hT⟩ := h hε
    exact ⟨T, fun z hz => hT _ hz _ rfl⟩
  · intro h ε hε
    obtain ⟨T, hT⟩ := h ε hε
    exact ⟨T, fun t ht z hz => hT z (hz ▸ ht)⟩

theorem curveDiskGrowth_strip {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z}
    (s : DiskSection 1 I) (hs : s.HasSublogarithmicGrowth) (base : Z)
    (B ε : ℝ) (hε : 0 < ε) : ∃ T : ℝ, ∀ z : diskHalfCylinder 1, T ≤ z.1.re →
      |z.1.im| ≤ B → dist (s.toFun z) base ≤ ε * z.1.re := by
  let period := 2 * Real.pi
  have hp : 0 < period := by dsimp [period]; positivity
  have bound (N : ℕ) (base : Z) : ∃ T : ℝ, ∀ z : diskHalfCylinder 1, T ≤ z.1.re →
      -(N : ℝ) * period ≤ z.1.im → z.1.im < ((N : ℝ) + 1) * period →
      dist (s.toFun z) base ≤ ε * z.1.re := by
    induction N generalizing base with
    | zero =>
      obtain ⟨ref, href⟩ := hs
      obtain ⟨T, hT⟩ := (curveDiskGrowth_iff_bound s base).mp
        ((DiskSection.isSublogarithmicAt_iff s ref base).mp href) ε hε
      exact ⟨T, fun z hz hlo hhi => hT z hz ⟨by simpa using hlo, by simpa [period] using hhi⟩⟩
    | succ N ih =>
      obtain ⟨T, hT⟩ := ih base
      obtain ⟨Tlow, hTlow⟩ := ih (I base)
      obtain ⟨Thigh, hThigh⟩ := ih (I.symm base)
      refine ⟨max T (max Tlow Thigh), ?_⟩
      intro z hz hlo hhi
      push_cast at hlo hhi
      have hNpos : 0 ≤ (N : ℝ) * period := by positivity
      by_cases hlow : z.1.im < -(N : ℝ) * period
      · have hre : (diskAngularShift 1 z).1.re = z.1.re := by simp [diskAngularShift]
        have hb := hTlow (diskAngularShift 1 z)
          (by rw [hre]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hz))
          (by change _ ≤ z.1.im + period; linarith)
          (by change z.1.im + period < _; linarith)
        rwa [s.equivariant, I.isometry.dist_eq, hre] at hb
      · by_cases hhigh : z.1.im < ((N : ℝ) + 1) * period
        · exact hT z ((le_max_left _ _).trans hz) (le_of_not_gt hlow) hhigh
        · let w : diskHalfCylinder 1 := ⟨⟨z.1.re, z.1.im - period⟩, z.2⟩
          have hshift : diskAngularShift 1 w = z := by
            apply Subtype.ext
            apply Complex.ext
            · simp [diskAngularShift, w]
            · change z.1.im - period + period = z.1.im
              ring
          have hb := hThigh w ((le_max_right _ _).trans ((le_max_right _ _).trans hz))
            (by change _ ≤ z.1.im - period; have := le_of_not_gt hhigh; linarith)
            (by change z.1.im - period < _; linarith)
          change dist (s.toFun w) (I.symm base) ≤ ε * z.1.re at hb
          rw [← I.isometry.dist_eq, I.apply_symm_apply, ← s.equivariant, hshift] at hb
          exact hb
  obtain ⟨N, hN⟩ := exists_nat_gt (B / period)
  have hNB : B < (N : ℝ) * period := (div_lt_iff₀ hp).mp hN
  obtain ⟨T, hT⟩ := bound N base
  refine ⟨T, fun z hz him => hT z hz ?_ ?_⟩ <;>
    have := abs_le.mp him <;> linarith

def curveGrowthLogExp (z : diskHalfCylinder 1) : LocalMonodromyDisc 1 :=
  localMonodromyExp 1 zero_lt_one (growthDiskLogCoordinate z)

theorem curveGrowthLogCoordinate_continuous : Continuous growthDiskLogCoordinate := by
  apply Continuous.subtype_mk
  change Continuous (fun z : diskHalfCylinder 1 => (⟨-z.1.re, z.1.im⟩ : ℂ))
  have heq (z : diskHalfCylinder 1) : (⟨-z.1.re, z.1.im⟩ : ℂ) =
      ((-z.1.re : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [heq]
  fun_prop

theorem curveGrowthLogExp_continuous : Continuous curveGrowthLogExp :=
  (localMonodromyExp 1 zero_lt_one).continuous.comp curveGrowthLogCoordinate_continuous

theorem curveGrowthLogExp_eventually {P : ℂ → Prop} (hP : ∀ᶠ a in 𝓝 0, P a) :
    ∃ T : ℝ, ∀ z : diskHalfCylinder 1, T < z.1.re → P (curveGrowthLogExp z : ℂ) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨-Real.log r, fun z hz => hball ?_⟩
  change dist (Complex.exp (growthDiskLogCoordinate z : ℂ)) 0 < r
  rw [dist_zero_right, Complex.norm_exp, ← Real.exp_log hr, Real.exp_lt_exp]
  change -z.1.re < Real.log r
  linarith

theorem curveGrowthLifts_agree {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    (T : ℝ) {v w : diskHalfCylinder 1 → X}
    (hv : ContinuousOn v {z | T < z.1.re}) (hw : ContinuousOn w {z | T < z.1.re})
    (hproj : ∀ z : diskHalfCylinder 1, T < z.1.re → p (v z) = p (w z)) :
    ∃ g : G, ∀ z : diskHalfCylinder 1, T < z.1.re → v z = g • w z := by
  letI := hp.toContinuousConstSMul
  let a : diskHalfCylinder 1 := ⟨⟨max T 0 + 1, 0⟩, by
    change diskLogRadius 1 < max T 0 + 1
    have := le_max_right T (0 : ℝ)
    simp [diskLogRadius]; linarith⟩
  have ha : T < a.1.re := by change T < max T 0 + 1; have := le_max_left T (0 : ℝ); linarith
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hproj a ha)
  refine ⟨g, hp.isCoveringMap.eqOn_of_comp_eqOn ?_ hv (hw.const_smul g) ?_ ha hg.symm⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    have himage : Subtype.val '' {z : diskHalfCylinder 1 | T < z.1.re} =
        {a : ℂ | max T 0 < a.re} := by
      ext b
      change (∃ z : diskHalfCylinder 1, T < z.1.re ∧ z.1 = b) ↔ max T 0 < b.re
      rw [max_lt_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, curveDiskGrowth_pos z⟩
      · rintro ⟨hb, hpos⟩
        exact ⟨⟨b, by simpa [diskHalfCylinder, diskLogRadius] using hpos⟩, hb, rfl⟩
    rw [himage]
    exact (convex_halfSpace_re_gt _).isPreconnected
  · intro z hz
    exact (hproj z hz).trans (hp.map_smul g).symm

def curveGrowthDiscOpen : TopologicalSpace.Opens ℂ :=
  ⟨@Metric.ball ℂ growthComplexPseudoMetric 0 1, Metric.isOpen_ball⟩

def curveGrowthPuncturedOpen : TopologicalSpace.Opens ℂ :=
  ⟨@Metric.ball ℂ growthComplexPseudoMetric 0 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩

def curveGrowthOrigin : GrowthDisc := growthDiscCenterAt zero_lt_one

theorem curveGrowthDisk_extend_MDifferentiableAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {F : GrowthDisc → M} {F' : ℂ → M}
    (hF : letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
          MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) F)
    (heq : ∀ z : GrowthDisc, F' z = F z) (z : GrowthDisc) :
    MDifferentiableAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) F' z.1 := by
  letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
  have hsame : (fun w : GrowthDisc => F' w) =ᶠ[𝓝 z] F := .of_forall heq
  have hh : MDifferentiableAt growthComplexModel (𝓘(ℂ, ℂ)) (fun z : GrowthDisc => F' z) z :=
    hsame.mdifferentiableAt_iff.mpr (hF z)
  exact (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val
    (U := curveGrowthDiscOpen) F' z).2 hh

theorem curveGrowthDisk_regular_bound {G Y Z : Type*} {X : Type} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] [MetricSpace Z]
    {p : X → Y} (hp : IsQuotientCoveringMap p G) (ρ : G →* (Z ≃ᵢ Z))
    {u : X → Z} (hu : IsRhoEquivariant ρ u) (huc : Continuous u)
    {v : diskHalfCylinder 1 → X} (hv : Continuous v)
    (F : GrowthDisc → Y) (hF : Continuous F)
    (hproj : ∀ z, p (v z) = F (growthDiscInclusion (curveGrowthLogExp z))) :
    ∃ base : Z, ∃ T : ℝ, ∀ z : diskHalfCylinder 1, T < z.1.re → dist (u (v z)) base ≤ 1 := by
  obtain ⟨x, hx⟩ := hp.toIsQuotientMap.surjective (F curveGrowthOrigin)
  let hl := hp.isCoveringMap.isLocalHomeomorph
  let inv := hl.localInverseAt x
  have hmem : F curveGrowthOrigin ∈ inv.source := hx ▸ hl.apply_self_mem_localInverseAt_source
  have hfx : inv (F curveGrowthOrigin) = x := hx ▸ hl.localInverseAt_apply_self
  have hcont : ContinuousAt (u ∘ inv ∘ F) curveGrowthOrigin :=
    huc.continuousAt.comp ((inv.continuousAt hmem).comp hF.continuousAt)
  have hnear : ∀ᶠ a in 𝓝 curveGrowthOrigin,
      F a ∈ inv.source ∧ dist (u (inv (F a))) (u x) < 1 := by
    have hsrc : ∀ᶠ a in 𝓝 curveGrowthOrigin, F a ∈ inv.source :=
      hF.continuousAt (inv.open_source.mem_nhds hmem)
    refine hsrc.and ?_
    have hb : ∀ᶠ a in 𝓝 curveGrowthOrigin, (u ∘ inv ∘ F) a ∈
        Metric.ball (u (inv (F curveGrowthOrigin))) 1 :=
      hcont (Metric.ball_mem_nhds _ zero_lt_one)
    simpa only [Function.comp_apply, Metric.mem_ball, hfx] using hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨T, hT⟩ := curveGrowthLogExp_eventually (Metric.ball_mem_nhds (0 : ℂ) hr)
  have htail (z : diskHalfCylinder 1) (hz : T < z.1.re) :=
    hball (show growthDiscInclusion (curveGrowthLogExp z) ∈ Metric.ball curveGrowthOrigin r from
      hT z hz)
  have hcomp : Continuous fun z => F (growthDiscInclusion (curveGrowthLogExp z)) :=
    hF.comp (continuous_subtype_val.comp curveGrowthLogExp_continuous |>.subtype_mk _)
  obtain ⟨g, hg⟩ := curveGrowthLifts_agree hp T hv.continuousOn
    (inv.continuousOn.comp hcomp.continuousOn (fun z hz => (htail z hz).1))
    (fun z hz => (hproj z).trans (hl.apply_localInverseAt_of_mem (htail z hz).1).symm)
  refine ⟨ρ g (u x), T, fun z hz => ?_⟩
  rw [hg z hz, hu, (ρ g).isometry.dist_eq]
  exact (htail z hz).2.le

theorem curveGrowthDisk_log_factor {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (h₀ : H 0 = 0)
    (hne : ¬∀ᶠ a in 𝓝 0, H a = 0) :
    ∃ (k : ℕ) (b : ℂ → ℂ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧
      ∀ᶠ a in 𝓝 0, H a = a ^ k * Complex.exp (b a) ∧ ContinuousAt b a ∧ ‖b a‖ ≤ B := by
  obtain ⟨k, a, ha, ha₀, hfac⟩ := hH.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have hk : 0 < k := by
    by_contra! hk
    have heq : H =ᶠ[𝓝 0] fun w => (w - 0) ^ k • a w := hfac
    have h := heq.eq_of_nhds
    rw [Nat.eq_zero_of_le_zero hk] at h
    exact ha₀ (by simpa [h₀] using h.symm)
  let b : ℂ → ℂ := fun w => Complex.log (a w / a 0) + Complex.log (a 0)
  have hdiv : ContinuousAt (fun w => a w / a 0) 0 := ha.continuousAt.div_const _
  have hslit : ∀ᶠ w in 𝓝 0, a w / a 0 ∈ Complex.slitPlane :=
    hdiv (Complex.isOpen_slitPlane.mem_nhds (by simp [ha₀]))
  have hb : ContinuousAt b 0 :=
    (hdiv.clog (by simp [ha₀])).add_const _
  have hbd : ∀ᶠ w in 𝓝 0, ‖b w‖ < ‖b 0‖ + 1 :=
    hb.norm (Iio_mem_nhds (lt_add_one _))
  refine ⟨k, b, ‖b 0‖ + 1, hk, by positivity, ?_⟩
  filter_upwards [hfac, ha.eventually_analyticAt, hslit, hbd] with w hfacw haw hslitw hbdw
  refine ⟨?_, ((haw.continuousAt.div_const (a 0)).clog hslitw).add_const _,
    hbdw.le⟩
  rw [show H w = w ^ k * a w by simpa [smul_eq_mul] using hfacw]
  congr 1
  dsimp only [b]
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hslitw), Complex.exp_log ha₀,
    div_mul_cancel₀ _ ha₀]

theorem curveGrowthDisk_puncture_param {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
    {n : ℕ} (S : PuncturedRiemannSurface M n) (j : Fin n) {F : GrowthDisc → M}
    (hF : letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
          MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) F)
    (h₀ : F curveGrowthOrigin = S.puncture j)
    (hreg : ∀ a : LocalMonodromyDisc 1, F (growthDiscInclusion a) ∈ S.regularSet) :
    ∃ (k : ℕ) (B T : ℝ) (φ : diskHalfCylinder 1 → diskHalfCylinder 1),
      0 < k ∧ 0 ≤ B ∧ ContinuousOn φ {z | T < z.1.re} ∧
      ∀ z : diskHalfCylinder 1, T < z.1.re →
        (S.discInclusion j (curveDiskCoordinate (φ z)) : M) =
          F (growthDiscInclusion (curveGrowthLogExp z)) ∧
        |(φ z).1.re - (k : ℝ) * z.1.re| ≤ B ∧
        |(φ z).1.im| ≤ (k : ℝ) * |z.1.im| + B := by
  let e := S.coordinate j
  let F' : ℂ → M := Function.extend Subtype.val F (fun _ => F curveGrowthOrigin)
  have hF' (z : GrowthDisc) : F' z = F z :=
    Subtype.val_injective.extend_apply _ _ _
  have hF₀ : F' 0 = S.puncture j := (hF' curveGrowthOrigin).trans h₀
  have ht : ∀ᶠ a in 𝓝 (0 : ℂ), a ∈ curveGrowthDiscOpen :=
    curveGrowthDiscOpen.2.mem_nhds curveGrowthOrigin.2
  have hs : ∀ᶠ a in 𝓝 (0 : ℂ), F' a ∈ e.source :=
    (curveGrowthDisk_extend_MDifferentiableAt hF hF' curveGrowthOrigin).continuousAt
      (e.open_source.mem_nhds (hF₀.symm ▸ S.puncture_mem j))
  let H : ℂ → ℂ := e ∘ F'
  have hH₀ : H 0 = 0 := by simpa only [H, Function.comp_apply, hF₀] using S.centered j
  have hH : AnalyticAt ℂ H 0 := by
    obtain ⟨r, hr, hab⟩ := Metric.mem_nhds_iff.mp (ht.and hs)
    apply DifferentiableOn.analyticAt (s := Metric.ball 0 r) _ (Metric.ball_mem_nhds _ hr)
    intro w hw
    obtain ⟨hwD, hwS⟩ := hab hw
    have hfun := curveGrowthDisk_extend_MDifferentiableAt hF hF' ⟨w, hwD⟩
    have hc := (S.holomorphic j _ hwS).mdifferentiableAt (e.open_source.mem_nhds hwS)
    exact (mdifferentiableAt_iff_differentiableAt.mp (hc.comp _ hfun)).differentiableWithinAt
  have hHne : ¬∀ᶠ a in 𝓝 0, H a = 0 := by
    intro hzero
    have hn : ∀ᶠ a in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [(ht.and (hs.and hzero)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with w h hw
      let a : LocalMonodromyDisc 1 := ⟨w, h.1, hw⟩
      have hreg' : F' w ∈ S.regularSet := (hF' (growthDiscInclusion a)).symm ▸ hreg a
      have heq : F' w = S.puncture j := e.injOn h.2.1 (S.puncture_mem j)
        (h.2.2.trans (S.centered j).symm)
      exact hreg' ⟨j, heq.symm⟩
    exact Filter.eventually_const.mp hn
  obtain ⟨k, b, B, hk, hB, hfac⟩ := curveGrowthDisk_log_factor hH hH₀ hHne
  obtain ⟨T₀, hT₀⟩ := curveGrowthLogExp_eventually (hs.and hfac)
  let T := max T₀ (B + 1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let W (z : diskHalfCylinder 1) : ℂ := -(k : ℂ) * (growthDiskLogCoordinate z : ℂ) -
    b (curveGrowthLogExp z)
  have hre (z : diskHalfCylinder 1) : (W z).re = (k : ℝ) * z.1.re - (b (curveGrowthLogExp z)).re := by
    simp [W, Complex.mul_re, growthDiskLogCoordinate]
  have him (z : diskHalfCylinder 1) : (W z).im = -(k : ℝ) * z.1.im - (b (curveGrowthLogExp z)).im := by
    simp [W, Complex.mul_im, growthDiskLogCoordinate]
  have hdata (z : diskHalfCylinder 1) (hz : T < z.1.re) := hT₀ z ((le_max_left _ _).trans_lt hz)
  have hwpos (z : diskHalfCylinder 1) (hz : T < z.1.re) : W z ∈ diskHalfCylinder 1 := by
    have hb := (Complex.re_le_norm _).trans (hdata z hz).2.2.2
    have ht' := (le_max_right T₀ (B + 1)).trans_lt hz
    have hmul := mul_le_mul_of_nonneg_right hk' (curveDiskGrowth_pos z).le
    change diskLogRadius 1 < (W z).re
    simp only [diskLogRadius, div_one, Real.log_one, hre]
    linarith
  let φ (z : diskHalfCylinder 1) : diskHalfCylinder 1 :=
    if hz : T < z.1.re then ⟨W z, hwpos z hz⟩ else curveDiskBaseLift
  have hφ (z : diskHalfCylinder 1) (hz : T < z.1.re) : (φ z : ℂ) = W z := by simp [φ, hz]
  refine ⟨k, B, T, φ, hk, hB, ?_, ?_⟩
  · apply IsInducing.subtypeVal.continuousOn_iff.mpr
    apply ContinuousOn.congr _ (fun z hz => hφ z hz)
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hbcont := ContinuousAt.comp' (f := Subtype.val ∘ curveGrowthLogExp)
      (hdata z hz).2.2.1 (continuous_subtype_val.comp curveGrowthLogExp_continuous).continuousAt
    exact (continuous_const.mul (continuous_subtype_val.comp
      curveGrowthLogCoordinate_continuous)).continuousAt.sub hbcont
  · intro z hz
    obtain ⟨hsz, hfacz, _, hbdz⟩ := hdata z hz
    let a := curveGrowthLogExp z
    have hexp : (curveDiskCoordinate (φ z) : ℂ) = H a := by
      change Complex.exp (-(φ z : ℂ)) = H a
      rw [hφ z hz, show -(W z) = (k : ℂ) * (growthDiskLogCoordinate z : ℂ) + b a by
        dsimp only [W, a]; ring, Complex.exp_add, Complex.exp_nat_mul]
      exact hfacz.symm
    refine ⟨?_, ?_, ?_⟩
    · change e.symm (curveDiskCoordinate (φ z) : ℂ) = F (growthDiscInclusion a)
      rw [hexp, show H a = e (F' a) from rfl, e.left_inv hsz]
      exact hF' (growthDiscInclusion a)
    · rw [hφ z hz, hre]
      rw [sub_sub_cancel_left, abs_neg]
      exact (Complex.abs_re_le_norm _).trans hbdz
    · rw [hφ z hz, him]
      calc
        _ ≤ |-(k : ℝ) * z.1.im| + |(b a).im| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
          exact add_le_add_right ((Complex.abs_im_le_norm _).trans hbdz) _

theorem curveGrowthDisk_subtype_holomorphic {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {O : TopologicalSpace.Opens ℂ} {U : Set ℂ} {F : ℂ → M}
    (hU : IsOpen U) (hsub : (O : Set ℂ) ⊆ U)
    (hF : MDifferentiableOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) F U) :
    MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) (fun z : O => F z) := by
  have hcoe : MDifferentiable growthComplexModel growthComplexModel (Subtype.val : O → ℂ) :=
    (contMDiff_subtype_val (I := growthComplexModel) (n := 1)).mdifferentiable one_ne_zero
  exact fun z => ((hF z (hsub z.2)).mdifferentiableAt (hU.mem_nhds (hsub z.2))).comp z (hcoe z)

def curveGrowthNegHalfPlane (w : LocalMonodromyHalfPlane 1) : diskHalfCylinder 1 :=
  ⟨-(w : ℂ), by simpa [diskHalfCylinder, diskLogRadius] using w.2⟩

theorem curveGrowthNegHalfPlane_continuous : Continuous curveGrowthNegHalfPlane :=
  continuous_subtype_val.neg.subtype_mk _

theorem curveGrowthNegHalfPlane_coordinate (w : LocalMonodromyHalfPlane 1) :
    curveDiskCoordinate (curveGrowthNegHalfPlane w) = localMonodromyExp 1 zero_lt_one w := by
  apply Subtype.ext
  exact congrArg Complex.exp (neg_neg (w : ℂ))

/-- The general disk test, expressed using the fixed compactification of the curve:
all holomorphic punctured disks admitting a holomorphic extension to the compact
surface are tested, using every lift to the universal cover. The covering comparison
is over the orbit quotient. The disk tests use lift coordinates of the associated
bundle pullback (`PuncturedDiskLift.associatedPullback_eval`); they do not assume
that a disk map is surjective on fundamental groups. -/
theorem PuncturedSurfaceSection.hasSublogarithmicGrowth_iff_holomorphic_disks
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A : PuncturedSurfaceRepresentation M Z n}
    {Mt : Type} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
    [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
    [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
    [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
    [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
    {U : PuncturedSurfaceCover A Mt} (u : PuncturedSurfaceSection U)
    (hu : IsHarmonicSection (𝓘(ℝ, ℂ))
      (⟨u.toFun, u.equivariant⟩ : FlatBundleSection A.rho Mt)) :
    let G := FundamentalGroup A.surface.carrier A.basepoint
    let q : GrowthQuotient G Mt → A.surface.carrier :=
      Quotient.lift U.projection (fun _ _ h =>
        U.quotientCover.apply_eq_iff_mem_orbit.mpr (MulAction.orbitRel_apply.mp h))
    u.HasSublogarithmicGrowth ↔
      ∀ (f : C(LocalMonodromyDisc 1, GrowthQuotient G Mt)),
        (letI : ChartedSpace ℂ (LocalMonodromyDisc 1) := growthPuncturedDiscCharts
         MDifferentiable growthComplexModel (𝓘(ℂ, ℂ))
           (fun z => (q (f z) : M))) →
        (∃ F : GrowthDisc → M,
          (letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
           MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) F) ∧
          ∀ z : LocalMonodromyDisc 1, F (growthDiscInclusion z) = (q (f z) : M)) →
        ∀ L : PuncturedDiskLift f,
          (L.pullbackSection (curveOrbitQuotientCover U.quotientCover)
            A.rho u.equivariant).HasSublogarithmicGrowth := by
  classical
  let G := FundamentalGroup A.surface.carrier A.basepoint
  let q := curveOrbitQuotientDescend U.quotientCover
  let hp := curveOrbitQuotientCover U.quotientCover
  dsimp only
  constructor
  · intro hgrowth f _ ⟨F, hF, hFext⟩ L
    let v (z : diskHalfCylinder 1) := L.toContinuousMap (growthDiskLogCoordinate z)
    have hvc : Continuous v := L.toContinuousMap.continuous.comp curveGrowthLogCoordinate_continuous
    have hvq (z : diskHalfCylinder 1) : U.projection (v z) = q (f (curveGrowthLogExp z)) :=
      congrArg q (congrFun L.projects (growthDiskLogCoordinate z))
    have hFval (a : LocalMonodromyDisc 1) : F (growthDiscInclusion a) = (q (f a) : M) := hFext a
    have hreg (a : LocalMonodromyDisc 1) : F (growthDiscInclusion a) ∈ A.surface.regularSet :=
      (hFval a).symm ▸ (q (f a)).2
    by_cases h₀ : F curveGrowthOrigin ∈ A.surface.regularSet
    · have hFr (z : GrowthDisc) : F z ∈ A.surface.regularSet := by
        by_cases hz : (z : ℂ) = 0
        · have hzc : z = curveGrowthOrigin := Subtype.ext hz
          exact hzc.symm ▸ h₀
        · exact hreg ⟨z.1, z.2, hz⟩
      let FF : GrowthDisc → A.surface.carrier := fun z => ⟨F z, hFr z⟩
      letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
      have hFF : Continuous FF := hF.continuous.subtype_mk _
      have huv : Continuous u.toFun := hu.1
      obtain ⟨base, T, hT⟩ := curveGrowthDisk_regular_bound U.quotientCover A.rho
        u.equivariant huv hvc FF hFF (fun z => (hvq z).trans (Subtype.ext (hFval _).symm))
      refine ⟨base, (curveDiskGrowth_iff_bound _ _).2 ?_⟩
      intro ε hε
      refine ⟨max (T + 1) (1 / ε), fun z hz _ => ?_⟩
      have ht : T < z.1.re := lt_of_lt_of_le (lt_add_one T) ((le_max_left _ _).trans hz)
      have hεz := (div_le_iff₀ hε).mp ((le_max_right (T + 1) (1 / ε)).trans hz)
      exact (hT z ht).trans (by simpa only [mul_comm] using hεz)
    · obtain ⟨j, hj⟩ : F curveGrowthOrigin ∈ Set.range A.surface.puncture := by
        simpa only [PuncturedRiemannSurface.regularSet, Set.mem_compl_iff, not_not] using h₀
      obtain ⟨k, B, T, φ, hk, hB, hφ, hparam⟩ :=
        curveGrowthDisk_puncture_param A.surface j hF hj.symm hreg
      obtain ⟨g, hg⟩ := curveGrowthLifts_agree U.quotientCover T hvc.continuousOn
        ((U.diskLift j).continuous.comp_continuousOn hφ) (fun z hz => by
          change U.projection (v z) = U.projection (U.diskLift j (φ z))
          rw [U.diskLift_projects]
          exact (hvq z).trans (Subtype.ext ((hparam z hz).1.trans (hFval _)).symm))
      obtain ⟨base, _⟩ := hgrowth j
      refine ⟨A.rho g base, (curveDiskGrowth_iff_bound _ _).2 ?_⟩
      intro ε hε
      let K : ℝ := (k : ℝ) + 1
      have hK : 0 < K := by dsimp [K]; positivity
      obtain ⟨T', hT'⟩ := curveDiskGrowth_strip (u.restrictDisk j) (hgrowth j) base
        ((k : ℝ) * (2 * Real.pi) + B) (ε / K) (div_pos hε hK)
      refine ⟨max (T + 1) (max B (T' + B)), fun z hz hsector => ?_⟩
      have ht : T < z.1.re := lt_of_lt_of_le (lt_add_one T) ((le_max_left _ _).trans hz)
      have hBz := (le_max_left B (T' + B)).trans ((le_max_right (T + 1) _).trans hz)
      have hTz := (le_max_right B (T' + B)).trans ((le_max_right (T + 1) _).trans hz)
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hmul := mul_le_mul_of_nonneg_right hk' (curveDiskGrowth_pos z).le
      have hdiff := abs_le.mp (hparam z ht).2.1
      have hlow : T' ≤ (φ z).1.re := by linarith
      have hhigh : (φ z).1.re ≤ K * z.1.re := by dsimp [K]; linarith [hdiff.2]
      have hangle : |(φ z).1.im| ≤ (k : ℝ) * (2 * Real.pi) + B := by
        change z.1.im ∈ Set.Ico 0 (2 * Real.pi) at hsector
        refine (hparam z ht).2.2.trans ?_
        rw [abs_of_nonneg hsector.1]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hsector.2.le (Nat.cast_nonneg k)) B
      change dist (u.toFun (v z)) (A.rho g base) ≤ ε * z.1.re
      rw [hg z ht, u.equivariant, (A.rho g).isometry.dist_eq]
      calc
        _ ≤ (ε / K) * (φ z).1.re := hT' _ hlow hangle
        _ ≤ (ε / K) * (K * z.1.re) := mul_le_mul_of_nonneg_left hhigh (div_pos hε hK).le
        _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
  · intro htest j
    let e : GrowthQuotient G Mt ≃ₜ A.surface.carrier :=
      (curveOrbitDescend_isHomeomorph U.quotientCover).homeomorph _
    let f : C(LocalMonodromyDisc 1, GrowthQuotient G Mt) :=
      (⟨e.symm, e.symm.continuous⟩ : C(A.surface.carrier, GrowthQuotient G Mt)).comp
        (A.surface.discInclusion j)
    have hf (z : LocalMonodromyDisc 1) : q (f z) = A.surface.discInclusion j z := by
      change e (e.symm (A.surface.discInclusion j z)) = _
      exact e.apply_symm_apply _
    let F : GrowthDisc → M := fun z => (A.surface.coordinate j).symm z
    have htarget (z : ℂ) (hz : z ∈ curveGrowthDiscOpen) : z ∈ (A.surface.coordinate j).target := by
      rw [A.surface.target_eq j]
      exact hz
    have hF : letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
        MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) F :=
      curveGrowthDisk_subtype_holomorphic (O := curveGrowthDiscOpen)
        (A.surface.coordinate j).open_target htarget (A.surface.inverse_holomorphic j)
    have hFext (z : LocalMonodromyDisc 1) : F (growthDiscInclusion z) = (q (f z) : M) :=
      congrArg Subtype.val (hf z).symm
    have hfh : letI : ChartedSpace ℂ (LocalMonodromyDisc 1) := growthPuncturedDiscCharts
        MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) (fun z => (q (f z) : M)) := by
      letI : ChartedSpace ℂ (LocalMonodromyDisc 1) := growthPuncturedDiscCharts
      have h := curveGrowthDisk_subtype_holomorphic (O := curveGrowthPuncturedOpen)
        (A.surface.coordinate j).open_target (fun z hz => htarget z hz.1)
        (A.surface.inverse_holomorphic j)
      intro z
      have heq : (fun a => F (growthDiscInclusion a)) =ᶠ[𝓝 z] (fun a => (q (f a) : M)) :=
        .of_forall hFext
      exact heq.mdifferentiableAt_iff.mp (h z)
    let L : PuncturedDiskLift f :=
      ⟨(U.diskLift j).comp ⟨curveGrowthNegHalfPlane, curveGrowthNegHalfPlane_continuous⟩, by
        funext w
        apply e.injective
        change U.projection (U.diskLift j (curveGrowthNegHalfPlane w)) =
          e (f (localMonodromyExp 1 zero_lt_one w))
        rw [U.diskLift_projects, curveGrowthNegHalfPlane_coordinate]
        exact (hf _).symm⟩
    let s := L.pullbackSection hp A.rho u.equivariant
    have hs : s.HasSublogarithmicGrowth := htest f hfh ⟨F, hF, hFext⟩ L
    obtain ⟨base, hbase⟩ := hs
    refine ⟨base, (curveDiskGrowth_iff_bound _ _).2 ?_⟩
    intro ε hε
    obtain ⟨T, hT⟩ := curveDiskGrowth_strip s ⟨base, hbase⟩ base (2 * Real.pi) ε hε
    refine ⟨T, fun z hz hsector => ?_⟩
    let w := curveGrowthNegHalfPlane (growthDiskLogCoordinate z)
    have hzw : curveGrowthNegHalfPlane (growthDiskLogCoordinate w) = z := by
      apply Subtype.ext
      apply Complex.ext <;> simp [w, curveGrowthNegHalfPlane, growthDiskLogCoordinate]
    have hw : |w.1.im| ≤ 2 * Real.pi := by
      change z.1.im ∈ Set.Ico 0 (2 * Real.pi) at hsector
      change |-(z.1.im)| ≤ 2 * Real.pi
      rw [abs_neg, abs_of_nonneg hsector.1]
      exact hsector.2.le
    have hb := hT w (by simpa [w, curveGrowthNegHalfPlane, growthDiskLogCoordinate] using hz) hw
    change dist (u.toFun (U.diskLift j (curveGrowthNegHalfPlane (growthDiskLogCoordinate w))))
      base ≤ ε * w.1.re at hb
    rw [hzw] at hb
    change dist (u.toFun (U.diskLift j z)) base ≤ ε * z.1.re
    simpa [w, curveGrowthNegHalfPlane, growthDiskLogCoordinate] using hb