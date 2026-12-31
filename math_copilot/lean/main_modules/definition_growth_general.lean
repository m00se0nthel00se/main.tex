-- definition_growth_general: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti
open scoped Manifold ContDiff

/-- The norm metric on the complex plane, fixed before forming disk subtypes. -/
noncomputable abbrev growthComplexPseudoMetric : PseudoMetricSpace ℂ :=
  @SeminormedAddCommGroup.toPseudoMetricSpace ℂ
    (@NormedAddCommGroup.toSeminormedAddCommGroup ℂ Complex.instNormedAddCommGroup)

/-- The standard complex disk with a fixed ambient metric. -/
abbrev GrowthDiscAt (r : ℝ) := ↥(@Metric.ball ℂ growthComplexPseudoMetric (0 : ℂ) r)

abbrev GrowthDisc := GrowthDiscAt 1

noncomputable abbrev growthComplexNormedSpace : NormedSpace ℂ ℂ :=
  @NormedField.toNormedSpace ℂ Complex.instNormedField

noncomputable abbrev growthComplexModel : ModelWithCorners ℂ ℂ ℂ :=
  @modelWithCornersSelf ℂ _ ℂ Complex.instNormedAddCommGroup growthComplexNormedSpace

noncomputable abbrev growthDiscChartsAt (r : ℝ) : ChartedSpace ℂ (GrowthDiscAt r) :=
  @TopologicalSpace.Opens.instChartedSpace ℂ ℂ _ _ (chartedSpaceSelf ℂ)
    ⟨@Metric.ball ℂ growthComplexPseudoMetric (0 : ℂ) r, Metric.isOpen_ball⟩

noncomputable abbrev growthDiscCharts : ChartedSpace ℂ GrowthDisc := growthDiscChartsAt 1

noncomputable abbrev growthDiscManifoldAt (r : ℝ) :
    @IsManifold ℂ _ ℂ Complex.instNormedAddCommGroup growthComplexNormedSpace
      ℂ _ growthComplexModel ⊤ (GrowthDiscAt r) _ (growthDiscChartsAt r) := by
  letI : NormedSpace ℂ ℂ := growthComplexNormedSpace
  exact inferInstanceAs (IsManifold growthComplexModel ⊤
    (↥(⟨@Metric.ball ℂ growthComplexPseudoMetric (0 : ℂ) r,
      Metric.isOpen_ball⟩ : TopologicalSpace.Opens ℂ)))

noncomputable abbrev growthDiscManifold :
    @IsManifold ℂ _ ℂ Complex.instNormedAddCommGroup growthComplexNormedSpace
      ℂ _ growthComplexModel ⊤ GrowthDisc _ growthDiscCharts := growthDiscManifoldAt 1

noncomputable abbrev growthPuncturedDiscChartsAt (r : ℝ) :
    ChartedSpace ℂ (LocalMonodromyDisc r) :=
  @TopologicalSpace.Opens.instChartedSpace ℂ ℂ _ _ (chartedSpaceSelf ℂ)
    ⟨@Metric.ball ℂ growthComplexPseudoMetric (0 : ℂ) r \ ({0} : Set ℂ),
      Metric.isOpen_ball.sdiff isClosed_singleton⟩

noncomputable abbrev growthPuncturedDiscCharts : ChartedSpace ℂ (LocalMonodromyDisc 1) :=
  growthPuncturedDiscChartsAt 1

/-- Holomorphicity for the fixed open-subtype atlas of the punctured disk. -/
def IsHolomorphicPuncturedGrowthDiscAt {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    {r : ℝ} (f : LocalMonodromyDisc r → M) : Prop :=
  @MDifferentiable ℂ _ ℂ Complex.instNormedAddCommGroup growthComplexNormedSpace
    ℂ _ growthComplexModel (LocalMonodromyDisc r) _ (growthPuncturedDiscChartsAt r)
    E _ _ E _ (modelWithCornersSelf ℂ E) M _ _ f

def IsHolomorphicPuncturedGrowthDisc {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    (f : LocalMonodromyDisc 1 → M) : Prop := IsHolomorphicPuncturedGrowthDiscAt (E := E) f

def growthDiscInclusionAt {r : ℝ} (z : LocalMonodromyDisc r) : GrowthDiscAt r := ⟨z.1, z.2.1⟩

def growthDiscInclusion (z : LocalMonodromyDisc 1) : GrowthDisc := growthDiscInclusionAt z

def growthDiscCenterAt {r : ℝ} (hr : 0 < r) : GrowthDiscAt r :=
  ⟨0, Metric.mem_ball_self hr⟩

/-- Inclusion of the smaller disk, for restricting a map on the larger disk. -/
def growthDiscRestrictAt {r R : ℝ} (h : r ≤ R) (z : GrowthDiscAt r) : GrowthDiscAt R :=
  ⟨z.val, Metric.ball_subset_ball h z.property⟩

/-- Inclusion of the smaller punctured disk, for restricting a map on the larger one. -/
def growthPuncturedDiscRestrictAt {r R : ℝ} (h : r ≤ R)
    (z : LocalMonodromyDisc r) : LocalMonodromyDisc R :=
  ⟨z.val, ⟨Metric.ball_subset_ball h z.property.1, z.property.2⟩⟩

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M]

/-- Holomorphicity into the projective embedding, with the disk atlas and scalar
instances fixed explicitly so that import changes do not re-elaborate them. -/
def QPCompactification.IsHolomorphicGrowthDiscAt {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) {r : ℝ} (F : GrowthDiscAt r → C.analyticSpace) : Prop :=
  @QPCompactification.IsHolomorphic E M _ _ _ _ _ _ _ S C ℂ (GrowthDiscAt r)
    Complex.instNormedAddCommGroup growthComplexNormedSpace (Module.Finite.self ℂ)
    _ (growthDiscChartsAt r) (growthDiscManifoldAt r) F

def QPCompactification.IsHolomorphicGrowthDisc {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) (F : GrowthDisc → C.analyticSpace) : Prop :=
  C.IsHolomorphicGrowthDiscAt F

/-- An extension to a specified projective compactification, not necessarily smooth. -/
def QPCompactification.IsGrowthDiscExtensionAt {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) {r : ℝ} (f : LocalMonodromyDisc r → M)
    (F : GrowthDiscAt r → C.analyticSpace) : Prop :=
  C.IsHolomorphicGrowthDiscAt F ∧ ∀ z, F (growthDiscInclusionAt z) = C.inclusion (f z)

def QPCompactification.IsGrowthDiscExtension {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) (f : LocalMonodromyDisc 1 → M)
    (F : GrowthDisc → C.analyticSpace) : Prop := C.IsGrowthDiscExtensionAt f F

/-- The holomorphic lift condition over a smaller disk. The projection is a map of
analytic carriers, e.g. the analytic map of a boundary blow-up. This packages
commutation without re-elaborating either disk subtype in a lifting statement. -/
def QPCompactification.GrowthDiscLiftAt {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) {Y : Type*} (p : C.analyticSpace → Y) {r R : ℝ}
    (h : r ≤ R) (F : GrowthDiscAt R → Y) (L : GrowthDiscAt r → C.analyticSpace) : Prop :=
  C.IsHolomorphicGrowthDiscAt L ∧ ∀ z, p (L z) = F (growthDiscRestrictAt h z)

/-- Extension across zero to some smooth projective compactification of the given
quasiprojective variety. No representation, lift, or target enters this predicate. -/
def HasNoEssentialSingularity (S : SmoothQuasiProjectiveStructure E M)
    (f : LocalMonodromyDisc 1 → M) : Prop :=
  ∃ (C : QPCompactification S) (_ : C.IsSmooth) (F : GrowthDisc → C.analyticSpace),
    C.IsGrowthDiscExtension f F

theorem hasNoEssentialSingularity_iff (S : SmoothQuasiProjectiveStructure E M)
    (f : LocalMonodromyDisc 1 → M) :
    HasNoEssentialSingularity S f ↔
      ∃ (C : QPCompactification S) (_ : C.IsSmooth) (F : GrowthDisc → C.analyticSpace),
        C.IsHolomorphicGrowthDisc F ∧
        ∀ z : LocalMonodromyDisc 1, F (growthDiscInclusion z) = C.inclusion (f z) :=
  Iff.rfl

variable {G : Type*} {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

abbrev GrowthQuotient (G X : Type*) [Group G] [MulAction G X] :=
  MulAction.orbitRel.Quotient G X

abbrev growthProjection (G X : Type*) [Group G] [MulAction G X] : X → GrowthQuotient G X :=
  Quotient.mk (MulAction.orbitRel G X)

/-- A lift of the punctured disk to the universal cover on the exponential half-plane. -/
structure PuncturedDiskLift (f : C(LocalMonodromyDisc 1, GrowthQuotient G X)) where
  toContinuousMap : C(LocalMonodromyHalfPlane 1, X)
  projects : growthProjection G X ∘ toContinuousMap = ⇑(f.comp (localMonodromyExp 1 zero_lt_one))

noncomputable def PuncturedDiskLift.baseLift
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (F : PuncturedDiskLift f) :
    {x : X // growthProjection G X x = f (localMeridianPoint 1 zero_lt_one)} :=
  ⟨F.toContinuousMap (localMonodromyLogPoint 1 zero_lt_one), by
    have hExp : localMonodromyExp 1 zero_lt_one (localMonodromyLogPoint 1 zero_lt_one) =
        localMeridianPoint 1 zero_lt_one := by
      apply Subtype.ext
      change Complex.exp ((Real.log (1 / 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ)
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    exact (congrFun F.projects _).trans (congrArg f hExp)⟩

/-- Conversion from the energy coordinates `(t, θ)` to `-t + iθ`. -/
def growthDiskLogCoordinate (z : diskHalfCylinder 1) : LocalMonodromyHalfPlane 1 :=
  ⟨⟨-z.1.re, z.1.im⟩, by simpa [diskHalfCylinder, diskLogRadius] using z.2⟩

variable {Z : Type*} [MetricSpace Z]

/-- Equivariance for the left deck action and the induced target isometries. -/
def IsRhoEquivariant (r : G →* (Z ≃ᵢ Z)) (u : X → Z) : Prop :=
  ∀ (g : G) (x : X), u (g • x) = r g (u x)

variable (hp : IsQuotientCoveringMap (growthProjection G X) G) (ρd : G →* (Z ≃ᵢ Z))

noncomputable def PuncturedDiskLift.pullbackSection {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)}
    (F : PuncturedDiskLift f) {u : X → Z} (hu : IsRhoEquivariant ρd u) :
    DiskSection 1 (ρd (localMonodromy hp zero_lt_one f F.baseLift)) where
  toFun z := u (F.toContinuousMap (growthDiskLogCoordinate z))
  equivariant z := by
    have hShift : growthDiskLogCoordinate (diskAngularShift 1 z) =
        localMonodromyShift (growthDiskLogCoordinate z) := by
      apply Subtype.ext
      apply Complex.ext <;>
        simp [growthDiskLogCoordinate, diskAngularShift, localMonodromyShift, Complex.mul_re,
          Complex.mul_im]
    rw [hShift]
    rw [(localMonodromy_eq_iff_shift hp zero_lt_one f F.baseLift F.toContinuousMap
      F.projects rfl _).mp rfl]
    exact hu _ _

/-- A change of lift is a deck translation, acting isometrically on the map and
by conjugation on its holonomy. -/
theorem PuncturedDiskLift.pullbackSection_changeLift {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)}
    (F F' : PuncturedDiskLift f) {u : X → Z} (hu : IsRhoEquivariant ρd u) :
    ∃ γ : G, (∀ w, F'.toContinuousMap w = γ • F.toContinuousMap w) ∧
      (∀ z, (F'.pullbackSection hp ρd hu).toFun z = ρd γ ((F.pullbackSection hp ρd hu).toFun z)) ∧
      ρd (localMonodromy hp zero_lt_one f F'.baseLift) =
        ρd γ * ρd (localMonodromy hp zero_lt_one f F.baseLift) * (ρd γ)⁻¹ := by
  obtain ⟨deck, hdeck⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp
    (F'.baseLift.property.trans F.baseLift.property.symm))
  have : PreconnectedSpace (LocalMonodromyHalfPlane 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_halfSpace_re_lt (Real.log 1)).isPreconnected
  have hproj : growthProjection G X ∘ F'.toContinuousMap =
      growthProjection G X ∘ (fun point ↦ deck • F.toContinuousMap point) := by
    rw [F'.projects, ← F.projects]
    funext point
    exact (hp.map_smul deck).symm
  have hpoint : ∀ point, F'.toContinuousMap point = deck • F.toContinuousMap point :=
    congrFun (hp.isCoveringMap.eq_of_comp_eq F'.toContinuousMap.continuous
      ((hp.continuous_const_smul deck).comp F.toContinuousMap.continuous)
      hproj (localMonodromyLogPoint 1 zero_lt_one) hdeck.symm)
  refine ⟨deck, hpoint, fun point ↦ ?_, ?_⟩
  · change u (F'.toContinuousMap _) = ρd deck (u (F.toContinuousMap _))
    rw [hpoint]
    exact hu _ _
  · have hshift := (localMonodromy_eq_iff_shift hp zero_lt_one f F.baseLift F.toContinuousMap
      F.projects rfl _).mp rfl
    have hmonodromy : localMonodromy hp zero_lt_one f F'.baseLift =
        deck * localMonodromy hp zero_lt_one f F.baseLift * deck⁻¹ := by
      apply (localMonodromy_eq_iff_shift hp zero_lt_one f F'.baseLift F'.toContinuousMap
        F'.projects rfl _).mpr
      intro point
      simp only [hpoint, hshift, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    simpa only [map_mul, map_inv] using congrArg ρd hmonodromy

/-- The disk growth tests are independent of the lift: isometric postcomposition
preserves KS energy and `Metric.translationLength_conj` preserves the coefficient. -/
theorem PuncturedDiskLift.pullbackSection_growth_iff [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (F F' : PuncturedDiskLift f)
    {u : X → Z} (hu : IsRhoEquivariant ρd u) :
    let s := F.pullbackSection hp ρd hu
    let s' := F'.pullbackSection hp ρd hu
    (s.HasSublogarithmicGrowth ↔ s'.HasSublogarithmicGrowth) ∧
    (s.HasLogarithmicEnergyGrowth ↔ s'.HasLogarithmicEnergyGrowth) := by
  have transport {firstHol secondHol : Z ≃ᵢ Z}
      {first : DiskSection 1 firstHol} {second : DiskSection 1 secondHol}
      (iso : Z ≃ᵢ Z) (hmap : ∀ point, second.toFun point = iso (first.toFun point))
      (hcircle : circleEnergy secondHol = circleEnergy firstHol) :
      (first.HasSublogarithmicGrowth → second.HasSublogarithmicGrowth) ∧
        (first.HasLogarithmicEnergyGrowth → second.HasLogarithmicEnergyGrowth) := by
    constructor
    · simp only [DiskSection.hasSublogarithmicGrowth_iff]
      rintro ⟨center, hcenter⟩
      refine ⟨iso center, ?_⟩
      simpa only [hmap, iso.dist_eq] using hcenter
    · simp only [DiskSection.hasLogarithmicEnergyGrowth_iff]
      rintro ⟨hfirst, bound, hbound⟩
      have hambient : second.ambient = iso ∘ first.ambient := by
        classical
        funext point
        by_cases hmem : point ∈ diskHalfCylinder 1
        · simp only [DiskSection.ambient, Function.comp_apply, dite_eq_left hmem, hmap]
        · simp only [DiskSection.ambient, Function.comp_apply, dite_eq_right hmem, hmap]
      rw [hambient, hcircle]
      obtain ⟨hsecond, hforms⟩ := ksPullbackTensor_comp_target_isometry 𝓘(ℝ, ℂ) hfirst iso
      refine ⟨hsecond, bound, ?_⟩
      intro inner outer hinner hlt houter
      have hregion : diskAnnulusRect inner outer ⊆ diskHalfCylinder 1 := by
        have hlog : diskLogRadius 1 ≤ diskLogRadius outer :=
          Real.log_le_log (by norm_num)
            (one_div_le_one_div_of_le (hinner.trans hlt) (houter.trans (by norm_num)))
        intro point hpoint
        exact hlog.trans_lt hpoint.1.1
      have henergy : ksEnergy 𝓘(ℝ, ℂ) hsecond (diskAnnulusRect inner outer) =
          ksEnergy 𝓘(ℝ, ℂ) hfirst (diskAnnulusRect inner outer) := by
        unfold ksEnergy
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [hforms.filter_mono
          (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hregion le_rfl))]
          with point hform
        simp only [ksEnergyDensity, hform]
      rw [henergy]
      exact hbound inner outer hinner hlt houter
  dsimp only
  obtain ⟨deck, -, hmap, hmonodromy⟩ := F.pullbackSection_changeLift hp ρd F' hu
  have hcircle : circleEnergy (ρd (localMonodromy hp zero_lt_one f F'.baseLift)) =
      circleEnergy (ρd (localMonodromy hp zero_lt_one f F.baseLift)) := by
    simp only [hmonodromy, circleEnergy, Metric.translationLength_conj]
  have forward := transport (ρd deck) hmap hcircle
  have backward := transport (ρd deck).symm
    (fun point ↦ by rw [hmap, IsometryEquiv.symm_apply_apply]) hcircle.symm
  exact ⟨⟨forward.1, backward.1⟩, ⟨forward.2, backward.2⟩⟩

variable [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
  [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X] [IsCancelSMul G X]
  [T2Space X] [LocallyCompactSpace X] [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X]
  [SimplyConnectedSpace X]

/-- Transport the fundamental group representation to the left deck action.
Reversing the meridian does not change its energy coefficient by `Metric.translationLength_inv`. -/
noncomputable def growthDeckRepresentation (hp : IsQuotientCoveringMap (growthProjection G X) G)
    {x₀ : GrowthQuotient G X} (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z)) : G →* (Z ≃ᵢ Z) :=
  ρ.comp ((MulEquiv.inv' G).trans (hp.fundamentalGroupEquiv e).symm).toMonoidHom

/-- The local holonomies of disks with no essential singularity are semisimple. -/
def HasSemisimpleLocalMonodromies (hp : IsQuotientCoveringMap (growthProjection G X) G)
    {x₀ : GrowthQuotient G X} (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z))
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X)) : Prop :=
  ∀ (f : C(LocalMonodromyDisc 1, GrowthQuotient G X)),
    IsHolomorphicPuncturedGrowthDisc (E := E) f → HasNoEssentialSingularity S f →
    ∀ a, Metric.IsSemisimple (growthDeckRepresentation hp e ρ (localMonodromy hp zero_lt_one f a))

variable [CompleteSpace Z] [IsCATZeroSpace Z]

/-- Sub-logarithmic growth, tested on every lift of every admissible disk. -/
def IsRhoEquivariant.HasSublogarithmicGrowth (hp : IsQuotientCoveringMap (growthProjection G X) G)
    {x₀ : GrowthQuotient G X} (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z))
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (_hs : HasSemisimpleLocalMonodromies hp e ρ S)
    {u : X → Z} (hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u) : Prop :=
  ∀ (f : C(LocalMonodromyDisc 1, GrowthQuotient G X)),
    IsHolomorphicPuncturedGrowthDisc (E := E) f → HasNoEssentialSingularity S f → ∀ F : PuncturedDiskLift f,
      DiskSection.HasSublogarithmicGrowth (F.pullbackSection hp (growthDeckRepresentation hp e ρ) hu)

/-- Logarithmic growth, tested on every lift of every admissible disk. -/
def IsRhoEquivariant.HasLogarithmicEnergyGrowth (hp : IsQuotientCoveringMap (growthProjection G X) G)
    {x₀ : GrowthQuotient G X} (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z))
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (_hs : HasSemisimpleLocalMonodromies hp e ρ S)
    {u : X → Z} (hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u) : Prop :=
  ∀ (f : C(LocalMonodromyDisc 1, GrowthQuotient G X)),
    IsHolomorphicPuncturedGrowthDisc (E := E) f → HasNoEssentialSingularity S f → ∀ F : PuncturedDiskLift f,
      DiskSection.HasLogarithmicEnergyGrowth (F.pullbackSection hp (growthDeckRepresentation hp e ρ) hu)

theorem IsRhoEquivariant.HasLogarithmicEnergyGrowth.pullback
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    {x₀ : GrowthQuotient G X} (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z))
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (hs : HasSemisimpleLocalMonodromies hp e ρ S)
    {u : X → Z} {hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u}
    (h : IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρ S hs hu)
    (f : C(LocalMonodromyDisc 1, GrowthQuotient G X))
    (hf : IsHolomorphicPuncturedGrowthDisc (E := E) f)
    (he : HasNoEssentialSingularity S f) (F : PuncturedDiskLift f) :
    (F.pullbackSection hp (growthDeckRepresentation hp e ρ) hu).HasLogarithmicEnergyGrowth :=
  h f hf he F