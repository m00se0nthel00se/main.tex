import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.RingTheory.Coherent.Basic
import PaperLib.AlgebraicGeometry.Analytification.Basic
import PaperLib.AlgebraicGeometry.Analytification.Morphism
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.RingTheory.Nagata
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.ComplexProjectiveSpace.Basic
import TauCeti.Topology.MetricSpace.CATZero
import TauCeti.Topology.SeparatedMap
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_smooth_projective_submanifold_3bca3176
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_normal_tubes_afd98934
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_projective_subvariety_9c306d4f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kahler_pluriharmonic_calculus_4f04a73a
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_algebraic_morphism_7905f9fc
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_ff15d3a2db_114a4281
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_base_locus_dff2b1d8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_curve_normalization_49e9b8e4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_1bbe43ac30_69fee7b1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_eee61ee2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_lefschetz_d5ed0486
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_ci_curve_lefschetz_39774a46
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_bertini_family_d3caf991
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_a1d7756e32_1e88c5f6
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_pmf_6e88a05f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_pseudo_anosov_53783a12
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_hironaka_0c9bf31f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_large_1132924c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_lifting_65e297ed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3bf9acde7c_ddfd55ef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_all_disks_ccc79ab5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_unique_curve_0d654333
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_qp_kahler_504bdbb1
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_unique_830d201b : String := "7d5efac313bd40eda8ef846333453973"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson UniformSpace Bundle
open scoped Manifold ContDiff

attribute [local instance] IsometryEquiv.instMulAction

open scoped TauCeti.ComplexManifold
open AlgebraicGeometry CategoryTheory

theorem uniqueLargeCompSurjective {g : ℕ} [Fact (2 ≤ g)] {Γ Δ : Type*}
    [Group Γ] [Group Δ] (ρ : Γ →* MappingClassGroup g) (hρ : ρ.IsSufficientlyLarge)
    (φ : Δ →* Γ) (hφ : Function.Surjective φ) : (ρ.comp φ).IsSufficientlyLarge := by
  have hrange : (ρ.comp φ).range = ρ.range := by
    ext γ
    constructor
    · rintro ⟨δ, rfl⟩
      exact ⟨φ δ, rfl⟩
    · rintro ⟨γ', rfl⟩
      obtain ⟨δ, rfl⟩ := hφ γ'
      exact ⟨δ, rfl⟩
  change Subgroup.IsSufficientlyLarge (ρ.comp φ).range
  rw [hrange]
  exact hρ

theorem uniqueDiskGrowthCongr {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {first second : Z ≃ᵢ Z} (h : first = second)
    (left : DiskSection 1 first) (right : DiskSection 1 second)
    (hfun : left.toFun = right.toFun) :
    left.HasLogarithmicEnergyGrowth ↔ right.HasLogarithmicEnergyGrowth := by
  subst second
  cases left
  cases right
  cases hfun
  rfl

section UniqueGrowthRestriction

variable {E F X Y : Type} {G H Z : Type*} [Group G] [Group H]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Y]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X]
    [MulAction H Y] [ProperlyDiscontinuousSMul H Y] [ContinuousConstSMul H Y]
    [IsCancelSMul H Y] [T2Space Y] [LocallyCompactSpace Y] [SimplyConnectedSpace Y]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ F) ⊤ H Y]

theorem uniqueGrowthRestrict
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (hq : IsQuotientCoveringMap (growthProjection H Y) H)
    {x₀ : GrowthQuotient G X} {y₀ : GrowthQuotient H Y}
    (ex : {x : X // growthProjection G X x = x₀})
    (ey : {y : Y // growthProjection H Y y = y₀})
    (ρx : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z))
    (ρy : FundamentalGroup (GrowthQuotient H Y) y₀ →* (Z ≃ᵢ Z))
    (Sx : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (Sy : SmoothQuasiProjectiveStructure F (GrowthQuotient H Y))
    (hsx : HasSemisimpleLocalMonodromies hp ex ρx Sx)
    (hsy : HasSemisimpleLocalMonodromies hq ey ρy Sy)
    (base : ContinuousMap (GrowthQuotient H Y) (GrowthQuotient G X))
    (lift : ContinuousMap Y X)
    (hlift : ∀ y, growthProjection G X (lift y) = base (growthProjection H Y y))
    (φ : H →* G) (hφ : ∀ δ y, lift (δ • y) = φ δ • lift y)
    (hrep : ∀ δ, growthDeckRepresentation hq ey ρy δ =
      growthDeckRepresentation hp ex ρx (φ δ))
    (hdisk : ∀ (d : ContinuousMap (LocalMonodromyDisc 1) (GrowthQuotient H Y)),
      IsHolomorphicPuncturedGrowthDisc (E := F) d → HasNoEssentialSingularity Sy d →
      IsHolomorphicPuncturedGrowthDisc (E := E) (base.comp d) ∧
        HasNoEssentialSingularity Sx (base.comp d))
    {u : X → Z} {hu : IsRhoEquivariant (growthDeckRepresentation hp ex ρx) u}
    (hg : IsRhoEquivariant.HasLogarithmicEnergyGrowth hp ex ρx Sx hsx hu)
    {hv : IsRhoEquivariant (growthDeckRepresentation hq ey ρy) (u ∘ lift)} :
    IsRhoEquivariant.HasLogarithmicEnergyGrowth hq ey ρy Sy hsy hv := by
  intro d hd he diskLift
  obtain ⟨hd', he'⟩ := hdisk d hd he
  let composite : PuncturedDiskLift (base.comp d) :=
    ⟨lift.comp diskLift.toContinuousMap, funext fun w =>
      (hlift _).trans (congrArg base (congrFun diskLift.projects w))⟩
  have hloop : localMonodromy hp zero_lt_one (base.comp d) composite.baseLift =
      φ (localMonodromy hq zero_lt_one d diskLift.baseLift) := by
    apply (localMonodromy_eq_iff_shift hp zero_lt_one _ _ _ composite.projects rfl _).2
    intro w
    change lift (diskLift.toContinuousMap (localMonodromyShift w)) =
      φ (localMonodromy hq zero_lt_one d diskLift.baseLift) • lift (diskLift.toContinuousMap w)
    rw [(localMonodromy_eq_iff_shift hq zero_lt_one d diskLift.baseLift diskLift.toContinuousMap
      diskLift.projects rfl _).1 rfl w]
    exact hφ _ _
  have hmono := (hrep (localMonodromy hq zero_lt_one d diskLift.baseLift)).trans
    (congrArg (growthDeckRepresentation hp ex ρx) hloop.symm)
  exact (uniqueDiskGrowthCongr hmono (diskLift.pullbackSection hq _ hv)
    (composite.pullbackSection hp _ hu) rfl).2 (hg _ hd' he' composite)

end UniqueGrowthRestriction

open CategoryTheory in
theorem uniqueGrowthSchemeMap {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (modelWithCornersSelf ℂ F) ⊤ N]
    [ConnectedSpace M] [ConnectedSpace N]
    (source : SmoothQuasiProjectiveStructure E M) (target : SmoothQuasiProjectiveStructure F N)
    (compactification : QPCompactification target) (hsmooth : compactification.IsSmooth)
    (map : M → N) (hmap : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) map)
    (lift : source.X_alg ⟶ target.X_alg)
    [AlgebraicGeometry.Scheme.Hom.IsOver lift (AlgebraicGeometry.Spec (.of ℂ))]
    (hlift : ∀ x, (source.iota x).map lift = target.iota (map x))
    (disk : LocalMonodromyDisc 1 → M)
    (hdisk : IsHolomorphicPuncturedGrowthDisc (E := E) disk)
    (hext : HasNoEssentialSingularity source disk) :
    IsHolomorphicPuncturedGrowthDisc (E := F) (map ∘ disk) ∧
      HasNoEssentialSingularity target (map ∘ disk) := by
  refine ⟨?_, ?_⟩
  · letI : ChartedSpace ℂ (LocalMonodromyDisc 1) := growthPuncturedDiscCharts
    exact hmap.comp hdisk
  · obtain ⟨P, _, extension, hhol, hprojects⟩ := hext
    have hhol' : P.IsHolomorphic (F := ℂ) (B := unitDiskOpen) extension := hhol
    obtain ⟨newExtension, hnew, hnewProjects⟩ := diskLift_extend_open_morphism P compactification
      P.j (lift ≫ compactification.j) extension hhol'
      (source.iota ∘ disk) (fun z => by
        apply P.kappa.injective
        rw [Equiv.apply_symm_apply]
        exact (hprojects z).symm)
    refine ⟨compactification, hsmooth, newExtension, hnew, fun z => ?_⟩
    have hp := hnewProjects z
    change newExtension (growthDiscInclusion z) =
      compactification.kappa ((source.iota (disk z)).map (lift ≫ compactification.j)) at hp
    rw [show (source.iota (disk z)).map (lift ≫ compactification.j) =
        ((source.iota (disk z)).map lift).map compactification.j from by
          apply Subtype.ext
          exact (Category.assoc _ _ _).symm, hlift] at hp
    exact hp

theorem uniquePluriharmonicComp {E F D X Y C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Y]
    [TopologicalSpace C] [ChartedSpace D C] [IsManifold (modelWithCornersSelf ℂ D) ⊤ C]
    [RiemannianBundle (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    {u : X → Y} (hu : IsKahlerPluriharmonicMap (E := E) (F := F) u)
    {lift : C → X}
    (hlift : MDifferentiable (modelWithCornersSelf ℂ D) (modelWithCornersSelf ℂ E) lift) :
    IsKahlerPluriharmonicMap (E := D) (F := F) (u ∘ lift) := by
  have hsmooth : ContMDiff (modelWithCornersSelf ℂ D) (modelWithCornersSelf ℂ E) ∞ lift :=
    hlift.contMDiff
  refine ⟨hu.1.comp (hsmooth.restrictScalars ℝ), ?_⟩
  intro domain disk hdisk
  exact hu.2 domain (lift ∘ disk) (hlift.comp hdisk)

theorem uniqueLiftDeckHom {X Y B C G H : Type*}
    [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C] [MulAction G X] [MulAction H Y]
    [PreconnectedSpace Y] [Nonempty Y] [IsCancelSMul G X]
    {p : X → B} {q : Y → C} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H)
    (base : C(C, B)) (lift : C(Y, X)) (hlift : p ∘ lift = base ∘ q) :
    ∃ φ : H →* G, ∀ δ y, lift (δ • y) = φ δ • lift y := by
  classical
  letI := hq.toContinuousConstSMul
  have hcomparison (δ : H) : ∃ γ : G, ∀ y : Y, lift (δ • y) = γ • lift y := by
    obtain ⟨γ, hγ⟩ := ladLift_agree isPreconnected_univ Set.univ_nonempty hp
      (F₁ := fun y => lift (δ • y)) (F₂ := lift)
      (lift.continuous.comp (continuous_const_smul δ)).continuousOn lift.continuous.continuousOn
      (fun y _ => by
        change p (lift (δ • y)) = p (lift y)
        rw [show p (lift (δ • y)) = base (q (δ • y)) from congrFun hlift (δ • y),
          show p (lift y) = base (q y) from congrFun hlift y]
        exact congrArg base (hq.apply_eq_iff_mem_orbit.mpr ⟨δ, rfl⟩))
    exact ⟨γ, fun y => hγ y (Set.mem_univ y)⟩
  choose deck hdeck using hcomparison
  let point : Y := Classical.choice inferInstance
  have hone : deck 1 = 1 := by
    apply IsCancelSMul.right_cancel _ _ (lift point)
    rw [← hdeck 1 point, one_smul, one_smul]
  have hmul (first second : H) : deck (first * second) = deck first * deck second := by
    apply IsCancelSMul.right_cancel _ _ (lift point)
    calc
      _ = lift ((first * second) • point) := (hdeck _ _).symm
      _ = lift (first • (second • point)) := congrArg lift (mul_smul _ _ _)
      _ = _ := by rw [hdeck first (second • point), hdeck second point, mul_smul]
  exact ⟨{ toFun := deck, map_one' := hone, map_mul' := hmul }, fun δ y => hdeck δ y⟩

def uniqueKahlerMetric {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    (form : SmoothTwoForm (modelWithCornersSelf ℝ E) M)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    {metric : ContMDiffRiemannianMetric (modelWithCornersSelf ℝ E) ∞ E
      (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x) //
      ∀ x a b, metric.inner x a b = SmoothBundleForm.eval₂ form x a
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x b)} := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hleft (x : M) (a b : TangentSpace (modelWithCornersSelf ℝ E) x) :
      form.eval₂ x (-(J x a)) b = form.eval₂ x a (J x b) := by
    have h := SmoothTwoForm.invariant_iff.mp hform.compatible.invariant x a (J x b)
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h
    rw [SmoothBundleForm.eval₂_neg_left, h]
  let bilinear := SmoothTwoForm.flatComp form (-J).toEndomorphism
  have hbilinear (x : M) (a b : TangentSpace (modelWithCornersSelf ℝ E) x) :
      bilinear x a b = form.eval₂ x a (J x b) := by
    simpa only [bilinear, SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
      SmoothTwoForm.flat_apply, SmoothAlmostComplexStructure.neg_toEndomorphism,
      ContMDiffSection.coe_neg, Pi.neg_apply, ContinuousLinearMap.neg_apply] using hleft x a b
  have hpositive := (TauCeti.Manifold.mem_positiveDefiniteBilinearSections bilinear).2
    ⟨(TauCeti.Manifold.mem_symmetricBilinearSections bilinear).2 (fun x a b => by
        rw [hbilinear, hbilinear, ← hleft x b a, SmoothBundleForm.eval₂_neg_left,
          SmoothBundleForm.eval₂_swap form x (J x b) a, neg_neg]),
      fun x a ha => (hbilinear x a a).symm ▸ hform.compatible.tames x a ha⟩
  refine ⟨ContMDiffRiemannianMetric.ofPositiveDefiniteSection bilinear hpositive, ?_⟩
  intro x a b
  rw [ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  exact hbilinear x a b

theorem uniquePullbackInducedMetric {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (modelWithCornersSelf ℂ F) ⊤ N]
    (form : SmoothTwoForm (modelWithCornersSelf ℝ F) N)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold F N))
    {p : M → N} (hp : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) p)
    (hinj : ∀ x, Function.Injective
      (mfderiv (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) p x)) :
    ∃ (form' : SmoothTwoForm (modelWithCornersSelf ℝ E) M)
      (metric : ContMDiffRiemannianMetric (modelWithCornersSelf ℝ E) ∞ E
        (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)),
      letI : RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x) :=
        ⟨metric.toRiemannianMetric⟩
      KahlerFormInducesMetric form' := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have hsmooth : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞ p :=
    (hp.contMDiff (n := ∞)).restrictScalars ℝ
  have hrealInj x := injective_mfderiv_restrictScalars (𝕜 := ℝ) (hinj x)
  let metric := uniqueKahlerMetric form hform
  refine ⟨SmoothForm.mpullback p hsmooth form,
    metric.val.pullback p (by simpa using hsmooth) hrealInj, ?_⟩
  intro x a b
  change metric.val.inner (p x) _ _ = _
  rw [metric.property]
  let deriv := mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) p x
  have hcommutes : deriv ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x b) =
      (SmoothAlmostComplexStructure.ofComplexManifold F N).toEndomorphism (p x) (deriv b) := by
    let derivReal : E →L[ℝ] F := deriv
    let derivComplex : E →L[ℂ] F :=
      mfderiv (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) p x
    have hderiv (arg : E) : derivReal arg = derivComplex arg :=
      DFunLike.congr_fun ((hp x).mfderiv_restrictScalars ℝ) arg
    change derivReal (@SMul.smul ℂ E _ Complex.I b) =
      @SMul.smul ℂ F _ Complex.I (derivReal b)
    exact (hderiv _).trans ((derivComplex.map_smul Complex.I (b : E)).trans
      (congrArg (fun vec : F => Complex.I • vec) (hderiv b).symm))
  simp only [SmoothBundleForm.eval₂_apply, SmoothForm.mpullback_apply]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact hcommutes.symm

theorem uniqueHarmonicAtOfLocalIsometry {D E F C M N : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace C] [ChartedSpace D C] [IsManifold (modelWithCornersSelf ℝ D) 2 C]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) 2 M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (modelWithCornersSelf ℝ F) 2 N]
    [RiemannianBundle (fun x : C => TangentSpace (modelWithCornersSelf ℝ D) x)]
    [RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [RiemannianBundle (fun x : N => TangentSpace (modelWithCornersSelf ℝ F) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ D) 1 D
      (fun x : C => TangentSpace (modelWithCornersSelf ℝ D) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) 1 E
      (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun x : N => TangentSpace (modelWithCornersSelf ℝ F) x)]
    {param : C → M} {map : M → N} {point : C}
    (hparam : IsLocalRiemannianIsometry (modelWithCornersSelf ℝ D) (modelWithCornersSelf ℝ E) param)
    (hmap : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) 2 map (param point))
    (hh : TauCeti.Manifold.IsHarmonicMapAt (modelWithCornersSelf ℝ D)
      (modelWithCornersSelf ℝ F) (map ∘ param) point) :
    TauCeti.Manifold.IsHarmonicMapAt (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ F) map (param point) := by
  obtain ⟨linear, hlinear⟩ := hparam.exists_linearIsometryEquiv_eq_mfderiv point
  let basis := stdOrthonormalBasis ℝ (TangentSpace (modelWithCornersSelf ℝ D) point)
  rw [TauCeti.Manifold.isHarmonicMapAt_iff] at hh ⊢
  refine ⟨hmap, ?_⟩
  symm
  apply (TauCeti.Manifold.eq_tensionField_iff hmap (basis.map linear)).2
  intro scalar hscalar
  have hchain := TauCeti.Manifold.laplaceBeltrami_comp_manifold hh.1 hscalar basis
  rw [hh.2, inner_zero_right, zero_add] at hchain
  rw [← hparam.laplaceBeltrami_comp (hscalar.comp (param point) hmap)]
  change TauCeti.Manifold.laplaceBeltrami _ (scalar ∘ (map ∘ param)) point = _
  rw [hchain, inner_zero_right, zero_add]
  apply Finset.sum_congr rfl
  intro index _
  simp only [OrthonormalBasis.map_apply, hlinear]
  rw [mfderiv_comp_apply point (hmap.mdifferentiableAt (by simp)) (hparam.mdifferentiableAt point)]
  rfl

theorem uniqueComplexBilinearConformal (form : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hsymm : ∀ left right, form left right = form right left)
    (hcomplex : ∀ left right, form (Complex.I * left) (Complex.I * right) = form left right) :
    ∀ left right, form left right = form 1 1 * inner ℝ left right := by
  have hdiag : form Complex.I Complex.I = form 1 1 := by simpa using hcomplex 1 1
  have hoff : form 1 Complex.I = 0 := by
    have heq := hcomplex 1 Complex.I
    rw [mul_one, Complex.I_mul_I, (form Complex.I).map_neg] at heq
    rw [hsymm Complex.I 1] at heq
    linarith
  have heq : form = form 1 1 • innerSL ℝ := by
    apply ContinuousLinearMap.coe_injective
    apply Complex.basisOneI.ext
    have hbase : ∀ i : Fin 2, form (Complex.basisOneI i) =
        (form 1 1 • innerSL ℝ) (Complex.basisOneI i) := by
      intro i
      apply ContinuousLinearMap.coe_injective
      apply Complex.basisOneI.ext
      intro j
      change form (Complex.basisOneI i) (Complex.basisOneI j) =
        form 1 1 * inner ℝ (Complex.basisOneI i) (Complex.basisOneI j)
      fin_cases i <;> fin_cases j <;>
        simp [Complex.coe_basisOneI, hdiag, hoff, hsymm Complex.I 1]
    exact hbase
  intro left right
  conv_lhs => rw [heq]
  rfl

set_option maxHeartbeats 1200000 in
theorem uniqueCurveHarmonic {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (modelWithCornersSelf ℂ F) ⊤ N]
    [RiemannianBundle (fun point : M => TangentSpace (modelWithCornersSelf ℝ E) point)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) 1 E
      (fun point : M => TangentSpace (modelWithCornersSelf ℝ E) point)]
    [RiemannianBundle (fun point : N => TangentSpace (modelWithCornersSelf ℝ F) point)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun point : N => TangentSpace (modelWithCornersSelf ℝ F) point)]
    (hdim : Module.finrank ℂ E = 1) (form : SmoothTwoForm (modelWithCornersSelf ℝ E) M)
    (hmetric : KahlerFormInducesMetric form) {map : M → N}
    (hmap : IsKahlerPluriharmonicMap (E := E) (F := F) map) :
    TauCeti.Manifold.IsHarmonicMap (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) map := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  rw [TauCeti.Manifold.isHarmonicMap_iff_forall_isHarmonicMapAt]
  intro point
  let equiv : E ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (hdim.trans (Module.finrank_self ℂ).symm)
  let chart := (TauCeti.extChartPartialDiffeomorph (modelWithCornersSelf ℂ E) ⊤ point).trans
    (equiv.toPartialDiffeomorph (n := ⊤))
  have hpoint : point ∈ chart.source := by
    simp [chart, TauCeti.extChartPartialDiffeomorph_source, (chartAt E point).open_target.interior_eq]
  let domain : TopologicalSpace.Opens ℂ := ⟨chart.target, chart.open_target⟩
  let param : domain → M := Subtype.val ∘ chart.toDiffeomorphSourceTarget.symm
  let coord : domain := chart.toDiffeomorphSourceTarget ⟨point, hpoint⟩
  have hcoord : param coord = point := congrArg Subtype.val
    (chart.toDiffeomorphSourceTarget.symm_apply_apply ⟨point, hpoint⟩)
  have hparam : IsLocalDiffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) ⊤ param := by
    intro z
    exact IsLocalDiffeomorphAt.comp (K := modelWithCornersSelf ℂ E) (P := M)
      (chart.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph z)
      (TauCeti.isLocalDiffeomorph_subtype_val (chart.toDiffeomorphSourceTarget.symm z))
  have hparamReal : IsLocalDiffeomorph (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) ⊤ param :=
    hparam.restrictScalars ℝ
  let baseMetric := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := modelWithCornersSelf ℝ E) (n := 1) (F := E)
    (V := fun point : M => TangentSpace (modelWithCornersSelf ℝ E) point)
  have hins (z : domain) := hparamReal.isInvertible_mfderiv (by simp) z
  let pulled := baseMetric.pullback param (hparamReal.contMDiff.of_le le_top) (fun z => (hins z).injective)
  let flat := TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := modelWithCornersSelf ℝ ℂ)
    (n := 1) domain
  let scale : domain → ℝ := fun z => pulled.inner z (1 : ℂ) (1 : ℂ)
  have hscale : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) 1 scale := by
    have hchart : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) ∞
        chart.symm chart.target := (chart.symm.contMDiffOn.of_le le_top).restrictScalars ℝ
    have hs := hchart.contDiffOn_inner_mfderiv (m := 1) (by simp) chart.open_target (1 : ℂ) 1
    refine ((contMDiffOn_iff_contDiffOn.mpr hs).comp_contMDiff
      (contMDiff_subtype_val (I := modelWithCornersSelf ℝ ℂ) (U := domain)) Subtype.property).congr ?_
    intro z
    change baseMetric.inner (param z)
      (mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) param z (1 : ℂ))
      (mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) param z (1 : ℂ)) = _
    have hderiv := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (I := modelWithCornersSelf ℝ E) (J := modelWithCornersSelf ℝ ℂ)
      (f := chart.symm) (x := z) (1 : ℂ)
    have hparamDeriv :
        mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) param z (1 : ℂ) =
        mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) chart.symm (z : ℂ) (1 : ℂ) :=
      hderiv
    exact congrArg₂ (fun a b => baseMetric.inner (param z) a b) hparamDeriv hparamDeriv
  have hpos (z : domain) : 0 < scale z := pulled.pos z (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0)
  have hflat (z : domain) (a b : TangentSpace (modelWithCornersSelf ℝ ℂ) z) :
      flat.inner z a b = inner ℝ (a : ℂ) (b : ℂ) := by
    rw [TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner]
    rfl
  have heq : flat.rescale scale hscale hpos = pulled := by
    ext z a b
    rw [ContMDiffRiemannianMetric.rescale_inner, hflat]
    symm
    apply uniqueComplexBilinearConformal (pulled.inner z) (pulled.symm z) _ a b
    intro left right
    let der : ℂ →L[ℝ] E := mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) param z
    let complexDer : ℂ →L[ℂ] E := mfderiv (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) param z
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    have hder (arg : ℂ) : der arg = complexDer arg := DFunLike.congr_fun
      ((hparam.mdifferentiable (by simp) z).mfderiv_restrictScalars ℝ) arg
    have hJ (arg : ℂ) : der (Complex.I * arg) = J (param z) (der arg) := by
      rw [hder, hder]
      exact complexDer.map_smul Complex.I arg
    change baseMetric.inner (param z) (der (Complex.I * left)) (der (Complex.I * right)) =
      baseMetric.inner (param z) (der left) (der right)
    rw [hJ left, hJ right]
    calc
      _ = form.eval₂ (param z) (J (param z) (der left)) (J (param z) (J (param z) (der right))) :=
        hmetric (param z) _ _
      _ = form.eval₂ (param z) (der right) (J (param z) (der left)) := by
        have hJsq : J (param z) (J (param z) (der right)) = -(der right) :=
          J.apply_apply (param z) (der right)
        let tangentLeft : TangentSpace (modelWithCornersSelf ℝ E) (param z) := J (param z) (der left)
        let tangentRight : TangentSpace (modelWithCornersSelf ℝ E) (param z) := der right
        refine (congrArg (fun vec => form.eval₂ (param z) (J (param z) (der left)) vec) hJsq).trans ?_
        exact (SmoothBundleForm.eval₂_neg_right form (param z) tangentLeft tangentRight).trans
          ((congrArg Neg.neg (SmoothBundleForm.eval₂_swap form (param z) tangentLeft tangentRight)).trans
            (neg_neg _))
      _ = baseMetric.inner (param z) (der right) (der left) := (hmetric (param z) _ _).symm
      _ = _ := baseMetric.symm (param z) _ _
  have hflatIso : IsLocalRiemannianIsometry (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      (WithMetric.toWithMetric flat) := by
    refine ⟨WithMetric.contMDiff_toWithMetric, fun z => ?_, fun z a b => ?_⟩
    · rw [WithMetric.mfderiv_toWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, rfl⟩
    · rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
      rfl
  have hf := (hmap.2 domain param (hparam.mdifferentiable (by simp))).isHarmonicMapAt coord
  have hflatHarmonic := uniqueHarmonicAtOfLocalIsometry hflatIso
    (map := (map ∘ param) ∘ WithMetric.ofWithMetric) (point := coord)
    ((TauCeti.Manifold.isHarmonicMapAt_iff.mp hf).1.comp _ WithMetric.contMDiff_ofWithMetric.contMDiffAt)
    hf
  have hpullHarmonic := (WithMetric.isHarmonicMapAt_rescale_iff_of_finrank_eq_two
    Complex.finrank_real_complex flat hscale hpos).mpr hflatHarmonic
  rw [heq] at hpullHarmonic
  have hpullIso : IsLocalRiemannianIsometry (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E)
      (param ∘ WithMetric.ofWithMetric : WithMetric pulled → M) := by
    have hsmooth : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ E) ∞ param :=
      hparamReal.contMDiff.of_le le_top
    refine ⟨hsmooth.comp WithMetric.contMDiff_ofWithMetric, fun z => ?_, fun z a b => ?_⟩
    · rw [WithMetric.mfderiv_comp_ofWithMetric, WithMetric.mfderiv_ofWithMetric]
      exact hins z.ofWithMetric
    · rw [WithMetric.inner_def, WithMetric.mfderiv_comp_ofWithMetric]
      rfl
  have hresult := uniqueHarmonicAtOfLocalIsometry hpullIso
    (map := map) (point := WithMetric.toWithMetric pulled coord)
    (hmap.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contMDiffAt hpullHarmonic
  simpa only [Function.comp_apply, WithMetric.ofWithMetric_toWithMetric, hcoord] using hresult

def uniqueRestrictDiffeomorph {E M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (equiv : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M N ⊤)
    (V : TopologicalSpace.Opens N) :
    Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E)
      (TopologicalSpace.Opens.comap ⟨equiv, equiv.continuous⟩ V) V ⊤ := by
  exact equiv.subtype (fun _ => Iff.rfl)

set_option maxHeartbeats 800000 in
def uniqueTransportStructure {E M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] [ConnectedSpace M] [ConnectedSpace N]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ N]
    (equiv : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M N ⊤)
    (structureOnN : SmoothQuasiProjectiveStructure E N) : SmoothQuasiProjectiveStructure E M where
  X_alg := structureOnN.X_alg
  overComplex := structureOnN.overComplex
  integral := structureOnN.integral
  smooth := structureOnN.smooth
  quasiProjective := structureOnN.quasiProjective
  iota := equiv.toEquiv.trans structureOnN.iota
  isOpen_preimage U := (structureOnN.isOpen_preimage U).preimage equiv.continuous
  holomorphic_eval U sectionValue := by
    let V : TopologicalSpace.Opens N := ⟨_, structureOnN.isOpen_preimage U⟩
    let restriction := uniqueRestrictDiffeomorph equiv V
    have hdiff : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) restriction :=
      restriction.contMDiff.mdifferentiable (by simp)
    change MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ)
      ((fun y : V => (structureOnN.iota y.val).eval U y.property sectionValue) ∘ restriction)
    exact (structureOnN.holomorphic_eval U sectionValue).comp hdiff
  local_coordinates point := by
    obtain ⟨U, hU, V, hpoint, hV, functions, W, coordinate, hcoordinate⟩ :=
      structureOnN.local_coordinates (equiv point)
    let restriction := uniqueRestrictDiffeomorph equiv V
    exact ⟨U, hU, _, hpoint, fun y => hV (restriction y), functions, W,
      restriction.trans coordinate, fun y j => hcoordinate (restriction y) j⟩

theorem uniqueProperlyDiscontinuous {Y B H : Type*} [Group H] [TopologicalSpace Y]
    [TopologicalSpace B] [T2Space B] [MulAction H Y] {p : Y → B}
    (hp : IsQuotientCoveringMap p H) : ProperlyDiscontinuousSMul H Y := by
  classical
  letI := hp.toContinuousConstSMul
  have near (pair : Y × Y) : ∃ O : Set (Y × Y), IsOpen O ∧ pair ∈ O ∧
      Set.Finite {δ : H | ∃ y, (y, δ • y) ∈ O} := by
    rcases pair with ⟨first, second⟩
    by_cases heq : p second = p first
    · obtain ⟨δ, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp heq
      obtain ⟨U, hU, hsmall⟩ := hp.disjoint first
      obtain ⟨V, hVU, hV, hfirst⟩ := mem_nhds_iff.mp hU
      refine ⟨V ×ˢ ((δ • ·) '' V), hV.prod (isOpenMap_smul δ V hV),
        ⟨hfirst, ⟨first, hfirst, rfl⟩⟩, (Set.finite_singleton δ).subset ?_⟩
      rintro γ ⟨y, hy, z, hz, hzy⟩
      change δ • z = γ • y at hzy
      have hshift : (δ⁻¹ * γ) • y = z := by
        rw [mul_smul, ← hzy, inv_smul_smul]
      exact inv_mul_eq_one.mp (hsmall (δ⁻¹ * γ) ⟨z, ⟨y, hVU hy, hshift⟩, hVU hz⟩) |>.symm
    · obtain ⟨U, V, hU, hV, hsecond, hfirst, huv⟩ := t2_separation heq
      have hc := hp.toIsQuotientMap.continuous
      refine ⟨(p ⁻¹' V) ×ˢ (p ⁻¹' U), (hV.preimage hc).prod (hU.preimage hc),
        ⟨hfirst, hsecond⟩, Set.finite_empty.subset ?_⟩
      rintro γ ⟨y, hy, hgy⟩
      have hgy' : p (γ • y) ∈ U := hgy
      rw [hp.map_smul γ] at hgy'
      exact False.elim (Set.disjoint_left.mp huv hgy' hy)
  choose neighborhood hopen hmem hfinite using near
  constructor
  intro K L hK hL
  obtain ⟨indices, hcover⟩ := (hK.prod hL).elim_finite_subcover neighborhood hopen
    (fun pair _ => Set.mem_iUnion.mpr ⟨pair, hmem pair⟩)
  refine (indices.finite_toSet.biUnion fun pair _ => hfinite pair).subset ?_
  rintro γ ⟨_, ⟨y, hy, rfl⟩, hgy⟩
  obtain ⟨pair, hpair⟩ := Set.mem_iUnion.mp (hcover (show (y, γ • y) ∈ K ×ˢ L from ⟨hy, hgy⟩))
  obtain ⟨hi, hnear⟩ := Set.mem_iUnion.mp hpair
  exact Set.mem_iUnion₂.mpr ⟨pair, hi, ⟨y, hnear⟩⟩

def uniqueCurveCoverAction {B : Type*} [TopologicalSpace B] (point : B) :
    MulAction (FundamentalGroup B point) (UniversalCover point) where
  smul γ path := UniversalCover.mk path.proj (γ⁻¹.toPath.trans path.path)
  one_smul := by
    rintro ⟨endpoint, path⟩
    change UniversalCover.mk endpoint ((1 : FundamentalGroup B point)⁻¹.toPath.trans path) = _
    rw [inv_one, FundamentalGroup.one_def, Path.Homotopic.Quotient.refl_trans]
  mul_smul first second := by
    rintro ⟨endpoint, path⟩
    change UniversalCover.mk endpoint ((first * second)⁻¹.toPath.trans path) =
      UniversalCover.mk endpoint (first⁻¹.toPath.trans (second⁻¹.toPath.trans path))
    rw [mul_inv_rev, FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc]

theorem uniqueCurveIsQuotientCovering {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [PathConnectedSpace B] [SemilocallySimplyConnectedSpace B] (point : B) :
    letI := uniqueCurveCoverAction point
    IsQuotientCoveringMap (UniversalCover.proj (x₀ := point)) (FundamentalGroup B point) := by
  letI := uniqueCurveCoverAction point
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨UniversalCover.isCoveringMap point, ?_, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro endpoint
    exact ⟨UniversalCover.mk endpoint (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath point endpoint)), rfl⟩
  · intro γ
    obtain ⟨loop, hloop⟩ := Quotient.exists_rep (γ⁻¹.toPath : Path.Homotopic.Quotient point point)
    have heq : (fun w : UniversalCover point => γ • w) =
        fun w => UniversalCover.mk w.proj ((Path.Homotopic.Quotient.mk loop).trans w.path) := by
      funext w
      change UniversalCover.mk w.proj (γ⁻¹.toPath.trans w.path) = _
      exact congrArg (fun initial : Path.Homotopic.Quotient point point =>
        UniversalCover.mk w.proj (initial.trans w.path)) hloop.symm
    rw [heq]
    exact UniversalCover.continuous_prepend loop
  · rintro first second ⟨endpoint, path⟩ h
    change UniversalCover.mk endpoint (first⁻¹.toPath.trans path) =
      UniversalCover.mk endpoint (second⁻¹.toPath.trans path) at h
    have hpath := eq_of_heq ((UniversalCover.mk.injEq _ _ _ _).mp h).2
    have hcancel := congrArg (fun initial => initial.trans path.symm) hpath
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at hcancel
    exact inv_injective (CategoryTheory.End.ext hcancel)
  · rintro ⟨first, pathFirst⟩ ⟨second, pathSecond⟩
    refine ⟨fun h => ?_, ?_⟩
    · change first = second at h
      subst second
      refine ⟨(FundamentalGroup.fromPath (pathFirst.trans pathSecond.symm))⁻¹, ?_⟩
      change UniversalCover.mk first
        (((FundamentalGroup.fromPath (pathFirst.trans pathSecond.symm))⁻¹)⁻¹.toPath.trans pathSecond) = _
      simp only [inv_inv, FundamentalGroup.toPath, FundamentalGroup.toArrow,
        FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    · rintro ⟨γ, hγ⟩
      exact (congrArg UniversalCover.proj hγ).symm

def uniqueBaseAnalytification {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} (K : QPCompactification S) :
    M ≃ₜ S.X_alg.Analytification ℂ := by
  let iota : M ≃ S.X_alg.Analytification ℂ := S.iota
  let intoCompactification := (ociHomeo K).isEmbedding.comp
    (K.j.isOpenEmbedding_analytificationMap (K := ℂ)).isEmbedding
  have hemb : Topology.IsEmbedding (iota : M → S.X_alg.Analytification ℂ) :=
    intoCompactification.of_comp_iff.mp (oci_isEmbedding_inclusion K)
  exact iota.toHomeomorphOfIsInducing hemb.isInducing

def uniqueClosedCurveAnalytification {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} (K : QPCompactification S)
    (A : ClosedSubvariety S.X_alg) {C : Set M} (hC : S.iota ⁻¹' A.complexPoints = C) :
    {equiv : C ≃ₜ A.Z.Analytification ℂ // ∀ x : C, QPComplexPoint.map A.ι (equiv x) = S.iota x} := by
  let comparison := uniqueBaseAnalytification K
  let inclusion := comparison.symm ∘ A.ι.analytificationMap (K := ℂ)
  have hEmb : Topology.IsEmbedding inclusion := comparison.symm.isEmbedding.comp
    (A.ι.isClosedEmbedding_analytificationMap (K := ℂ)).isEmbedding
  have hRange : Set.range inclusion = C := by
    rw [← hC]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨p, ?_⟩
      change A.ι.analytificationMap p = comparison (inclusion p)
      exact (comparison.apply_symm_apply (A.ι.analytificationMap p)).symm
    · rintro ⟨p, hp⟩
      refine ⟨p, comparison.symm_apply_eq.mpr ?_⟩
      exact hp
  let identify := hEmb.toHomeomorph.trans (Homeomorph.setCongr hRange)
  refine ⟨identify.symm, fun x => ?_⟩
  have hx : inclusion (identify.symm x) = (x : M) :=
    congrArg Subtype.val (identify.apply_symm_apply x)
  change A.ι.analytificationMap (identify.symm x) = comparison x.val
  exact comparison.symm_apply_eq.mp hx

theorem uniqueIntegralOfConnectedAnalytification (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))]
    [Smooth (Z ↘ Spec (.of ℂ))] [ConnectedSpace (Z.Analytification ℂ)] : IsIntegral Z := by
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of ℂ))
  letI : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (Z ↘ Spec (.of ℂ))
  have hdense : DenseRange (Scheme.Analytification.toScheme (X := Z) (K := ℂ)) := by
    apply (dense_iff_closure_eq.mpr closure_closedPoints).mono
    intro z hz
    exact oci_exists_point z hz
  letI : PreconnectedSpace Z := hdense.preconnectedSpace Scheme.Analytification.continuous_toScheme
  letI : Nonempty Z := Nonempty.map Scheme.Analytification.toScheme (inferInstance : Nonempty (Z.Analytification ℂ))
  letI : ConnectedSpace Z := ⟨inferInstance⟩
  letI (z : Z) : IsRegularLocalRing (Z.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Z ↘ Spec (.of ℂ)) z
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk Z

structure UniqueCurveChartData {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} (K : QPCompactification S) (C : Set M) (x : C) where
  chart : OpenPartialHomeomorph C ℂ
  center_mem : x ∈ chart.source
  inverse_holomorphic : MDifferentiableOn (modelWithCornersSelf ℂ ℂ)
    (modelWithCornersSelf ℂ (Fin K.N → ℂ)) (K.ambientMap ∘ K.inclusion ∘ Subtype.val ∘ chart.symm)
    chart.target
  forward : Projectivization ℂ (Fin (K.N + 1) → ℂ) → ℂ
  forward_eq : ∀ y ∈ chart.source, forward (K.ambientMap (K.inclusion y.val)) = chart y
  forward_holomorphic : ∀ y ∈ chart.source, MDifferentiableAt
    (modelWithCornersSelf ℂ (Fin K.N → ℂ)) (modelWithCornersSelf ℂ ℂ) forward
    (K.ambientMap (K.inclusion y.val))
  regular_parameter : ∃ (U : K.Xbar_alg.Opens) (f : Γ(K.Xbar_alg, U)),
    ((ociEquiv K).symm (K.inclusion x.val)).toScheme ∈ U ∧
      HasFDerivAt (fun z => ociEv U f ((ociEquiv K).symm (K.inclusion (chart.symm z).val)))
        (1 : ℂ →L[ℂ] ℂ) (chart x)

def uniqueAxisChart {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} (K : QPCompactification S) (boundary : K.SNCBoundary)
    {k : ℕ} (I : Fin k → K.Xbar_alg.IdealSheafData) (hk : k + 1 = Module.finrank ℂ E)
    (hpos : 0 < k) (hsnc : K.IsSNCWithHypersurfaces boundary I)
    (x : K.openDivisor (⨆ i, I i)) : UniqueCurveChartData K (K.openDivisor (⨆ i, I i)) x := by
  classical
  let C := K.openDivisor (⨆ i, I i)
  let cuts := Fin.append (fun i => K.divisorAnalyticPoints (I i)) boundary.component
  let embed : C → K.analyticSpace := K.inclusion ∘ Subtype.val
  have hC (p : M) : p ∈ C ↔ ∀ i, K.inclusion p ∈ K.divisorAnalyticPoints (I i) := by
    change K.inclusion p ∈ K.divisorAnalyticPoints (⨆ i, I i) ↔ _
    simp only [oci_mem_divisorAnalyticPoints, oci_mem_support_iSup]
  let center := embed x
  let incident (i : Fin k) : {j // center ∈ cuts j} :=
    ⟨Fin.castAdd boundary.numComponents i, by simpa [cuts, center, embed] using (hC x).1 x.property i⟩
  let chosen := oci_exists_chart K boundary I hsnc ⟨0, hpos⟩ ((hC x).1 x.property _)
  let joint : K.SNCBoundaryChart cuts center := Classical.choice chosen
  let index : Fin k ↪ Fin joint.reference.dim :=
    ⟨fun i => joint.coordinate (incident i), fun i j eq =>
      Fin.castAdd_injective _ _ (congrArg Subtype.val (joint.coordinate.injective eq))⟩
  let unused : Set (Fin joint.reference.dim) := (Set.range index)ᶜ
  have hunused : Fintype.card unused = 1 := by
    have hc := Fintype.card_congr (Equiv.Set.sumCompl (Set.range index))
    simp only [Fintype.card_sum, Fintype.card_range index, Fintype.card_fin] at hc
    change k + Fintype.card unused = joint.reference.dim at hc
    have hd := oci_chart_dim K boundary.smooth joint
    omega
  let free := (Fintype.card_eq_one_iff.mp hunused).choose
  have hfree := (Fintype.card_eq_one_iff.mp hunused).choose_spec
  let line := (LinearIsometry.single ℂ (fun _ : Fin joint.reference.dim => ℂ) free.val).toContinuousLinearMap
  have hline (z : ℂ) : line z = Pi.single free.val z := rfl
  have hsection (z : ℂ) : line z free.val = z := by simp [hline]
  have hzero (z : ℂ) (i : Fin k) : line z (index i) = 0 := by
    have hne : index i ≠ free.val := fun he => free.property ⟨i, he⟩
    simp [hline, Pi.single_eq_of_ne hne]
  have haxis (vec : Fin joint.reference.dim → ℂ) (hvec : ∀ i, vec (index i) = 0) :
      line (vec free.val) = vec := by
    ext j
    by_cases hj : j ∈ Set.range index
    · obtain ⟨i, rfl⟩ := hj
      rw [hzero, hvec]
    · have hj' : j = free.val := congrArg Subtype.val (hfree ⟨j, hj⟩)
      rw [hj', hsection]
  let source : Set C := embed ⁻¹' joint.chart.source
  let param := joint.chart.symm ∘ line
  let domain := line ⁻¹' joint.chart.target
  let target := domain ∩ (param ⁻¹' Set.range K.inclusion)
  have hdomain : IsOpen domain := joint.chart.open_target.preimage line.continuous
  have hparam : ContinuousOn param domain := joint.chart.symm.continuousOn.comp
    line.continuous.continuousOn (fun _ hz => hz)
  have htarget : IsOpen target := hparam.isOpen_inter_preimage hdomain (oci_isOpen_range_inclusion K)
  have hEmbed : Topology.IsEmbedding embed := (oci_isEmbedding_inclusion K).comp Topology.IsEmbedding.subtypeVal
  let fwd : C → ℂ := fun p => joint.chart (embed p) free.val
  have hleft (p : C) (hp : p ∈ source) : line (fwd p) = joint.chart (embed p) := by
    apply haxis
    intro i
    apply (oci_component_iff K joint (incident i) hp).mp
    simpa [cuts, embed, incident] using (hC p).1 p.property i
  have hmem (z : ℂ) (hz : z ∈ target) : Function.invFun K.inclusion (param z) ∈ C := by
    apply (hC _).2
    intro i
    rw [Function.invFun_eq hz.2]
    have hcut := (oci_component_iff K joint (incident i) (joint.chart.map_target hz.1)).mpr
      (show joint.chart (param z) (index i) = 0 from by
        rw [show joint.chart (param z) = line z from joint.chart.right_inv hz.1, hzero])
    simpa [cuts, incident, param] using hcut
  let inv : ℂ → C := fun z => if hz : z ∈ target then ⟨_, hmem z hz⟩ else x
  have hinv (z : ℂ) (hz : z ∈ target) : embed (inv z) = param z := by
    simp only [inv, dif_pos hz, embed, Function.comp_apply]
    exact Function.invFun_eq hz.2
  let chart : OpenPartialHomeomorph C ℂ :=
    { toFun := fwd
      invFun := inv
      source := source
      target := target
      map_source' := fun p hp => by
        refine ⟨?_, ?_⟩
        · change line (fwd p) ∈ joint.chart.target
          rw [hleft p hp]
          exact joint.chart.map_source hp
        · change joint.chart.symm (line (fwd p)) ∈ Set.range K.inclusion
          rw [hleft p hp, joint.chart.left_inv hp]
          exact ⟨p.val, rfl⟩
      map_target' := fun z hz => by
        change embed (inv z) ∈ joint.chart.source
        rw [hinv z hz]
        exact joint.chart.map_target hz.1
      left_inv' := fun p hp => by
        apply hEmbed.injective
        have h : fwd p ∈ target := ⟨by simpa [domain, hleft p hp] using joint.chart.map_source hp,
          by simpa [param, hleft p hp, joint.chart.left_inv hp] using
            (show embed p ∈ Set.range K.inclusion from ⟨p.val, rfl⟩)⟩
        rw [hinv _ h]
        exact (congrArg joint.chart.symm (hleft p hp)).trans (joint.chart.left_inv hp)
      right_inv' := fun z hz => by
        change joint.chart (embed (inv z)) free.val = z
        rw [hinv z hz, show joint.chart (param z) = line z from joint.chart.right_inv hz.1, hsection]
      open_source := joint.chart.open_source.preimage hEmbed.continuous
      open_target := htarget
      continuousOn_toFun := (continuous_apply free.val).comp_continuousOn
        (joint.chart.continuousOn.comp hEmbed.continuous.continuousOn (fun _ hp => hp))
      continuousOn_invFun := hEmbed.continuousOn_iff.mpr
        ((hparam.mono Set.inter_subset_left).congr hinv) }
  refine ⟨chart, joint.center_mem, ?_, fun p => ociRetr K joint p free.val, ?_, ?_, ?_⟩
  · intro z hz
    have hderiv := (oci_chart_symm_mdifferentiableAt K joint hz.1).comp z
      line.differentiableAt.mdifferentiableAt
    refine hderiv.mdifferentiableWithinAt.congr (fun w hw => ?_) ?_
    · exact congrArg K.ambientMap (hinv w hw)
    · exact congrArg K.ambientMap (hinv z hz)
  · intro y hy
    exact congrFun (ociRetr_apply K joint hy) free.val
  · intro y hy
    let project : (Fin joint.reference.dim → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj free.val
    exact project.differentiableAt.mdifferentiableAt.comp _ (ociRetr_mdifferentiableAt K joint hy)
  · have hx := chart.map_source joint.center_mem
    have hcenter : param (chart x) = embed x := by
      rw [← hinv _ hx]
      exact congrArg embed (chart.left_inv joint.center_mem)
    have hparam := ociPar_param K joint hx.1
    obtain ⟨germ, _, hderiv⟩ := ociPar_surj K joint hx.1 (ContinuousLinearMap.proj free.val)
    obtain ⟨U, hU, f, hf⟩ := K.Xbar_alg.presheaf.exists_germ_eq germ
    have hsectionDeriv := hparam.diff U f hU
    rw [← hf, ociD_germ hparam hU f] at hderiv
    have hcomp := (hsectionDeriv.hasFDerivAt.congr_fderiv hderiv).comp (chart x) line.hasFDerivAt
    have hcompDeriv : (ContinuousLinearMap.proj free.val).comp line = (1 : ℂ →L[ℂ] ℂ) :=
      ContinuousLinearMap.ext hsection
    refine ⟨U, f, ?_, (hcomp.congr_fderiv hcompDeriv).congr_of_eventuallyEq ?_⟩
    · change ((ociEquiv K).symm (embed x)).toScheme ∈ U
      rw [← hcenter]
      exact hU
    · filter_upwards [chart.open_target.mem_nhds hx] with z hz
      exact congrArg (ociEv U f ∘ (ociEquiv K).symm) (hinv z hz)

def uniqueChartedCurve {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {K : QPCompactification S} {C : Set M}
    (data : ∀ x : C, UniqueCurveChartData K C x) : ChartedSpace ℂ C where
  atlas := Set.range (fun x => (data x).chart)
  chartAt x := (data x).chart
  mem_chart_source x := (data x).center_mem
  chart_mem_atlas x := Set.mem_range_self x

theorem uniqueManifoldCurve {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {K : QPCompactification S} {C : Set M}
    (data : ∀ x : C, UniqueCurveChartData K C x) :
    letI := uniqueChartedCurve data
    IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ C := by
  letI := uniqueChartedCurve data
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let transition := (data x).chart.symm.trans (data y).chart
  have hdiff : DifferentiableOn ℂ transition transition.source := by
    intro z hz
    have hz' : z ∈ (data x).chart.target ∧ (data x).chart.symm z ∈ (data y).chart.source :=
      hz
    have hsubset : transition.source ⊆ (data x).chart.target := fun _ hw => hw.1
    have hderiv := ((data y).forward_holomorphic _ hz'.2).comp_mdifferentiableWithinAt z
      (((data x).inverse_holomorphic z hz'.1).mono hsubset)
    refine hderiv.differentiableWithinAt.congr (fun w hw => ?_) ?_
    · exact ((data y).forward_eq _ hw.2).symm
    · exact ((data y).forward_eq _ hz'.2).symm
  change ContDiffOn ℂ ⊤ transition (transition.source ∩ Set.range (modelWithCornersSelf ℂ ℂ))
  exact (hdiff.contDiffOn transition.open_source).mono Set.inter_subset_left

theorem uniqueHolomorphicCurveInclusion {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {K : QPCompactification S} {C : Set M}
    (data : ∀ x : C, UniqueCurveChartData K C x) :
    letI := uniqueChartedCurve data
    MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E)
      (algebraicCurveInclusion C) := by
  letI := uniqueChartedCurve data
  letI := uniqueManifoldCurve data
  apply (K.interior_test_holomorphic (algebraicCurveInclusion C)).mpr
  intro x
  change MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (Fin K.N → ℂ))
    (K.ambientMap ∘ K.inclusion ∘ (Subtype.val : C → M)) x
  let chart := (data x).chart
  have hx := (data x).center_mem
  have hchart := chart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ ℂ) (n := ⊤) (chart_mem_atlas ℂ x))
    (chart.map_source hx)
  have hdiff := (data x).inverse_holomorphic (chart x) (chart.map_source hx)
  have hh := (hchart.mdifferentiableAt_comp_iff
      (g := K.ambientMap ∘ K.inclusion ∘ (Subtype.val : C → M)) (by simp)).1
    (hdiff.mdifferentiableAt (chart.open_target.mem_nhds (chart.map_source hx)))
  simpa only [chart.left_inv hx] using hh

theorem uniqueEvalEq {Z : Scheme.{0}} [Z.Over (Spec (.of ℂ))]
    (p : Z.Analytification ℂ) (U : Z.Opens) (f : Γ(Z, U)) (hp : p.toScheme ∈ U) :
    ociEv U f p = QPComplexPoint.eval p U hp f := by
  rw [ociEv_of_mem f hp, Scheme.Analytification.evalSection_apply]
  let center : (Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  let b := Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp
  have he : (Spec (.of ℂ)).Γevaluation center ≫ (Scheme.Spec.residueFieldIsoOfField center).hom =
      (Scheme.ΓSpecIso (.of ℂ)).hom := by
    simp [Scheme.Spec.residueFieldIsoOfField]
  symm
  change ((Z.evaluation U (p.hom center) hp ≫ p.hom.residueFieldMap center) ≫
    (Scheme.Spec.residueFieldIsoOfField center).hom) f = _
  rw [Scheme.evaluation_naturality p.hom center (show p.hom center ∈ U from hp), Category.assoc]
  have hmem : center ∈ p.hom ⁻¹ᵁ U := hp
  have htop : center ∈ (⊤ : (Spec (.of ℂ)).Opens) := trivial
  have hr : (Spec (.of ℂ)).evaluation (p.hom ⁻¹ᵁ U) center hmem =
      (Spec (.of ℂ)).presheaf.map (homOfLE b).op ≫ (Spec (.of ℂ)).Γevaluation center := by
    change (_ ≫ (Spec (.of ℂ)).residue center) =
      _ ≫ ((Spec (.of ℂ)).presheaf.germ ⊤ center htop ≫ (Spec (.of ℂ)).residue center)
    rw [← Category.assoc, (Spec (.of ℂ)).presheaf.germ_res (homOfLE b) center htop]
  rw [hr, Category.assoc, he]
  rfl

theorem uniqueCurveEvaluation {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {C : Set M} [ChartedSpace ℂ C]
    (A : ClosedSubvariety S.X_alg) (p : C ≃ₜ A.Z.Analytification ℂ)
    (hp : ∀ x : C, QPComplexPoint.map A.ι (p x) = S.iota x)
    (hi : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) (algebraicCurveInclusion C))
    (U : A.Z.Opens) (f : Γ(A.Z, U)) (x : C) (hx : (p x).toScheme ∈ U) :
    MDifferentiableAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
      (fun y => ociEv U f (p y)) x := by
  have hpoint (y : C) : A.ι (p y).toScheme = (S.iota y.val).point :=
    congrArg QPComplexPoint.point (hp y)
  obtain ⟨germ, hgerm⟩ := A.ι.stalkMap_surjective (p x).toScheme
    (A.Z.presheaf.germ U _ hx f)
  obtain ⟨O, hO, s, hs⟩ := S.X_alg.presheaf.exists_germ_eq germ
  rw [← hs, A.ι.germ_stalkMap_apply] at hgerm
  have hpre : (p x).toScheme ∈ A.ι ⁻¹ᵁ O := hO
  obtain ⟨W, hW, hsub, _, heq⟩ := ociEv_congr_of_germ_eq hpre hx (A.ι.app O s) f hgerm
  let V : TopologicalSpace.Opens M := ⟨_, S.isOpen_preimage O⟩
  have hxV : x.val ∈ V := by
    change (S.iota x.val).point ∈ O
    rwa [← hpoint]
  have hEval : MDifferentiableAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ)
      (fun y => ociEv O s (S.iota y)) x.val := by
    apply (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff
      (x := (⟨x.val, hxV⟩ : V))).mp
    have hfun : (fun y => ociEv O s (S.iota y)) ∘ (Subtype.val : V → M) =
        (fun y : V => (S.iota y.val).eval O y.property s) := by
      funext y
      exact uniqueEvalEq _ O s y.property
    rw [hfun]
    exact S.holomorphic_eval O s ⟨x.val, hxV⟩
  apply (hEval.comp x (hi x)).congr_of_eventuallyEq
  have hWV : IsOpen {y : C | (p y).toScheme ∈ W} :=
    W.isOpen.preimage (Scheme.Analytification.continuous_toScheme.comp p.continuous)
  filter_upwards [hWV.mem_nhds hW] with y hy
  have hO' : (A.ι.analytificationMap (p y)).toScheme ∈ O := hsub hy
  exact (heq (p y) hy).symm.trans ((ociEv_analytificationMap A.ι O s (p y) hO').symm.trans
    (congrArg (ociEv O s) (hp y)))

theorem uniqueCurveCoordinates {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    {S : SmoothQuasiProjectiveStructure E M} (K : QPCompactification S) {C : Set M}
    (data : ∀ x : C, UniqueCurveChartData K C x)
    (A : ClosedSubvariety S.X_alg) (p : C ≃ₜ A.Z.Analytification ℂ)
    (hp : ∀ x : C, QPComplexPoint.map A.ι (p x) = S.iota x) (x : C) :
    letI := uniqueChartedCurve data
    ∃ (U : A.Z.Opens) (_ : IsAffineOpen U) (V : TopologicalSpace.Opens C)
      (_ : x ∈ V) (hV : ∀ y : V, (p y.val).toScheme ∈ U)
      (f : Fin (Module.finrank ℂ ℂ) → Γ(A.Z, U))
      (W : TopologicalSpace.Opens (Fin (Module.finrank ℂ ℂ) → ℂ))
      (e : Diffeomorph (modelWithCornersSelf ℂ ℂ)
        (modelWithCornersSelf ℂ (Fin (Module.finrank ℂ ℂ) → ℂ)) V W ⊤),
        ∀ (y : V) (j : Fin (Module.finrank ℂ ℂ)),
          (e y).val j = QPComplexPoint.eval (p y.val) U (hV y) (f j) := by
  letI := uniqueChartedCurve data
  letI := uniqueManifoldCurve data
  let chart := (data x).chart
  have hx := (data x).center_mem
  have hzx := chart.map_source hx
  let inc : A.Z ⟶ K.Xbar_alg := A.ι ≫ K.j
  have hinc (y : C) : inc.analytificationMap (p y) = (ociEquiv K).symm (K.inclusion y.val) := by
    change QPComplexPoint.map inc (p y) = (ociEquiv K).symm (K.inclusion y.val)
    rw [show QPComplexPoint.map inc (p y) = QPComplexPoint.map K.j (QPComplexPoint.map A.ι (p y)) from
      Subtype.ext (Category.assoc _ _ _).symm, hp]
    exact (ociEquiv K).symm_apply_apply _ |>.symm
  obtain ⟨O, s, hxO, hderiv⟩ := (data x).regular_parameter
  have hxO' : (p x).toScheme ∈ inc ⁻¹ᵁ O := by
    change (inc.analytificationMap (p x)).toScheme ∈ O
    rwa [hinc]
  obtain ⟨U, hU, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset hxO'
  let f : Γ(A.Z, U) := A.Z.presheaf.map (homOfLE hsub).op (inc.app O s)
  let V₀ : Set C := {y | (p y).toScheme ∈ U}
  have hV₀ : IsOpen V₀ := U.isOpen.preimage (Scheme.Analytification.continuous_toScheme.comp p.continuous)
  let domain := chart.target ∩ chart.symm ⁻¹' V₀
  have hdomain : IsOpen domain := chart.symm.continuousOn.isOpen_inter_preimage chart.open_target hV₀
  have hzx' : chart x ∈ domain := ⟨hzx, by
    change (p (chart.symm (chart x))).toScheme ∈ U
    rwa [chart.left_inv hx]⟩
  let eval : C → ℂ := fun y => ociEv U f (p y)
  have heq (y : C) (hy : y ∈ V₀) : eval y = ociEv O s ((ociEquiv K).symm (K.inclusion y.val)) := by
    rw [← hinc y]
    exact (ociEv_res hsub (inc.app O s) hy).trans
      (ociEv_analytificationMap inc O s (p y) (hsub hy)).symm
  have hderiv' : HasFDerivAt (eval ∘ chart.symm) (1 : ℂ →L[ℂ] ℂ) (chart x) := by
    apply hderiv.congr_of_eventuallyEq
    filter_upwards [hdomain.mem_nhds hzx'] with z hz
    exact heq _ hz.2
  have hhol : DifferentiableOn ℂ (eval ∘ chart.symm) domain := by
    intro z hz
    have hd := uniqueCurveEvaluation A p hp (uniqueHolomorphicCurveInclusion data) U f _ hz.2
    have hchart := chart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ ℂ) (n := ⊤) (chart_mem_atlas ℂ x)) hz.1
    exact ((hd.comp z (hchart.mdifferentiableAt (by simp))).differentiableAt).differentiableWithinAt
  have hlocal₀ := TauCeti.isLocalDiffeomorphAt_of_fderiv_eq
    (n := ⊤) (hhol.contDiffOn hdomain) hdomain hzx' (by simp)
    (e := ContinuousLinearEquiv.refl ℂ ℂ) hderiv'.fderiv.symm
  have hchart := chart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℂ ℂ) (n := ⊤) (chart_mem_atlas ℂ x)) hzx
  have hlocal : IsLocalDiffeomorphAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ⊤ eval x := by
    simpa only [chart.left_inv hx] using hchart.comp_iff_right.mp hlocal₀
  letI : Unique (Fin (Module.finrank ℂ ℂ)) :=
    Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp (by simp))
  let line := (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin (Module.finrank ℂ ℂ) => ℂ)).symm
  let lineDiffeo : Diffeomorph (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin (Module.finrank ℂ ℂ) → ℂ)) ℂ
      (Fin (Module.finrank ℂ ℂ) → ℂ) ⊤ :=
    { line.toEquiv with
      contMDiff_toFun := line.contDiff.contMDiff
      contMDiff_invFun := line.symm.contDiff.contMDiff }
  have hl' : IsLocalDiffeomorphAt (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (Fin (Module.finrank ℂ ℂ) → ℂ)) ⊤ lineDiffeo (eval x) :=
    ⟨lineDiffeo.toPartialDiffeomorph, Set.mem_univ _, fun _ _ => rfl⟩
  have hl := IsLocalDiffeomorphAt.comp _ _ hlocal hl'
  obtain ⟨localChart, hmem, hlocalEq⟩ := hl
  let Φ := localChart.restrOpen V₀ hV₀
  let V : TopologicalSpace.Opens C := ⟨Φ.source, Φ.open_source⟩
  let W : TopologicalSpace.Opens (Fin (Module.finrank ℂ ℂ) → ℂ) := ⟨Φ.target, Φ.open_target⟩
  refine ⟨U, hU, V, ⟨hmem, hxU⟩, fun y => y.property.2, fun _ => f, W,
    Φ.toDiffeomorphSourceTarget, fun y j => ?_⟩
  change Φ y.val j = _
  rw [show Φ y.val = localChart y.val from rfl, ← hlocalEq y.property.1]
  exact uniqueEvalEq _ U f y.property.2

set_option maxHeartbeats 1200000 in
/-- A sufficiently large mapping-class representation admits at most one equivariant
pluriharmonic map to Teichmüller space of logarithmic energy growth. The base variety
is presented as the orbit quotient of its simply connected holomorphic cover. -/
theorem wp_pluriharmonic_eq_of_logarithmic_growth
    {g : ℕ} [hg : Fact (2 ≤ g)] {E X : Type} {G : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X]
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (x₀ : GrowthQuotient G X) (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* MappingClassGroup g)
    (hρ : MonoidHom.IsSufficientlyLarge (g := g) ρ) :
    letI := wpCompletion_isCATZeroSpace g
    letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
        (TeichmullerSpace g) := teichmullerIsManifold g hg.out
    letI := (instWPIsContMDiffRiemannianBundle g).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    let r := growthDeckRepresentation hp e ((mcgWPIsometryHom g).comp ρ)
    let ρbar := (mcgCompletionAction g).comp ρ
    let hs : HasSemisimpleLocalMonodromies hp e ρbar S := by
      intro f hf he a
      exact mcgCompletionAction_isSemisimple _
    ∀ (u v : MulActionHom (⇑r) X (TeichmullerSpace g)),
      IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑u) →
      IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑v) →
      (∀ w ∈ ({u, v} : Set (MulActionHom (⇑r) X (TeichmullerSpace g))),
        IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs
          (u := fun x => Completion.coe' (w x)) (by
            intro γ x
            change Completion.coe' (w (γ • x)) =
              (growthDeckRepresentation hp e ρbar) γ (Completion.coe' (w x))
            rw [show w (γ • x) = r γ (w x) from w.map_smul' γ x]
            exact (mcgCompletionAction_coe _ _).symm)) →
      u = v := by
  intro deck completionRep semisimple u v hu hv hgrowth
  letI := wpCompletion_isCATZeroSpace g
  letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
      (TeichmullerSpace g) := teichmullerIsManifold g hg.out
  letI := (instWPIsContMDiffRiemannianBundle g).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  by_cases hzero : Module.finrank ℂ E = 0
  · letI : Subsingleton E := Module.finrank_zero_iff.mp hzero
    letI : DiscreteTopology X := ChartedSpace.discreteTopology E X
    letI : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
    letI : Subsingleton G := ⟨fun γ δ =>
      IsCancelSMul.right_cancel γ δ e.val (Subsingleton.elim _ _)⟩
    letI : Subsingleton (FundamentalGroup (GrowthQuotient G X) x₀) :=
      (hp.fundamentalGroupEquiv e).injective.subsingleton
    obtain ⟨first, hfirst, second, hsecond, hin⟩ := hρ
    have hrange : ∀ member ∈ ρ.range, member = 1 := by
      rintro _ ⟨γ, rfl⟩
      rw [Subsingleton.elim γ 1, map_one]
    exact (hin.2.2.2.2 (congrArg mcgPMFFixedPoints
      ((hrange first hfirst).trans (hrange second hsecond).symm))).elim
  · by_cases hone : Module.finrank ℂ E = 1
    · obtain ⟨_, _, _, _, _, _, _, form, _, _, hform⟩ := S.exists_kahler_form
      have hproj : IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ⊤
          (growthProjection G X) := TauCeti.isLocalDiffeomorph_quotientMk
      obtain ⟨pulled, metric, hmetric⟩ := uniquePullbackInducedMetric form hform
        (hproj.mdifferentiable (by simp)) (fun point => (hproj.isInvertible_mfderiv (by simp) point).injective)
      letI : RiemannianBundle (fun point : X => TangentSpace (modelWithCornersSelf ℝ E) point) :=
        ⟨metric.toRiemannianMetric⟩
      letI := (Bundle.instIsContMDiffRiemannianBundle metric).of_le
        (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      exact wp_harmonic_eq_of_logarithmic_growth_curve hone hp S x₀ e ρ hρ pulled hmetric u v
        (uniqueCurveHarmonic hone pulled hmetric hu) (uniqueCurveHarmonic hone pulled hmetric hv) hgrowth
    · have hdim : 2 ≤ Module.finrank ℂ E := by omega
      obtain ⟨K, hK, ⟨boundary⟩⟩ := S.exists_smooth_snc_compactification
      apply MulActionHom.ext
      intro point
      obtain ⟨k, tuple, _, _, _, htransverse, hpoint, hfamily⟩ :=
        K.exists_open_completeIntersection_through boundary hdim (growthProjection G X point)
      have hsnc := htransverse.2.1
      let C := K.openDivisor (K.completeIntersectionIdeal (fun i => (tuple i).rep))
      have hC : C ∈ piOneSurjectiveCurves S := hfamily
      let c : C := ⟨growthProjection G X point, hpoint⟩
      letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC.2.1
      have hmodel : ∃ (_ : ChartedSpace ℂ C) (_ : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ C),
          ∃ (T : SmoothQuasiProjectiveStructure ℂ C) (j : T.X_alg ⟶ S.X_alg)
            (_ : Scheme.Hom.IsOver j (Spec (.of ℂ))),
            MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E)
              (algebraicCurveInclusion C) ∧
            ∀ x : C, (T.iota x).map j = S.iota (algebraicCurveInclusion C x) := by
        have halg := hC.2.2.1
        change ∃ A : ClosedSubvariety S.X_alg,
          S.iota ⁻¹' A.complexPoints = C ∧ A.IsSmooth ∧ A.HasDimension 1 at halg
        obtain ⟨A, hpoints, smooth, _⟩ := halg
        let comparison := uniqueClosedCurveAnalytification K A hpoints
        letI : IsQuasiProjective (S.X_alg ↘ Spec (.of ℂ)) := S.quasiProjective
        letI : Smooth (A.Z ↘ Spec (.of ℂ)) := smooth
        letI : IsQuasiProjective (A.Z ↘ Spec (.of ℂ)) :=
          IsQuasiProjective.comp_immersion A.ι (S.X_alg ↘ Spec (.of ℂ))
        letI : ConnectedSpace (A.Z.Analytification ℂ) := comparison.val.connectedSpace_iff.mp inferInstance
        letI : IsIntegral A.Z := uniqueIntegralOfConnectedAnalytification A.Z
        have hopen (U : A.Z.Opens) : IsOpen {y : C | (comparison.val y).toScheme ∈ U} :=
          U.isOpen.preimage (Scheme.Analytification.continuous_toScheme.comp comparison.val.continuous)
        let data : ∀ x : C, UniqueCurveChartData K C x :=
          fun x => uniqueAxisChart K boundary _ (by omega) (by omega) hsnc x
        letI : ChartedSpace ℂ C := uniqueChartedCurve data
        letI : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ C := uniqueManifoldCurve data
        have hregular : (∀ (U : A.Z.Opens) (f : Γ(A.Z, U)),
              let V : TopologicalSpace.Opens C := ⟨_, hopen U⟩
              MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
                (fun x : V => QPComplexPoint.eval (comparison.val x.val) U x.property f)) ∧
            (∀ x : C,
              ∃ (U : A.Z.Opens) (_ : IsAffineOpen U) (V : TopologicalSpace.Opens C)
                (_ : x ∈ V) (hV : ∀ y : V, (comparison.val y.val).toScheme ∈ U)
                (f : Fin (Module.finrank ℂ ℂ) → Γ(A.Z, U))
                (W : TopologicalSpace.Opens (Fin (Module.finrank ℂ ℂ) → ℂ))
                (e : Diffeomorph (modelWithCornersSelf ℂ ℂ)
                  (modelWithCornersSelf ℂ (Fin (Module.finrank ℂ ℂ) → ℂ)) V W ⊤),
                ∀ (y : V) (j : Fin (Module.finrank ℂ ℂ)),
                  (e y).val j = QPComplexPoint.eval (comparison.val y.val) U (hV y) (f j)) := by
          refine ⟨?_, uniqueCurveCoordinates K data A comparison.val comparison.property⟩
          intro U f
          dsimp only
          intro x
          have hd := uniqueCurveEvaluation A comparison.val comparison.property
            (uniqueHolomorphicCurveInclusion data) U f x.val x.property
          have hd' := (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (x := x)).2 hd
          have heq : (fun y : (⟨_, hopen U⟩ : TopologicalSpace.Opens C) =>
              QPComplexPoint.eval (comparison.val y.val) U y.property f) =
              (fun y => ociEv U f (comparison.val y)) ∘ Subtype.val := by
            ext y
            exact (uniqueEvalEq _ U f y.property).symm
          rw [heq]
          exact hd'
        obtain ⟨heval, hcoord⟩ := hregular
        let T : SmoothQuasiProjectiveStructure ℂ C :=
          { X_alg := A.Z
            overComplex := ClosedSubvariety.overComplex A
            smooth := smooth
            iota := comparison.val.toEquiv
            isOpen_preimage := hopen
            holomorphic_eval := heval
            local_coordinates := hcoord }
        exact ⟨uniqueChartedCurve data, uniqueManifoldCurve data, T, A.ι, ClosedSubvariety.ιOver A,
          uniqueHolomorphicCurveInclusion data, comparison.property⟩
      obtain ⟨charts, hmanifold, T, j, hj, hinclusion, hjpoints⟩ := hmodel
      letI : ChartedSpace ℂ C := charts
      letI : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ C := hmanifold
      letI : Scheme.Hom.IsOver j (Spec (.of ℂ)) := hj
      letI : LocallyPathConnectedSpace C := ChartedSpace.locallyPathConnectedSpace ℂ C
      letI : PathConnectedSpace C := PathConnectedSpace.of_locallyPathConnectedSpace
      letI : SemilocallySimplyConnectedSpace C := (modelWithCornersSelf ℂ ℂ).semilocallySimplyConnectedSpace C
      let W := UniversalCover c
      let H := FundamentalGroup C c
      let proj : W → C := UniversalCover.proj
      letI : MulAction H W := uniqueCurveCoverAction c
      have hcover : IsQuotientCoveringMap proj H := uniqueCurveIsQuotientCovering c
      letI : ContinuousConstSMul H W := hcover.toContinuousConstSMul
      letI : IsCancelSMul H W := hcover.isCancelSMul
      let localHomeo := hcover.isLocalHomeomorph
      letI : ChartedSpace ℂ W := localHomeo.chartedSpaceComap
      letI : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ W := localHomeo.isManifold_chartedSpaceComap
      letI : T2Space W := hcover.isCoveringMap.t2Space
      letI : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace ℂ W
      letI : ProperlyDiscontinuousSMul H W := uniqueProperlyDiscontinuous hcover
      have hproj : IsLocalDiffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ⊤ proj :=
        localHomeo.isLocalDiffeomorph_chartedSpaceComap
      letI : ContMDiffConstSMul (modelWithCornersSelf ℂ ℂ) ⊤ H W := ⟨fun δ => by
        apply ContMDiff.of_comp_isLocalDiffeomorph hproj (continuous_const_smul δ)
        exact hproj.contMDiff.congr (fun _ => (hcover.map_smul δ).symm)⟩
      let Q := GrowthQuotient H W
      letI : ConnectedSpace Q := curveGrowthQuotient_connected
      have hquot : IsQuotientCoveringMap (growthProjection H W) H := curveOrbitQuotientCover hcover
      have hquotHol : IsLocalDiffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) ⊤
          (growthProjection H W) := TauCeti.isLocalDiffeomorph_quotientMk
      let descent : Q ≃ₜ C := (curveOrbitDescend_isHomeomorph hcover).homeomorph _
      have hdesc (w : W) : descent (growthProjection H W w) = proj w := rfl
      let identify : Diffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) Q C ⊤ := by
        refine { descent.toEquiv with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
        · exact (hquotHol.contMDiff_comp_iff hquot.surjective le_rfl).1 hproj.contMDiff
        · exact (hproj.contMDiff_comp_iff hcover.surjective le_rfl).1
            (hquotHol.contMDiff.congr (fun w => descent.symm_apply_eq.mpr (hdesc w).symm))
      let Sy := uniqueTransportStructure identify T
      let base : C(Q, GrowthQuotient G X) := (algebraicCurveInclusion C).comp ⟨descent, descent.continuous⟩
      have hbase : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) base :=
        hinclusion.comp (identify.contMDiff.mdifferentiable (by simp))
      obtain ⟨lift, hlift⟩ := ladLift_exists hp (base.comp
        ⟨growthProjection H W, hquot.toIsQuotientMap.continuous⟩)
      have hcomm : growthProjection G X ∘ lift = base ∘ growthProjection H W := funext hlift
      obtain ⟨φ, hφ⟩ := uniqueLiftDeckHom hp hquot base lift hcomm
      let w₀ : W := (UniversalCover.basepointLift c).val
      have hφonto : Function.Surjective φ :=
        subvariety_surjective_of_fundamentalGroup hcover hp lift hcomm φ hφ w₀ (hC.2.2.2 (proj w₀))
      have hprojX : IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ⊤
          (growthProjection G X) := TauCeti.isLocalDiffeomorph_quotientMk
      have hliftHol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) lift := by
        apply ContMDiff.mdifferentiable (n := ⊤) _ (by simp)
        apply ContMDiff.of_comp_isLocalDiffeomorph hprojX lift.continuous
        rw [hcomm]
        exact hbase.contMDiff.comp hquotHol.contMDiff
      let y₀ := growthProjection H W w₀
      let ey : {w : W // growthProjection H W w = y₀} := ⟨w₀, rfl⟩
      let exEquiv := (MulEquiv.inv' G).trans (hp.fundamentalGroupEquiv e).symm
      let eyEquiv := (MulEquiv.inv' H).trans (hquot.fundamentalGroupEquiv ey).symm
      let ρy := (((ρ.comp exEquiv.toMonoidHom).comp φ).comp eyEquiv.symm.toMonoidHom)
      have hρy : ρy.IsSufficientlyLarge :=
        uniqueLargeCompSurjective _
          (uniqueLargeCompSurjective _ (uniqueLargeCompSurjective _ hρ _ exEquiv.surjective) _ hφonto)
          _ eyEquiv.symm.surjective
      have hrep (δ : H) : ρy (eyEquiv δ) = ρ (exEquiv (φ δ)) := by
        simp [ρy]
      let deckY := growthDeckRepresentation hquot ey ((mcgWPIsometryHom g).comp ρy)
      let restrictMap (w : MulActionHom (⇑deck) X (TeichmullerSpace g)) :
          MulActionHom (⇑deckY) W (TeichmullerSpace g) :=
        { toFun := w ∘ lift
          map_smul' := fun δ y => by
            change w (lift (δ • y)) = deckY δ (w (lift y))
            rw [hφ]
            exact (w.map_smul' (φ δ) (lift y)).trans
              (congrArg (fun γ => mcgWPIsometryHom g γ (w (lift y))) (hrep δ).symm) }
      let completionY := (mcgCompletionAction g).comp ρy
      have semisimpleY : HasSemisimpleLocalMonodromies hquot ey completionY Sy := by
        intro d hd he a
        exact mcgCompletionAction_isSemisimple _
      have hdisk (d : C(LocalMonodromyDisc 1, Q))
          (hd : IsHolomorphicPuncturedGrowthDisc (E := ℂ) d) (he : HasNoEssentialSingularity Sy d) :
          IsHolomorphicPuncturedGrowthDisc (E := E) (base.comp d) ∧
            HasNoEssentialSingularity S (base.comp d) := by
        let j' : Sy.X_alg ⟶ S.X_alg := j
        letI : @Scheme.Hom.IsOver Sy.X_alg S.X_alg j' (Spec (.of ℂ)) Sy.overComplex S.overComplex := hj
        exact uniqueGrowthSchemeMap Sy S K hK base hbase j' (fun x => hjpoints (identify x)) d hd he
      obtain ⟨_, _, _, _, _, _, _, form, _, _, hform⟩ := Sy.exists_kahler_form
      obtain ⟨pulled, metric, hmetric⟩ := uniquePullbackInducedMetric form hform
        (hquotHol.mdifferentiable (by simp))
        (fun w => (hquotHol.isInvertible_mfderiv (by simp) w).injective)
      letI : RiemannianBundle (fun w : W => TangentSpace (modelWithCornersSelf ℝ ℂ) w) :=
        ⟨metric.toRiemannianMetric⟩
      letI := (Bundle.instIsContMDiffRiemannianBundle metric).of_le
        (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      have hequal : restrictMap u = restrictMap v := by
        apply wp_harmonic_eq_of_logarithmic_growth_curve (Module.finrank_self ℂ) hquot Sy y₀ ey ρy hρy
          pulled hmetric
        · exact uniqueCurveHarmonic (Module.finrank_self ℂ) pulled hmetric (uniquePluriharmonicComp hu hliftHol)
        · exact uniqueCurveHarmonic (Module.finrank_self ℂ) pulled hmetric (uniquePluriharmonicComp hv hliftHol)
        · intro w hw
          have restrictGrowth (map : MulActionHom (⇑deck) X (TeichmullerSpace g))
              (hmem : map ∈ ({u, v} : Set _)) := hgrowth map hmem
          have transfer (map : MulActionHom (⇑deck) X (TeichmullerSpace g))
              (hmem : map ∈ ({u, v} : Set _))
              {hequiv : IsRhoEquivariant (growthDeckRepresentation hquot ey completionY)
                (fun w : W => Completion.coe' (restrictMap map w))} :
              IsRhoEquivariant.HasLogarithmicEnergyGrowth hquot ey completionY Sy semisimpleY hequiv := by
            exact uniqueGrowthRestrict hp hquot e ey completionRep completionY S Sy semisimple semisimpleY
              base lift hlift φ hφ (fun δ => congrArg (mcgCompletionAction g) (hrep δ)) hdisk
              (restrictGrowth map hmem)
          rcases Set.mem_insert_iff.mp hw with rfl | hw
          · exact transfer u (Set.mem_insert _ _)
          · obtain rfl := Set.mem_singleton_iff.mp hw
            exact transfer v (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hagree : u (lift w₀) = v (lift w₀) := congrArg (fun w => w w₀) hequal
      have hsame : growthProjection G X point = growthProjection G X (lift w₀) := by
        rw [hlift]
        exact (congrArg (algebraicCurveInclusion C) (UniversalCover.proj_basepointLift c)).symm
      obtain ⟨δ, hδ⟩ := hp.apply_eq_iff_mem_orbit.mp hsame
      rw [← hδ]
      calc
        u (δ • lift w₀) = deck δ (u (lift w₀)) := u.map_smul' δ _
        _ = deck δ (v (lift w₀)) := congrArg (deck δ) hagree
        _ = v (δ • lift w₀) := (v.map_smul' δ _).symm
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_unique_830d201b"
  let nodes := parse "AwmState"
  let stamps := parse "AwmBuild"
  -- The module's own constants, and the index of the module that holds them: imported, the
  -- module's; at the end of its own source (`inline`), none, as Lean has for whatever the
  -- file being elaborated declares.
  let _ := modName
  let ownIdx : Option ModuleIdx := Option.none
  let ownNames : Array Name := env.constants.map₂.toList.toArray.map (·.1)
  let moduleNames := env.header.moduleNames
  -- Everything a constant refers to, a theorem's proof included: the compiled module holds it.
  let refsOf : ConstantInfo → Array Name := fun ci =>
    let base := ci.type.getUsedConstants
    let more : Array Name :=
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else if let .thmInfo tv := ci then tv.value.getUsedConstants
      else if let .inductInfo iv := ci then iv.ctors.toArray ++ iv.all.toArray
      else if let .ctorInfo cv := ci then #[cv.induct]
      else if let .recInfo rv := ci then rv.all.toArray
        ++ (rv.rules.toArray.map (fun r => r.rhs.getUsedConstants.push r.ctor)).flatten
      else #[]
    base ++ more
  -- A theorem Lean made up for another declaration (an equation lemma, a matcher's, a
  -- `simp` auxiliary, a proof it abstracted out of a definition) is no declaration of the
  -- text: it is written wherever it is first needed, so which module holds it depends on
  -- what that module imports, and Lean lets several modules hold the same one (only while
  -- they state the same: one kept from a declaration's earlier body is refused beside the
  -- new one, see below and `STALE_AXIOMS_QUERY`). It has no
  -- place in the source and its name extends the declaration's; it stands for that
  -- declaration here.
  let baseOf : Name → Option Name := fun c => Id.run do
    for start in [c, privateToUserName c] do
      let mut p := start.getPrefix
      for _ in [0:64] do
        if p.isAnonymous then break
        if env.contains p then return Option.some p
        p := p.getPrefix
    return Option.none
  let isAux : Name → CommandElabM Bool := fun c => do
    if !((env.find? c).any (fun ci => ci matches .thmInfo _)) then return false
    if (← findDeclarationRanges? c).isSome then return false
    return (baseOf c).isSome
  -- An interface twin (`name.mcInterface`) is how `name` was read off its signature: a proof
  -- Lean abstracted out of that signature is written under the twin, and `name`'s type cites
  -- it, so a proof restating that type refers to it (2026-11-29, project 28). It is `name`'s.
  let written : Name → CommandElabM Name := fun c => do
    let mut r := c
    for _ in [0:8] do
      if let .str p "mcInterface" := r then
        r := p
        continue
      if !(← isAux r) then break
      r := (baseOf r).getD r
    return r
  let mut decls : Array (Name × ConstantInfo) := #[]
  -- Of `decls`, those Lean made up for a declaration and wrote no source for (a `match`'s
  -- auxiliary definition, a recursor): their names depend on what the environment already
  -- held, so two builds of one text on different imports may name them differently
  -- (2026-12-21, project 48: `….match_1_1` on every earlier node, `….match_1_3` on the
  -- nodes the text names). Reported apart; no fingerprint covers the list.
  let mut generated : NameSet := {}
  let mut openData : NameSet := {}
  let mut ownRefs : Array (Name × Array Name) := #[]
  let mut seen : NameSet := {}
  let mut used : Array (Name × Name) := #[]
  -- Of each own constant naming `sorryAx`: the declaration it stands for, whether the `sorry`
  -- is in that declaration's own type, and whether it is synthetic (`sorryAx _ true`, Lean's
  -- mark for a term it failed to elaborate). Only words the refusal; `sorried` is the verdict.
  let mut sorryParts : Array (Name × Bool × Bool) := #[]
  for (c, ci) in ownNames.filterMap (fun c => (env.find? c).map (fun ci => (c, ci))) do
    -- the module's stamp is the build's, not the text's
    if stamps.isPrefixOf c then continue
    -- nor are the twins the interface commands elaborate to read a type off
    if (`McInterface).isPrefixOf c then continue
    if let .str _ "mcInterface" := c then continue
    let mut owner := c
    if ← isAux c then
      -- A proof Lean took out of one of this module's declarations is part of it: what the
      -- proof refers to, the declaration does (2026-11-25, project 9: a definition used an
      -- earlier node's theorem only inside such a proof, and the node was not imported).
      owner ← written c
      if owner == c then continue
    else
      decls := decls.push (c, ci)
      if (← findDeclarationRanges? c).isNone && (baseOf c).isSome then
        generated := generated.insert c
      if let .axiomInfo _ := ci then
        if !(← liftTermElabM (Meta.isProp ci.type)) then
          openData := openData.insert c
    -- One Lean made up here for a declaration of another module (an equation lemma a proof
    -- here unfolded it by) states that declaration as it was when this module was built, and
    -- whatever imports this module reads it so. So what it refers to, this module rests on,
    -- the declaration itself above all, though no term of this module names either: a
    -- definitional unfolding leaves no trace in a proof (2026-12-18, project 48:
    -- `SymSurface.kappaM.eq_1`, kept from the definition's earlier body by a close that
    -- did not move when it was redrafted, and refused beside a module built on the new
    -- one). It is no declaration of this module, so nothing else here counts it.
    if owner == c || env.getModuleIdxFor? owner == ownIdx then
      ownRefs := ownRefs.push (owner, refsOf ci)
      if (refsOf ci).contains ``sorryAx then
        let val? : Option Expr :=
          if let .defnInfo dv := ci then Option.some dv.value
          else if let .opaqueInfo ov := ci then Option.some ov.value
          else if let .thmInfo tv := ci then Option.some tv.value
          else Option.none
        sorryParts := sorryParts.push (owner, owner == c && ci.type.hasSorry,
          ci.type.hasSyntheticSorry || val?.any (·.hasSyntheticSorry))
    for r0 in refsOf ci do
      let r ← written r0
      if seen.contains r then continue
      seen := seen.insert r
      if let Option.some j := env.getModuleIdxFor? r then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          used := used.push (moduleNames[j.toNat]!, r)
  -- A made-up theorem a term refers to counts by what it states, not by its name: Lean
  -- shares one abstracted proof among every declaration of a module that needs the same
  -- fact, under the name of whichever came first, so the name says what else the module
  -- holds (2026-11-25, project 3: a definition's term named a proof of the line above it in
  -- the draft and one of a helper the close added). Every term hashed below refers only to
  -- the constants listed here.
  let mut auxKeys : Std.HashMap Name UInt64 := {}
  let mut looked : NameSet := {}
  for (_, rs) in ownRefs ++ (used.filterMap fun (_, r) => (env.find? r).map ((r, refsOf ·))) do
    for r in rs do
      if looked.contains r then continue
      looked := looked.insert r
      if ← isAux r then
        if let Option.some ci := env.find? r then
          auxKeys := auxKeys.insert r (mixHash 13 (hash ci.type))
  let binfo : BinderInfo → UInt64 := fun bi =>
    if bi matches .default then 1 else if bi matches .implicit then 2
    else if bi matches .strictImplicit then 3 else 4
  let kids : Expr → List Expr := fun e =>
    if let .app f a := e then [f, a] else if let .lam _ t b _ := e then [t, b]
    else if let .forallE _ t b _ := e then [t, b]
    else if let .letE _ t v b _ := e then [t, v, b] else if let .mdata _ b := e then [b]
    else if let .proj _ _ b := e then [b] else []
  -- A binder Lean named itself (`[Fintype n]`) has a name made from where the text stood,
  -- another one in every text: only the name as written is the declaration's.
  let bname : Name → UInt64 := fun n => hash n.eraseMacroScopes
  let node : Expr → List UInt64 → UInt64 := fun x hs =>
    let sub := hs.foldl mixHash 31
    if let .bvar i := x then mixHash 1 (hash i)
    else if let .fvar f := x then mixHash 2 (hash f.name)
    else if let .mvar m := x then mixHash 3 (hash m.name)
    else if let .sort l := x then mixHash 4 (hash l)
    else if let .const n ls := x then mixHash 5 (mixHash ((auxKeys.get? n).getD (hash n)) (hash ls))
    else if x matches .app .. then mixHash 6 sub
    else if let .lam n _ _ bi := x then mixHash 7 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .forallE n _ _ bi := x then mixHash 8 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .letE n _ _ _ nd := x then mixHash 9 (mixHash (bname n) (mixHash (hash nd) sub))
    else if let .lit l := x then mixHash 10 (hash l)
    else if x matches .mdata .. then sub
    else if let .proj s i _ := x then mixHash 12 (mixHash (hash s) (mixHash (hash i) sub))
    else sub   -- unreachable: every constructor of `Expr` is above
  let _strictBEq : BEq Expr := ⟨Expr.equal⟩
  let strict : Expr → StateM (Std.HashMap Expr UInt64) (Option UInt64) := fun e => do
    let mut stack : List (Expr × Bool) := [(e, false)]
    for _ in [0:4000000] do
      if let (x, ready) :: rest := stack then
        stack := rest
        let memo ← get
        if memo.contains x then continue
        let ks := kids x
        if !ready && !ks.isEmpty then
          stack := (ks.map (·, false)) ++ ((x, true) :: stack)
        else
          let hs := ks.filterMap memo.get?
          if hs.length != ks.length then return Option.none
          modify (·.insert x (node x hs))
      else
        break
    if !stack.isEmpty then return Option.none
    return (← get).get? e
  let constHash : Name → ConstantInfo → StateM (Std.HashMap Expr UInt64) (Option UInt64) :=
    fun c ci => do
      let ty? ← strict ci.type
      if ty?.isNone then return Option.none
      let base := mixHash (hash c) (mixHash (ty?.getD 0) (hash ci.levelParams))
      let mut kindPart : UInt64 := 28           -- `.quotInfo`
      if let .defnInfo dv := ci then
        let v? ← strict dv.value
        if v?.isNone then return Option.none
        kindPart := mixHash 21 (mixHash (v?.getD 0) (hash (dv.safety == .safe, dv.safety == .unsafe)))
      else if let .opaqueInfo ov := ci then
        let v? ← strict ov.value
        if v?.isNone then return Option.none
        kindPart := mixHash 22 (mixHash (v?.getD 0) (hash ov.isUnsafe))
      -- proved or assumed: the same to whoever uses it
      else if ci matches .thmInfo _ then
        kindPart := 23
      else if let .axiomInfo av := ci then
        kindPart := if av.isUnsafe then 24 else 23
      else if let .inductInfo iv := ci then
        kindPart := mixHash 25 (mixHash (hash (iv.numParams, iv.numIndices,
            iv.isRec, iv.isUnsafe, iv.numNested)) (mixHash (hash iv.ctors) (hash iv.all)))
      else if let .ctorInfo cv := ci then
        kindPart := mixHash 26 (hash (cv.induct, cv.cidx, cv.numParams, cv.numFields))
      else if let .recInfo rv := ci then
        kindPart := mixHash 27 (hash (rv.numParams, rv.numIndices, rv.numMotives,
            rv.numMinors, rv.k))
      return Option.some (mixHash base kindPart)
  let show_ : Option UInt64 → Json := fun h? =>
    if let Option.some h := h? then Json.str (toString h) else Json.str ""
  let mut memo : Std.HashMap Expr UInt64 := {}
  let mut declares : Array (String × Json) := #[]
  let mut unknown : Array Json := #[]
  for (c, ci) in decls do
    let (h, memo') := (constHash c ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString c))
    declares := declares.push (toString c, show_ h)
  let mut uses : Array Json := #[]
  for (m, r, ci) in used.filterMap (fun (m, r) => (env.find? r).map (fun ci => (m, r, ci))) do
    let (h, memo') := (constHash r ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString r))
    uses := uses.push (Json.mkObj [("module", Json.str (toString m)),
      ("name", Json.str (toString r)), ("fingerprint", show_ h)])
  -- A declaration whose terms still name `sorryAx` (a `sorry` that was not built as its axiom)
  -- is no module: everything that imports it would rest on `sorry` without a word.
  let mut sorried : NameSet := {}
  for (c, rs) in ownRefs do
    if rs.contains ``sorryAx then sorried := sorried.insert c
  let mut sorryKinds : Std.HashMap Name (Bool × Bool) := {}
  for (c, inType, synth) in sorryParts do
    let was := (sorryKinds.get? c).getD (false, false)
    sorryKinds := sorryKinds.insert c (was.1 || inType, was.2 || synth)
  -- what rests on open data, here: its fingerprint moves with theirs
  let mut grew := !openData.isEmpty
  while grew do
    grew := false
    for (c, rs) in ownRefs do
      if !openData.contains c && rs.any openData.contains then
        openData := openData.insert c
        grew := true
  -- The library constants the module's declarations name in their statements and in their
  -- definitions' bodies (not in proofs, and not Lean's core): which of the plan's carriers a
  -- text uses, for carrier tracking (owner, 2026-12-15). Read by `read_library_refs`; no
  -- fingerprint covers it, so adding it moved no recorded verdict.
  let mut libRefs : NameSet := {}
  for (_, ci) in decls do
    let rs := ci.type.getUsedConstants ++ (
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else #[])
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !nodes.isPrefixOf mn && !stamps.isPrefixOf mn && !(`Init).isPrefixOf mn
            && !(`Std).isPrefixOf mn && !(`Lean).isPrefixOf mn then
          libRefs := libRefs.insert r
  -- The modules declaring what the module's own constants refer to, proofs included, that
  -- the prelude does not bring (it and what it imports, Lean's core with them) and that are
  -- no node's nor stamp: the library modules the text needs imported of its own (owner,
  -- 2026-12-22). Read by `read_library_modules`; no fingerprint covers it.
  let prelude := parse "AwmPrelude"
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:moduleNames.size] do
    index := index.insert moduleNames[i]! i
  let mut base : NameSet := {}
  let mut todo : Array Name := moduleNames.filter (prelude.isPrefixOf ·)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if base.contains m then continue
    base := base.insert m
    if let Option.some i := index.get? m then
      for imp in env.header.moduleData[i]!.imports do
        if !base.contains imp.module then todo := todo.push imp.module
  let mut libMods : NameSet := {}
  for (_, rs) in ownRefs do
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !base.contains mn && !nodes.isPrefixOf mn && !stamps.isPrefixOf mn then
          libMods := libMods.insert mn
  -- The axioms of other node modules the module's declarations rest on, as Lean collects
  -- them (`collectAxioms`, which for an imported constant reads what its module kept), and
  -- every axiom among the module's own constants. A module keeps the axioms its
  -- declarations reached when it was built, and was elaborated with them opaque: once one
  -- is a definition or a theorem in its owner's module, the module is built again (owner,
  -- 2026-12-27, project 59; `axiom_record`). Read by `read_axiom_record`; no fingerprint
  -- covers either list.
  let mut ownAxioms : NameSet := {}
  for c in ownNames do
    if stamps.isPrefixOf c then continue
    if let Option.some (.axiomInfo _) := env.find? c then
      ownAxioms := ownAxioms.insert c
  let mut reached : NameSet := {}
  for (c, _) in decls do
    for a in (← collectAxioms c) do
      if reached.contains a then continue
      if let Option.some j := env.getModuleIdxFor? a then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          reached := reached.insert a
  let reachedJson : Array Json := reached.toArray.filterMap fun a =>
    (env.getModuleIdxFor? a).map fun j => Json.mkObj [
      ("module", Json.str (toString moduleNames[j.toNat]!)), ("name", Json.str (toString a))]
  IO.println (Json.compress (Json.mkObj [("awm_module_facts", Json.num 1),
    ("axioms", Json.arr (ownAxioms.toArray.map (fun c => Json.str (toString c)))),
    ("reached_axioms", Json.arr reachedJson),
    ("declares", Json.mkObj declares.toList), ("uses", Json.arr uses),
    ("unknown", Json.arr unknown), ("open_data", Json.arr (openData.toArray.map (fun c => Json.str (toString c)))),
    ("sorried", Json.arr (sorried.toArray.map (fun c => Json.str (toString c)))),
    ("sorry_kinds", Json.mkObj (sorryKinds.toList.map (fun p => (toString p.1,
      Json.mkObj [("type", Json.bool p.2.1), ("synthetic", Json.bool p.2.2)])))),
    ("library_refs", Json.arr (libRefs.toArray.map (fun c => Json.str (toString c)))),
    ("library_modules", Json.arr (libMods.toArray.map (fun c => Json.str (toString c)))),
    ("generated", Json.arr (generated.toArray.map (fun c => Json.str (toString c))))]))
