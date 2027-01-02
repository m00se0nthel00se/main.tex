import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.Geometry.Complex.KobayashiIsometry
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.GroupTheory.SurfaceGroup.Basic
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.AlgebraicGeometry.WeilRestriction.ComplexToReal
import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Topology.MetricSpace.CATZero
import TauCeti.RingTheory.Nagata
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_postcomposition_c2ba9cc2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_7443efc657_d10edff4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_naturality_eaed255e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_d66fe329bb_15dc22d3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_c775244cea_1949ca86
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_teich_contractible_2fa7b5f4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_annulus_85516126
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_wp_isometry_69852887
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kahler_pluriharmonic_calculus_4f04a73a
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_crossings_9cd68959
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_algebraic_morphism_7905f9fc
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_hironaka_0c9bf31f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_lifting_65e297ed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_proper_discontinuous_10fb6c2d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wp_kahler_negative_f66606e1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_unique_830d201b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_existence_ea4f3428
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_biholomorphic_047197dd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_6c116ae380_dc61e84c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_855e7ba4a5_f1a713a4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_conjugate_structure_d1588015
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_maximality_3936f146
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_conjugate_qp_acb84f2b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_moduli_cover_qp_54ef8eb4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_maxproper_ac089da5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nremark_d6dc6eb3c7_884883a3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_hol_2d24244e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_borel_hyperbolic_f010b084
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_riemann_existence_439a6369
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_borel_d5bdcf9c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_algebraicmorphism_951ee9b0
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_hr_0369ab77 : String := "21450214703f4dddb6982774fec2dd90"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson

open scoped Manifold ContDiff

/-- The restricted action supplies the freeness instance for the orbit manifold. -/
theorem hrSourceRestrictedFree {g : ℕ} {X : Type} [TopologicalSpace X]
    [MulAction (MappingClassGroup g) X] [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] : IsCancelSMul H X := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun a x ha => ?_
  let b : MulAction.stabilizer H x := ⟨a, ha⟩
  letI : Finite (MulAction.stabilizer H x) := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  obtain ⟨n, hn, hb⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite b)
  have hp : a ^ n = 1 := congrArg Subtype.val hb
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right a) (by simpa using hp)

theorem hrRigGrowIsoBefore {Z : Type} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A B : Z ≃ᵢ Z} (s : DiskSection 1 A) (t : DiskSection 1 B) (i : Z ≃ᵢ Z)
    (h : A = i * B * i⁻¹) (he : ∀ w, s.toFun w = i (t.toFun w))
    (ht : t.HasLogarithmicEnergyGrowth) : s.HasLogarithmicEnergyGrowth := by
  have eq : s.ambient = i ∘ t.ambient := by
    funext w
    unfold DiskSection.ambient
    simp only [Function.comp_apply]
    split <;> exact he _
  obtain ⟨h₁, C, hc⟩ := (DiskSection.hasLogarithmicEnergyGrowth_iff t).mp ht
  obtain ⟨h₂, heq⟩ := pbn_energy_transform h₁ i 0 (U' := diskHalfCylinder 1) (by simp)
  simp only [add_zero] at h₂ heq
  have ce := circleEnergy_eq_of_translationLength_eq A B (h ▸ Metric.translationLength_conj i B)
  apply (DiskSection.hasLogarithmicEnergyGrowth_iff s).mpr
  rw [ce, eq]
  refine ⟨h₂, C, fun r R hr hrr hR => ?_⟩
  have he₂ : ksEnergy 𝓘(ℝ, ℂ) h₂ (diskAnnulusRect r R) = ksEnergy 𝓘(ℝ, ℂ) h₁ (diskAnnulusRect r R) :=
    heq (diskAnnulusRect r R) (diskAnnulusRect r R) rfl (pbn_rect_half (shellAux_f_log_pos (hr.trans hrr) hR).le)
  rw [he₂]
  exact hc r R hr hrr hR

section HrRig
open UniformSpace Bundle
open scoped TauCeti.ComplexManifold
attribute [local instance] hrTeichComplex hrTeichMetricOne hrTeichCompletionCAT hrTeichSimplyConnected
  hrTeichProper hrTeichContinuous hrTeichFree hrTeichLocallyCompact hrTeichComplexAction
  hrTeichQuotientComplex IsometryEquiv.instMulAction
set_option maxHeartbeats 1800000

variable {g : ℕ} [hg : Fact (2 ≤ g)] (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [H.FiniteIndex]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)

abbrev hrRigGrowth (f : X → TeichmullerSpace g) : Prop :=
  ∃ h : IsRhoEquivariant
      (growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x))
      (fun y => Completion.coe' (f y)),
    IsRhoEquivariant.HasLogarithmicEnergyGrowth
      (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) S (hrSemisimpleMonodromy H x S) h

theorem hrRigDeck (a : H) :
    growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x) a =
    mcgCompletionAction g a.val := by
  exact congrArg (mcgCompletionAction g) (hrDescentAux_based_deck H x a)

theorem hrRigUnique {u v : X → TeichmullerSpace g}
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hv : ∀ (a : H) y, v (a • y) = a • v y)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (pv : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) v)
    (gu : hrRigGrowth H S x u) (gv : hrRigGrowth H S x v) : u = v := by
  let r := growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩
    ((mcgWPIsometryHom g).comp (hrBasedRepresentation H x))
  have hr (a : H) : r a = mcgWPIsometryHom g a.val :=
    congrArg (mcgWPIsometryHom g) (hrDescentAux_based_deck H x a)
  let U : MulActionHom (⇑r) X (TeichmullerSpace g) := ⟨u, fun a y => by rw [hr]; exact hu a y⟩
  let V : MulActionHom (⇑r) X (TeichmullerSpace g) := ⟨v, fun a y => by rw [hr]; exact hv a y⟩
  have eq : U = V := by
    refine wp_pluriharmonic_eq_of_logarithmic_growth (hrSourceCovering H) S _ ⟨x, rfl⟩
      (hrBasedRepresentation H x) (hrBasedRepresentation_isSufficientlyLarge H x) U V pu pv ?_
    intro w hw
    rcases (Set.mem_insert_iff.mp hw) with h|h
    · subst w; exact gu.choose_spec
    · have h' := Set.mem_singleton_iff.mp h
      subst w; exact gv.choose_spec
  exact congrArg (fun f : MulActionHom (⇑r) X (TeichmullerSpace g) => (f : X → TeichmullerSpace g)) eq

theorem hrRigMax (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x)))) :
    C.IsMaximal (hrBasedRepresentation H x) := by
  intro b δ he
  let e := ((hrSourceCovering H).fundamentalGroupEquiv ⟨x, rfl⟩).trans (MulEquiv.inv' H).symm
  apply h b δ
  apply e.injective
  rw [map_one]
  exact Subtype.ext he

theorem hrRigDescentHol {A B D F : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace E A] [ChartedSpace E B] [ChartedSpace F D]
    {p : A → B} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p)
    (hs : Function.Surjective p) {f : B → D}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) (f ∘ p)) : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f := by
  intro y
  obtain ⟨s, ds, eq⟩ := maxproper_local_section hp hs y
  apply ((hf (s y)).comp y ds).congr_of_eventuallyEq
  filter_upwards [eq] with t ht using congrArg f ht.symm

theorem hrRigLiftBihol (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u)
    (e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (GrowthQuotient H X) (hrTeichQuotient H) ⊤)
    (he : ∀ y, e (growthProjection H X y) = hrTeichProjection H (u y)) :
    ∃ d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤, ⇑d = u := by
  have hi : Function.Injective u := by
    intro y z h
    have eq : growthProjection H X y = growthProjection H X z := e.injective ((he y).trans ((congrArg (hrTeichProjection H) h).trans (he z).symm))
    obtain ⟨a, ha⟩ := (hrSourceCovering H).apply_eq_iff_mem_orbit.mp eq
    have h1 : a = 1 := protoAux_smul_cancel (hrTeichCovering H)
      ((hu a z).symm.trans ((congrArg u ha).trans (h.trans (one_smul H (u z)).symm)))
    subst a
    exact ha.symm.trans (one_smul H z)
  have hs : Function.Surjective u := by
    intro t
    obtain ⟨y, hy⟩ := e.surjective (hrTeichProjection H t)
    obtain ⟨z, rfl⟩ := (hrSourceCovering H).toIsQuotientMap.surjective y
    obtain ⟨a, ha⟩ := (hrTeichCovering H).apply_eq_iff_mem_orbit.mp (hy.symm.trans (he z))
    exact ⟨a • z, (hu a z).trans ha⟩
  let d := Equiv.ofBijective u ⟨hi, hs⟩
  refine ⟨⟨d, hd.contMDiff, ?_⟩, rfl⟩
  apply MDifferentiable.contMDiff
  intro t
  obtain ⟨y, rfl⟩ := d.surjective t
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection H X) := TauCeti.isLocalDiffeomorph_quotientMk
  let q := hrTeichProjection H
  let v := e.symm ∘ q
  have dv : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) v :=
    (e.symm.contMDiff.mdifferentiable (by simp)).comp ((hrTeichProjection_localBiholomorphism H).mdifferentiable (by simp))
  obtain ⟨s, ds, heq⟩ := maxproper_local_section hp (hrSourceCovering H).toIsQuotientMap.surjective (v (d y))
  have hq : ∀ᶠ t in 𝓝 (d y), q (u (s (v t))) = q t := by
    filter_upwards [(dv (d y)).continuousAt.eventually heq] with t ht
    exact (he _).symm.trans ((congrArg e ht).trans (e.apply_symm_apply (q t)))
  obtain ⟨a, ha⟩ := (hrTeichCovering H).apply_eq_iff_mem_orbit.mp hq.self_of_nhds.symm
  let f := fun t => a • s (v t)
  have df : MDifferentiableAt 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) f (d y) :=
    ((contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ⊤) a).mdifferentiable (by simp) _).comp _
      (ds.comp _ (dv _))
  have he0 : u (f (d y)) = d y := (hu _ _).trans ha
  obtain ⟨p, hy, hpe⟩ := hrTeichProjection_localBiholomorphism H (d y)
  apply df.congr_of_eventuallyEq
  have hn := p.open_source.mem_nhds hy
  filter_upwards [hn, ((hd _).comp _ df).continuousAt (he0.symm ▸ hn : p.source ∈ 𝓝 (u (f (d y)))), hq] with t ht ht' htq
  apply d.symm_apply_eq.mpr
  apply p.toPartialEquiv.injOn ht ht'
  exact (hpe ht).symm.trans ((htq.symm.trans (((hrTeichCovering H).map_smul a).symm.trans
    (congrArg q (hu _ _).symm))).trans (hpe ht'))

open AlgebraicGeometry CategoryTheory in
theorem hrRigDisk {F Y D W : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y] [ConnectedSpace Y]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [TopologicalSpace W] [ChartedSpace D W] [IsManifold 𝓘(ℂ, D) ⊤ W] [ConnectedSpace W]
    (P : SmoothQuasiProjectiveStructure F Y) (T : SmoothQuasiProjectiveStructure D W)
    (ht : IsBorelHyperbolic T) (m : GrowthQuotient H X → W)
    (ha : IsAlgebraicMap (.ofQuasiProjective S) (.ofQuasiProjective T) m)
    (hi : IsIso ha.schemeLift.hom)
    (k : Y → GrowthQuotient H X) (hk : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, D) (m ∘ k))
    (f : LocalMonodromyDisc 1 → Y) (hf : HasNoEssentialSingularity P f) :
    HasNoEssentialSingularity S (k ∘ f) := by
  obtain ⟨A, -, a, h₁, h₂⟩ := hf
  obtain ⟨B, hB, -⟩ := S.exists_smooth_snc_compactification
  obtain ⟨l, hl, he⟩ := ht.isAlgebraicMap P hk
  let j : S.X_alg ⟶ T.X_alg := ha.schemeLift.hom
  letI : IsIso j := hi
  letI : j.IsOver (Spec (.of ℂ)) := ha.schemeLift.isOver
  letI : (inv j).IsOver (Spec (.of ℂ)) := diskLift_over_of_fac (inv j) j (𝟙 _) (IsIso.inv_hom_id _)
  let b : puncturedUnitDiskOpen → QPComplexPoint P.X_alg := P.iota ∘ f
  have hb : ∀ t : puncturedUnitDiskOpen, (b t).map A.j = A.kappa.symm (a (puncturedUnitDiskPoint t)) := by
    intro t
    rw [show a (puncturedUnitDiskPoint t) = A.inclusion (f t) from h₂ t]
    exact (A.kappa.symm_apply_apply _).symm
  obtain ⟨c, hc, hc'⟩ := diskLift_extend_open_morphism A B A.j (l ≫ inv j ≫ B.j) a h₁ b hb
  refine ⟨B, hB, c, hc, fun t => (hc' t).trans ?_⟩
  apply congrArg B.kappa
  apply Subtype.ext
  have hpt : (S.iota (k (f t))).val ≫ j = (T.iota (m (k (f t)))).val :=
    congrArg Subtype.val (ha.schemeLift_spec _)
  change (P.iota (f t)).val ≫ l ≫ inv j ≫ B.j = (S.iota (k (f t))).val ≫ B.j
  rw [← Category.assoc, he, Function.comp_apply, ← hpt, Category.assoc, IsIso.hom_inv_id_assoc]

theorem hrRigLocalIsom (a : MappingClassGroup g) :
    IsLocalRiemannianIsometry (teichmullerRealModel g) (teichmullerRealModel g)
      (fun t : TeichmullerSpace g => a • t) := by
  constructor
  · exact (wp_smul_contMDiff a).of_le le_top
  · let d : Diffeomorph (teichmullerRealModel g) (teichmullerRealModel g)
        (TeichmullerSpace g) (TeichmullerSpace g) ⊤ :=
      ⟨MulAction.toPerm a, wp_smul_contMDiff a, wp_smul_contMDiff a⁻¹⟩
    intro y
    exact d.isInvertible_mfderiv (by simp)
  · exact wp_smul_preserves_metric a

theorem hrRigNorm {Γ : Type} [Group Γ] (A : Subgroup Γ) [IsMulTorsionFree A]
    (K : Subgroup Γ) (hle : K ≤ A) : IsMulTorsionFree K := by
  constructor
  intro n hn a b hab he
  let i := Subgroup.inclusion hle
  apply Subgroup.inclusion_injective hle
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map i)
    (by rw [← map_pow, ← map_pow, he])

theorem hrRigChosen (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (gu : hrRigGrowth H S x u) :
    ∃ d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤, ⇑d = u := by
  let w := hrPluriharmonicDescent H S x
  have hw : w.lift = u := hrRigUnique H S x w.equivariant hu w.lift_pluriharmonic pu
    ⟨w.completion_equivariant, w.logarithmic_growth⟩ gu
  have comm : ⇑w.map ∘ growthProjection H X = hrTeichProjection H ∘ u := hw ▸ w.commutes
  have hm : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (⇑w.map) := by
    refine hrRigDescentHol (p := growthProjection H X) TauCeti.isLocalDiffeomorph_quotientMk
      Quotient.mk_surjective ?_
    rw [comm]
    exact ((hrTeichProjection_localBiholomorphism H).mdifferentiable (by simp)).comp hd
  obtain ⟨e, he⟩ := hrPluriharmonicDescent_exists_biholomorphism H S x C (hrRigMax H S x C h) dim hm
  exact hrRigLiftBihol H u hu hd e (fun y => (congrFun he _).trans (congrFun comm y))

theorem hrRigPluriComp {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    {u : X → TeichmullerSpace g}
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    {f : Y → X} (hf : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) f) :
    IsKahlerPluriharmonicMap (E := F) (F := TeichmullerComplexModel g) (u ∘ f) := by
  refine ⟨pu.1.comp (hf.contMDiff.restrictScalars ℝ), ?_⟩
  exact fun V φ hφ => pu.2 V (f ∘ φ) (hf.comp hφ)

theorem hrRigCompletionEquiv {u : X → TeichmullerSpace g}
    (hu : ∀ (a : H) y, u (a • y) = a • u y) :
    IsRhoEquivariant (growthDeckRepresentation (hrSourceCovering H) ⟨x, rfl⟩ (hrCompletionRepresentation H x))
      (fun y => Completion.coe' (u y)) := by
  intro a y
  simp only [hu, hrRigDeck, mcgCompletionAction_coe, Subgroup.smul_def]

local instance hrRigContract : ContractibleSpace (TeichmullerSpace g) :=
  (teichmuller_contractible g hg.out).some.contractibleSpace

theorem hrRigTranslate (K : Subgroup (MappingClassGroup g)) [IsMulTorsionFree K] [K.FiniteIndex]
    (P : SmoothQuasiProjectiveStructure (TeichmullerComplexModel g) (GrowthQuotient K (TeichmullerSpace g)))
    (z : TeichmullerSpace g) (a : MappingClassGroup g)
    (l : TeichmullerSpace g → X) (dl : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) l)
    (ha : ∀ b : K, a * b.val * a⁻¹ ∈ H)
    (hl : ∀ (b : K) t, l (b • t) = (⟨a * b.val * a⁻¹, ha b⟩ : H) • l t)
    {u : X → TeichmullerSpace g} (hu : ∀ (b : H) y, u (b • y) = b • u y)
    (gu : hrRigGrowth H S x u)
    (hdisk : ∀ (k : GrowthQuotient K (TeichmullerSpace g) → GrowthQuotient H X),
      MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) k →
      ∀ f : LocalMonodromyDisc 1 → GrowthQuotient K (TeichmullerSpace g),
        HasNoEssentialSingularity P f → HasNoEssentialSingularity S (k ∘ f)) :
    let v := fun t => a⁻¹ • u (l t)
    (∀ (b : K) y, v (b • y) = b • v y) ∧ hrRigGrowth K P z v := by
  let v := fun t => a⁻¹ • u (l t)
  let i (b : K) : H := ⟨a * b.val * a⁻¹, ha b⟩
  have hv (b : K) (t : TeichmullerSpace g) : v (b • t) = b • v t := by
    dsimp [v]
    rw [hl, hu]
    simp [Subgroup.smul_def, mul_smul]
  refine ⟨hv, hrRigCompletionEquiv K z hv, ?_⟩
  intro f hf hf' F
  let k : GrowthQuotient K (TeichmullerSpace g) → GrowthQuotient H X :=
    Quotient.map l (by
      rintro _ t ⟨b, rfl⟩
      exact ⟨i b, (hl b t).symm⟩)
  have dk : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) k := by
    refine hrRigDescentHol (hrTeichProjection_localBiholomorphism K) Quotient.mk_surjective ?_
    have dp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection H X) := TauCeti.isLocalDiffeomorph_quotientMk
    exact (dp.mdifferentiable (by simp)).comp dl
  let f' : C(LocalMonodromyDisc 1, GrowthQuotient H X) := ⟨k ∘ f, dk.continuous.comp f.continuous⟩
  let L : PuncturedDiskLift f' :=
    ⟨⟨l ∘ F.toContinuousMap, dl.continuous.comp F.toContinuousMap.continuous⟩,
     funext fun w => congrArg k (congrFun F.projects w)⟩
  letI := growthPuncturedDiscCharts
  have df : IsHolomorphicPuncturedGrowthDisc (E := E) f' := dk.comp hf
  have hlift := gu.choose_spec f' df (hdisk k dk f hf') L
  let b := localMonodromy (hrTeichCovering K) zero_lt_one f F.baseLift
  have hmon : localMonodromy (hrSourceCovering H) zero_lt_one f' L.baseLift = i b := by
    apply (localMonodromy_eq_iff_shift _ _ f' L.baseLift L.toContinuousMap L.projects rfl _).mpr
    intro w
    change l (F.toContinuousMap (localMonodromyShift w)) = i b • l (F.toContinuousMap w)
    have hshift := (localMonodromy_eq_iff_shift (hrTeichCovering K) zero_lt_one f F.baseLift
      F.toContinuousMap F.projects rfl b).mp rfl
    rw [hshift]
    exact hl b _
  refine hrRigGrowIsoBefore _ _ (mcgCompletionAction g a⁻¹) ?_ ?_ hlift
  · rw [hrRigDeck, hrRigDeck, hmon]
    change mcgCompletionAction g b.val = mcgCompletionAction g a⁻¹ *
      mcgCompletionAction g (a * b.val * a⁻¹) * (mcgCompletionAction g a⁻¹)⁻¹
    simp [map_mul, mul_assoc]
  · intro w
    exact (mcgCompletionAction_coe _ _).symm

theorem hrRigExtend (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (hrPluriharmonicDescent H S x).lift)
    (a : MappingClassGroup g) (A : X → X) (dA : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) A)
    (K : Subgroup (MappingClassGroup g)) [IsMulTorsionFree K] [K.FiniteIndex]
    (hle : K ≤ H) (ha : ∀ b : K, a * b.val * a⁻¹ ∈ H)
    (hA : ∀ (b : K) y, A ((Subgroup.inclusion hle b) • y) = (⟨a * b.val * a⁻¹, ha b⟩ : H) • A y) :
    let u := (hrPluriharmonicDescent H S x).lift
    ∀ y, u (A y) = a • u y := by
  let w := hrPluriharmonicDescent H S x
  have gu : hrRigGrowth H S x w.lift := ⟨w.completion_equivariant, w.logarithmic_growth⟩
  obtain ⟨d, he⟩ := hrRigChosen H S x C h dim w.lift w.equivariant hd w.lift_pluriharmonic gu
  have hm : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (⇑w.map) := by
    refine hrRigDescentHol (p := growthProjection H X) TauCeti.isLocalDiffeomorph_quotientMk
      Quotient.mk_surjective ?_
    rw [w.commutes]
    exact ((hrTeichProjection_localBiholomorphism H).mdifferentiable (by simp)).comp hd
  obtain ⟨halg, hiso⟩ := hrPluriharmonicDescent_isAlgebraicIso H S x C (hrRigMax H S x C h) dim hm
  let P := moduliQuasiProjectiveStructure K
  have hdisk (k : GrowthQuotient K (TeichmullerSpace g) → GrowthQuotient H X)
      (hk : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, E) k)
      (f : LocalMonodromyDisc 1 → GrowthQuotient K (TeichmullerSpace g))
      (hf : HasNoEssentialSingularity P f) : HasNoEssentialSingularity S (k ∘ f) :=
    hrRigDisk H S P (moduliQuasiProjectiveStructure H) (moduliCover_isBorelHyperbolic H)
      w.map halg hiso k (hm.comp hk) f hf
  have hs (b : K) (t : TeichmullerSpace g) : d.symm (b • t) = Subgroup.inclusion hle b • d.symm t := by
    apply d.injective
    change d (d.symm (b • t)) = d _
    rw [d.apply_symm_apply]
    exact (congrArg (fun r : TeichmullerSpace g => b • r) (d.apply_symm_apply t).symm).trans (by
      change (Subgroup.inclusion hle b) • d (d.symm t) = d _
      simpa only [← he] using (w.equivariant (Subgroup.inclusion hle b) (d.symm t)).symm)
  have ds := d.symm.contMDiff.mdifferentiable (by simp)
  obtain ⟨h₁, g₁⟩ := hrRigTranslate H S x K P (d x) 1 d.symm ds
    (fun b => by simp [hle b.property]) (by intro b t; simp only [one_mul, inv_one, mul_one]; exact hs b t) w.equivariant gu hdisk
  obtain ⟨h₂, g₂⟩ := hrRigTranslate H S x K P (d x) a (A ∘ d.symm) (dA.comp ds) ha
    (by intro b t; simp only [Function.comp_apply, hs, hA]) w.equivariant gu hdisk
  have p₁ := wpExist_isKahlerPluriharmonicMap_isometry_comp (E := TeichmullerComplexModel g)
    (F := TeichmullerComplexModel g) (F' := TeichmullerComplexModel g) (hrRigLocalIsom (1 : MappingClassGroup g)⁻¹)
    (hrRigPluriComp w.lift_pluriharmonic ds)
  have p₂ := wpExist_isKahlerPluriharmonicMap_isometry_comp (E := TeichmullerComplexModel g)
    (F := TeichmullerComplexModel g) (F' := TeichmullerComplexModel g) (hrRigLocalIsom a⁻¹)
    (hrRigPluriComp w.lift_pluriharmonic (dA.comp ds))
  have eq := hrRigUnique K P (d x) h₁ h₂ p₁ p₂ g₁ g₂
  intro u y
  have h' := congrFun eq (d y)
  change (1 : MappingClassGroup g)⁻¹ • w.lift (d.symm (d y)) = a⁻¹ • w.lift (A (d.symm (d y))) at h'
  simp only [d.symm_apply_apply, inv_one, one_smul] at h'
  exact (smul_inv_smul a _).symm.trans (congrArg (a • ·) h'.symm)

theorem hrRigHol (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (gu : hrRigGrowth H S x u)
    [MulAction (MappingClassGroup g) X]
    (act : ∀ (a : H) (y : X), a • y = a.val • y)
    (hHol : ∀ a : MappingClassGroup g, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : X => a • y)) :
    ∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤,
      ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y := by
  let w := hrPluriharmonicDescent H S x
  have he : u = w.lift := hrRigUnique H S x hu w.equivariant pu w.lift_pluriharmonic gu
    ⟨w.completion_equivariant, w.logarithmic_growth⟩
  subst u
  obtain ⟨e, he⟩ := hrRigChosen H S x C h dim w.lift hu hd pu gu
  refine ⟨e, fun a y => ?_⟩
  rw [he]
  let K := H.normalCore
  have hle : K ≤ H := H.normalCore_le
  letI : IsMulTorsionFree K := hrRigNorm H K hle
  letI : K.FiniteIndex := H.finiteIndex_normalCore
  have ha (b : K) : a * b.val * a⁻¹ ∈ H := hle (Subgroup.Normal.conj_mem _ b.property a)
  refine hrRigExtend H S x C h dim hd a _ (hHol a) K hle ha ?_ y
  intro b t
  rw [act, act]
  simp [mul_smul]

theorem hrRigReflect {U V : TopologicalSpace.Opens ℂ} (f : U → V)
    (hf : ∀ z, (f z).val = star z.val) : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f := by
  let c := Complex.conjCLE
  have he : (Subtype.val : V → ℂ) ∘ f = c ∘ (Subtype.val : U → ℂ) := funext hf
  have hd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
    intro z
    apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
    rw [he]
    exact (c.contDiff.contMDiff.comp contMDiff_subtype_val) z
  have de (z : U) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ) = c.toContinuousLinearMap := by
    have eq := congrArg (β := ℂ →L[ℝ] ℂ) (fun r : U → ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r z : ℂ →L[ℝ] ℂ)) he
    have dv := (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := 1) (U := V)).mdifferentiable one_ne_zero
    have du := (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := 1) (U := U)).mdifferentiable one_ne_zero
    rw [mfderiv_comp z (dv _) (hd.mdifferentiable (by simp) _),
        mfderiv_comp z (c.differentiable.mdifferentiable _) (du _)] at eq
    simp [mfderiv_eq_fderiv, c.hasFDerivAt.fderiv] at eq
    exact eq
  refine ⟨hd, ?_, ?_⟩
  · intro z
    exact ⟨c, (de z).symm⟩
  · intro z v w
    change inner ℝ ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ) v)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ) w) = inner ℝ (v : ℂ) (w : ℂ)
    rw [de]
    exact Complex.conjLIE.inner_map_map _ _

theorem hrRigReflectMap {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]
    (u : Y → X) (hu : Complex.IsAntiholomorphic E Y E X u)
    {U V : TopologicalSpace.Opens ℂ} (f : V → U) (hf : ∀ z, (f z).val = star z.val)
    (φ : U → Y) (hφ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (u ∘ φ ∘ f) := by
  intro z
  classical
  let p : ℂ → Y := fun t => if h : t ∈ U then φ ⟨t, h⟩ else φ (f z)
  have ep (t : U) : p t.val = φ t := by simp [p]
  have dp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) p (star z.val) := by
    rw [← hf]
    let r : ℂ → U := fun t => if h : t ∈ U then ⟨t,h⟩ else f z
    have dr : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) r (f z).val := by
      suffices hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ r (f z).val from hh.mdifferentiableAt (by simp)
      apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds (f z).property] with t ht
      change t ∈ U at ht
      simp [r, ht]
    have eq : p = φ ∘ r := by funext t; simp [p,r]; split <;> rfl
    rw [eq]
    exact (hφ _).comp _ dr
  have hh := maxproper_antiholo_comp (z := z.val) (φ := p) (hu _) dp
  have e : u ∘ φ ∘ f = (fun t : ℂ => u (p (star t))) ∘ (Subtype.val : V → ℂ) := by
    funext t
    simp only [Function.comp_apply, ← hf t, ep]
  rw [e]
  exact hh.comp z ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1)).mdifferentiableAt one_ne_zero)

theorem hrRigPluriAnti {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ⊤ Y]
    {v : X → TeichmullerSpace g}
    (pv : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) v)
    (u : Y → X) (hu : Complex.IsAntiholomorphic E Y E X u)
    (hd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (v ∘ u)) :
    IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (v ∘ u) := by
  refine ⟨hd.contMDiff.restrictScalars ℝ, ?_⟩
  intro U φ hφ
  let V : TopologicalSpace.Opens ℂ := ⟨star ⁻¹' (U : Set ℂ), U.isOpen.preimage continuous_star⟩
  let f : V → U := fun z => ⟨star z.val, z.property⟩
  let r : U → V := fun z => ⟨star z.val, show star (star z.val) ∈ U by rw [star_star]; exact z.property⟩
  have hrf : f ∘ r = id := funext fun z => Subtype.ext (star_star z.val)
  have hdf := hrRigReflectMap u hu f (fun _ => rfl) φ hφ
  have hh := pv.2 V (u ∘ φ ∘ f) hdf
  have hr := hrRigReflect r (fun _ => rfl)
  have he : ((v ∘ u) ∘ φ) = (v ∘ (u ∘ φ ∘ f)) ∘ r := by simp only [Function.comp_assoc, hrf, Function.comp_id]
  rw [he]
  constructor
  · exact hh.1.comp (hr.contMDiff.of_le cw_two_le)
  · intro t
    exact (hrDescentAux_tensionField_precomp hr (hh.1 (r t))).trans (hh.2 (r t))

theorem hrRigAnti (C : QPCompactification S)
    (h : C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))))
    (dim : 3 * g - 3 ≤ Module.finrank ℂ E)
    (u : X → TeichmullerSpace g)
    (hu : ∀ (a : H) y, u (a • y) = a • u y)
    (hd : Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) u)
    (pu : IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) u)
    (gu : hrRigGrowth H S x u)
    [MulAction (MappingClassGroup g) X]
    (act : ∀ (a : H) (y : X), a • y = a.val • y)
    (hHol : ∀ a : MappingClassGroup g, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : X => a • y)) :
    ∃ e : X ≃ₜ TeichmullerSpace g,
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) (⇑e) ∧
        Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E X (⇑e.symm) ∧
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y := by
  let c := conjugateComplexStructure E X
  have hd' := (mdifferentiable_conjugate_source_iff (E := E) (F := TeichmullerComplexModel g) u).mpr hd
  have hb := conjugate_source_biholomorph_is_anti (E := E) (M := X)
    (F := TeichmullerComplexModel g) (N := TeichmullerSpace g)
  have hc := conjugate_deck_action (G := H) (E := E) (X := X)
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ (MappingClassGroup g) X := ⟨fun a => (hHol a).contMDiff⟩
  have hc' := conjugate_deck_action (G := MappingClassGroup g) (E := E) (X := X)
  have hdata := conjugate_source_maximality_and_growth S C x (hrCompletionRepresentation H x) (hrSemisimpleMonodromy H x S)
  let old := (inferInstance : ChartedSpace E X)
  have hm' := c.isManifold
  have hr : @Complex.IsAntiholomorphic E X E X _ _ _ c.chartedSpace _ _ _ old id := by
    have hi := @conjugate_source_biholomorph_is_anti E E X X _ _ _ _ _ _ _ old inferInstance _ c.chartedSpace hm'
    letI := c.chartedSpace
    exact (hi (Diffeomorph.refl 𝓘(ℂ, E) X ⊤)).2
  have pu' := @hrRigPluriAnti g hg E X _ _ _ _ old inferInstance _ _ _ X _ c.chartedSpace hm' u pu id hr hd'
  letI : ChartedSpace E X := c.chartedSpace
  letI : IsManifold 𝓘(ℂ, E) ⊤ X := hm'
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := hc
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ (MappingClassGroup g) X := hc'
  obtain ⟨Sb, Cb, _, _, _, hm, hs, hh⟩ := hdata.2
  obtain ⟨e, he⟩ := hrRigHol H Sb x Cb (hm.mpr h) dim u hu hd' pu'
    ⟨gu.choose, (hh _ gu.choose).mpr gu.choose_spec⟩ act (fun a =>
      (contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ⊤) a).mdifferentiable (by simp))
  exact ⟨e.toHomeomorph, (hb e).1, (hb e).2, he⟩

end HrRig

/-- A maximal smooth quasiprojective quotient of the contractible Kähler source, in
complex dimension at least that of Teichmüller space, gives equivariant rigidity. -/
theorem hauptRigidity {g : ℕ} (hg : 2 ≤ g)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [ContractibleSpace X] [MulAction (MappingClassGroup g) X]
    [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (hHol : ∀ a : MappingClassGroup g,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : X => a • x))
    (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H]
    (hKahler : letI := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ⊤ X)
      ∃ form : SmoothTwoForm 𝓘(ℝ, E) X,
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E) :
    letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun a => (hHol a.val).contMDiff⟩
    letI : ContinuousConstSMul H X := ⟨fun a => (hHol a.val).continuous⟩
    letI : IsCancelSMul H X := hrSourceRestrictedFree H
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    letI : IsManifold 𝓘(ℂ, E) ⊤ (GrowthQuotient H X) := TauCeti.instIsManifoldQuotient
    ∀ (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X))
      (C : QPCompactification S) (x : X),
      C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))) →
      letI := teichmullerChartedSpace g hg
      letI := teichmullerIsManifold g hg
      (∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤,
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) ∨
      (∃ e : X ≃ₜ TeichmullerSpace g,
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) (⇑e) ∧
        Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E X (⇑e.symm) ∧
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) := by
  letI : Fact (2 ≤ g) := ⟨hg⟩
  letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun a => (hHol a.val).contMDiff⟩
  letI : ContinuousConstSMul H X := ⟨fun a => (hHol a.val).continuous⟩
  letI : IsCancelSMul H X := hrSourceRestrictedFree H
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  letI := teichmullerIsManifold g hg
  letI := hrTeichMetricOne (g := g)
  letI := wpCompletion_isCATZeroSpace g
  intro S C x hmax
  let w := hrPluriharmonicDescent H S x
  have hw : hrRigGrowth H S x w.lift := ⟨w.completion_equivariant, w.logarithmic_growth⟩
  rcases (hrPluriharmonicDescent_holomorphic_or_antiholomorphic H S x).2 with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl (hrRigHol H S x C hmax hDim w.lift w.equivariant h w.lift_pluriharmonic hw
      (fun _ _ => rfl) hHol)
  · exact Or.inr (hrRigAnti H S x C hmax hDim w.lift w.equivariant h w.lift_pluriharmonic hw
      (fun _ _ => rfl) hHol)

/-


#check IsLocalDiffeomorph.toDiffeomorph
#check IsLocalDiffeomorph.toDiffeomorphOfBijective
#check IsLocalDiffeomorph.of_comp
#check IsLocalDiffeomorph.comp
#check IsLocalDiffeomorph.mdifferentiable_iff
#check IsLocalDiffeomorph.contMDiff_iff
#check IsLocalDiffeomorph.contMDiff_iff_of_comp
#check IsLocalDiffeomorph.mdifferentiable_iff_of_comp
#check IsLocalDiffeomorphAt
#check Diffeomorph.isLocalDiffeomorph
#print IsLocalRiemannianIsometry
#check hrDescentAux_tensionField_precomp
#check hrDescentAux_based_deck
#check Subgroup.normalCore
#check Subgroup.normalCore_le
#check Subgroup.finiteIndex_normalCore
#check Subgroup.isMulTorsionFree_of_le
#check IsMulTorsionFree.of_injective
#check Metric.translationLength_conj
#check Metric.translationLength_conjugate
#check hrTeichComplex
#check hrTeichMetricOne
#check hrTeichSimplyConnected
#check hrTeichProper
#check hrTeichFree
#check hrTeichComplexAction
#check hrSourceCovering
#check hrTeichProjection_localBiholomorphism

theorem hrRigGrowIso {Z : Type} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A B : Z ≃ᵢ Z} (s : DiskSection 1 A) (t : DiskSection 1 B) (i : Z ≃ᵢ Z)
    (h : A = i * B * i⁻¹) (he : ∀ w, s.toFun w = i (t.toFun w))
    (ht : t.HasLogarithmicEnergyGrowth) : s.HasLogarithmicEnergyGrowth := by
  have eq : s.ambient = i ∘ t.ambient := by
    funext w
    unfold DiskSection.ambient
    simp only [Function.comp_apply]
    split <;> exact he _
  obtain ⟨h₁, C, hc⟩ := (DiskSection.hasLogarithmicEnergyGrowth_iff t).mp ht
  obtain ⟨h₂, heq⟩ := pbn_energy_transform h₁ i 0 (U' := diskHalfCylinder 1) (by simp)
  simp only [add_zero] at h₂ heq
  have ce := circleEnergy_eq_of_translationLength_eq A B (h ▸ Metric.translationLength_conj i B)
  apply (DiskSection.hasLogarithmicEnergyGrowth_iff s).mpr
  rw [ce, eq]
  refine ⟨h₂, C, fun r R hr hrr hR => ?_⟩
  have he₂ : ksEnergy 𝓘(ℝ, ℂ) h₂ (diskAnnulusRect r R) = ksEnergy 𝓘(ℝ, ℂ) h₁ (diskAnnulusRect r R) :=
    heq (diskAnnulusRect r R) (diskAnnulusRect r R) rfl (pbn_rect_half (shellAux_f_log_pos (hr.trans hrr) hR).le)
  rw [he₂]
  exact hc r R hr hrr hR

-/
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_hr_0369ab77"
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
