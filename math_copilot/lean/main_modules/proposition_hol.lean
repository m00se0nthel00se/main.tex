import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.Geometry.Complex.KobayashiIsometry
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.GroupTheory.SurfaceGroup.Basic
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import PaperLib.Topology.Homeomorph.CompactOpen
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Topology.ComplexProjectiveSpace.Basic
import TauCeti.Topology.MetricSpace.CATZero
import TauCeti.RingTheory.Nagata
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_siu_43bab61d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_siu_q_0f8a84ee
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kahler_pluriharmonic_calculus_4f04a73a
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3bf9acde7c_ddfd55ef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wp_kahler_negative_f66606e1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_qp_kahler_504bdbb1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_existence_ea4f3428
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_pluriharmonic_4549b660
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_conjugate_structure_d1588015
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3d8145da4a_ec4b9f4f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_pluriharmonic_curvature_vanishing_48f692ee
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_unique_continuation_pluriharmonic_dd8550b2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_rank_three_be970b40
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_u_is_high_rank_55ad5a0e
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_hol_2d24244e : String := "fcb893d8e35e43ceb92ae5298f35686f"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson Topology
open scoped Manifold

attribute [local instance] hrTeichProper hrTeichContinuous hrTeichFree hrTeichLocallyCompact

section
open Bundle UniformSpace MulOpposite
open scoped ContDiff

attribute [local instance] IsometryEquiv.instMulAction hrTeichComplex hrTeichComplexAction
  hrTeichMetricOne

theorem propositionHol_diskGrowth_congr {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {A B : Z ≃ᵢ Z} (h : A = B) (s : DiskSection 1 A)
    (t : DiskSection 1 B) (he : s.toFun = t.toFun) :
    s.HasLogarithmicEnergyGrowth ↔ t.HasLogarithmicEnergyGrowth := by
  subst B
  have hst : s = t := by
    cases s
    cases t
    cases he
    rfl
  rw [hst]

theorem propositionHol_smooth_lift {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (base : X) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TeichmullerComplexModel g) ∞
      (hrPluriharmonicDescent H S base).lift := by
  let M := GrowthQuotient H X
  let p : X → M := growthProjection H X
  let hp : IsQuotientCoveringMap p H := hrSourceCovering H
  let b := p base
  let e : p ⁻¹' {b} := ⟨base, rfl⟩
  let G := FundamentalGroup M b
  let α : G ≃* H := (hp.fundamentalGroupEquiv e).trans (MulEquiv.inv' H).symm
  letI : MulAction G X := MulAction.compHom X α.toMonoidHom
  have hq : IsQuotientCoveringMap p G := by
    refine ⟨hp.toIsQuotientMap, ⟨fun γ ↦ hp.continuous_const_smul (α γ)⟩, ?_, ?_⟩
    · intro y z
      rw [hp.apply_eq_iff_mem_orbit]
      constructor
      · rintro ⟨δ, hδ⟩
        exact ⟨α.symm δ, by change α (α.symm δ) • z = y; rw [α.apply_symm_apply]; exact hδ⟩
      · rintro ⟨γ, hγ⟩
        exact ⟨α γ, hγ⟩
    · intro y
      obtain ⟨U, hU, hdisj⟩ := hp.disjoint y
      exact ⟨U, hU, fun γ hγ ↦ α.injective ((hdisj (α γ) hγ).trans α.map_one.symm)⟩
  have hend (γ : G) : hq.fundamentalGroupEquiv e γ = op γ⁻¹ := by
    apply hq.fundamentalGroupToMulOpposite_apply_eq_iff.mpr
    change α γ⁻¹ • base = _
    rw [show α γ⁻¹ = (hp.fundamentalGroupEquiv e γ).unop by simp [α]]
    exact hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)
  let ρ := hrBasedRepresentation H base
  letI := wpCompletion_isCATZeroSpace g
  have hpHol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p := isLocalDiffeomorph_quotientMk
  let quotientMap := curveOrbitQuotientDescend hq
  obtain ⟨v, hv, hvPluri, hvEq, hvGrowth⟩ :=
    exists_wp_equivariant_pluriharmonic_map_of_sufficientlyLarge S ρ
      (hrBasedRepresentation_isSufficientlyLarge H base) hpHol hq e hend
  let R := (mcgWPIsometryHom g).comp ρ
  let r := growthDeckRepresentation hp e R
  let ρbar := (mcgCompletionAction g).comp ρ
  let rbar := growthDeckRepresentation hp e ρbar
  have hr (δ : H) : r δ = R (α.symm δ) := rfl
  have hrbar (δ : H) : rbar δ = ρbar (α.symm δ) := rfl
  let w : MulActionHom (⇑r) X (TeichmullerSpace g) :=
    { toFun := v
      map_smul' := fun δ y ↦ by
        change v (δ • y) = r δ (v y)
        rw [hr]
        calc
          v (δ • y) = v ((α.symm δ) • y) := by
            change v (δ • y) = v (α (α.symm δ) • y)
            rw [α.apply_symm_apply]
          _ = R (α.symm δ) (v y) := v.map_smul' (α.symm δ) y }
  have hwEq : IsRhoEquivariant rbar (fun y ↦ Completion.coe' (w y)) := by
    intro δ y
    rw [hrbar]
    change Completion.coe' (v (δ • y)) = ρbar (α.symm δ) (Completion.coe' (v y))
    simpa only [Function.comp_apply, show ∀ y : X, (α.symm δ : G) • y = δ • y from
      fun y ↦ congrArg (· • y) (α.apply_symm_apply δ)] using hvEq (α.symm δ) y
  have hwGrowth : IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S
      (hrSemisimpleMonodromy H base S) hwEq := by
    intro f hf he L
    have hπ : Function.Injective quotientMap := by
      intro y z
      refine Quotient.inductionOn₂ y z (fun y z hyz ↦ ?_)
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (hq.apply_eq_iff_mem_orbit.mp hyz))
    have hπQ : IsQuotientMap quotientMap :=
      IsQuotientMap.of_comp isQuotientMap_quotient_mk'.continuous quotientMap.continuous
        hq.toIsQuotientMap
    let iso : GrowthQuotient G X ≃ₜ M :=
      (Equiv.ofBijective quotientMap ⟨hπ, hπQ.surjective⟩).toHomeomorphOfContinuousOpen
        quotientMap.continuous
        (IsOpenMap.of_comp isQuotientMap_quotient_mk'.continuous Quotient.mk_surjective
          hq.isOpenQuotientMap.isOpenMap)
    let f' := iso.symm.toContinuousMap.comp f
    have hf' : ⇑quotientMap ∘ ⇑f' = ⇑f := funext fun z ↦ iso.apply_symm_apply (f z)
    let L' : PuncturedDiskLift f' :=
      { toContinuousMap := L.toContinuousMap
        projects := by
          funext z
          apply hπ
          exact (congrFun L.projects z).trans (congrFun hf' _).symm }
    let hq' := curveOrbitQuotientCover hq
    let δ := localMonodromy hp zero_lt_one f L.baseLift
    let γ := localMonodromy hq' zero_lt_one f' L'.baseLift
    have hγ : γ = α.symm δ := by
      apply (localMonodromy_eq_iff_shift hq' zero_lt_one f' L'.baseLift
        L'.toContinuousMap L'.projects rfl _).mpr
      intro z
      change L.toContinuousMap (localMonodromyShift z) = α (α.symm δ) • L.toContinuousMap z
      rw [α.apply_symm_apply]
      exact (localMonodromy_eq_iff_shift hp zero_lt_one f L.baseLift
        L.toContinuousMap L.projects rfl δ).mp rfl z
    apply (propositionHol_diskGrowth_congr ((hrbar δ).trans (congrArg ρbar hγ.symm))
      (L.pullbackSection hp rbar hwEq) (L'.pullbackSection hq' ρbar hvEq) rfl).mpr
    exact hvGrowth f' (hf' ▸ hf) (hf' ▸ he) L'
  have hUnique := existsUnique_wp_equivariant_pluriharmonic_map hp S b e ρ
    (hrBasedRepresentation_isSufficientlyLarge H base)
  have hchoice : (hrChosenLift H S base : X → TeichmullerSpace g) = w := by
    exact congrArg (fun u : MulActionHom (⇑r) X (TeichmullerSpace g) ↦ ⇑u)
      (hUnique.unique hUnique.exists.choose_spec ⟨hvPluri, hwGrowth⟩)
  rw [(hrPluriharmonicDescent H S base).lift_eq_chosen, hchoice]
  exact hv

end

section
open Bundle
open scoped ContDiff TauCeti.ComplexManifold

theorem propositionHol_orthonormalBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (core : InnerProductSpace.Core ℂ E) {n : ℕ}
    (hdim : Module.finrank ℂ E = n) :
    ∃ basis : Module.Basis (Fin n) ℂ E,
      ∀ i j, core.inner (basis i) (basis j) = if i = j then 1 else 0 := by
  letI : Module ℂ E := inferInstance
  let preCore : PreInnerProductSpace.Core ℂ E := inferInstance
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore preCore
  let basis := (stdOrthonormalBasis ℂ E).reindex (finCongr hdim)
  exact ⟨basis.toBasis, basis.inner_eq_ite⟩

theorem propositionHol_exists_kahler_coordinates {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ⊤ M] (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (point : M) {n : ℕ} (hdim : Module.finrank ℂ E = n) :
    ∃ coord : E ≃L[ℂ] (Fin n → ℂ), ∀ i j : Fin n,
      let vec := fun idx : Fin n ↦ coord.symm (Pi.single idx 1)
      form.eval₂ point (vec i) (vec j) = 0 ∧
        form.eval₂ point (vec i) (Complex.I • vec j) = if i = j then 1 else 0 := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := SmoothForm.bilinFormAt form point
  have hB (left right : E) : B left right = form.eval₂ point left right :=
    SmoothForm.bilinFormAt_apply form point left right
  have hskew (left right : E) : B left right = -B right left := by
    rw [hB, hB]
    exact SmoothBundleForm.eval₂_swap form point left right
  have hinv (left right : E) : B (Complex.I • left) (Complex.I • right) = B left right := by
    rw [hB, hB]
    exact hform.compatible.invariant point left right
  have hpos (vec : E) (hvec : vec ≠ 0) : 0 < B vec (Complex.I • vec) := by
    rw [hB]
    exact hform.compatible.tames point vec hvec
  have hcross (left right : E) : B (Complex.I • left) right = -B left (Complex.I • right) := by
    have he := hinv left (Complex.I • right)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at he
    linarith
  have hscale (scalar : ℂ) (left right : E) :
      B (scalar • left) right =
        scalar.re * B left right + scalar.im * B (Complex.I • left) right := by
    rw [← Complex.re_smul_add_im_smul scalar left, map_add, map_smul, map_smul]
    rfl
  let innerForm (left right : E) : ℂ := ⟨B left (Complex.I • right), B left right⟩
  let core : InnerProductSpace.Core ℂ E :=
    { inner := innerForm
      conj_inner_symm := fun left right ↦ by
        change (starRingEnd ℂ) (innerForm right left) = innerForm left right
        apply Complex.ext
        · change B right (Complex.I • left) = B left (Complex.I • right)
          rw [hskew right (Complex.I • left), hcross, neg_neg]
        · change -B right left = B left right
          exact (hskew left right).symm
      re_inner_nonneg := fun vec ↦ by
        change 0 ≤ B vec (Complex.I • vec)
        by_cases he : vec = 0
        · simp [he]
        · exact (hpos vec he).le
      add_left := fun left right arg ↦ by
        apply Complex.ext <;> simp [innerForm, map_add, LinearMap.add_apply]
      smul_left := fun left right scalar ↦ by
        change innerForm (scalar • left) right = (starRingEnd ℂ) scalar * innerForm left right
        apply Complex.ext
        · change B (scalar • left) (Complex.I • right) =
            scalar.re * B left (Complex.I • right) - (-scalar.im) * B left right
          rw [hscale, hinv]
          ring
        · change B (scalar • left) right =
            scalar.re * B left right + (-scalar.im) * B left (Complex.I • right)
          rw [hscale, hcross]
          ring
      definite := fun vec he ↦ by
        by_contra hne
        exact (hpos vec hne).ne' (congrArg Complex.re he) }
  obtain ⟨basis, hbasis⟩ := propositionHol_orthonormalBasis core hdim
  let coord := basis.equivFun.toContinuousLinearEquiv
  have hvec (idx : Fin n) : coord.symm (Pi.single idx 1) = basis idx := by
    apply coord.injective
    rw [coord.apply_symm_apply]
    funext j
    change (Pi.single idx 1 : Fin n → ℂ) j = basis.equivFun (basis idx) j
    rw [Module.Basis.equivFun_self]
    simp [Pi.single, Function.update_apply, eq_comm]
  refine ⟨coord, fun i j ↦ ?_⟩
  dsimp only
  rw [hvec, hvec]
  have hij := hbasis i j
  change innerForm (basis i) (basis j) = _ at hij
  rw [← hB, ← hB]
  constructor
  · simpa only [innerForm, apply_ite, Complex.one_im,
      Complex.zero_im, ite_self] using congrArg Complex.im hij
  · simpa only [innerForm, apply_ite, Complex.one_re,
      Complex.zero_re] using congrArg Complex.re hij

theorem propositionHol_mfderiv_smul {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {point : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f point)
    (scalar : ℂ) (vec : E) :
    let derivative : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f point
    derivative (scalar • vec) = scalar • derivative vec := by
  let realDerivative : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f point
  let complexDerivative : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f point
  change realDerivative (scalar • vec) = scalar • realDerivative vec
  have h : realDerivative = complexDerivative.restrictScalars ℝ := by
    ext arg
    exact DFunLike.congr_fun (hf.mfderiv_restrictScalars ℝ) arg
  rw [h]
  exact map_smul complexDerivative scalar vec

theorem propositionHol_kahler_pullback {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ⊤ N]
    {p : M → N} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p)
    (form : SmoothTwoForm 𝓘(ℝ, E) N)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E N)) :
    SmoothTwoForm.IsKahler (I := 𝓘(ℝ, E)) (M := M)
      (SmoothForm.mpullback p ((hp.restrictScalars ℝ).contMDiff.of_le le_top) form)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  apply SmoothTwoForm.isKahler_ofComplexManifold_iff.mpr
  refine ⟨hform.isClosed.mpullback _ _, ⟨?_, ?_⟩⟩
  · intro point left right
    let leftVec : E := left
    let rightVec : E := right
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) p point
    have hD (vec : E) : D (Complex.I • vec) = Complex.I • D vec :=
      propositionHol_mfderiv_smul ((hp point).mdifferentiableAt (by simp)) _ _
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
    change form.eval₂ (p point) (D (Complex.I • leftVec)) (D (Complex.I • rightVec)) =
      form.eval₂ (p point) (D leftVec) (D rightVec)
    rw [hD, hD]
    exact hform.compatible.invariant (p point) (D leftVec) (D rightVec)
  · intro point vec hvec
    let modelVec : E := vec
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) p point
    let equiv : E ≃L[ℝ] E := ((hp.restrictScalars ℝ) point).mfderivToContinuousLinearEquiv (by simp)
    have hdvec : D modelVec ≠ 0 := fun he ↦
      hvec (equiv.injective (he.trans equiv.map_zero.symm))
    have hD : D (Complex.I • modelVec) = Complex.I • D modelVec :=
      propositionHol_mfderiv_smul ((hp point).mdifferentiableAt (by simp)) _ _
    rw [SmoothForm.eval₂_mpullback]
    change 0 < form.eval₂ (p point) (D modelVec) (D (Complex.I • modelVec))
    rw [hD]
    exact hform.compatible.tames (p point) (D modelVec) hdvec

theorem propositionHol_isOpen_nonzero_part {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (bar : Bool) :
    IsOpen {point | siuDifferentialPart (E := E) (F := F) bar
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f point) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro point hpoint
  let L (q : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f q
  let coord := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) id f L point
  let scalar := if bar then Complex.I else -Complex.I
  obtain ⟨vec, hvec⟩ : ∃ vec, siuDifferentialPart bar (L point) vec ≠ 0 := by
    by_contra! hall
    exact hpoint (funext hall)
  have hc : ContinuousAt coord point :=
    ((hf point).mfderiv_const (m := 0) (by simp)).continuousAt
  have hcont : ContinuousAt
      (fun q ↦ coord q vec + scalar • coord q (Complex.I • vec)) point :=
    (hc.clm_apply continuousAt_const).add (continuousAt_const.smul (hc.clm_apply continuousAt_const))
  have hne : coord point vec + scalar • coord point (Complex.I • vec) ≠ 0 := by
    rw [show coord point = L point from
      TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq id f L rfl rfl]
    intro hzero
    apply hvec
    change (2⁻¹ : ℂ) • (L point vec + scalar • L point (Complex.I • vec)) = 0
    rw [hzero, smul_zero]
  have hSource := (chartAt E point).open_source.mem_nhds (mem_chart_source E point)
  have hTarget := hf.continuous.continuousAt.preimage_mem_nhds
    ((chartAt F (f point)).open_source.mem_nhds (mem_chart_source F (f point)))
  filter_upwards [hcont.eventually_ne hne, hSource, hTarget] with q hq hsrc htgt
  intro hzero
  apply hq
  have htgt' : f q ∈ (chartAt F (f point)).source := htgt
  let A := tangentCoordChange 𝓘(ℝ, E) point q q
  let B := tangentCoordChange 𝓘(ℝ, F) (f q) (f point) (f q)
  have hCoord : coord q = B ∘L L q ∘L A := inTangentCoordinates_eq id f L hsrc htgt'
  have hA : A (Complex.I • vec) = Complex.I • A vec :=
    tangentCoordChange_smul ℝ (𝕜' := ℂ) ⟨hsrc, mem_chart_source E q⟩ _ _
  have hB (arg : F) : B (scalar • arg) = scalar • B arg :=
    tangentCoordChange_smul ℝ (𝕜' := ℂ) ⟨mem_chart_source F (f q), htgt'⟩ _ _
  have hpart : L q (A vec) + scalar • L q (Complex.I • A vec) = 0 := by
    have he := congrFun hzero (A vec)
    change (2⁻¹ : ℂ) • (L q (A vec) + scalar • L q (Complex.I • A vec)) = 0 at he
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  simp only [hCoord, ContinuousLinearMap.comp_apply, hA, ← hB, ← map_add, hpart, map_zero]

theorem propositionHol_siu_conclusion {E F M N : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (targetForm : SmoothTwoForm 𝓘(ℝ, F) N)
    (htarget : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      targetForm)
    (basis : F ≃L[ℂ] (Fin m → ℂ))
    (hneg : ∀ y, IsSiuStronglyNegativeAt
      (RiemannianBundle.g (E := fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)) basis y)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hpluri : IsKahlerPluriharmonicMap (E := E) (F := F) f)
    (hrank : ∃ point, 3 ≤ mfderivRank 𝓘(ℝ, E) 𝓘(ℝ, F) f point) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f ∨ Complex.IsAntiholomorphic E M F N f := by
  obtain ⟨point, hpt⟩ := hrank
  have hdimR := hpt.trans (mfderivRank_le_finrank_source (f := f) (x := point)
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)))
  have hdim := Module.finrank_mul_finrank ℝ ℂ E
  rw [Complex.finrank_real_complex] at hdim
  obtain ⟨dim, hdimE⟩ : ∃ dim, Module.finrank ℂ E = dim + 2 :=
    ⟨Module.finrank ℂ E - 2, by omega⟩
  let L (q : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f q
  let U := {q | 3 ≤ mfderivRank 𝓘(ℝ, E) 𝓘(ℝ, F) f q}
  have hU : IsOpen U := isOpen_setOf_le_mfderivRank hf (by simp) 3
  have hpointwise (q : M) (hq : q ∈ U) :
      siuDifferentialPart false (L q) = 0 ∨ siuDifferentialPart true (L q) = 0 := by
    obtain ⟨coord, hcoord⟩ := propositionHol_exists_kahler_coordinates form hform q hdimE
    exact siu_partial_or_partialBar_eq_zero_of_density_eq_zero form hform _ targetForm htarget
      f hf coord basis q hcoord (hneg (f q))
      (siu_curvatureDensity_eq_zero_of_pluriharmonic form hform targetForm htarget
        f hf hpluri coord basis q) hq
  have hmetric : KahlerFormInducesMetric targetForm := by
    intro y left right
    exact htarget.2 y left right
  by_cases hnonzero : siuDifferentialPart false (L point) ≠ 0
  · let V := U ∩ {q | siuDifferentialPart false (L q) ≠ 0}
    have hV : IsOpen V := hU.inter (propositionHol_isOpen_nonzero_part hf false)
    left
    refine (pluriharmonic_partialBar_unique_continuation targetForm htarget.1 hmetric
      hpluri hV ⟨point, hpt, hnonzero⟩ ?_).2
    intro q hq vec
    exact congrFun ((hpointwise q hq.1).resolve_left hq.2) vec
  · have hother : siuDifferentialPart true (L point) ≠ 0 := by
      push_neg at hnonzero
      intro hfalse
      have hL : L point = 0 := by
        ext vec
        have hpos := congrFun hnonzero vec
        have hneg := congrFun hfalse vec
        change (2⁻¹ : ℂ) • (L point vec + (-Complex.I) • L point (Complex.I • vec)) = 0 at hpos
        change (2⁻¹ : ℂ) • (L point vec + Complex.I • L point (Complex.I • vec)) = 0 at hneg
        have hadd := congrArg₂ (· + ·) hpos hneg
        rw [← smul_add] at hadd
        have hsum := (smul_eq_zero.mp (hadd.trans (add_zero _))).resolve_left (by norm_num)
        rw [neg_smul] at hsum
        have hdouble : L point vec + L point vec = 0 := by
          convert hsum using 1 <;> abel
        rwa [← two_smul ℂ, smul_eq_zero, or_iff_right (by norm_num : (2 : ℂ) ≠ 0)] at hdouble
      have hzero : mfderivRank 𝓘(ℝ, E) 𝓘(ℝ, F) f point = 0 := by
        simp [mfderivRank_def, show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f point = 0 from hL]
      omega
    let V := U ∩ {q | siuDifferentialPart true (L q) ≠ 0}
    have hV : IsOpen V := hU.inter (propositionHol_isOpen_nonzero_part hf true)
    right
    refine (pluriharmonic_partial_unique_continuation targetForm htarget.1 hmetric
      hpluri hV ⟨point, hpt, hother⟩ ?_).2
    intro q hq vec
    let modelVec : E := vec
    have he := congrFun ((hpointwise q hq.1).resolve_right hq.2) modelVec
    change (2⁻¹ : ℂ) • (L q modelVec + (-Complex.I) • L q (Complex.I • modelVec)) = 0 at he
    change (2⁻¹ : ℂ) • (L q modelVec - Complex.I • L q (Complex.I • modelVec)) = 0
    simpa only [neg_smul, sub_eq_add_neg] using he

theorem propositionHol_descend_antiholomorphic {E F M M' N N' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']
    [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace N'] [ChartedSpace F N']
    {p : M → M'} {q : N → N'} {f : M → N} {u : M' → N'}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) (hsurj : Function.Surjective p)
    (hq : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, F) q)
    (hu : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) u) (hf : Complex.IsAntiholomorphic E M F N f)
    (hcomm : u ∘ p = q ∘ f) : Complex.IsAntiholomorphic E M' F N' u := by
  intro point
  obtain ⟨lift, rfl⟩ := hsurj point
  have hpC := (hp lift).mdifferentiableAt (by simp)
  have hpR := hpC.restrictScalars ℝ
  let Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) p lift
  let Dq : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) q (f lift)
  let Df : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f lift
  let Du : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (p lift)
  have hD : Function.Surjective Dp :=
    ((hp.restrictScalars ℝ).mfderivToContinuousLinearEquiv (by simp) lift).surjective
  have hchain (arg : E) : Du (Dp arg) = Dq (Df arg) := by
    let deriv (fn : M → N') : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) fn lift
    calc
      Du (Dp arg) = deriv (u ∘ p) arg :=
        (DFunLike.congr_fun (mfderiv_comp lift (hu (p lift)) hpR) arg).symm
      _ = deriv (q ∘ f) arg := congrArg (fun fn ↦ deriv fn arg) hcomm
      _ = Dq (Df arg) :=
        DFunLike.congr_fun (mfderiv_comp lift ((hq (f lift)).restrictScalars ℝ) (hf lift).1) arg
  refine ⟨hu (p lift), fun vec ↦ ?_⟩
  obtain ⟨arg, rfl⟩ := hD vec
  change Du (Complex.I • Dp arg) = -(Complex.I • Du (Dp arg))
  have hanti : Df (Complex.I • arg) = -(Complex.I • Df arg) := (hf lift).2 arg
  have hDp : Dp (Complex.I • arg) = Complex.I • Dp arg := propositionHol_mfderiv_smul hpC _ _
  have hDq (vec : F) : Dq (Complex.I • vec) = Complex.I • Dq vec :=
    propositionHol_mfderiv_smul (hq (f lift)) _ _
  rw [← hDp, hchain, hanti, map_neg, hDq, ← hchain]

end

open scoped ContDiff TauCeti.ComplexManifold

/-- The standing pluriharmonic descent is a homotopy equivalence and is either
holomorphic or conjugate holomorphic, with the same type for its lift. -/
theorem hrPluriharmonicDescent_holomorphic_or_antiholomorphic {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    let u := hrPluriharmonicDescent H S x
    (∃ e : ContinuousMap.HomotopyEquiv (GrowthQuotient H X) (hrTeichQuotient H),
      e.toFun = u.map) ∧
    ((MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) (⇑u.map) ∧
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u.lift) ∨
      (Complex.IsAntiholomorphic E (GrowthQuotient H X) (TeichmullerComplexModel g)
          (hrTeichQuotient H) (⇑u.map) ∧
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) u.lift)) := by
  dsimp only
  refine ⟨hrPluriharmonicDescent_exists_homotopyEquiv H S x, ?_⟩
  let u := hrPluriharmonicDescent H S x
  let F := TeichmullerComplexModel g
  let p := growthProjection H X
  let q := hrTeichProjection H
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p := isLocalDiffeomorph_quotientMk
  have hq : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, F) ⊤ q := hrTeichProjection_localBiholomorphism H
  have hps : Function.Surjective p := Quotient.mk_surjective
  have hcomm : ⇑u.map ∘ p = q ∘ u.lift := hrPluriharmonicDescent_commutes H S x
  have hpR := hp.restrictScalars ℝ
  have hqR := hq.restrictScalars ℝ
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u.lift := propositionHol_smooth_lift H S x
  have hmapSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (⇑u.map) := by
    apply (hpR.contMDiff_comp_iff hps le_top).mp
    rw [hcomm]
    exact (hqR.contMDiff.of_le le_top).comp hsmooth
  obtain ⟨point, hpt⟩ := hrPluriharmonicDescent_exists_high_real_rank H S x
  obtain ⟨lift, rfl⟩ := hps point
  have hrank_eq : mfderivRank 𝓘(ℝ, E) 𝓘(ℝ, F) (⇑u.map) (p lift) =
      mfderivRank 𝓘(ℝ, E) 𝓘(ℝ, F) u.lift lift := by
    rw [← mfderivRank_comp_of_surjective (hmapSmooth.mdifferentiable (by simp) (p lift))
      ((hpR lift).mdifferentiableAt (by simp))
      (hpR.mfderivToContinuousLinearEquiv (by simp) lift).surjective, hcomm]
    exact mfderivRank_comp_of_injective ((hqR (u.lift lift)).mdifferentiableAt (by simp))
      (hsmooth.mdifferentiable (by simp) lift)
      (hqR.mfderivToContinuousLinearEquiv (by simp) (u.lift lift)).injective
  have hrank : 3 ≤ mfderivRank 𝓘(ℝ, E) 𝓘(ℝ, F) u.lift lift := by
    rw [← hrank_eq]
    exact (show 3 ≤ 4 * g - 5 from by have := Fact.out (p := 2 ≤ g); omega).trans hpt
  obtain ⟨_, _, _, _, _, _, _, form, _, _, hform⟩ := S.exists_kahler_form
  let formLift : SmoothTwoForm 𝓘(ℝ, E) X := SmoothForm.mpullback p (hpR.contMDiff.of_le le_top) form
  have hformLift : formLift.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X) :=
    propositionHol_kahler_pullback hp form hform
  letI := hrTeichComplex (g := g)
  letI := hrTeichMetricOne (g := g)
  obtain ⟨targetForm, htargetForm, htargetMetric⟩ := wp_isKahler g
  have htarget : IsSiuKahlerMetric (Bundle.RiemannianBundle.g
      (E := fun y : TeichmullerSpace g ↦ TangentSpace 𝓘(ℝ, F) y)) targetForm :=
    ⟨htargetForm, htargetMetric⟩
  have hqHol : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, F) q := hq.contMDiff.mdifferentiable (by simp)
  rcases propositionHol_siu_conclusion (f := u.lift) formLift hformLift targetForm htarget
      (EuclideanSpace.equiv (Fin (3 * g - 3)) ℂ) (wp_siuStronglyNegative g) hsmooth
      (hrPluriharmonicDescent_lift_pluriharmonic H S x) ⟨lift, hrank⟩ with hhol | hanti
  · refine Or.inl ⟨?_, hhol⟩
    have hcomp : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) (⇑u.map ∘ p) := by
      rw [hcomm]
      exact hqHol.comp hhol
    intro point
    obtain ⟨lift, rfl⟩ := hps point
    exact ((hp lift).mdifferentiableAt_comp_iff (by simp)).mp (hcomp lift)
  · exact Or.inr ⟨propositionHol_descend_antiholomorphic hp hps hqHol
      (hmapSmooth.mdifferentiable (by simp)) hanti hcomm, hanti⟩
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_hol_2d24244e"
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
