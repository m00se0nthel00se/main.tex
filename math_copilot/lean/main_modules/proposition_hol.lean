-- proposition_hol: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_hol_2d24244e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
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