-- introtheorem_pluriharmonic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_pluriharmonic_4549b660) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson UniformSpace Bundle

open scoped Manifold ContDiff

attribute [local instance] IsometryEquiv.instMulAction

theorem wpUq_cover {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [Group H] [MulAction G X] [MulAction H X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    (μ : H ≃* G) (hμ : ∀ (h : H) (x : X), h • x = μ h • x) : IsQuotientCoveringMap p H := by
  rw [isQuotientCoveringMap_iff_isCoveringMap_and] at hp ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  refine ⟨h1, h2, ⟨fun h => ?_⟩, ⟨?_⟩, ?_⟩
  · simpa only [hμ] using h3.continuous_const_smul (μ h)
  · intro a b x hab
    rw [hμ, hμ] at hab
    exact μ.injective (IsCancelSMul.right_cancel _ _ _ hab)
  · intro a b
    rw [h5]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨μ.symm g, ?_⟩
      simpa [hμ] using hg
    · rintro ⟨h, hh⟩
      exact ⟨μ h, by simpa [hμ] using hh⟩

/-- The fundamental group identified with the left deck group. -/
noncomputable def wpUq_deck {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    {y : Y} (e : p ⁻¹' {y}) : FundamentalGroup Y y ≃* G :=
  ((MulEquiv.inv' G).trans (hp.fundamentalGroupEquiv e).symm).symm

theorem wpUq_deck_apply {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    {y : Y} (e : p ⁻¹' {y}) (γ : FundamentalGroup Y y) :
    wpUq_deck hp e γ = (MulOpposite.unop (hp.fundamentalGroupEquiv e γ))⁻¹ := by
  apply (wpUq_deck hp e).symm.injective
  rw [MulEquiv.symm_apply_apply]
  simp [wpUq_deck]

theorem wpUq_endpoint {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    {y : Y} (e : p ⁻¹' {y}) [MulAction (FundamentalGroup Y y) X]
    (hμ : ∀ (h : FundamentalGroup Y y) (x : X), h • x = wpUq_deck hp e h • x)
    (hq : IsQuotientCoveringMap p (FundamentalGroup Y y)) (γ : FundamentalGroup Y y) :
    hq.fundamentalGroupEquiv e γ = MulOpposite.op γ⁻¹ := by
  change hq.fundamentalGroupToMulOpposite e γ = _
  rw [hq.fundamentalGroupToMulOpposite_apply_eq_iff, MulOpposite.unop_op, hμ, map_inv,
    wpUq_deck_apply, inv_inv]
  exact hp.unop_fundamentalGroupToMulOpposite_smul

theorem wpUq_section_congr {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I I' : Z ≃ᵢ Z} (h : I = I') (s : DiskSection 1 I) (s' : DiskSection 1 I')
    (hf : s.toFun = s'.toFun) (hs : s.HasLogarithmicEnergyGrowth) :
    s'.HasLogarithmicEnergyGrowth := by
  subst h
  cases s
  cases s'
  cases hf
  exact hs

theorem wpUq_growth {G H : Type*} {X : Type} [Group G] [Group H] [TopologicalSpace X]
    [MulAction G X] [MulAction H X] {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (hq : IsQuotientCoveringMap (growthProjection H X) H) (μ : H ≃* G)
    (hμ : ∀ (h : H) (x : X), h • x = μ h • x) (r : G →* (Z ≃ᵢ Z)) (r' : H →* (Z ≃ᵢ Z))
    (hr : ∀ h, r (μ h) = r' h) {u : X → Z} (hu : IsRhoEquivariant r u)
    (hu' : IsRhoEquivariant r' u)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (F : PuncturedDiskLift f)
    {d : C(LocalMonodromyDisc 1, GrowthQuotient H X)} (l : PuncturedDiskLift d)
    (hl : l.toContinuousMap = F.toContinuousMap)
    (h : (l.pullbackSection hq r' hu').HasLogarithmicEnergyGrowth) :
    (F.pullbackSection hp r hu).HasLogarithmicEnergyGrowth := by
  refine wpUq_section_congr ?_ _ _ ?_ h
  · rw [← hr]
    congr 1
    symm
    rw [localMonodromy_eq_iff_shift hp zero_lt_one f F.baseLift F.toContinuousMap F.projects rfl]
    intro w
    rw [← hμ, ← hl]
    exact (localMonodromy_eq_iff_shift hq zero_lt_one d l.baseLift l.toContinuousMap
      l.projects rfl _).mp rfl w
  · funext z
    change u (l.toContinuousMap _) = u (F.toContinuousMap _)
    rw [hl]

theorem wpUq_exists_lift {G H : Type*} {X : Type} [Group G] [Group H] [TopologicalSpace X]
    [MulAction G X] [MulAction H X]
    (hq : IsQuotientCoveringMap (growthProjection G X) H)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (F : PuncturedDiskLift f) :
    ∃ (d : C(LocalMonodromyDisc 1, GrowthQuotient H X)) (l : PuncturedDiskLift d),
      l.toContinuousMap = F.toContinuousMap ∧ (curveOrbitQuotientDescend hq) ∘ d = f := by
  let h := (curveOrbitDescend_isHomeomorph hq).homeomorph
  let d : C(LocalMonodromyDisc 1, GrowthQuotient H X) :=
    ⟨h.symm ∘ f, h.symm.continuous.comp f.continuous⟩
  refine ⟨d, ⟨F.toContinuousMap, ?_⟩, rfl, ?_⟩
  · funext w
    apply h.injective
    change growthProjection G X (F.toContinuousMap w) = h (h.symm (f (localMonodromyExp 1 zero_lt_one w)))
    rw [h.apply_symm_apply]
    exact congrFun F.projects w
  · funext z
    exact h.apply_symm_apply (f z)

/-- A sufficiently large mapping class group representation admits exactly one
WP-pluriharmonic equivariant map of logarithmic energy growth, measured in the WP completion. -/
theorem existsUnique_wp_equivariant_pluriharmonic_map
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
      (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    let r := growthDeckRepresentation hp e ((mcgWPIsometryHom g).comp ρ)
    let ρbar := (mcgCompletionAction g).comp ρ
    let hs : HasSemisimpleLocalMonodromies hp e ρbar S := by
      intro f hf he a
      exact mcgCompletionAction_isSemisimple _
    ∃! u : MulActionHom (⇑r) X (TeichmullerSpace g),
      IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑u) ∧
      IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs
        (u := fun x => Completion.coe' (u x)) (by
          intro γ x
          change Completion.coe' (u (γ • x)) =
            (growthDeckRepresentation hp e ρbar) γ (Completion.coe' (u x))
          rw [show u (γ • x) = r γ (u x) from u.map_smul' γ x]
          exact (mcgCompletionAction_coe _ _).symm) := by
  letI := wpCompletion_isCATZeroSpace g
  letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
      (TeichmullerSpace g) := teichmullerIsManifold g hg.out
  letI := (instWPIsContMDiffRiemannianBundle g).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  intro r ρbar hs
  let μ := wpUq_deck hp e
  letI act : MulAction (FundamentalGroup (GrowthQuotient G X) x₀) X :=
    MulAction.compHom X μ.toMonoidHom
  have hμ : ∀ (h : FundamentalGroup (GrowthQuotient G X) x₀) (x : X), h • x = μ h • x :=
    fun _ _ => rfl
  have hq := wpUq_cover hp μ hμ
  have hr : ∀ {Z : Type} [MetricSpace Z]
      (σ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z)) γ,
      growthDeckRepresentation hp e σ (μ γ) = σ γ := by
    intro Z _ σ γ
    exact congrArg σ (μ.symm_apply_apply γ)
  obtain ⟨u, -, hpl, hu, hgr⟩ := exists_wp_equivariant_pluriharmonic_map_of_sufficientlyLarge
    S ρ hρ (q := growthProjection G X) isLocalDiffeomorph_quotientMk hq e
    (wpUq_endpoint hp e hμ hq)
  let u' : MulActionHom (⇑r) X (TeichmullerSpace g) := ⟨u, fun γ x => by
    obtain ⟨h, rfl⟩ := μ.surjective γ
    have h1 := u.map_smul' h x
    rw [hμ] at h1
    refine h1.trans ?_
    exact congrArg (fun i : TeichmullerSpace g ≃ᵢ TeichmullerSpace g => i (u x)) (hr _ h).symm⟩
  have hug : ∀ hu' : IsRhoEquivariant (growthDeckRepresentation hp e ρbar)
      (fun x => Completion.coe' (u' x)),
      IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs hu' := by
    intro hu' f hf he F
    obtain ⟨d, l, hl, hd⟩ := wpUq_exists_lift hq F
    exact wpUq_growth hp (curveOrbitQuotientCover hq) μ hμ _ _ (hr _) hu' hu F l hl
      (hgr d (by rw [hd]; exact hf) (by rw [hd]; exact he) l)
  refine ⟨u', ⟨hpl, hug _⟩, ?_⟩
  rintro v ⟨hv, hvg⟩
  refine wp_pluriharmonic_eq_of_logarithmic_growth hp S x₀ e ρ hρ v u' hv hpl ?_
  intro w hw
  rcases hw with h | h
  · subst h
    exact hvg
  · have h' : w = u' := h
    subst h'
    exact hug _

/- scratch

set_option pp.proofs true in
#print IsQuotientCoveringMap.fiberEquivGroup
example {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [MulAction G X] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) {y : Y} (e : p ⁻¹' {y}) [SimplyConnectedSpace X]
    (γ : FundamentalGroup Y y) :
    (hp.fundamentalGroupEquiv e γ).unop • (e : X) = 0 := by
  unfold IsQuotientCoveringMap.fundamentalGroupEquiv
  unfold IsQuotientCoveringMap.fundamentalGroupToMulOpposite
  simp
  trace_state
  sorry
#print IsQuotientCoveringMap
#print IsQuotientCoveringMap.fundamentalGroupEquiv
#print IsQuotientCoveringMap.fundamentalGroupToMulOpposite
#print ContMDiffConstSMul
#print GrowthQuotient
example {E X : Type} {G : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X] :
  IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection G X) := by
  have i : ChartedSpace E (GrowthQuotient G X) := by infer_instance
  show_term have i : ChartedSpace E (GrowthQuotient G X) := by infer_instance
  exact?

-/

