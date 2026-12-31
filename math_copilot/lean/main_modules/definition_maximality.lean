-- definition_maximality: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_maximality_3936f146) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

universe v u w

attribute [local instance] diskLiftingComplexField diskLiftingComplexNormedSpace
  diskLiftingComplexFiniteDimensional diskLiftingComplexMetric diskLiftingComplexTopology
  diskLiftingComplexChart diskLiftingOpenChart diskLiftingOpenManifold

variable {E X : Type} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold (modelWithCornersSelf ℂ E) ⊤ X] [ConnectedSpace X]
  [Group G] {S : SmoothQuasiProjectiveStructure E X}

noncomputable def maximalityDiskCenter : unitDiskOpen :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- A holomorphic disk through the boundary of the chosen projective compactification.
The punctured restriction is recorded as a lift along the open analytic inclusion.
Holomorphicity on the whole disk is tested in the ambient projective manifold so that
this also applies to singular compactifications. -/
structure AnalyticBoundaryDisk (C : QPCompactification S) where
  disk : unitDiskOpen → C.analyticSpace
  disk_holomorphic : C.IsHolomorphic (F := ℂ) disk
  punctured : puncturedUnitDiskOpen → X
  holomorphic : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) punctured
  agrees : ∀ z : puncturedUnitDiskOpen,
    C.inclusion (punctured z) = disk (puncturedUnitDiskPoint z)
  center_outside : disk maximalityDiskCenter ∉ Set.range C.inclusion

noncomputable def AnalyticBoundaryDisk.restriction {C : QPCompactification S}
    (a : AnalyticBoundaryDisk C) : ContinuousMap (LocalMonodromyDisc 1) X :=
  ⟨a.punctured, a.holomorphic.continuous⟩

/-- Maximality for the given compactification tests the positive meridian after
transport to `x₀`. All connecting paths are tested, since changing the path only
conjugates the element. -/
def IsMaximalForAnalyticInclusion (C : QPCompactification S)
    {x₀ : X} (ρ : FundamentalGroup X x₀ →* G) : Prop :=
  ∀ (a : AnalyticBoundaryDisk C)
    (δ : Path (a.restriction (localMeridianPoint 1 zero_lt_one)) x₀),
    ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (localMeridianClass zero_lt_one a.restriction)) ≠ 1

abbrev QPCompactification.BoundaryDisk (C : QPCompactification S) :=
  AnalyticBoundaryDisk C

/-- Maximality relative to the chosen projective compactification. -/
abbrev QPCompactification.IsMaximal (C : QPCompactification S)
    {x₀ : X} (ρ : FundamentalGroup X x₀ →* G) : Prop :=
  IsMaximalForAnalyticInclusion C ρ

theorem isMaximalForAnalyticInclusion_comp_iff (C : QPCompactification S)
    {x₀ : X} (ρ : FundamentalGroup X x₀ →* G) :
    IsMaximalForAnalyticInclusion C ρ ↔
      ∀ (a : AnalyticBoundaryDisk C)
        (δ : Path (a.restriction (localMeridianPoint 1 zero_lt_one)) x₀),
        ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (localMeridianClass zero_lt_one a.restriction)) ≠ 1 := Iff.rfl

/-- Transport a fundamental-group representation to the left deck group of a universal
quotient covering, using inversion to pass to the opposite group. -/
noncomputable def maximalityDeckRepresentation {U : Type u} {P : Type w} {B : Type}
    [TopologicalSpace U] [TopologicalSpace B] [Group P] [MulAction P U] [SimplyConnectedSpace U]
    {p : U → B} (hp : IsQuotientCoveringMap p P) {x₀ : B} (e₀ : p ⁻¹' {x₀})
    (ρ : FundamentalGroup B x₀ →* G) : P →* G :=
  ρ.comp ((MulEquiv.inv' P).trans (hp.fundamentalGroupEquiv e₀).symm).toMonoidHom

/-- Transporting a loop along a path `δ` corresponds, under the endpoint deck homomorphism,
to replacing the lift `e₀` by its monodromy along the reversed path. -/
theorem maximalityDeck_transport_aux {B U P : Type*} [TopologicalSpace B] [TopologicalSpace U]
    [Group P] [MulAction P U] {p : U → B} (hp : IsQuotientCoveringMap p P)
    {x₀ x₁ : B} (e₀ : p ⁻¹' {x₀}) (δ : Path x₁ x₀) (γ : FundamentalGroup B x₁) :
    hp.fundamentalGroupToMulOpposite e₀ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ γ) =
      hp.fundamentalGroupToMulOpposite
        (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ.symm) e₀) γ := by
  rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_iff]
  set e := hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ.symm) e₀ with he
  have h1 : (FundamentalGroup.fundamentalGroupMulEquivOfPath δ γ).asHom =
      (Path.Homotopic.Quotient.mk δ.symm).trans
        (γ.asHom.trans (Path.Homotopic.Quotient.mk δ)) := by
    rfl
  have h2 : hp.isCoveringMap.monodromy γ.asHom e =
      hp.toPermFiber x₁ (hp.fundamentalGroupToMulOpposite e γ).unop e := by
    apply Subtype.ext
    rw [IsQuotientCoveringMap.toPermFiber_apply_apply_coe,
      hp.unop_fundamentalGroupToMulOpposite_smul]
  have h3 : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ) e = e₀ := by
    rw [he, ← IsCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, IsCoveringMap.monodromy_refl, id]
  rw [h1, IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply, ← he, h2,
    hp.monodromy_toPermFiber, h3, IsQuotientCoveringMap.toPermFiber_apply_apply_coe]

/-- The deck representation evaluated on the endpoint deck element of a loop is the inverse
of the representation evaluated on the loop. -/
theorem maximalityDeckRepresentation_unop_fundamentalGroupToMulOpposite
    {U : Type u} {P : Type w} {B : Type}
    [TopologicalSpace U] [TopologicalSpace B] [Group P] [MulAction P U] [SimplyConnectedSpace U]
    {p : U → B} (hp : IsQuotientCoveringMap p P) {x₀ : B} (e₀ : p ⁻¹' {x₀})
    (ρ : FundamentalGroup B x₀ →* G) (γ : FundamentalGroup B x₀) :
    maximalityDeckRepresentation hp e₀ ρ (hp.fundamentalGroupToMulOpposite e₀ γ).unop =
      (ρ γ)⁻¹ := by
  have h : MulOpposite.op (hp.fundamentalGroupToMulOpposite e₀ γ).unop⁻¹ =
      hp.fundamentalGroupEquiv e₀ γ⁻¹ := by
    rw [MulOpposite.op_inv, MulOpposite.op_unop, map_inv]
    rfl
  simp only [maximalityDeckRepresentation, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_trans, Function.comp_apply, MulEquiv.inv'_apply]
  rw [h, MulEquiv.symm_apply_apply, map_inv]

/-- The maximality test for a single punctured disk, in path form and in deck form. -/
theorem maximalityDeck_pointwise_iff
    {U P : Type} [TopologicalSpace U] [Group P] [MulAction P U] [SimplyConnectedSpace U]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel P U)) P)
    {x₀ : MulAction.orbitRel.Quotient P U}
    (ρ : FundamentalGroup (MulAction.orbitRel.Quotient P U) x₀ →* G)
    (e₀ : (Quotient.mk (MulAction.orbitRel P U)) ⁻¹' {x₀})
    (f : C(LocalMonodromyDisc 1, MulAction.orbitRel.Quotient P U)) :
    (∀ δ : Path (f (localMeridianPoint 1 zero_lt_one)) x₀,
        ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (localMeridianClass zero_lt_one f)) ≠ 1) ↔
      ∀ e : (Quotient.mk (MulAction.orbitRel P U)) ⁻¹' {f (localMeridianPoint 1 zero_lt_one)},
        maximalityDeckRepresentation hp e₀ ρ (localMonodromy hp zero_lt_one f e) ≠ 1 := by
  have key : ∀ δ : Path (f (localMeridianPoint 1 zero_lt_one)) x₀,
      maximalityDeckRepresentation hp e₀ ρ (localMonodromy hp zero_lt_one f
        (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ.symm) e₀)) =
      (ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (localMeridianClass zero_lt_one f)))⁻¹ := by
    intro δ
    show maximalityDeckRepresentation hp e₀ ρ (hp.fundamentalGroupToMulOpposite
      (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ.symm) e₀)
      (localMeridianClass zero_lt_one f)).unop = _
    rw [← maximalityDeck_transport_aux,
      maximalityDeckRepresentation_unop_fundamentalGroupToMulOpposite]
  constructor
  · intro h e he
    let δ : Path (f (localMeridianPoint 1 zero_lt_one)) x₀ := PathConnectedSpace.somePath _ _
    have hc := (maximalityDeckRepresentation hp e₀ ρ).map_isConj
      (localMonodromy_change_lift hp zero_lt_one f
        (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ.symm) e₀) e)
    rw [he, isConj_one_left, key, inv_eq_one] at hc
    exact h δ hc
  · intro h δ hδ
    apply h (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ.symm) e₀)
    rw [key, hδ, inv_one]

/-- The equivalent maximality test in a universal quotient covering, with the
representation transported to the deck group. -/
theorem isMaximalForAnalyticInclusion_deck_iff
    {U P : Type} [TopologicalSpace U] [Group P] [MulAction P U] [SimplyConnectedSpace U]
    [ChartedSpace E (MulAction.orbitRel.Quotient P U)]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ (MulAction.orbitRel.Quotient P U)]
    [ConnectedSpace (MulAction.orbitRel.Quotient P U)]
    {S' : SmoothQuasiProjectiveStructure E (MulAction.orbitRel.Quotient P U)}
    (C : QPCompactification S')
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel P U)) P)
    {x₀ : MulAction.orbitRel.Quotient P U}
    (ρ : FundamentalGroup (MulAction.orbitRel.Quotient P U) x₀ →* G)
    (e₀ : (Quotient.mk (MulAction.orbitRel P U)) ⁻¹' {x₀}) :
    IsMaximalForAnalyticInclusion C ρ ↔
      ∀ (a : AnalyticBoundaryDisk C)
        (e : (Quotient.mk (MulAction.orbitRel P U)) ⁻¹'
          {a.restriction (localMeridianPoint 1 zero_lt_one)}),
        maximalityDeckRepresentation hp e₀ ρ (localMonodromy hp zero_lt_one a.restriction e) ≠ 1 :=
  forall_congr' fun a => maximalityDeck_pointwise_iff hp ρ e₀ a.restriction