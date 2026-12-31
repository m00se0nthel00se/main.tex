-- definition_prose_855e7ba4a5: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_855e7ba4a5_f1a713a4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti CategoryTheory Manifold

open scoped Manifold

/-- The real left regular representation of the deck group. -/
noncomputable abbrev realRegularRep (G : Type) [Group G] : Rep ℝ G :=
  Rep.of (Representation.ofMulAction ℝ G G)

/-- The carrier of `𝓜' = 𝒯/H`. -/
abbrev teichmullerSubgroupQuotient {g : ℕ} (H : Subgroup (MappingClassGroup g)) :=
  MulAction.orbitRel.Quotient H (TeichmullerSpace g)

local instance teichmullerSubgroupProperlyDiscontinuous {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) : ProperlyDiscontinuousSMul H (TeichmullerSpace g) := by
  letI := mcg_properlyDiscontinuousSMul (Fact.out : 2 ≤ g)
  infer_instance

local instance teichmullerSubgroupIsCancelSMul {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] :
    IsCancelSMul H (TeichmullerSpace g) := by
  letI := teichmullerSubgroupProperlyDiscontinuous H
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun a x ha => ?_
  let b : MulAction.stabilizer H x := ⟨a, ha⟩
  letI : Finite (MulAction.stabilizer H x) := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  obtain ⟨n, hn, hb⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite b)
  have hp : a ^ n = 1 := congrArg Subtype.val hb
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right a) (by simpa using hp)

local instance teichmullerSubgroupSmoothAction {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) :
    letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
    ContMDiffConstSMul 𝓘(ℂ, TeichmullerComplexModel g) ⊤ H (TeichmullerSpace g) := by
  letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
  letI := teichmullerIsManifold g (Fact.out : 2 ≤ g)
  exact ⟨fun a => (mcg_smul_mdifferentiable (Fact.out : 2 ≤ g) a.val).contMDiff⟩

local instance teichmullerSubgroupContinuousAction {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) : ContinuousConstSMul H (TeichmullerSpace g) := by
  letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
  exact ⟨fun a => (mcg_smul_mdifferentiable (Fact.out : 2 ≤ g) a.val).continuous⟩

local instance teichmullerSubgroupLocallyCompact {g : ℕ} [Fact (2 ≤ g)] :
    LocallyCompactSpace (TeichmullerSpace g) := by
  letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
  exact ChartedSpace.locallyCompactSpace (TeichmullerComplexModel g) _

/-- The atlas on `𝓜'` descended from Teichmüller space. -/
noncomputable abbrev teichmullerSubgroupChartedSpace {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] :
    ChartedSpace (TeichmullerComplexModel g) (teichmullerSubgroupQuotient H) := by
  letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
  exact MulAction.instChartedSpaceQuotient

/-- The quotient projection `𝒯 → 𝓜'`, bundled as a continuous map. -/
def teichmullerSubgroupProjection {g : ℕ} (H : Subgroup (MappingClassGroup g)) :
    TopCat.of (TeichmullerSpace g) ⟶ TopCat.of (teichmullerSubgroupQuotient H) :=
  TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel H (TeichmullerSpace g)), continuous_quot_mk⟩

/-- The descended complex manifold structure. -/
local instance teichmullerSubgroupIsManifold {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] :
    letI := teichmullerSubgroupChartedSpace H
    IsManifold 𝓘(ℂ, TeichmullerComplexModel g) ⊤ (teichmullerSubgroupQuotient H) := by
  letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
  letI := teichmullerIsManifold g (Fact.out : 2 ≤ g)
  exact TauCeti.instIsManifoldQuotient (G := H) (M := TeichmullerSpace g)
    (I := 𝓘(ℂ, TeichmullerComplexModel g)) (n := ⊤)

/-- The quotient projection is locally biholomorphic in the descended atlas. -/
theorem teichmullerSubgroupProjection_isLocalDiffeomorph {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] :
    letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
    letI := teichmullerSubgroupChartedSpace H
    IsLocalDiffeomorph 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, TeichmullerComplexModel g) ⊤
      (teichmullerSubgroupProjection H) := by
  letI := teichmullerChartedSpace g (Fact.out : 2 ≤ g)
  letI := teichmullerIsManifold g (Fact.out : 2 ≤ g)
  exact isLocalDiffeomorph_quotientMk

/-- The canonical quotient-covering datum used in the local system construction. -/
abbrev teichmullerSubgroupCovering {g : ℕ} [Fact (2 ≤ g)] (H : Subgroup (MappingClassGroup g))
    [IsMulTorsionFree H] : IsQuotientCoveringMap (teichmullerSubgroupProjection H) H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The source of the quotient covering is simply connected. -/
theorem teichmullerSubgroupCovering_simplyConnected {g : ℕ} [Fact (2 ≤ g)] :
    SimplyConnectedSpace (TeichmullerSpace g) := by
  obtain ⟨e⟩ := teichmuller_contractible g (Fact.out : 2 ≤ g)
  haveI : ContractibleSpace (TeichmullerSpace g) := e.contractibleSpace
  infer_instance

/-- The local system on `𝒯/H` associated to the left regular real representation.
The construction for a torsion-free finite-index `H` does not use its index. -/
noncomputable def teichmullerRegularLocalSystem {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] :
    LocalCoefficientSystem ℝ (TopCat.of (teichmullerSubgroupQuotient H)) :=
  (teichmullerSubgroupCovering H).associatedLocalSystem ℝ (realRegularRep H)

/-- A sheet identifies the fiber with the real group algebra. -/
noncomputable def teichmullerRegularFiberIso {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H]
    {x : FundamentalGroupoid (teichmullerSubgroupQuotient H)}
    (e : (teichmullerSubgroupProjection H) ⁻¹' {x.as}) :
    (teichmullerRegularLocalSystem H).obj x ≅ ModuleCat.of ℝ (MonoidAlgebra ℝ H) :=
  (teichmullerSubgroupCovering H).associatedLocalSystemFiberIso ℝ (realRegularRep H) e

/-- In sheet coordinates the deck action sends `e_δ` to `e_(γδ)`. -/
theorem teichmullerRegularLocalSystem_fiber {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H]
    {x : FundamentalGroupoid (teichmullerSubgroupQuotient H)}
    (e : (teichmullerSubgroupProjection H) ⁻¹' {x.as}) (γ δ : H) :
    letI := (teichmullerSubgroupCovering H).mulActionFiber x.as
    (teichmullerRegularFiberIso H (γ • e)).hom.hom
      ((teichmullerRegularFiberIso H e).inv.hom (MonoidAlgebra.single δ 1)) =
        MonoidAlgebra.single (γ * δ) 1 := by
  letI := (teichmullerSubgroupCovering H).mulActionFiber x.as
  have key : (teichmullerRegularFiberIso H (γ • e)).hom.hom
      ((realRegularRep H).coinvariantsTensorMk
        (Rep.of ((teichmullerSubgroupCovering H).fiberRepresentation ℝ x.as))
        (MonoidAlgebra.single δ 1) (Finsupp.single e 1)) =
      (realRegularRep H).ρ γ (MonoidAlgebra.single δ 1) := by
    let h := teichmullerSubgroupCovering H
    change (h.associatedLocalSystemFiberIso ℝ (realRegularRep H) (γ • e)).hom.hom _ = _
    rw [h.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk]
    have he : h.fiberEquivGroup (γ • e) e = γ⁻¹ :=
      (h.fiberEquivGroup_eq_iff (γ • e) e γ⁻¹).2 (inv_smul_smul γ (e : TeichmullerSpace g)).symm
    rw [he, inv_inv, one_smul]
  have hinv : (teichmullerRegularFiberIso H e).inv.hom (MonoidAlgebra.single δ 1) =
      (realRegularRep H).coinvariantsTensorMk
        (Rep.of ((teichmullerSubgroupCovering H).fiberRepresentation ℝ x.as))
        (MonoidAlgebra.single δ 1) (Finsupp.single e 1) :=
    IsQuotientCoveringMap.associatedLocalSystemFiberIso_inv_apply (teichmullerSubgroupCovering H) ℝ
      (realRegularRep H) e _
  rw [hinv, key]
  exact Representation.ofMulAction_single γ δ (1 : ℝ)

/-- With the coordinate sheet fixed at `e`, the class of `a ⊗ [γ • e]`
is sent to `ρ(γ⁻¹) a`. -/
theorem teichmullerRegularFiberIso_coinvariantsTensorMk {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H]
    {x : FundamentalGroupoid (teichmullerSubgroupQuotient H)}
    (e : (teichmullerSubgroupProjection H) ⁻¹' {x.as}) (γ : H) (a : realRegularRep H) :
    letI := (teichmullerSubgroupCovering H).mulActionFiber x.as
    (teichmullerRegularFiberIso H e).hom.hom
      (Rep.coinvariantsTensorMk (realRegularRep H)
        (Rep.of ((teichmullerSubgroupCovering H).fiberRepresentation ℝ x.as))
        a (Finsupp.single (γ • e) 1)) = (realRegularRep H).ρ γ⁻¹ a := by
  let h := teichmullerSubgroupCovering H
  letI := h.mulActionFiber x.as
  change (h.associatedLocalSystemFiberIso ℝ (realRegularRep H) e).hom.hom _ = _
  rw [h.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk]
  have he : h.fiberEquivGroup e (γ • e) = γ := (h.fiberEquivGroup_eq_iff e _ γ).2 rfl
  rw [he, one_smul]

/-- The finite-index subgroup `Γ'` is infinite. -/
theorem teichmullerFiniteIndexSubgroup_infinite {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (MappingClassGroup g)) [Subgroup.FiniteIndex H] [IsMulTorsionFree H] :
    Infinite H := by
  haveI : Fact (2 ≤ g) := ⟨hg⟩
  have hinf : Infinite (MappingClassGroup g) := by
    obtain ⟨a, -, b, -, ha, -⟩ := mcg_top_isSufficientlyLarge (g := g)
    obtain ⟨c, hc⟩ : ∃ c : ℝ → UniformSpace.Completion (TeichmullerSpace g),
        Metric.IsAxis (mcgCompletionAction g a) c :=
      (pseudoAnosov_wp_exists_axis a ha).elim fun γ hγ => ⟨_, hγ⟩
    have hτ : 0 < Metric.translationLength (mcgCompletionAction g a) :=
      (pseudoAnosov_wp_isHyperbolic a ha).2
    obtain ⟨hline, hshift⟩ := hc
    have hpow : ∀ n : ℕ, ((mcgCompletionAction g a) ^ n) (c 0) =
        c (0 + n * Metric.translationLength (mcgCompletionAction g a)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', IsometryEquiv.mul_apply, ih, hshift]
        congr 1
        push_cast
        ring
    rw [← not_finite_iff_infinite]
    intro hfin
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite a)
    have h1 : (mcgCompletionAction g a) ^ n = 1 := by rw [← map_pow, hn1, map_one]
    have h2 := hpow n
    rw [h1, IsometryEquiv.coe_one, id_eq, zero_add] at h2
    have h3 := hline 0 (n * Metric.translationLength (mcgCompletionAction g a))
    have hpos' : (0 : ℝ) < n * Metric.translationLength (mcgCompletionAction g a) := by
      positivity
    rw [← h2, dist_self, zero_sub, abs_neg, abs_of_pos hpos'] at h3
    exact hpos'.ne h3
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact absurd ((Subgroup.finite_iff_finite_and_finiteIndex H).mpr ⟨hfin, inferInstance⟩)
    (not_finite_iff_infinite.mpr hinf)

/-- The regular basis consists of point masses permuted by left translation, so the
regular module of an infinite group is infinite-dimensional. -/
theorem realRegularRep_not_finiteDimensional (G : Type) [Group G] :
    (∀ δ : G, (MonoidAlgebra.basis G ℝ δ).coeff = Finsupp.single δ (1 : ℝ)) ∧
    (∀ γ δ : G, (realRegularRep G).ρ γ (MonoidAlgebra.basis G ℝ δ) =
      MonoidAlgebra.basis G ℝ (γ * δ)) ∧
    (Infinite G → ¬ FiniteDimensional ℝ (realRegularRep G)) := by
  refine ⟨fun δ => ?_, fun γ δ => ?_, fun hinf h => ?_⟩
  · rw [MonoidAlgebra.basis_apply]
    rfl
  · simp only [MonoidAlgebra.basis_apply]
    exact Representation.ofMulAction_single γ δ (1 : ℝ)
  · change Module.Finite ℝ (MonoidAlgebra ℝ G) at h
    exact (Module.Finite.finite_basis (MonoidAlgebra.basis G ℝ)).not_infinite hinf

/-- The real coefficient module for `Γ'` is infinite-dimensional. -/
theorem teichmullerRegularModule_infiniteDimensional {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (MappingClassGroup g)) [Subgroup.FiniteIndex H] [IsMulTorsionFree H] :
    ¬ FiniteDimensional ℝ (realRegularRep H) :=
  (realRegularRep_not_finiteDimensional H).2.2 (teichmullerFiniteIndexSubgroup_infinite hg H)

/-

#check @IsQuotientCoveringMap.associatedLocalSystemFiberIso
#check @IsQuotientCoveringMap.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk
#check @IsQuotientCoveringMap.fiberEquivGroup_eq_iff
#check @IsQuotientCoveringMap.associatedLocalSystem
#check @pseudoAnosov_wp_exists_axis
#check @pseudoAnosov_wp_isHyperbolic
#check @isPseudoAnosov_iff
#check @mcg_top_isSufficientlyLarge
#check @Metric.IsHyperbolic
#check @TauCeti.instIsManifoldQuotient
#check @MulAction.instChartedSpaceQuotient
#print IsQuotientCoveringMap.associatedLocalSystemFiberIso
#print Metric.IsAxis
#print Metric.IsHyperbolic
#print Metric.IsSemisimple
#check @IsQuotientCoveringMap.associatedLocalSystemFiberIso_inv_apply
#check @IsQuotientCoveringMap.associatedLocalSystemFiberIso_inv
#check @IsQuotientCoveringMap.associatedLocalSystemFiberIso_hom_apply
#check @Rep.coinvariantsTensorMk
#check @IsQuotientCoveringMap.associatedLocalSystemFiberIso_inv_apply
#print Metric.IsAxis

#check (Nat.zero_le)

#check Nat.succ_le_iff

-/
