-- lemma_dimensions: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_dimensions_6ca0b833) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson Manifold

/-- A second countable `T0` space is `Type`-small. -/
theorem dimAux_small (X : Type*) [TopologicalSpace X] [T0Space X] [SecondCountableTopology X] :
    Small.{0} X := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable b := hbc.to_subtype
  obtain ⟨φ, hφ⟩ := exists_injective_nat b
  refine small_of_injective (β := Set ℕ) (f := fun x => {n | ∃ s : b, φ s = n ∧ x ∈ s.1}) ?_
  intro x y hxy
  refine (inseparable_iff_forall_isOpen.mpr ?_).eq
  have key : ∀ s ∈ b, x ∈ s ↔ y ∈ s := by
    intro s hs
    have h1 := congrArg (fun A : Set ℕ => φ ⟨s, hs⟩ ∈ A) hxy
    simp only [Set.mem_ofPred_eq, eq_iff_iff] at h1
    constructor
    · intro hx
      obtain ⟨t, ht, hyt⟩ := h1.mp ⟨⟨s, hs⟩, rfl, hx⟩
      rwa [hφ ht] at hyt
    · intro hy
      obtain ⟨t, ht, hxt⟩ := h1.mpr ⟨⟨s, hs⟩, rfl, hy⟩
      rwa [hφ ht] at hxt
  intro U hU
  constructor
  · intro hx
    obtain ⟨s, hs, hxs, hsU⟩ := hb.exists_subset_of_mem_open hx hU
    exact hsU ((key s hs).mp hxs)
  · intro hy
    obtain ⟨s, hs, hys, hsU⟩ := hb.exists_subset_of_mem_open hy hU
    exact hsU ((key s hs).mpr hys)

/-- A proper action on a contractible manifold modelled on a finite-dimensional real
normed space bounds the action dimension, in any universe. -/
theorem dimAux_actdim_le {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [ContractibleSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] :
    actdim G ≤ (Module.finrank ℝ E : ℕ∞) := by
  haveI : Small.{0} X := dimAux_small X
  let e : Shrink.{0} X ≃ X := (equivShrink X).symm
  letI : TopologicalSpace (Shrink.{0} X) := TopologicalSpace.induced e inferInstance
  let h : Shrink.{0} X ≃ₜ X := e.toHomeomorphOfIsInducing ⟨rfl⟩
  haveI : T2Space (Shrink.{0} X) := h.symm.t2Space
  haveI : SecondCountableTopology (Shrink.{0} X) := h.secondCountableTopology
  haveI : ContractibleSpace (Shrink.{0} X) := h.contractibleSpace
  haveI : Nonempty X := inferInstance
  haveI : Nonempty (Shrink.{0} X) := h.nonempty
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  letI c1 : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) E :=
    L.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  letI c2 : ChartedSpace X (Shrink.{0} X) := h.isOpenEmbedding.singletonChartedSpace
  letI c3 : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) X :=
    ChartedSpace.comp (Fin (Module.finrank ℝ E) → ℝ) E X
  letI c4 : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) (Shrink.{0} X) :=
    ChartedSpace.comp (Fin (Module.finrank ℝ E) → ℝ) X (Shrink.{0} X)
  letI : MulAction G (Shrink.{0} X) := Equiv.mulAction G e
  have hsm : ∀ (a : G) (y : Shrink.{0} X), a • y = h.symm (a • h y) := fun a y => rfl
  haveI : ContinuousConstSMul G (Shrink.{0} X) := ⟨fun a => by
    simp only [hsm]
    exact h.symm.continuous.comp ((continuous_const_smul a).comp h.continuous)⟩
  haveI : ProperlyDiscontinuousSMul G (Shrink.{0} X) := ⟨fun {K K'} hK hK' => by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hK.image h.continuous) (hK'.image h.continuous)).subset ?_
    rintro a ⟨y, ⟨k, hk, rfl⟩, hy⟩
    refine ⟨h (a • k), ⟨h k, ⟨k, hk, rfl⟩, ?_⟩, ⟨_, hy, rfl⟩⟩
    simp [hsm]⟩
  exact actdim_le (G := G) (X := Shrink.{0} X)

theorem dimAux_qi {A B C D : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [PseudoMetricSpace C] [PseudoMetricSpace D] (e1 : A ≃ᵢ B) {f : B → C} {L K : ℝ}
    (hq : Metric.IsQuasiIsometry L K f) (e2 : C ≃ᵢ D) : Metric.IsQuasiIsometric A D :=
  (e2.isQuasiIsometry.comp (hq.comp e1.isQuasiIsometry)).isQuasiIsometric

/-- The obstructor dimension of a torsion-free finite-index subgroup of the mapping class
group is `6g - 6`. -/
theorem dimAux_obdim_subgroup {g : ℕ} (hg : 2 ≤ g) (H : Subgroup (MappingClassGroup g))
    [H.FiniteIndex] [Group.FG H] :
    obdim H = ((6 * g - 6 : ℕ) : ℕ∞) := by
  haveI := mcg_fg g hg
  have hG := mcg_obdim_eq g hg
  obtain ⟨S, hS⟩ := Group.exists_isFiniteSymmGenSet (MappingClassGroup g)
  obtain ⟨T, hT⟩ := Group.exists_isFiniteSymmGenSet H
  obtain ⟨L, C, hq⟩ := PaperLib.Group.exists_isQuasiIsometry_subtype_of_finiteIndex H hT hS
  -- end counts of the ambient group
  have hGfin : ¬ Finite (MappingClassGroup g) := by
    intro hf
    unfold obdim at hG
    rw [dif_pos hf] at hG
    have : (0 : ℕ∞) = ((6 * g - 6 : ℕ) : ℕ∞) := hG
    have h2 : (0 : ℕ) = 6 * g - 6 := by exact_mod_cast this
    omega
  have hG2 : Group.groupEndCount (MappingClassGroup g) ≠ 2 := by
    intro he
    unfold obdim at hG
    rw [dif_neg hGfin, dif_pos he] at hG
    have : (1 : ℕ∞) = ((6 * g - 6 : ℕ) : ℕ∞) := hG
    have h2 : (1 : ℕ) = 6 * g - 6 := by exact_mod_cast this
    omega
  have hG0 : Group.groupEndCount (MappingClassGroup g) ≠ 0 := fun h0 =>
    hGfin (Group.groupEndCount_eq_zero_iff_finite.mp h0)
  have hends : Group.groupEndCount H = Group.groupEndCount (MappingClassGroup g) := by
    haveI : Fact (Subgroup.closure T = ⊤) := ⟨hT.2.2.2⟩
    haveI : Fact (Subgroup.closure S = ⊤) := ⟨hS.2.2.2⟩
    refine Group.groupEndCount_eq_of_isQuasiIsometric_withWordDist hT.1 hS.1 ?_
    have e1 : @IsometryEquiv H (Group.WithWordDist T)
        hT.wordMetricSpace.toPseudoEMetricSpace _ := hT.wordMetricEquivWithWordDist
    have e2 : @IsometryEquiv (MappingClassGroup g) (Group.WithWordDist S)
        hS.wordMetricSpace.toPseudoEMetricSpace _ := hS.wordMetricEquivWithWordDist
    exact @dimAux_qi _ _ _ _ _ hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace _
      (@IsometryEquiv.symm _ _ hT.wordMetricSpace.toPseudoEMetricSpace _ e1) _ _ _ hq e2
  rw [← hG]
  refine obdim_eq_of_quasiIsometry hT hS ⟨_, L, C, hq⟩ ?_ ?_
  · rw [hends]; simp [hG0, hG2]
  · simp [hG0, hG2]

/-- The quotient of the contractible complex manifold by the finite-index subgroup
has complex dimension at least that of the Teichmüller quotient. The dimensions
of the quotients are the ranks of their respective complex chart models.
The finite-index inclusion gives the word-metric quasi-isometry used to compare
obstructor dimensions; this is not an extra hypothesis on the action. -/
theorem moduli_complexDimension_le_quotient
    {g : ℕ} (hg : 2 ≤ g) (H : Subgroup (MappingClassGroup g))
    [H.FiniteIndex] [IsMulTorsionFree H]
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [ContractibleSpace X] [MulAction (MappingClassGroup g) X]
    [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ (MappingClassGroup g) X] :
    let M := MulAction.orbitRel.Quotient H X
    let M' := MulAction.orbitRel.Quotient H (TeichmullerSpace g)
    (3 * g - 3 = Module.finrank ℂ (TeichmullerComplexModel g)) ∧
      Module.finrank ℂ (TeichmullerComplexModel g) ≤ Module.finrank ℂ E := by
  intro M M'
  have h1 : Module.finrank ℂ (TeichmullerComplexModel g) = 3 * g - 3 := by simp
  refine ⟨h1.symm, ?_⟩
  rw [h1]
  haveI := mcg_fg g hg
  haveI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  have hob := dimAux_obdim_subgroup hg H
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  haveI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  haveI : ContinuousConstSMul H X := ⟨fun a =>
    (ContMDiffConstSMul.contMDiff_const_smul (I := modelWithCornersSelf ℂ E) (n := ⊤)
      (a : MappingClassGroup g)).continuous⟩
  haveI : ProperlyDiscontinuousSMul H X := ⟨fun {K K'} hK hK' => by
    refine Set.Finite.of_finite_image (f := Subtype.val)
      ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := MappingClassGroup g)
        hK hK').subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨a, ha, rfl⟩
    exact ha⟩
  have hact : actdim H ≤ (Module.finrank ℝ E : ℕ∞) := dimAux_actdim_le (G := H) (E := E) (X := X)
  have hle := (obdim_le_actdim H).trans hact
  rw [hob, finrank_real_of_complex] at hle
  have : 6 * g - 6 ≤ 2 * Module.finrank ℂ E := by exact_mod_cast hle
  omega