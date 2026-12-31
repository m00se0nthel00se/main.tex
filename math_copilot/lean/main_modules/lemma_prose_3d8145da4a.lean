-- lemma_prose_3d8145da4a: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3d8145da4a_ec4b9f4f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson Topology
open scoped Manifold

theorem hrStandingMap_cwType {M E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] : CWType M := by
  obtain ⟨K, topology, cells, hausdorff, _, ⟨equiv⟩⟩ :=
    exists_countable_cw_homotopyEquiv_of_complexManifold (E := E) (M := M)
  letI := topology
  exact ⟨⟨K, topology, hausdorff, Set.univ, cells,
    ⟨equiv.trans (Homeomorph.Set.univ K).symm.toHomotopyEquiv⟩⟩⟩

/-- The standing descended map is a homotopy equivalence when the source has
contractible universal cover. Its induced fundamental-group map identifies the
same deck group on both sides, and the target cover is Teichmüller space. -/
theorem hrPluriharmonicDescent_exists_homotopyEquiv
    {g : ℕ} [Fact (2 ≤ g)] (H : Subgroup (MappingClassGroup g))
    [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    ∃ e : ContinuousMap.HomotopyEquiv (GrowthQuotient H X) (hrTeichQuotient H),
      e.toFun = (hrPluriharmonicDescent H S x).map := by
  let sourceCover : IsQuotientCoveringMap (growthProjection H X) H := hrSourceCovering H
  let targetCover : IsQuotientCoveringMap (hrTeichProjection H) H := hrTeichCovering H
  let teichHomeomorph := (teichmuller_contractible g (Fact.out : 2 ≤ g)).some
  letI : ContractibleSpace (TeichmullerSpace g) := teichHomeomorph.contractibleSpace
  letI : PathConnectedSpace (GrowthQuotient H X) :=
    sourceCover.surjective.pathConnectedSpace sourceCover.continuous
  letI : PathConnectedSpace (hrTeichQuotient H) :=
    targetCover.surjective.pathConnectedSpace targetCover.continuous
  let descended := hrPluriharmonicDescent H S x
  let liftPoint : {t : TeichmullerSpace g //
      hrTeichProjection H t = descended.map (growthProjection H X x)} :=
    ⟨descended.lift x, (congrFun descended.commutes x).symm⟩
  have weak : descended.map.IsWeakHomotopyEquivalence := by
    apply ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ
      (x := growthProjection H X x) rfl
    intro degree
    cases degree with
    | zero =>
      apply (HomotopyGroup.bijective_map_iff_bijective_mapOfEq descended.map rfl).2
      let sourceDeck := sourceCover.fundamentalGroupEquiv ⟨x, rfl⟩
      let targetDeck := targetCover.fundamentalGroupEquiv liftPoint
      have commute : ⇑targetDeck ∘ FundamentalGroup.map descended.map (growthProjection H X x)
          = ⇑sourceDeck :=
        funext fun loop ↦ descended.fundamentalGroup_identity loop liftPoint rfl
      have bijective := (targetDeck.bijective.of_comp_iff'
        (FundamentalGroup.map descended.map (growthProjection H X x))).1
        (commute ▸ sourceDeck.bijective)
      simpa [FundamentalGroup.mapOfEq] using bijective
    | succ degree =>
      letI : Subsingleton (HomotopyGroup (Fin (degree + 2)) (GrowthQuotient H X)
          (growthProjection H X x)) :=
        (sourceCover.isCoveringMap.homotopyGroupPiMulEquiv x degree).symm.injective.subsingleton
      letI : Subsingleton (HomotopyGroup (Fin (degree + 2)) (hrTeichQuotient H)
          (descended.map (growthProjection H X x))) := by
        rw [← liftPoint.property]
        exact (targetCover.isCoveringMap.homotopyGroupPiMulEquiv liftPoint.val degree).symm.injective.subsingleton
      exact Function.bijective_of_subsingleton' _
  letI : SecondCountableTopology (GrowthQuotient H X) := by
    obtain ⟨dim, embed, hembed, _⟩ := S.exists_kahler_form
    letI : SecondCountableTopology (ComplexProjectiveSpace dim) := by
      change SecondCountableTopology (Quotient (MulAction.orbitRel
        (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : EuclideanSpace ℂ (Fin (dim + 1))) 1)))
      exact ContinuousConstSMul.secondCountableTopology
    exact hembed.secondCountableTopology
  letI : SecondCountableTopology (TeichmullerSpace g) := teichHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (hrTeichQuotient H) :=
    targetCover.isOpenQuotientMap.secondCountableTopology
  letI : ProperlyDiscontinuousSMul H (TeichmullerSpace g) := hrTeichProper (H := H)
  letI : ContinuousConstSMul H (TeichmullerSpace g) := targetCover.toContinuousConstSMul
  letI : IsCancelSMul H (TeichmullerSpace g) := targetCover.isCancelSMul
  letI : LocallyCompactSpace (TeichmullerSpace g) := hrTeichLocallyCompact
  letI := hrTeichQuotientComplex (H := H)
  letI : CWType (GrowthQuotient H X) := hrStandingMap_cwType (E := E)
  letI : CWType (hrTeichQuotient H) := hrStandingMap_cwType (E := TeichmullerComplexModel g)
  exact ⟨weak.homotopyEquiv, weak.homotopyEquiv_toFun⟩