-- lemma_u_is_high_rank: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_u_is_high_rank_55ad5a0e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson Topology
open scoped Manifold

attribute [local instance] hrTeichProper hrTeichContinuous hrTeichFree hrTeichLocallyCompact

/-- A compact manifold is second countable, so complex projective space is. -/
theorem hrHighRank_projectiveSpace_secondCountable (n : ℕ) :
    SecondCountableTopology (ComplexProjectiveSpace n) :=
  ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexProjectiveSpace n)

/-- A smooth quasiprojective structure embeds the manifold in a projective space, so the
manifold is second countable. -/
theorem hrHighRank_quasiProjective_secondCountable {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M] (S : SmoothQuasiProjectiveStructure E M) :
    SecondCountableTopology M := by
  obtain ⟨n, ι, hι, -⟩ := S.exists_kahler_form
  have := hrHighRank_projectiveSpace_secondCountable n
  exact hι.secondCountableTopology

/-- Teichmüller space is homeomorphic to a Euclidean space, so its quotient by `H` is second
countable. -/
theorem hrHighRank_teichQuotient_secondCountable {g : ℕ} [hg : Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) :
    SecondCountableTopology (hrTeichQuotient H) := by
  have : SecondCountableTopology (TeichmullerSpace g) :=
    (teichmuller_contractible g hg.out).some.secondCountableTopology
  exact ContinuousConstSMul.secondCountableTopology

theorem hrPluriharmonicDescent_exists_high_real_rank {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x₀ : X) :
    ∃ x : GrowthQuotient H X, 4 * g - 5 ≤ Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TeichmullerComplexModel g)
        (⇑(hrPluriharmonicDescent H S x₀).map) x).toLinearMap) := by
  have hg : 2 ≤ g := Fact.out
  have hd : 1 ≤ 4 * g - 5 := by omega
  have : SimplyConnectedSpace (TeichmullerSpace g) := teichmullerSubgroupCovering_simplyConnected
  -- Both quotients are paracompact Hausdorff real manifolds.
  have : SecondCountableTopology (GrowthQuotient H X) :=
    hrHighRank_quasiProjective_secondCountable S
  have : SecondCountableTopology (hrTeichQuotient H) := hrHighRank_teichQuotient_secondCountable H
  have : LocallyCompactSpace (GrowthQuotient H X) := ChartedSpace.locallyCompactSpace E _
  have : LocallyCompactSpace (hrTeichQuotient H) :=
    ChartedSpace.locallyCompactSpace (TeichmullerComplexModel g) _
  have : IsManifold 𝓘(ℝ, E) ⊤ (GrowthQuotient H X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ⊤ (GrowthQuotient H X))
  have : IsManifold 𝓘(ℝ, TeichmullerComplexModel g) ⊤ (hrTeichQuotient H) :=
    IsManifold.restrictScalars ℝ (hrTeichQuotientComplex (H := H))
  -- The descended map is a smooth homotopy equivalence.
  obtain ⟨e, he⟩ := hrPluriharmonicDescent_exists_homotopyEquiv H S x₀
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TeichmullerComplexModel g)
      ((⊤ : ℕ∞) : WithTop ℕ∞) e.toFun := by
    rw [he]
    exact (hrPluriharmonicDescent H S x₀).map_pluriharmonic.1
  -- Degree `4g-5` cohomology of the regular local system on the target is nonzero.
  have key := exists_finrank_mfderiv_ge_of_local_cohomology_nonzero
    (teichmullerSubgroupCovering H) (realRegularRep H) e hsmooth hd
    (teichmullerRegularLocalCohomology_nonzero H)
  rwa [he] at key