-- fact_manifold_cw_type: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_manifold_cw_type_1294a060) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Topology

/-- A second-countable Hausdorff topological manifold has the homotopy type of a
countable CW complex. No smooth structure or compactness is required. The stronger
finite CW type results for compact smooth real and compact complex manifolds are
separate library results (`TauCeti.FiniteCWType.of_isManifold` and
`TauCeti.ComplexManifold.finiteCWType`); `TauCeti.FiniteCWType.toCWType` forgets finiteness. -/
theorem exists_countable_cw_homotopyEquiv_of_chartedSpace {M E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M] :
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CWComplex X t Set.univ),
      @T2Space X t ∧ (∀ k, Countable (@Topology.CWComplex.cell X t Set.univ c k)) ∧
        Nonempty (@ContinuousMap.HomotopyEquiv M X _ t) := by
  sorry

/-- In particular, a second-countable Hausdorff finite-dimensional complex manifold
has the homotopy type of a countable CW complex. -/
theorem exists_countable_cw_homotopyEquiv_of_complexManifold {M E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] :
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CWComplex X t Set.univ),
      @T2Space X t ∧ (∀ k, Countable (@Topology.CWComplex.cell X t Set.univ c k)) ∧
        Nonempty (@ContinuousMap.HomotopyEquiv M X _ t) := by
  sorry