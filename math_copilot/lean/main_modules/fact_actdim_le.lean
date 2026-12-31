-- fact_actdim_le: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_actdim_le_9c963f9e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped ENat

/-- A properly discontinuous action on a contractible topological `d`-manifold
bounds the action dimension by `d`. -/
theorem actdim_le {G : Type*} [Group G] {d : ℕ} {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℝ) X] [ContractibleSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] :
    actdim G ≤ (d : ℕ∞) := by
  sorry