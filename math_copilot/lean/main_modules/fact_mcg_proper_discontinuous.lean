-- fact_mcg_proper_discontinuous: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_proper_discontinuous_10fb6c2d) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- The mapping class group of a closed surface of genus at least two acts properly
 discontinuously on its Teichmüller space. -/
theorem mcg_properlyDiscontinuousSMul {g : ℕ} (hg : 2 ≤ g) :
    ProperlyDiscontinuousSMul (WeilPetersson.MappingClassGroup g)
      (WeilPetersson.TeichmullerSpace g) := by
  sorry