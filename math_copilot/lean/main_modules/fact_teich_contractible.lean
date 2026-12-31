-- fact_teich_contractible: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_teich_contractible_2fa7b5f4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- Teichmüller's theorem: Teichmüller space of a closed surface of genus at least two
is homeomorphic to Euclidean space of dimension `6 * g - 6`. -/
theorem teichmuller_contractible (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (WeilPetersson.TeichmullerSpace g ≃ₜ EuclideanSpace ℝ (Fin (6 * g - 6))) := by
  sorry