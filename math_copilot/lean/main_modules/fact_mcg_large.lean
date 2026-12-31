-- fact_mcg_large: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_large_c7e7946f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- For genus at least two, the full mapping class group is sufficiently large. -/
theorem mcg_top_isSufficientlyLarge {g : ℕ} [Fact (2 ≤ g)] :
    Subgroup.IsSufficientlyLarge (g := g) (⊤ : Subgroup (MappingClassGroup g)) := by
  sorry