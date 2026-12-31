-- fact_mcg_fg: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_fg_3a4a30a5) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- The mapping class group of a closed surface of genus at least two is finitely generated. -/
theorem mcg_fg (g : ℕ) (hg : 2 ≤ g) : Group.FG (WeilPetersson.MappingClassGroup g) := by
  sorry