-- fact_despotovic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_despotovic_9fb13fc8) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- Despotović's computation of the obstructor dimension of the mapping class group
of a closed orientable surface of genus at least two (unpublished thesis). -/
theorem mcg_obdim_eq (g : ℕ) (hg : 2 ≤ g) :
    @obdim (WeilPetersson.MappingClassGroup g) _ (mcg_fg g hg) =
      ((6 * g - 6 : ℕ) : ℕ∞) := by sorry