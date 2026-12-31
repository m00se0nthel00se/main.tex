-- fact_pa_two_fixed: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_pa_two_fixed_34001684) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson in
/-- A pseudo-Anosov mapping class fixes exactly two projective measured foliations. -/
theorem IsPseudoAnosov.ncard_fixedBy {g : ℕ} [Fact (2 ≤ g)] {f : MappingClassGroup g}
    (hf : IsPseudoAnosov (g := g) f) :
    Set.ncard (MulAction.fixedBy (ProjectiveMeasuredFoliation g) f) = 2 := by
  sorry