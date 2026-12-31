-- fact_stratum_equivariant: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_stratum_equivariant_f34c613b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson in
theorem wpStratum_image_mcgCompletionAction {g : ℕ} [Fact (2 ≤ g)]
    (γ : MappingClassGroup g) (σ : Multicurve g) :
    (mcgCompletionAction g γ) '' (wpStratum σ) = wpStratum (γ • σ) := by
  sorry