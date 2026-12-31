-- fact_pa_no_fixed_point: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_pa_no_fixed_point_e9d3fec5) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson UniformSpace

/-- The action of a pseudo-Anosov mapping class on the completion is hyperbolic. -/
theorem pseudoAnosov_wp_isHyperbolic {g : ℕ} [Fact (2 ≤ g)]
    (f : MappingClassGroup g) (hf : IsPseudoAnosov f) :
    Metric.IsHyperbolic (mcgCompletionAction g f) := by sorry

/-- A pseudo-Anosov mapping class has positive Weil–Petersson translation length.
In particular it has no fixed point in the completion, by `Metric.translationLength_le_dist`. -/
theorem pseudoAnosov_wp_translationLength_pos {g : ℕ} [Fact (2 ≤ g)]
    (f : MappingClassGroup g) (hf : IsPseudoAnosov f) :
    0 < Metric.translationLength (mcgCompletionAction g f) := by sorry

/-- The axis of a pseudo-Anosov can be taken entirely in Teichmüller space. -/
theorem pseudoAnosov_wp_exists_axis {g : ℕ} [Fact (2 ≤ g)]
    (f : MappingClassGroup g) (hf : IsPseudoAnosov f) :
    ∃ γ : ℝ → TeichmullerSpace g,
      Metric.IsAxis (mcgCompletionAction g f) (fun t => Completion.coe' (γ t)) := by sorry