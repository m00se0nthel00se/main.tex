-- fact_wolpert_semisimple: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- Wolpert's dichotomy on the Weil–Petersson completion of Teichmüller space
for a closed oriented surface of genus `g ≥ 2` (no punctures or boundary).
Wolpert's extended action is the canonical `mcgCompletionAction`: its values
agree on the dense Teichmüller space by `mcgCompletionAction_coe`, and a
continuous extension from that dense subspace is unique. -/
theorem mcgCompletionAction_isElliptic_or_isHyperbolic {g : ℕ} [Fact (2 ≤ g)]
    (γ : MappingClassGroup g) :
    Metric.IsElliptic (mcgCompletionAction g γ) ∨
      Metric.IsHyperbolic (mcgCompletionAction g γ) := by
  sorry

/-- Every mapping class attains its minimum displacement on the WP completion. -/
theorem mcgCompletionAction_isSemisimple {g : ℕ} [Fact (2 ≤ g)]
    (γ : MappingClassGroup g) :
    Metric.IsSemisimple (mcgCompletionAction g γ) := by
  sorry