-- fact_dw_proper: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_dw_proper_b6298758) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson

/-- A sufficiently large representation acts properly on the Weil–Petersson completion. -/
theorem mcgCompletionAction_isProperNPCRepresentation {G : Type*} [Group G]
    {g : ℕ} [Fact (2 ≤ g)] (ρ : G →* MappingClassGroup g)
    (hρ : MonoidHom.IsSufficientlyLarge (g := g) ρ)
    (Λ : Finset G) (hgen : Subgroup.closure (Λ : Set G) = ⊤) :
    letI := wpCompletion_isCATZeroSpace g
    IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hgen := by
  sorry