-- theorem_prose_790a85cf85: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- The metric completion of Weil–Petersson Teichmüller space is CAT(0).
Completeness is supplied by the standard metric completion instance. -/
theorem wpCompletion_isCATZeroSpace (g : ℕ) [Fact (2 ≤ g)] :
    TauCeti.IsCATZeroSpace (UniformSpace.Completion (WeilPetersson.TeichmullerSpace g)) := by
  sorry