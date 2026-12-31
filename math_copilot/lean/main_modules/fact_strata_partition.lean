-- fact_strata_partition: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_strata_partition_b568ba9c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
theorem wpStratum_pairwise_disjoint (g : ℕ) [Fact (2 ≤ g)] :
    Pairwise (fun σ τ : Multicurve g => Disjoint (wpStratum σ) (wpStratum τ)) := by
  sorry

theorem iUnion_wpStratum_eq_univ (g : ℕ) [Fact (2 ≤ g)] :
    (⋃ σ : Multicurve g, wpStratum σ) = Set.univ := by
  sorry