-- fact_pa_no_multicurve: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_pa_no_multicurve_e620e93f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson in
/-- A pseudo-Anosov mapping class does not preserve a nonempty multicurve. -/
theorem IsPseudoAnosov.smul_multicurve_ne {g : ℕ} {f : MappingClassGroup g}
    (hf : IsPseudoAnosov f) {σ : Multicurve g} (hσ : σ ≠ ∅) :
    f • σ ≠ σ := by
  sorry