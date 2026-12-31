-- fact_cat_kappa_globalization: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_cat_kappa_globalization_69379542) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Filter Topology in
/-- The Cartan–Hadamard globalization theorem for nonpositive upper curvature bounds. -/
theorem isCATKappaSpace_of_locally_CATKappa {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SimplyConnectedSpace X] {κ : ℝ} (hκ : κ ≤ 0)
    (hgeo : ∀ x y : X, ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y)
    (hloc : ∀ x : X, ∃ s : Set X, s ∈ 𝓝 x ∧ Metric.IsCATKappaSpace κ s) :
    Metric.IsCATKappaSpace κ X := by
  sorry