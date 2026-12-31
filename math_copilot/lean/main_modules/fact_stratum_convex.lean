-- fact_stratum_convex: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_stratum_convex_44c36620) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson Manifold
open scoped Manifold Bundle

theorem wpStratum_isGeodesicallyConvex {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g) :
    Metric.IsGeodesicallyConvex (wpStratum σ) := by sorry