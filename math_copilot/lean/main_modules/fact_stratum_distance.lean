-- fact_stratum_distance: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_stratum_distance_a719257e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson Manifold
open scoped Bundle

/-- The Riemannian distance of the stratum's Weil–Petersson metric is the
restriction of the Weil–Petersson completion distance. -/
theorem wpStratum_riemannianEDist_eq {g : ℕ} [Fact (2 ≤ g)] (σ : Multicurve g)
    (x y : wpStratum σ) :
    let K := wpStratumKahlerData σ
    letI := K.2.charts
    let I := modelWithCornersSelf ℝ (WPStratumModel K.1)
    letI : Bundle.RiemannianBundle (fun z : wpStratum σ => TangentSpace I z) := ⟨K.2.metric⟩
    Manifold.riemannianEDist I x y = edist x.val y.val := by
  sorry