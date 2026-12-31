-- fact_mcg_wp_isometry: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_wp_isometry_69852887) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold
open scoped Manifold Bundle

/-- Changing the marking by a mapping class preserves the WP distance. -/
theorem wp_smul_isometry {g : ℕ} [Fact (2 ≤ g)]
    (γ : WeilPetersson.MappingClassGroup g) :
    Isometry (fun x : WeilPetersson.TeichmullerSpace g => γ • x) := by
  sorry

/-- The mapping class action is smooth for the underlying real manifold. -/
theorem wp_smul_contMDiff {g : ℕ} [Fact (2 ≤ g)]
    (γ : WeilPetersson.MappingClassGroup g) :
    ContMDiff (teichmullerRealModel g) (teichmullerRealModel g) ⊤
      (fun x : WeilPetersson.TeichmullerSpace g => γ • x) := by
  sorry

/-- The differential of a change of marking preserves the WP metric tensor. -/
theorem wp_smul_preserves_metric {g : ℕ} [Fact (2 ≤ g)]
    (γ : WeilPetersson.MappingClassGroup g) (x : WeilPetersson.TeichmullerSpace g)
    (v w : TangentSpace (teichmullerRealModel g) x) :
    let D := mfderiv (teichmullerRealModel g) (teichmullerRealModel g)
      (fun y : WeilPetersson.TeichmullerSpace g => γ • y) x
    (weilPeterssonMetricData g).metric.inner (γ • x) (D v) (D w) =
      (weilPeterssonMetricData g).metric.inner x v w := by
  sorry