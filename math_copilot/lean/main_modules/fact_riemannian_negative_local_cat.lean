-- fact_riemannian_negative_local_cat: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_riemannian_negative_local_cat_8aa8d1fa) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold Bundle CovariantDerivative
open scoped Manifold ContDiff

/-- Riemannian comparison for an upper sectional-curvature bound. The induced CAT
neighborhood is taken closed because `Metric.IsCATKappaSpace` includes completeness.
The ambient manifold may itself be an open submanifold with its Riemannian distance. -/
theorem riemannian_locally_isCATKappaSpace_of_sectionalCurvature_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (κ : ℝ)
    (hκ : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p u v ≤ κ) :
    ∀ p : M, ∃ C : Set M, p ∈ interior C ∧ IsClosed C ∧
      ∃ hfin : ∀ y z : C, edist y z ≠ ⊤,
        let d : MetricSpace C := EMetricSpace.toMetricSpace hfin
        @Metric.IsCATKappaSpace κ C d := by
  sorry