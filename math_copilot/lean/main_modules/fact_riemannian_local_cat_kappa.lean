-- fact_riemannian_local_cat_kappa: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_riemannian_local_cat_kappa_cc58f084) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold Bundle CovariantDerivative
open scoped Manifold ContDiff

/-- A smooth Riemannian manifold with sectional curvature at most `κ` has, at each
point, a closed ball of positive radius that is CAT(κ) with the restricted Riemannian
 distance. The ambient extended distance is finite on each such ball. -/
theorem riemannian_locally_isCATKappaSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (κ : ℝ)
    (hκ : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ κ)
    (x : M) :
    ∃ r : ℝ, 0 < r ∧
      let B : Set M := {y | riemannianEDist I y x ≤ ENNReal.ofReal r}
      let d : MetricSpace B := EMetricSpace.toMetricSpace (fun y z : B =>
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
          ((edist_triangle (y : M) x (z : M)).trans (add_le_add
            ((IsRiemannianManifold.out (I := I) (y : M) x).trans_le y.property)
            (((edist_comm x (z : M)).trans
              (IsRiemannianManifold.out (I := I) (z : M) x)).trans_le z.property))))
      @Metric.IsCATKappaSpace κ B d := by sorry