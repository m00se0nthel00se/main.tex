-- fact_wp_kahler_negative: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wp_kahler_negative_f66606e1) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti Manifold Bundle
open scoped Manifold ContDiff Bundle TauCeti.ComplexManifold

/-- The Weil–Petersson metric is the real metric of a Kähler form for the Bers atlas. -/
theorem wp_isKahler (g : ℕ) [hg : Fact (2 ≤ g)] :
    letI : TopologicalSpace (TeichmullerSpace g) := instTopologicalSpaceTeichmullerSpace g
    letI : ChartedSpace (TeichmullerComplexModel g) (TeichmullerSpace g) :=
      teichmullerChartedSpace g hg.out
    letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
        (TeichmullerSpace g) := teichmullerIsManifold g hg.out
    ∃ form : TauCeti.SmoothTwoForm 𝓘(ℝ, TeichmullerComplexModel g) (TeichmullerSpace g),
      TauCeti.SmoothTwoForm.IsKahler form
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
          (TeichmullerComplexModel g) (TeichmullerSpace g)) ∧
      ∀ (x : TeichmullerSpace g) (u v : TeichmullerComplexModel g),
        (weilPeterssonMetricData g).metric.inner x u v = form.val x ![u, Complex.I • v] := by sorry

/-- Schumacher's strong negativity of the Weil–Petersson curvature in Siu's sense. -/
theorem wp_siuStronglyNegative (g : ℕ) [hg : Fact (2 ≤ g)] :
    ∀ x : TeichmullerSpace g,
      IsSiuStronglyNegativeAt
        (topology := instTopologicalSpaceTeichmullerSpace g)
        (atlas := teichmullerChartedSpace g hg.out)
        (weilPeterssonMetricData g).metric.toRiemannianMetric
        (EuclideanSpace.equiv (Fin (3 * g - 3)) ℂ) x := by sorry

/-- Strict negativity on every real tangent two-plane, for the Levi–Civita connection
of the supplied metric. The geometry is elaborated on an abstract real manifold before
specializing to the WP instances. -/
noncomputable def wpSectionalNegativityPredicate {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ⊤ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] : Prop :=
  ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![u, v] →
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v < 0

/-- Every real tangent two-plane has strictly negative Weil–Petersson sectional curvature. -/
theorem wp_sectionalCurvature_neg (g : ℕ) [Fact (2 ≤ g)] :
    @wpSectionalNegativityPredicate (TeichmullerComplexModel g) (TeichmullerSpace g)
      _ _ _ (instTopologicalSpaceTeichmullerSpace g)
      (@TopologicalSpace.t2Space_of_metrizableSpace _ _
        (@EMetricSpace.metrizableSpace _ (@MetricSpace.toEMetricSpace _ (instWPMetricSpace g))))
      (instWPChartedSpace g) (teichmullerRealIsManifold g)
      (instWPRiemannianBundle g) (instWPIsContMDiffRiemannianBundle g) := by sorry