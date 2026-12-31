-- fact_mese_local_geodesic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mese_local_geodesic_0d0466e0) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti CovariantDerivative
open scoped Manifold ContDiff

/-- Hartman's local rigidity step. Arc length geodesics are encoded by their
locally minimizing subsegments, rescaled to the unit parameter interval:
`IsGeodesicSegment` on the whole parameter interval would require global
minimization. Segments are taken in finite-distance components with the
induced distance so the ambient Riemannian manifold need not be connected.
The parallel-field condition is the pullback Levi–Civita derivative in a
fixed tangent trivialization at the point of evaluation. -/
theorem mese_locally_maps_into_geodesic
    {m : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
    {B : Type*} [EMetricSpace B] [ChartedSpace K B] [IsManifold J ∞ B]
    [RiemannianBundle (fun b : B => TangentSpace J b)]
    [IsContMDiffRiemannianBundle J ∞ F (fun b : B => TangentSpace J b)]
    [IsRiemannianManifold J B]
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hconn : IsConnected U)
    {p : Fin m → ℝ} (hp : p ∈ U) {d : ℝ} (hd : 0 < d)
    {f : (Fin m → ℝ) × ℝ → B}
    (hf : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × ℝ) J ∞ f (U ×ˢ Set.Icc 0 d)) :
    let S := U ×ˢ Set.Icc 0 d
    let D := fun z => mfderivWithin 𝓘(ℝ, (Fin m → ℝ) × ℝ) J f S z
    let fu := fun z => D z (0, 1)
    let fi := fun (i : Fin m) z => D z (Pi.single i 1, 0)
    let nabla := leviCivitaConnection J B
    (∀ x ∈ U,
      letI := boundedComponent.pseudoMetricSpace (f (x, 0))
      ∃ γ : ℝ → Metric.boundedComponent (f (x, 0)),
        Set.EqOn (fun t => (γ t : B)) (fun t => f (x, t)) (Set.Icc 0 d) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) d, ∃ r > 0,
          ∀ a ∈ Set.Icc (0 : ℝ) d ∩ Metric.ball u r,
          ∀ b ∈ Set.Icc (0 : ℝ) d ∩ Metric.ball u r,
            a ≤ b →
            IsGeodesicSegment (fun t => γ (a + t * (b - a))) (γ a) (γ b) ∧
              dist (γ a) (γ b) = b - a) →
    (∀ z ∈ S, ∀ i : Fin m,
      let e := trivializationAt F (TangentSpace J) (f z)
      let v := fun w => e.continuousLinearMapAt ℝ (f w) (fu w)
      let X := (Pi.single i (1 : ℝ), (0 : ℝ))
      e.symmL ℝ (f z) (fderivWithin ℝ v S z X) +
        TauCeti.Manifold.christoffelForm (Module.finBasis ℝ F)
          (nabla.isCovariantDerivativeOn (s := e.baseSet)) (f z) (fu z) (D z X) = 0) →
    (∀ z ∈ S, ∀ i : Fin m,
      (inferInstance : RiemannianBundle (fun b : B => TangentSpace J b)).g.inner
        (f z) (nabla.curvatureTensor (f z) (fi i z) (fu z) (fu z)) (fi i z) = 0) →
    (∀ z ∈ S, ∀ (a c : TangentSpace J (f z)), LinearIndependent ℝ ![a,c] →
      nabla.sectionalCurvature (isMetricCompatible_leviCivitaConnection J) (f z) a c < 0) →
    ∃ V : Set (Fin m → ℝ), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      letI := boundedComponent.pseudoMetricSpace (f (p, 0))
      ∃ (a b : Metric.boundedComponent (f (p, 0)))
        (η : ℝ → Metric.boundedComponent (f (p, 0))), IsGeodesicSegment η a b ∧
        Set.MapsTo (fun x => f (x, 0)) V ((fun t => (η t : B)) '' Set.Icc 0 1) := by
  sorry