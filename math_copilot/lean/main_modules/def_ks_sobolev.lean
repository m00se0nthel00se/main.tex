-- def_ks_sobolev: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal

/-- Membership in the local Korevaar–Schoen Sobolev space on `U`, using the ball-average
version of the approximate energy. On each compact subset of `U`, the integrated
approximate energies are bounded for all sufficiently small positive radii. -/
noncomputable def HasLocallyFiniteKSEnergy.{u,v,w,z}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type w} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type z} [MetricSpace Z] [CompleteSpace Z]
    (U : Set M) (f : M → Z) : Prop :=
  let μ := riemannianVolume I M
  IsOpen U ∧ AEStronglyMeasurable f (μ.restrict U) ∧
    ∀ K : Set M, IsCompact K → K ⊆ U →
      (∀ q : Z, (∫⁻ x in K, (edist (f x) q) ^ 2 ∂μ) < ⊤) ∧
        ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ δ : NNReal, 0 < δ ∧
          ∀ r : NNReal, 0 < r → r < δ →
            (∫⁻ x in K,
              let B := {y : M | riemannianEDist I x y < (r : ℝ≥0∞)} ∩ U
              (∫⁻ y in B, (edist (f x) (f y)) ^ 2 ∂μ) /
                ((r : ℝ≥0∞) ^ 2 * μ B) ∂μ) ≤ C