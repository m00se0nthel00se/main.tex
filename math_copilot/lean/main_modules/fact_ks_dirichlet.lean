-- fact_ks_dirichlet: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_dirichlet_6fa7188d) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory Set TauCeti
open scoped Manifold ENNReal ContDiff

/-- The KS Dirichlet problem (KS1 Theorem 2.2) on a smooth Riemannian
manifold. The smoothness condition concerns the actual tangent inner products
used to compute the energy, not just the atlas. Uniqueness is for the Sobolev
class. The equivariant problem is a downstream application of the argument on
the compact quotient. -/
theorem ks_dirichlet {E M Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ⊤ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) ∞ E
      (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsRiemannianManifold (modelWithCornersSelf ℝ E) M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} (hΩ : IsKSLipschitzDomain (modelWithCornersSelf ℝ E) Ω)
    (hc : IsCompact (closure Ω))
    (hb : ∀ x ∈ Ω, (closure (connectedComponentIn Ω x) ∩ frontier Ω).Nonempty)
    (φ : M → Z) (hφ : HasFiniteKSEnergy (modelWithCornersSelf ℝ E) Ω φ) :
    let I := modelWithCornersSelf ℝ E
    ∃ (u : M → Z) (hu : HasFiniteKSEnergy I Ω u),
      ksTrace I hΩ hc hu.localEnergy hu.energy_lt_top hu.l2 =
        ksTrace I hΩ hc hφ.localEnergy hφ.energy_lt_top hφ.l2 ∧
      (∀ (w : M → Z) (hw : HasFiniteKSEnergy I Ω w),
        ksTrace I hΩ hc hw.localEnergy hw.energy_lt_top hw.l2 =
          ksTrace I hΩ hc hφ.localEnergy hφ.energy_lt_top hφ.l2 →
        ksEnergy I hu.localEnergy Ω ≤ ksEnergy I hw.localEnergy Ω ∧
        (ksEnergy I hw.localEnergy Ω = ksEnergy I hu.localEnergy Ω →
          u =ᵐ[(riemannianVolume I M).restrict Ω] w)) := by sorry

/-- The zero-trace Poincaré inequality used in the KS Dirichlet argument. -/
theorem ks_dirichlet_poincare {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ⊤ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsRiemannianManifold (modelWithCornersSelf ℝ E) M]
    {Ω : Set M} (hΩ : IsKSLipschitzDomain (modelWithCornersSelf ℝ E) Ω)
    (hc : IsCompact (closure Ω))
    (hb : ∀ x ∈ Ω, (closure (connectedComponentIn Ω x) ∩ frontier Ω).Nonempty) :
    let I := modelWithCornersSelf ℝ E
    ∃ C : NNReal, ∀ (u : M → ℝ) (hu : HasFiniteKSEnergy I Ω u),
      HasZeroKSTrace I hΩ hc u →
        (∫⁻ x in Ω, edist (u x) 0 ^ 2 ∂(riemannianVolume I M)) ≤
          (C : ℝ≥0∞) * ksEnergy I hu.localEnergy Ω := by sorry

/-- Interior regularity of an ordinary Dirichlet minimizer for a smooth
Riemannian metric (KS1 Theorem 2.4.6). Continuity of the metric alone is not
the Riemannian regularity hypothesis of this theorem. Local agreement
expresses interior harmonicity with the ambient continuity convention of
`IsKSHarmonicOn`. Pointwise uniqueness is downstream via
`MeasureTheory.Measure.eqOn_open_of_ae_eq`. -/
theorem ks_dirichlet_interior_regular {E M Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ⊤ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) ∞ E
      (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsRiemannianManifold (modelWithCornersSelf ℝ E) M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} (hΩ : IsKSLipschitzDomain (modelWithCornersSelf ℝ E) Ω)
    (hc : IsCompact (closure Ω))
    {u : M → Z} (hu : HasFiniteKSEnergy (modelWithCornersSelf ℝ E) Ω u) :
    let I := modelWithCornersSelf ℝ E
    (∀ (w : M → Z) (hw : HasFiniteKSEnergy I Ω w),
      ksTrace I hΩ hc hw.localEnergy hw.energy_lt_top hw.l2 =
        ksTrace I hΩ hc hu.localEnergy hu.energy_lt_top hu.l2 →
      ksEnergy I hu.localEnergy Ω ≤ ksEnergy I hw.localEnergy Ω) →
    ∃ v : M → Z, v =ᵐ[(riemannianVolume I M).restrict Ω] u ∧
      (∀ x ∈ Ω, ∃ (B : Set M) (f : M → Z),
        IsOpen B ∧ x ∈ B ∧ B ⊆ Ω ∧ EqOn v f B ∧ IsKSHarmonicOn I B f) ∧
      LocallyLipschitzOn Ω v := by sorry

/-- Boundary continuity for the ordinary KS minimizer with Lipschitz data
(Serbinowski), expressed as a continuous representative on the closure. -/
theorem ks_dirichlet_boundary_continuous {E M Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [EMetricSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ⊤ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) ∞ E
      (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsRiemannianManifold (modelWithCornersSelf ℝ E) M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} (hΩ : IsKSLipschitzDomain (modelWithCornersSelf ℝ E) Ω)
    (hc : IsCompact (closure Ω))
    {φ u : M → Z} (hφ : HasFiniteKSEnergy (modelWithCornersSelf ℝ E) Ω φ)
    (hu : HasFiniteKSEnergy (modelWithCornersSelf ℝ E) Ω u) :
    let I := modelWithCornersSelf ℝ E
    ksTrace I hΩ hc hu.localEnergy hu.energy_lt_top hu.l2 =
      ksTrace I hΩ hc hφ.localEnergy hφ.energy_lt_top hφ.l2 →
    (∀ (w : M → Z) (hw : HasFiniteKSEnergy I Ω w),
      ksTrace I hΩ hc hw.localEnergy hw.energy_lt_top hw.l2 =
        ksTrace I hΩ hc hφ.localEnergy hφ.energy_lt_top hφ.l2 →
      ksEnergy I hu.localEnergy Ω ≤ ksEnergy I hw.localEnergy Ω) →
    (∃ K, LipschitzOnWith K φ (closure Ω)) →
    ∃ v : M → Z, ContinuousOn v (closure Ω) ∧
      v =ᵐ[(riemannianVolume I M).restrict Ω] u ∧ EqOn v φ (frontier Ω) := by sorry