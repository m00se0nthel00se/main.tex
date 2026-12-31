-- fact_local_isometric_first_variation: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_local_isometric_first_variation_7001081b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold Bundle ContDiff

/-- The classical first-variation criterion at C² regularity. The variations are
C² jointly near the initial slice (which itself need not be C∞), and are fixed
outside a compact subset of the region of integration. -/
theorem contMDiff_two_harmonic_iff_dirichletEnergy_stationary
    {E F H K M Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    [I.Boundaryless] [J.Boundaryless]
    [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [EMetricSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun y : Y => TangentSpace J y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : Y => TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [IsRiemannianManifold J Y]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {f : M → Y} (_hf : ContMDiff I J 2 f) :
    TauCeti.Manifold.IsHarmonicMap I J f ↔
      ∀ (g : ℝ × M → Y) (S W : Set M) (ε : ℝ),
        0 < ε → IsCompact S → IsOpen W → S ⊆ W → IsCompact (closure W) →
        ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) J 2 g
          (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set M)) →
        (∀ x, g (0, x) = f x) →
        (∀ s ∈ Set.Ioo (-ε) ε, ∀ x ∉ S, g (s, x) = f x) →
        HasDerivAt (fun s : ℝ =>
          ∫ x in W, (let b := stdOrthonormalBasis ℝ (TangentSpace I x)
                     let D := mfderiv I J (fun y => g (s, y)) x
                     ∑ j, inner ℝ (D (b j)) (D (b j))) ∂(riemannianVolume I M)) 0 0 := by
  sorry

/-- Locality in the distance data: the a.e. KS density on an open set depends
only on the pairwise distances of images of points in neighborhoods in that set. -/
theorem ksEnergyDensity_ae_eq_of_locally_eq_edist
    {E H M Z Z' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z']
    {U : Set M} {u : M → Z} {v : M → Z'}
    (hu : HasLocallyFiniteKSEnergy I U u) (hv : HasLocallyFiniteKSEnergy I U v)
    (_h_dist : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ a ∈ W, ∀ b ∈ W, edist (u a) (u b) = edist (v a) (v b)) :
    ksEnergyDensity I hu =ᵐ[(riemannianVolume I M).restrict U] ksEnergyDensity I hv := by
  sorry