-- fact_ks_subharmonic_distance: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_subharmonic_distance_ff1adfa7) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti TauCeti.Manifold InnerProductSpace
open scoped Manifold ContDiff

/-- Weak subharmonicity for the Riemannian metric, tested against nonnegative smooth
functions with compact support in the domain, with the sign `Δ = div grad`. The
Euclidean distributional subharmonicity carrier uses the flat rather than the
Riemannian Laplacian and volume, so it is used separately in the Euclidean statement. -/
def IsKSWeaklySubharmonicOn {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
    (f : M → ℝ) (Ω : Set M) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I (𝓘(ℝ, ℝ)) ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in Ω, f x * laplaceBeltrami I φ x ∂riemannianVolume I M

/-- Distance and squared distance between harmonic maps to an NPC space. -/
theorem IsKSHarmonicOn.subharmonic_dist {E H M Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [EMetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} {u v : M → Z} (hu : IsKSHarmonicOn I Ω u)
    (hv : IsKSHarmonicOn I Ω v) :
    ContinuousOn (fun x => dist (u x) (v x)) Ω ∧
    IsKSWeaklySubharmonicOn I (fun x => dist (u x) (v x)) Ω ∧
    ContinuousOn (fun x => dist (u x) (v x) ^ 2) Ω ∧
    IsKSWeaklySubharmonicOn I (fun x => dist (u x) (v x) ^ 2) Ω := by sorry

local instance ksEuclideanContinuousMetric {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsContinuousRiemannianBundle E (fun x : E => TangentSpace (𝓘(ℝ, E)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := 1)

/-- The weak distance inequalities in the standard Euclidean metric, stated using
Lebesgue measure and the Euclidean distributional Laplacian. -/
theorem IsKSHarmonicOn.distributionalSubharmonic_dist_euclidean {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : TopologicalSpace.Opens E} {u v : E → Z}
    (hu : IsKSHarmonicOn (𝓘(ℝ, E)) (Ω : Set E) u)
    (hv : IsKSHarmonicOn (𝓘(ℝ, E)) (Ω : Set E) v) :
    DistributionalSubharmonicOn volume Ω (fun x => dist (u x) (v x)) ∧
    DistributionalSubharmonicOn volume Ω (fun x => dist (u x) (v x) ^ 2) := by sorry

/-- The Euclidean sub-mean assertions follow from the weak distance inequalities
by the library conversion; `InnerProductSpace.subharmonicOn_iff_distributionalSubharmonicOn`
also gives the reverse conversion on continuous functions. -/
theorem IsKSHarmonicOn.subharmonic_dist_euclidean {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : TopologicalSpace.Opens E} {u v : E → Z}
    (hu : IsKSHarmonicOn (𝓘(ℝ, E)) (Ω : Set E) u)
    (hv : IsKSHarmonicOn (𝓘(ℝ, E)) (Ω : Set E) v) :
    TauCeti.SubharmonicOn (fun x => dist (u x) (v x)) (Ω : Set E) ∧
    TauCeti.SubharmonicOn (fun x => dist (u x) (v x) ^ 2) (Ω : Set E) ∧
    DistributionalSubharmonicOn volume Ω (fun x => dist (u x) (v x)) ∧
    DistributionalSubharmonicOn volume Ω (fun x => dist (u x) (v x) ^ 2) := by
  have h := hu.distributionalSubharmonic_dist_euclidean hv
  have hc : Continuous (fun x => dist (u x) (v x)) := hu.continuous.dist hv.continuous
  exact ⟨h.1.subharmonicOn_of_continuousOn hc.continuousOn,
    h.2.subharmonicOn_of_continuousOn (hc.pow 2).continuousOn, h⟩

attribute [local instance] IsometryEquiv.instMulAction

/-- Fiberwise distance, descended along the covering projection. In the quotient
covering presentation the value is independent of the lift of the base point,
since the two sections are equivariant for the same isometric action. -/
noncomputable def FlatBundleSection.distanceOnBase {G X M Z : Type*}
    [Group G] [MulAction G X] [MetricSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    (p : X → M) (s t : FlatBundleSection ρ X) : M → ℝ :=
  Function.extend p (fun x => dist (s.lift x) (t.lift x)) (fun _ => 0)

/-- The distance of two harmonic flat-bundle sections is continuous and weakly
subharmonic on the base. The covering carries the lifted Riemannian metric. -/
theorem IsHarmonicSection.subharmonic_dist {E H X M Z G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [EMetricSpace X] [ChartedSpace H X] [IsManifold I 2 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]
    [IsRiemannianManifold I X]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    [Group G] [MulAction G X] {ρ : G →* (Z ≃ᵢ Z)}
    {p : X → M} (hp : IsQuotientCoveringMap p G) (hmetric : IsLocalRiemannianIsometry I I p)
    {s t : FlatBundleSection ρ X} (hs : IsHarmonicSection I s) (ht : IsHarmonicSection I t) :
    Continuous (FlatBundleSection.distanceOnBase p s t) ∧
    IsKSWeaklySubharmonicOn I (FlatBundleSection.distanceOnBase p s t) Set.univ := by sorry