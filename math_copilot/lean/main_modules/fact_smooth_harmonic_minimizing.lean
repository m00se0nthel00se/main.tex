-- fact_smooth_harmonic_minimizing: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_smooth_harmonic_minimizing_75a954a5) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti TauCeti.Manifold CovariantDerivative TopologicalSpace
open scoped Manifold Bundle ContDiff ENNReal TauCeti BigOperators

variable {E F H K M Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : Y => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J Y]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The sum of squared lengths of the differential on a Riemannian orthonormal
basis, with no factor of one half. -/
noncomputable def smoothVariationEnergyDensity (f : M → Y) (x : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, inner ℝ (mfderiv I J f x (b i)) (mfderiv I J f x (b i))

/-- Classical Dirichlet energy on a region in the trace normalization. -/
noncomputable def smoothVariationEnergy (f : M → Y) (W : Set M) : ℝ :=
  ∫ x in W, smoothVariationEnergyDensity I J f x ∂(riemannianVolume I M)

/-- A smooth variation near the zero parameter, fixed off a compact support. -/
def IsSmoothCompactVariation (f : M → Y) (g : ℝ × M → Y) (S : Set M) : Prop :=
  IsCompact S ∧ (∀ x, g (0, x) = f x) ∧
    ∃ ε : ℝ, 0 < ε ∧
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) J ∞ g
        (Set.Ioo (-ε) ε ×ˢ (Set.univ : Set M)) ∧
      ∀ s ∈ Set.Ioo (-ε) ε, ∀ x ∉ S, g (s, x) = f x

/-- The initial velocity at a fixed spatial point, in the fiber at `g (0,x)`. -/
noncomputable def smoothVariationVelocity (g : ℝ × M → Y) (x : M) :
    TangentSpace J (g (0, x)) :=
  mfderiv (modelWithCornersSelf ℝ ℝ) J (fun s : ℝ => g (s, x)) 0 1

/-- Classical first variation, locally on a relatively compact open neighborhood
of the support, or globally for finite total energy. -/
theorem smooth_dirichletEnergy_first_variation [I.Boundaryless] [J.Boundaryless]
    {f : M → Y} (_hf : ContMDiff I J ∞ f)
    {g : ℝ × M → Y} {S W : Set M} (_hg : IsSmoothCompactVariation I J f g S)
    (_hW : IsOpen W) (_hSW : S ⊆ W)
    (_hfin : IsCompact (closure W) ∨
      W = Set.univ ∧ Integrable (smoothVariationEnergyDensity I J f) (riemannianVolume I M)) :
    HasDerivAt (fun s : ℝ => smoothVariationEnergy I J (fun x => g (s, x)) W)
      (-2 * ∫ x in W,
        inner ℝ (tensionField I J (fun y => g (0, y)) x) (smoothVariationVelocity J g x)
          ∂(riemannianVolume I M)) 0 := by sorry

/-- Smooth harmonic maps are exactly the stationary maps for compactly
supported smooth variations, tested by local Dirichlet energies. -/
theorem smooth_harmonic_iff_dirichletEnergy_stationary [I.Boundaryless] [J.Boundaryless]
    {f : M → Y} (_hf : ContMDiff I J ∞ f) :
    TauCeti.Manifold.IsHarmonicMap I J f ↔
      ∀ (g : ℝ × M → Y) (S W : Set M), IsSmoothCompactVariation I J f g S →
        IsOpen W → S ⊆ W → IsCompact (closure W) →
        HasDerivAt (fun s : ℝ => smoothVariationEnergy I J (fun x => g (s, x)) W) 0 0 := by sorry

/-- The fixed-trace Korevaar–Schoen interpolation theorem. The nonnegative
squared-distance-gradient correction is written on the left to avoid subtraction
in extended nonnegative reals. Compact closure supplies the compact metric
completion of the domain in the ambient manifold. -/
theorem ksEnergy_geodesic_convexity_with_same_trace
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {Ω : Set M} (hΩ : IsKSLipschitzDomain I Ω) (hc : IsCompact (closure Ω))
    (_hconn : IsConnected Ω)
    {f₀ f₁ : M → Z} (h₀ : HasFiniteKSEnergy I Ω f₀) (h₁ : HasFiniteKSEnergy I Ω f₁)
    (_htrace : ksTrace I hΩ hc h₀.localEnergy h₀.energy_lt_top h₀.l2 =
      ksTrace I hΩ hc h₁.localEnergy h₁.energy_lt_top h₁.l2)
    {γ : M → ℝ → Z} (_hγ : ∀ x ∈ Ω, IsGeodesicSegment (γ x) (f₀ x) (f₁ x))
    {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ hi : HasFiniteKSEnergy I Ω (ksGeodesicInterpolation γ s),
      ksTrace I hΩ hc hi.localEnergy hi.energy_lt_top hi.l2 =
        ksTrace I hΩ hc h₀.localEnergy h₀.energy_lt_top h₀.l2 ∧
      ∃ A : (x : M) → TangentSpace I x →L[ℝ] ℝ,
        IsRiemannianW12Differential I Ω (fun x => dist (f₀ x) (f₁ x)) A ∧
          ksEnergy I hi.localEnergy Ω + ENNReal.ofReal (s * (1 - s)) *
            (∫⁻ x in Ω, ENNReal.ofReal (ksCotangentNormSq I (A x))
              ∂(riemannianVolume I M)) ≤
          ENNReal.ofReal (1 - s) * ksEnergy I h₀.localEnergy Ω +
            ENNReal.ofReal s * ksEnergy I h₁.localEnergy Ω := by sorry

/-- Smooth boundary in the same local epigraph convention as KS Lipschitz boundary. -/
def HasSmoothKSBoundary (Ω : Set M) : Prop :=
  ∀ x ∈ frontier Ω,
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    let c := extChartAt I x
    ∃ (e : E ≃L[ℝ] (ℝ × V)) (g : V → ℝ) (W : Set (ℝ × V)),
      let a : E → ℝ × V := fun y => e (y - c x)
      ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ IsOpen W ∧ 0 ∈ W ∧ W ⊆ a '' c.target ∧
        (a '' (c '' (Ω ∩ c.source))) ∩ W = {q | g q.2 < q.1} ∩ W

/-- Normal-coordinate weak differential, tested on the components in a tangent
orthonormal basis at the center of the ball. -/
def IsNormalCoordinateW12Differential {p : Y} (Ω : Set M) (u : M → TangentSpace J p)
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J p) : Prop :=
  let b := stdOrthonormalBasis ℝ (TangentSpace J p)
  ∀ j, IsRiemannianW12Differential I Ω (fun x => inner ℝ (b j) (u x))
    (fun x => (innerSL ℝ (b j)).comp (A x))

/-- The classical weak Dirichlet energy computed using normal coordinates. -/
noncomputable def normalCoordinateDirichletEnergy {p : Y} (Ω : Set M)
    (exp : TangentSpace J p → Y) (u : M → TangentSpace J p)
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J p) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    let D := mfderiv (modelWithCornersSelf ℝ (TangentSpace J p)) J exp (u x)
    ∑ i, inner ℝ (D (A x (b i))) (D (A x (b i)))) ∂(riemannianVolume I M)

/-- Points of a closed ball, without inheriting the ambient subspace distance. -/
structure KSNormalBallPoint (p : Y) (r : ℝ) where
  val : Y
  property : val ∈ Metric.closedBall p r

/-- The intrinsic length metric on the closed ball, computed using lengths of
ambient continuous paths constrained to the ball. -/
def KSBallHasInducedLengthMetric (p : Y) (r : ℝ) [MetricSpace (KSNormalBallPoint p r)] : Prop :=
  ∀ x y : KSNormalBallPoint p r, edist x y =
    ⨅ (γ : Path x.val y.val) (_ : Set.range γ ⊆ Metric.closedBall p r), eVariationOn γ Set.univ

/-- A compact closed ball in a normal neighborhood. The chart from the tangent
space is the exponential: its radial curves are minimizing geodesics with the
prescribed initial velocities, on a slightly larger ball to exclude cut points
at the boundary. Convexity in the induced length metric is handled by CAT(0). -/
structure KSConvexNormalBall (p : Y) (r : ℝ) where
  pos : 0 < r
  compact : IsCompact (Metric.closedBall p r)
  chart : OpenPartialHomeomorph (TangentSpace J p) Y
  image_ball : chart '' Metric.closedBall 0 r = Metric.closedBall p r
  smooth_exp : ContMDiffOn (modelWithCornersSelf ℝ (TangentSpace J p)) J ∞ chart chart.source
  smooth_log : ContMDiffOn J (modelWithCornersSelf ℝ (TangentSpace J p)) ∞ chart.symm chart.target
  radial : ∃ R : ℝ, r < R ∧ Metric.closedBall 0 R ⊆ chart.source ∧
    ∀ v ∈ Metric.closedBall (0 : TangentSpace J p) R,
      IsGeodesicSegment (fun t : ℝ => chart (t • v)) p (chart v) ∧
      mfderiv (modelWithCornersSelf ℝ ℝ) J (fun t : ℝ => chart (t • v)) 0 1 = v

/-- On a compact normal ball the metric coefficients are uniformly equivalent
to the Euclidean metric of the normal coordinates. -/
theorem ksNormalBall_metric_comparable {p : Y} {r : ℝ} (B : KSConvexNormalBall J p r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v ∈ Metric.closedBall (0 : TangentSpace J p) r,
      ∀ a : TangentSpace J p,
        let D := mfderiv (modelWithCornersSelf ℝ (TangentSpace J p)) J B.chart v
        c * ‖a‖ ^ 2 ≤ inner ℝ (D a) (D a) ∧ inner ℝ (D a) (D a) ≤ C * ‖a‖ ^ 2 := by sorry

/-- Classical Sobolev membership and energy on a convex normal ball agree with KS. -/
theorem ksNormalBall_sobolev_energy {p : Y} {r : ℝ} (B : KSConvexNormalBall J p r)
    [MetricSpace (KSNormalBallPoint p r)]
    [CompleteSpace (KSNormalBallPoint p r)] [IsCATZeroSpace (KSNormalBallPoint p r)]
    (_hlen : KSBallHasInducedLengthMetric p r)
    {Ω : Set M} (_hΩ : IsKSLipschitzDomain I Ω) (_hc : IsCompact (closure Ω))
    (w : M → KSNormalBallPoint p r) :
    let u := fun x => B.chart.symm (w x).val
    (HasFiniteKSEnergy I Ω w ↔ ∃ A, IsNormalCoordinateW12Differential I J Ω u A) ∧
    ∀ (hw : HasFiniteKSEnergy I Ω w) A,
      IsNormalCoordinateW12Differential I J Ω u A →
      ksEnergy I hw.localEnergy Ω = normalCoordinateDirichletEnergy I J Ω B.chart u A := by sorry

/-- Equality of KS traces is the classical zero-boundary condition in normal coordinates. -/
theorem ksNormalBall_same_trace_iff {p : Y} {r : ℝ} (B : KSConvexNormalBall J p r)
    [MetricSpace (KSNormalBallPoint p r)]
    [CompleteSpace (KSNormalBallPoint p r)] [IsCATZeroSpace (KSNormalBallPoint p r)]
    (_hlen : KSBallHasInducedLengthMetric p r)
    {Ω : Set M} (hΩ : IsKSLipschitzDomain I Ω) (hc : IsCompact (closure Ω))
    {f w : M → KSNormalBallPoint p r} (hf : HasFiniteKSEnergy I Ω f)
    (hw : HasFiniteKSEnergy I Ω w) :
    ksTrace I hΩ hc hw.localEnergy hw.energy_lt_top hw.l2 =
      ksTrace I hΩ hc hf.localEnergy hf.energy_lt_top hf.l2 ↔
    let b := stdOrthonormalBasis ℝ (TangentSpace J p)
    ∀ j, IsRiemannianW120 I ∞ Ω
      (fun x => inner ℝ (b j) (B.chart.symm (w x).val - B.chart.symm (f x).val)) := by sorry

/-- Jost's minimization theorem for a C² harmonic map into a compact convex
normal ball of a manifold of nonpositive sectional curvature, expressed with
its equivalent KS energy and trace. The open-submanifold metric is the
restriction of the ambient metric. -/
theorem smooth_harmonic_minimizes_ksEnergy_in_normalBall [I.Boundaryless] [J.Boundaryless]
    (_hnpc : ∀ (y : Y) (u v : TangentSpace J y),
      sectionalCurvature (leviCivitaConnection J Y) (isMetricCompatible_leviCivitaConnection J) y u v ≤ 0)
    {p : Y} {r : ℝ} (_B : KSConvexNormalBall J p r)
    [MetricSpace (KSNormalBallPoint p r)]
    [CompleteSpace (KSNormalBallPoint p r)] [IsCATZeroSpace (KSNormalBallPoint p r)]
    (_hlen : KSBallHasInducedLengthMetric p r)
    (Ω : Opens M) (hΩ : IsKSLipschitzDomain I (Ω : Set M))
    (hc : IsCompact (closure (Ω : Set M))) (_hconn : IsConnected (Ω : Set M))
    (_hbd : (frontier (Ω : Set M)).Nonempty) (_hsbd : HasSmoothKSBoundary I (Ω : Set M))
    (f : M → KSNormalBallPoint p r)
    (_hcont : ContinuousOn (fun x => (f x).val) (closure (Ω : Set M)))
    (_hC2 : ContMDiffOn I J 2 (fun x => (f x).val) (Ω : Set M))
    (_hharm : TauCeti.Manifold.IsHarmonicMap I J (fun x : Ω => (f x.1).val))
    (_hfin : (∫⁻ x in (Ω : Set M), ENNReal.ofReal
      (smoothVariationEnergyDensity I J (fun y => (f y).val) x) ∂(riemannianVolume I M)) < ⊤) :
    ∃ hf : HasFiniteKSEnergy I (Ω : Set M) f,
      ksEnergy I hf.localEnergy (Ω : Set M) =
        (∫⁻ x in (Ω : Set M), ENNReal.ofReal
          (smoothVariationEnergyDensity I J (fun y => (f y).val) x) ∂(riemannianVolume I M)) ∧
      ∀ (w : M → KSNormalBallPoint p r) (hw : HasFiniteKSEnergy I (Ω : Set M) w),
        ksTrace I hΩ hc hw.localEnergy hw.energy_lt_top hw.l2 =
          ksTrace I hΩ hc hf.localEnergy hf.energy_lt_top hf.l2 →
        ksEnergy I hf.localEnergy (Ω : Set M) ≤ ksEnergy I hw.localEnergy (Ω : Set M) := by sorry