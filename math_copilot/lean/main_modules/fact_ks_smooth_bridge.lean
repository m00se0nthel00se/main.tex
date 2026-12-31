-- fact_ks_smooth_bridge: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_smooth_bridge_6c4d220c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory Filter TauCeti
open scoped Manifold Bundle NNReal ENNReal BigOperators Topology

variable {E F H K M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [EMetricSpace M] [ChartedSpace H M] [MetricSpace Y] [ChartedSpace K Y]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  [IsManifold I 1 M] [IsManifold J 1 Y]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun y : Y => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : Y => TangentSpace J y)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J Y]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The squared Hilbert–Schmidt norm of the classical differential, in the KS
normalization (the trace, with no factor of one half). -/
noncomputable def ksClassicalEnergyDensity (g : M → Y) (x : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, inner ℝ (mfderiv I J g x (b i)) (mfderiv I J g x (b i))

/-- The classical Dirichlet energy with the same normalization as `ksEnergy`. -/
noncomputable def ksClassicalDirichletEnergy (g : M → Y) (U : Set M) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (ksClassicalEnergyDensity I J g x) ∂(riemannianVolume I M)

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {f : M → Z}

/-- KS1, Theorems 1.8.1, 1.9.6 and 2.3.2: for a globally `W¹,²` map, the
weak limit of the raw directional quotient measures in a chart has density
`π_f(V,V)` with respect to Riemannian volume. This is stated by testing on
relatively compact chart neighborhoods. It does not assert almost-everywhere
convergence of the raw quotients (as opposed to radius-averaged quotients).

For smooth comparison one identifies the same weak limit using the classical
pointwise speed and a local Lipschitz bound. The chart regularity input is
`Manifold.IsLocallyLipschitz.of_contMDiff`, and the chart-to-distance comparison is
`PaperLib.Manifold.instIsChartBiLipschitz_of_isRiemannianManifold`. For a closed
convex target in a Riemannian manifold, its induced metric is used for the raw
quotients, and the classical differential is taken into the ambient manifold. -/
theorem ksDirectionalEnergy_weakLimit_of_hasFiniteKSEnergy
    (hf : HasFiniteKSEnergy I U f) (a : M) (v : E → E)
    (hv : ∀ y ∈ interior (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U,
      ∃ s ∈ 𝓝 y, ∃ L : NNReal, LipschitzOnWith L v s)
    (W : Set M) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWU : closure W ⊆ U ∩ ((extChartAt I a).source ∩
      (extChartAt I a) ⁻¹' interior (extChartAt I a).target)) :
    let c := extChartAt I a
    let μ := (riemannianVolume I M).comap (Subtype.val : W → M)
    let q := fun (t : ℝ) (x : W) =>
      dist (f (c.symm (c x.1 + t • v (c x.1)))) (f x.1) ^ 2 / t ^ 2
    let d := fun x : W =>
      let V := mfderiv (modelWithCornersSelf ℝ E) I c.symm (c x.1) (v (c x.1))
      ksDirectionalEnergy ((ksPullbackTensor I hf.localEnergy).form x.1) V
    Integrable d μ ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (q t) μ) ∧
    ∀ φ : BoundedContinuousFunction W ℝ,
      Tendsto (fun t : ℝ => ∫ x, φ x * q t x ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, φ x * d x ∂μ)) := by sorry

/-- The KS trace normalization (1.10v): sum the squared directional energies
in a Riemannian orthonormal basis, without dividing by two. -/
theorem ksEnergyDensity_eq_sum_directionalEnergy
    (hf : HasFiniteKSEnergy I U f) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ksEnergyDensity I hf.localEnergy x =
      ∑ i, ksDirectionalEnergy ((ksPullbackTensor I hf.localEnergy).form x) (b i) := by sorry