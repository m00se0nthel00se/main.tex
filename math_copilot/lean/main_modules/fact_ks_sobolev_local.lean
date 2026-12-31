-- fact_ks_sobolev_local: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_sobolev_local_6c08f16d) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped Manifold ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [hZ : IsCATZeroSpace Z]
  {U : Set M} {f : M → Z}

/-- The ball-average difference quotient, normalized to converge to the trace density. -/
noncomputable def ksApproxEnergyDensity (U : Set M) (f : M → Z) (r : NNReal)
    (x : M) : ℝ≥0∞ :=
  let μ := riemannianVolume I M
  let B := {y : M | riemannianEDist I x y < (r : ℝ≥0∞)} ∩ U
  ((Module.finrank ℝ E : ℝ≥0∞) + 2) *
    ((∫⁻ y in B, (edist (f x) (f y)) ^ 2 ∂μ) / ((r : ℝ≥0∞) ^ 2 * μ B))

theorem ksApproxEnergyDensity_eq_of_eqOn_ball {V : Set M} {g : M → Z}
    {r : NNReal} (hr : 0 < r) {x : M}
    (hU : {y : M | riemannianEDist I x y < (r : ℝ≥0∞)} ⊆ U)
    (hV : {y : M | riemannianEDist I x y < (r : ℝ≥0∞)} ⊆ V)
    (hfg : Set.EqOn f g {y : M | riemannianEDist I x y < (r : ℝ≥0∞)}) :
    ksApproxEnergyDensity I U f r x = ksApproxEnergyDensity I V g r x := by sorry

/-- Weak convergence of the KS approximate energy measures on the open domain. -/
theorem ksEnergyDensity_weakLimit (hf : HasFiniteKSEnergy I U f)
    (φ : M → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    Tendsto
      (fun r : NNReal => ∫ x, φ x ∂(((riemannianVolume I M).restrict U).withDensity
        (ksApproxEnergyDensity I U f r)))
      (𝓝[>] (0 : NNReal))
      (𝓝 (∫ x, φ x ∂(((riemannianVolume I M).restrict U).withDensity
        (fun x => ENNReal.ofReal (ksEnergyDensity I hf.localEnergy x))))) := by sorry

include hZ

theorem ksEnergy_lt_top_of_locallyFinite {K : Set M}
    (hf : HasLocallyFiniteKSEnergy I U f) (hK : IsOpen K)
    (hcompact : IsCompact (closure K)) (hKU : closure K ⊆ U) :
    ksEnergy I hf K < ⊤ := by sorry

theorem HasLocallyFiniteKSEnergy.restrict {V : Set M}
    (hf : HasLocallyFiniteKSEnergy I U f) (hV : IsOpen V) (hVU : V ⊆ U) :
    HasLocallyFiniteKSEnergy I V f := by sorry

theorem ksEnergyDensity_restrict {V : Set M}
    (hf : HasLocallyFiniteKSEnergy I U f) (hV : IsOpen V) (hVU : V ⊆ U) :
    ksEnergyDensity I (HasLocallyFiniteKSEnergy.restrict I hf hV hVU) =ᵐ[(riemannianVolume I M).restrict V]
      ksEnergyDensity I hf := by sorry

theorem hasLocallyFiniteKSEnergy_of_openCover {ι : Type*}
    (V : ι → Set M) (hV : ∀ i, IsOpen (V i)) (hcover : U = ⋃ i, V i)
    (hf : ∀ i, HasLocallyFiniteKSEnergy I (V i) f) :
    HasLocallyFiniteKSEnergy I U f := by sorry