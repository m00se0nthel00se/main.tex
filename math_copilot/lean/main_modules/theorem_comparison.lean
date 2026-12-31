-- theorem_comparison: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_comparison_3c3b581e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold

attribute [local instance] IsometryEquiv.instMulAction

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- The lift of the pointwise fiberwise geodesic interpolation. -/
noncomputable def PuncturedSurfaceSection.geodesicInterpolationLift
    (h k : PuncturedSurfaceSection U) (s : ℝ) : Mt → Z :=
  ksGeodesicInterpolation (fun x => catZeroGeodesic (h.toFun x) (k.toFun x)) s

/-- Equivariance of the canonical interpolation used to bundle the section. -/
theorem PuncturedSurfaceSection.geodesicInterpolationLift_equivariant
    (h k : PuncturedSurfaceSection U) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ γ x, h.geodesicInterpolationLift k s (γ • x) =
      A.rho γ (h.geodesicInterpolationLift k s x) := by sorry

/-- The local energy witness needed to bundle the interpolating section. The
canonical segments are `isGeodesicSegment_catZeroGeodesic`; their two-point
bound is `IsGeodesicSegment.dist_le_add`. -/
theorem PuncturedSurfaceSection.geodesicInterpolationLift_locallyFiniteEnergy
    (h k : PuncturedSurfaceSection U) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasLocallyFiniteKSEnergy (𝓘(ℝ, ℂ)) Set.univ (h.geodesicInterpolationLift k s) := by sorry

/-- Pointwise constant-speed interpolation of sections, computed on equivariant lifts. -/
noncomputable def PuncturedSurfaceSection.geodesicInterpolation
    (h k : PuncturedSurfaceSection U) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    PuncturedSurfaceSection U :=
  ⟨h.geodesicInterpolationLift k s, h.geodesicInterpolationLift_equivariant k hs,
    h.geodesicInterpolationLift_locallyFiniteEnergy k hs⟩

variable [ChartedSpace ℂ A.surface.carrier]
  [IsManifold (𝓘(ℝ, ℂ)) 1 A.surface.carrier]
  [RiemannianBundle (fun b : A.surface.carrier => TangentSpace (𝓘(ℝ, ℂ)) b)]

/-- The fiberwise distance between harmonic sections of logarithmic energy growth is constant.
For the puncture argument, `TauCeti.SubharmonicOn.le_of_le_frontier` gives
comparison with the logarithmic barrier. In complex coordinates use
`Complex.isPlurisubharmonicOn_coe_iff_subharmonicOn`, then
`Complex.isPlurisubharmonicOn_ball_of_punctured_bddAbove` and
`Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le` across the puncture.
The strong maximum principle uses `Complex.IsPlurisubharmonicOn.eq_of_le_of_isConnected`
in connected charts. These principles enter the proof, not the statement. -/
theorem PuncturedSurfaceSection.distanceOnBase_eq_const
    (h k : PuncturedSurfaceSection U)
    (hmetric : IsLocalRiemannianIsometry (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) U.projection)
    (hconf : U.IsConformalOnPunctureDisks)
    (hh : IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨h.toFun, h.equivariant⟩ : FlatBundleSection A.rho Mt))
    (hk : IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨k.toFun, k.equivariant⟩ : FlatBundleSection A.rho Mt))
    (hlog : h.HasLogarithmicEnergyGrowth) (klog : k.HasLogarithmicEnergyGrowth) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : A.surface.carrier,
      FlatBundleSection.distanceOnBase U.projection
        (⟨h.toFun, h.equivariant⟩ : FlatBundleSection A.rho Mt)
        (⟨k.toFun, k.equivariant⟩ : FlatBundleSection A.rho Mt) b = D := by sorry

/-- Fiberwise geodesic interpolation preserves harmonicity for the two sections in the comparison theorem.
The weak maximum principle used in the comparison argument is
`TauCeti.PDE.UniformlyEllipticOn.value_le_const_of_measure_ne_top`, with
`TauCeti.W1p`, `TauCeti.w1p0Submodule`, and `TauCeti.PDE.energyFormH1`. -/
theorem PuncturedSurfaceSection.isHarmonicSection_geodesicInterpolation
    (h k : PuncturedSurfaceSection U)
    (hmetric : IsLocalRiemannianIsometry (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) U.projection)
    (hconf : U.IsConformalOnPunctureDisks)
    (hh : IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨h.toFun, h.equivariant⟩ : FlatBundleSection A.rho Mt))
    (hk : IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨k.toFun, k.equivariant⟩ : FlatBundleSection A.rho Mt))
    (hlog : h.HasLogarithmicEnergyGrowth) (klog : k.HasLogarithmicEnergyGrowth)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let f := h.geodesicInterpolation k hs
    IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨f.toFun, f.equivariant⟩ : FlatBundleSection A.rho Mt) := by sorry

/-- The three KS tensors have the same representative on the base. The equations
are expressed by pullback along the local Riemannian isometry (so null sets are
checked in local covering charts). The diagonal gives the squared speed in every
Lipschitz vector field direction, and the trace gives the squared gradient. -/
theorem PuncturedSurfaceSection.geodesicInterpolation_pullbackTensor_eq
    (h k : PuncturedSurfaceSection U)
    (hmetric : IsLocalRiemannianIsometry (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) U.projection)
    (hconf : U.IsConformalOnPunctureDisks)
    (hh : IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨h.toFun, h.equivariant⟩ : FlatBundleSection A.rho Mt))
    (hk : IsHarmonicSection (𝓘(ℝ, ℂ)) (⟨k.toFun, k.equivariant⟩ : FlatBundleSection A.rho Mt))
    (hlog : h.HasLogarithmicEnergyGrowth) (klog : k.HasLogarithmicEnergyGrowth)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let I := 𝓘(ℝ, ℂ)
    let f := h.geodesicInterpolation k hs
    let pf := (ksPullbackTensor I f.locallyFiniteEnergy).form
    let ph := (ksPullbackTensor I h.locallyFiniteEnergy).form
    let pk := (ksPullbackTensor I k.locallyFiniteEnergy).form
    ∃ baseForm : (b : A.surface.carrier) → TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ,
      ∀ᵐ x ∂riemannianVolume I Mt,
        (∀ v w : TangentSpace I x,
          pf x v w = ph x v w ∧ ph x v w = pk x v w ∧
          pk x v w = baseForm (U.projection x) (mfderiv I I U.projection x v)
            (mfderiv I I U.projection x w)) ∧
        (∀ v : TangentSpace I x,
          ksDirectionalEnergy (pf x) v = ksDirectionalEnergy (ph x) v ∧
          ksDirectionalEnergy (ph x) v = ksDirectionalEnergy (pk x) v) ∧
        ksEnergyDensity I f.locallyFiniteEnergy x = ksEnergyDensity I h.locallyFiniteEnergy x ∧
        ksEnergyDensity I h.locallyFiniteEnergy x = ksEnergyDensity I k.locallyFiniteEnergy x := by sorry