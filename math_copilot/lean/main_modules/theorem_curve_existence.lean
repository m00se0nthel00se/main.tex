-- theorem_curve_existence: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_curve_existence_95aa8092) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal BigOperators

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

/-- A locally Lipschitz section agreeing, in the inner half of every puncture
 disk, with the radially constant minimizing meridian model. -/
def PuncturedSurfaceSection.IsCurvePrototype (v : PuncturedSurfaceSection U) : Prop :=
  (∀ x : Mt, ∃ V : Set Mt, IsOpen V ∧ x ∈ V ∧
    ∃ K : NNReal, LipschitzOnWith K v.toFun V) ∧
  ∀ j : Fin n, ∃ (P : Z) (γ : ℝ → Z), P ∈ Metric.minSet (A.peripheral j) ∧
    IsGeodesicSegment γ P (A.peripheral j P) ∧
    ∀ p : diskHalfCylinder 1, Real.log 2 ≤ p.val.re →
      p.val.im ∈ Set.Icc 0 (2 * Real.pi) →
      (v.restrictDisk j).toFun p = circleReparametrize γ p.val.im

/-- A proper NPC representation with semisimple meridians admits a harmonic
 section of logarithmic energy growth. The metric upstairs is a lifted metric
 in the conformal class; no hyperbolicity or nonempty puncture set is required. -/
theorem exists_harmonicSection_curve [Nonempty Z]
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
      Isometry (fun x : Mt => γ • x)) :
    ∃ u : PuncturedSurfaceSection U,
      IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ u.toFun ∧ u.HasLogarithmicEnergyGrowth := by
  sorry

/-- The harmonic section can be chosen with the same core-energy excess bound
 as any prototype. Bounding the excess at each radius is equivalent to bounding
 its supremum, with the excess interpreted in `EReal` to retain infinite energy.
 The geodesic distance inequality, nested convex intersection, subharmonic
 comparison and weak maximum principle enter the proof, not the hypotheses. -/
theorem exists_harmonicSection_curve_le_prototype
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
      Isometry (fun x : Mt => γ • x))
    {F : Set Mt}
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume (𝓘(ℝ, ℂ)) Mt))
    (v : PuncturedSurfaceSection U) (hv : v.IsCurvePrototype) (C : ℝ)
    (hC : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (v.coreEnergy hF r : EReal) - ((∑ j : Fin n, A.energy j * Real.log (1 / r) : ℝ) : EReal)
        ≤ (C : EReal)) :
    ∃ u : PuncturedSurfaceSection U,
      IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ u.toFun ∧ u.HasLogarithmicEnergyGrowth ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 →
        (u.coreEnergy hF s : EReal) ≤ ((∑ j : Fin n, A.energy j * Real.log (1 / s) + C : ℝ) : EReal) := by
  sorry