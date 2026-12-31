-- theorem_smooth_points: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_smooth_points_a54f6425) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory Set TauCeti
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- The induced divisor area, expressed in base coordinates by the zero-section map. -/
noncomputable def smoothPointBaseArea (K : C.PoincareKahler P) (j : Fin B.numComponents)
    {Ω : Set ℂ} (zero : Ω → C.analyticSpace) : Measure ℂ :=
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI : MeasurableSpace (B.smoothComponent j) := borel _
  letI : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
  letI : MeasurableSpace C.analyticSpace := borel _
  let g := (K.curvePair j).metric.toContinuousRiemannianMetric
  letI : RiemannianBundle (fun x : B.smoothComponent j => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toRiemannianMetric⟩
  letI := Bundle.instIsContinuousRiemannianBundle g
  Measure.map Subtype.val (Measure.comap zero (Measure.map (B.smoothComponentInclusion j)
    (riemannianVolume 𝓘(ℝ, ℂ) (B.smoothComponent j))))

variable {X G Z : Type*} [EMetricSpace X] [Group G] [MulAction G X]
  [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

/-- Express the section in a logarithmic trivialization on physical times greater
than `b`, translating time by `b` for the unit half-cylinder API. -/
noncomputable def smoothPointCylinderSection {Ω : Set ℂ}
    (u : FlatBundleSection ρ X) (b : ℝ) (L : ℂ × ℂ → X) (m : G)
    (hm : ∀ w ∈ Ω, ∀ z : ℂ, b < z.re →
      L (w, z + ⟨0, 2 * Real.pi⟩) = m • L (w, z)) : NormalTubeCylinderSection Ω Z where
  lift q := u (L (⟨q 0, q 1⟩, ⟨q 2 + b, q 3⟩))
  monodromy := ρ m
  twist w hw t ht θ := by
    change u (L (⟨w.re, w.im⟩, ⟨t + b, θ + 2 * Real.pi⟩)) =
      ρ m (u (L (⟨w.re, w.im⟩, ⟨t + b, θ⟩)))
    have he : (⟨t + b, θ + 2 * Real.pi⟩ : ℂ) = ⟨t + b, θ⟩ + ⟨0, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp
    have hw' : (⟨w.re, w.im⟩ : ℂ) ∈ Ω := by simpa using hw
    rw [he, hm _ hw' _ (by change b < t + b; linarith)]
    exact u.map_smul' m _

/-- Both tail integrals, using physical time and one angular period. -/
noncomputable def SmoothPointTailBounds {Ω : Set ℂ} (f : NormalTubeCylinderSection Ω Z)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (μ : Measure ℂ) (b t₀ : ℝ) : Prop :=
  lintegral (Measure.comap Subtype.val μ) (fun p : Ω =>
    ∫⁻ t in Ioi t₀, (normalTubeEnergyExcess f p (t - b)).toENNReal) < (⊤ : ℝ≥0∞) ∧
  (∫⁻ q in Ω ×ˢ (Ioi t₀ ×ˢ Ioc (0 : ℝ) (2 * Real.pi)),
      let x := normalTubeCylinderPoint q.1 (q.2.1 - b) q.2.2
      ENNReal.ofReal ((normalTubeParallelEnergy (f := f) hf x +
        normalTubePerpEnergy (f := f) hf x) / q.2.1 ^ 2)
      ∂(μ.prod (volume.prod volume))) < (⊤ : ℝ≥0∞)

/-- Uniform excess over all finite annuli in almost every transverse disk. -/
noncomputable def SmoothPointSliceBounds {Ω : Set ℂ} (f : NormalTubeCylinderSection Ω Z)
    (μ : Measure ℂ) (b s₀ : ℝ) : Prop :=
  ∀ᵐ w : Ω ∂(Measure.comap Subtype.val μ),
    ∃ (hw : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (f.diskSlice w).ambient)
      (A : ℝ), ∀ l h : ℝ, s₀ ≤ l → l < h →
      let e := ksEnergy 𝓘(ℝ, ℂ) hw (diskCylinderRect (l - b) (h - b))
      e < (⊤ : ℝ≥0∞) ∧ 0 ≤ e.toReal - circleEnergy f.monodromy * (h - l) ∧
        e.toReal - circleEnergy f.monodromy * (h - l) ≤ A

variable [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]

/-- The truncated-energy comparison from surface existence, with the prescribed prototype. -/
noncomputable def HasSurfacePrototypeEnergyBound
    (hproj : IsQuotientCoveringMap proj G)
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (hss : ∀ g : G, Metric.IsSemisimple (ρ g))
    (k : FlatBundleSection ρ X) (hk : PrototypeLocallyLipschitz E proj (k : X → Z))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) : Prop :=
  let I := 𝓘(ℝ, E)
  let hper : PrototypePeripheralSemisimple N proj ρ := by
    intro j a p hp r hr hr' θ l g hl he hg
    exact hss g
  let V := buildPrototypeSection N k hproj hk hper
  let v := prototypeSection N k V
  ∃ (hv : HasLocallyFiniteKSEnergy I univ (v : X → Z)) (A : NNReal),
    ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
      sectionEnergy I proj (ρ := ρ) (fun g x => u.map_smul' g x)
          hu.hasLocallyFiniteKSEnergy hF (N.truncatedManifold s) ≤
        sectionEnergy I proj (ρ := ρ) (prototypeSection_equivariant V) hv hF
          (N.truncatedManifold s) + (A : ℝ≥0∞)

/-- The shell covering used for the local upper bound, with the disk of interest
included among the smooth pieces. The covering is independent of the shell radii. -/
structure SmoothPointShellCover {R : ℝ} (Q : SmoothShellPatch P proj G R) where
  radius_le : R ≤ normalTubeCutoffRadius
  numPatches : ℕ
  patches : Fin numPatches → SmoothShellPatch P proj G R
  patchIndex : Fin numPatches
  patch_eq : patches patchIndex = Q
  finiteCrossings : Set.Finite B.crossings
  outer : B.crossings → ℝ
  outer_ge : ∀ b, R ≤ outer b
  axes : ∀ b, CrossingAxisParametrizations N b (outer b)
  cover : ∀ r₁ r₂ (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ R),
    (proj ⁻¹' N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans radius_le)) =ᵐ[riemannianVolume 𝓘(ℝ, E) X]
      proj ⁻¹' ((⋃ i, (patches i).annulus r₁ r₂) ∪
        ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂))

/-- Compatible charts for the annular lower bound and the prototype estimates.
The base is in the smooth divisor locus; no exclusion of whole crossing charts is imposed. -/
structure SmoothPointShellCoordinates (K : C.PoincareKahler P) {R : ℝ}
    (Q : SmoothShellPatch P proj G R) where
  tube : PoincareTubeCoordinates K Q.component Q.base
  center_eq : tube.center = Q.center
  chart_eq : tube.chart = Q.chart
  frame_eq : tube.frameIndex = Q.frame
  prototypeDisk : PrototypeTubeDiskPatch (G := G) N proj
  component_eq : prototypeDisk.component = Q.component
  disk_eq : prototypeDisk.disk = Q.base
  prototype_center_eq : HEq prototypeDisk.frameCenter Q.center
  prototype_chart_eq : HEq prototypeDisk.chart Q.chart
  meridian_eq : prototypeDisk.meridian = Q.meridian

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

variable (_hSurface : Module.finrank ℂ E = 2) (_hBoundary : C.boundary.Nonempty)
    (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : IsProperNPCRepresentation ρ Λ hgen)
    (hss : ∀ g : G, Metric.IsSemisimple (ρ g))
    (k : FlatBundleSection ρ X) (hk : PrototypeLocallyLipschitz E proj (k : X → Z))
    (_hprototype :
      let hper : PrototypePeripheralSemisimple N proj ρ := by
        intro j a p hp r hr hr' θ l g hl he hg
        exact hss g
      PrototypeLocallyLipschitz E proj
        (prototypeSection N k (buildPrototypeSection N k hproj hk hper) : X → Z))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (hbound : HasSurfacePrototypeEnergyBound (N := N) hproj hF hss k hk u hu)

include _hSurface _hBoundary _hsmooth _hmetric _hproper _hprototype hbound in
/-- Tail integrability at a smooth point in unitary normal coordinates. -/
theorem harmonicSection_smooth_points {R : ℝ} (_hR : 0 < R)
    (Q : SmoothShellPatch P proj G R) (_shellCover : SmoothPointShellCover Q)
    (_coordinates : SmoothPointShellCoordinates K Q) :
    let b := diskLogRadius R
    let f := smoothPointCylinderSection u b Q.liftPoint Q.meridian Q.lift_shift
    let μ := smoothPointBaseArea K Q.component (fun p : Q.base => Q.point (p.1, 0))
    ∃ hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
        (normalTubeCylinderDomain Q.base) f.lift,
      ∃ t₀ : ℝ, max 0 b < t₀ ∧ ∀ t ≥ t₀, SmoothPointTailBounds f hf μ b t := by sorry

include _hSurface _hBoundary _hsmooth _hmetric _hproper _hprototype hbound in
/-- Tail integrability in any smaller adapted holomorphic chart, and the annular
energy excess estimate for almost every holomorphic transverse slice. -/
theorem harmonicSection_smooth_points_holomorphic
    {R : ℝ} (_hR : 0 < R) (Q : SmoothShellPatch P proj G R)
    (_shellCover : SmoothPointShellCover Q) (_coordinates : SmoothPointShellCoordinates K Q)
    (χ : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ))
    (_hχ : letI := N.ambientCharts
      MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) χ χ.source)
    (_hχinv : letI := N.ambientCharts
      MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) χ.symm χ.target)
    (c : ℂ) (r b : ℝ) (_hr : 0 < r)
    (_hcompact : Metric.closedBall c r ×ˢ Metric.closedBall (0 : ℂ) (Real.exp (-b)) ⊆ χ.target)
    (_hzero : ∀ w ∈ Metric.closedBall c r,
      χ.symm (w, 0) ∈ Q.point '' (Q.base ×ˢ ({0} : Set ℂ)))
    (L : ℂ × ℂ → X) (m : G)
    (_hL : ContinuousOn L (Metric.ball c r ×ˢ {z : ℂ | b < z.re}))
    (_hLproj : ∀ w ∈ Metric.ball c r, ∀ z : ℂ, b < z.re →
      C.inclusion (proj (L (w, z))) = χ.symm (w, ksLogPolarPoint z.re z.im))
    (hm : ∀ w ∈ Metric.ball c r, ∀ z : ℂ, b < z.re →
      L (w, z + ⟨0, 2 * Real.pi⟩) = m • L (w, z)) :
    let f := smoothPointCylinderSection u b L m hm
    let μ := smoothPointBaseArea K Q.component (fun w : Metric.ball c r => χ.symm (w.1, 0))
    ∃ hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
        (normalTubeCylinderDomain (Metric.ball c r)) f.lift,
      ∃ s₀ : ℝ, max 0 b < s₀ ∧
        (∀ s ≥ s₀, SmoothPointTailBounds f hf μ b s) ∧ SmoothPointSliceBounds f μ b s₀ := by sorry