-- lemma_shell_crossing: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_crossing_2ee1ebef) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- The crossing coordinates on the open surface, used on the chart source. -/
noncomputable def crossingCoordinate (N : C.NormalTubes B) (b : B.crossings) (x : M) : ℂ × ℂ :=
  letI := N.ambientCharts
  (N.crossingChart b).chart (C.inclusion x)

/-- The representative downstairs of a coordinate region in the crossing chart. -/
def crossingBaseRegion (N : C.NormalTubes B) (b : B.crossings) (D : Set (ℂ × ℂ)) : Set M :=
  letI := N.ambientCharts
  C.inclusion ⁻¹' (N.crossingChart b).chart.source ∩ crossingCoordinate N b ⁻¹' D

lemma crossingBaseRegion_isOpen (b : B.crossings) {D : Set (ℂ × ℂ)} (hD : IsOpen D) :
    IsOpen (crossingBaseRegion N b D) := by
  letI := N.ambientCharts
  let c := (N.crossingChart b).chart
  change IsOpen (C.inclusion ⁻¹' (c.source ∩ c ⁻¹' D))
  exact (c.continuousOn.isOpen_inter_preimage c.open_source hD).preimage C.interior_embedding.continuous

lemma crossingBidisk_isOpen (b : B.crossings) (R : ℝ) :
    IsOpen (crossingBaseRegion N b (crossingTruncatedBidisk R 0)) :=
  crossingBaseRegion_isOpen b ((crossingPuncturedDisk R).isOpen.prod (crossingPuncturedDisk R).isOpen)

/-- The frame dual to logarithmic polar coordinates, up to signs of the radial parameters. -/
noncomputable def crossingLogPolarFrame (z : ℂ × ℂ) : Fin 4 → ℂ × ℂ :=
  ![(z.1, 0), (Complex.I * z.1, 0), (0, z.2), (0, Complex.I * z.2)]

/-- The first axis area, obtained by integrating the component area density. -/
noncomputable def CrossingAxisParametrizations.area₁ {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (K : C.PoincareKahler P) : ℝ≥0∞ :=
  ∫⁻ z in crossingPuncturedDisk R, A.density₁ K z ∂crossingLogPolarMeasure

noncomputable def CrossingAxisParametrizations.area₂ {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (K : C.PoincareKahler P) : ℝ≥0∞ :=
  ∫⁻ z in crossingPuncturedDisk R, A.density₂ K z ∂crossingLogPolarMeasure

attribute [local instance] IsometryEquiv.instMulAction

variable {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

/-- The square root of the lifted logarithmic frame's Gram determinant
converts Riemannian volume to the reference logarithmic polar density. -/
theorem crossingEnergyDensity_estimate (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R)
    (_hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius)
    (_hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v)) :
    let I := 𝓘(ℝ, E)
    let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
    let q := crossingCoordinate N b ∘ proj
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (f : FlatBundleSection ρ X) (hf : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (f : X → Z)),
        ∀ᵐ x ∂(riemannianVolume I X).restrict (proj ⁻¹' U),
          let z := q x
          let d := (show E →L[ℝ] (ℂ × ℂ) from mfderiv I 𝓘(ℝ, ℂ × ℂ) q x).inverse
          let t := (ksPullbackTensor I hf).form x
          let p := t.compl₁₂ d.toLinearMap d.toLinearMap
          let w : Fin 4 → TangentSpace I x := fun i => d (crossingLogPolarFrame z i)
          let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (w i) (w j)
          let e₁ := crossingFirstEnergy p z
          let e₂ := crossingSecondEnergy p z
          |ksEnergyDensity I hf x * Real.sqrt gram.det -
            ((A.density₁ K z.1).toReal * e₂ + (A.density₂ K z.2).toReal * e₁)| ≤
              L * ‖z.1‖ * ‖z.2‖ * (e₁ + e₂) := by
  sorry

/-- Upper and lower shell energy estimates in the inner crossing bidisk.
The inequalities use extended nonnegative energies. -/
theorem crossingShell_estimates (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (_hR : R ≤ V.innerRadius)
    (_hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X)) :
    let I := 𝓘(ℝ, E)
    let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
    let hU := crossingBidisk_isOpen (N := N) b R
    let gi := ρ (V.crossing b).meridian₁
    let gj := ρ (V.crossing b).meridian₂
    let v := prototypeSection N k V
    ∃ L : ℝ, 0 ≤ L ∧
      ∃ hv : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (v : X → Z),
        ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
          let D := crossingShell R r₁ r₂
          let W := crossingBaseRegion N b D
          let m := A.modelMeasure K gi gj D
          sectionEnergyOpen I proj hU (ρ := ρ) (fun g x _ => prototypeSection_equivariant V g x) hv hF W ≤
            m + ENNReal.ofReal L ∧
          ∀ (f : FlatBundleSection ρ X) (hf : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (f : X → Z)),
            m ≤ sectionEnergyOpen I proj hU (ρ := ρ) (fun g x _ => f.map_smul' g x) hf hF W + ENNReal.ofReal L := by
  sorry

/-- Uniform bounded remainder in the logarithmic asymptotic of the crossing
model mass, where `-Real.log r` is the height of radius `r`. -/
theorem crossingShellModelAsymptotic (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) {Y : Type*} [MetricSpace Y]
    (gi gj : Y ≃ᵢ Y)
    (_hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius) :
    ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      |(A.modelMeasure K gi gj (crossingShell R r₁ r₂)).toReal -
        (circleEnergy gj * (A.area₁ K).toReal + circleEnergy gi * (A.area₂ K).toReal) *
          (Real.log r₂ - Real.log r₁)| ≤ L := by
  sorry