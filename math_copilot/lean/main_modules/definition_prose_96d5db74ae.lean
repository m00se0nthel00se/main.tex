-- definition_prose_96d5db74ae: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_96d5db74ae_d78fae4e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open MeasureTheory Manifold AlgebraicGeometry TopologicalSpace
open scoped ENNReal Manifold ContDiff

/-- Planar area weighted by the inverse square modulus, namely `dρ/ρ dφ`
on the punctured plane. -/
noncomputable def crossingLogPolarMeasure : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))

/-- The product reference volume `dV₀` in crossing coordinates. -/
noncomputable def crossingReferenceMeasure : Measure (ℂ × ℂ) :=
  crossingLogPolarMeasure.prod crossingLogPolarMeasure

noncomputable def crossingPolarPoint (rho phi r theta : ℝ) : ℂ × ℂ :=
  (circleMap 0 rho phi, circleMap 0 r theta)

/-- First polar energy: the KS diagonal on `ρ ∂ρ` and `∂φ`. -/
noncomputable def crossingFirstEnergy (p : LinearMap.BilinForm ℝ (ℂ × ℂ))
    (z : ℂ × ℂ) : ℝ :=
  ksDirectionalEnergy p (z.1, (0 : ℂ)) + ksDirectionalEnergy p (Complex.I * z.1, (0 : ℂ))

/-- Second polar energy: the KS diagonal on `r ∂r` and `∂θ`. -/
noncomputable def crossingSecondEnergy (p : LinearMap.BilinForm ℝ (ℂ × ℂ))
    (z : ℂ × ℂ) : ℝ :=
  ksDirectionalEnergy p ((0 : ℂ), z.2) + ksDirectionalEnergy p ((0 : ℂ), Complex.I * z.2)

/-- The punctured disk on either axis. -/
def crossingPuncturedDisk (R : ℝ) : Opens ℂ :=
  ⟨complexAnnulus 0 R, by
    change IsOpen ({z : ℂ | (0 : ℝ) < ‖z‖} ∩ {z : ℂ | ‖z‖ < R})
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- The restrictions of the inverse crossing chart to the punctured axes. -/
structure CrossingAxisParametrizations (N : C.NormalTubes B) (p : B.crossings) (R : ℝ) where
  i : {a : Fin B.numComponents // p.1 ∈ B.component a}
  j : {a : Fin B.numComponents // p.1 ∈ B.component a}
  axis_i : letI := N.ambientCharts; (N.crossingChart p).axis i = false
  axis_j : letI := N.ambientCharts; (N.crossingChart p).axis j = true
  radius_pos : 0 < R
  radius_first : letI := N.ambientCharts; R ≤ (N.crossingChart p).firstRadius
  radius_second : letI := N.ambientCharts; R ≤ (N.crossingChart p).secondRadius
  first : crossingPuncturedDisk R → B.smoothComponent j.1
  second : crossingPuncturedDisk R → B.smoothComponent i.1
  first_eq : letI := N.ambientCharts; ∀ z : crossingPuncturedDisk R,
    B.smoothComponentInclusion j.1 (first z) = (N.crossingChart p).chart.symm (z.1, 0)
  second_eq : letI := N.ambientCharts; ∀ z : crossingPuncturedDisk R,
    B.smoothComponentInclusion i.1 (second z) = (N.crossingChart p).chart.symm (0, z.1)

/-- Density of the pulled-back component area form in logarithmic polar area.
The factor `‖z‖²` converts from planar area. -/
noncomputable def crossingComponentDensity (K : C.PoincareKahler P)
    (j : Fin B.numComponents) {R : ℝ}
    (a : crossingPuncturedDisk R → B.smoothComponent j) (z : ℂ) : ℝ≥0∞ := by
  classical
  letI := N.componentCharts j
  letI := N.componentReal j
  letI := N.componentComplex j
  exact if h : z ∈ crossingPuncturedDisk R then
    let w : crossingPuncturedDisk R := ⟨z, h⟩
    let d := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a w
    ENNReal.ofReal (poincareTwoFormValue (K.curvePair j).form (a w)
      (d (1 : ℂ)) (d Complex.I) * ‖z‖ ^ 2)
  else 0

noncomputable def CrossingAxisParametrizations.density₁ {p : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N p R) (K : C.PoincareKahler P) : ℂ → ℝ≥0∞ :=
  crossingComponentDensity K A.j.1 A.first

noncomputable def CrossingAxisParametrizations.density₂ {p : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N p R) (K : C.PoincareKahler P) : ℂ → ℝ≥0∞ :=
  crossingComponentDensity K A.i.1 A.second

/-- The crossing integrand, with `density₁` on Σⱼ and `density₂` on Σᵢ. -/
noncomputable def crossingModelWeight {X : Type*} [MetricSpace X] (gi gj : X ≃ᵢ X)
    (density₁ density₂ : ℂ → ℝ≥0∞) (z : ℂ × ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (circleEnergy gj) * density₁ z.1 +
    ENNReal.ofReal (circleEnergy gi) * density₂ z.2) / ENNReal.ofReal (2 * Real.pi)

/-- The model mass in coordinates. -/
noncomputable def crossingModelMeasure {X : Type*} [MetricSpace X] (gi gj : X ≃ᵢ X)
    (density₁ density₂ : ℂ → ℝ≥0∞) : Measure (ℂ × ℂ) :=
  crossingReferenceMeasure.withDensity (crossingModelWeight gi gj density₁ density₂)

/-- The model mass for the given crossing chart and Poincaré metrics. -/
noncomputable def CrossingAxisParametrizations.modelMeasure {p : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N p R) (K : C.PoincareKahler P)
    {X : Type*} [MetricSpace X] (gi gj : X ≃ᵢ X) : Measure (ℂ × ℂ) :=
  crossingModelMeasure gi gj (A.density₁ K) (A.density₂ K)

theorem crossingModelMeasure_eq {X : Type*} [MetricSpace X] (gi gj : X ≃ᵢ X)
    (density₁ density₂ : ℂ → ℝ≥0∞) (V : Set (ℂ × ℂ)) (hV : MeasurableSet V) :
    crossingModelMeasure gi gj density₁ density₂ V = ∫⁻ z in V,
      (ENNReal.ofReal (circleEnergy gj) * density₁ z.1 +
        ENNReal.ofReal (circleEnergy gi) * density₂ z.2) /
        ENNReal.ofReal (2 * Real.pi) ∂crossingReferenceMeasure :=
  withDensity_apply (crossingModelWeight gi gj density₁ density₂) hV

/-- The truncated bidisk `𝔅(s)` with outer radius `R`. -/
def crossingTruncatedBidisk (R s : ℝ) : Set (ℂ × ℂ) :=
  (complexAnnulus s R) ×ˢ (complexAnnulus s R)

/-- The local representative of the shell, using the boundary convention of
the difference of the truncated bidisks. -/
def crossingShell (R r₁ r₂ : ℝ) : Set (ℂ × ℂ) :=
  crossingTruncatedBidisk R r₁ \ crossingTruncatedBidisk R r₂

theorem crossingModelMeasure_mono_additive (R r₁ r₂ : ℝ) :
    crossingShell R r₁ r₂ = crossingTruncatedBidisk R r₁ \ crossingTruncatedBidisk R r₂ := rfl