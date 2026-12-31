-- definition_prose_8ff3f412e2: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_8ff3f412e2_b14cb0b2) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold

variable {M : Type} [TopologicalSpace M]
  {R : Type*} [TopologicalSpace R] [T2Space R] [CompactSpace R]
  [ConnectedSpace R] [ChartedSpace ℂ R] [IsManifold (𝓘(ℂ, ℂ)) ⊤ R]
  {n : ℕ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {C : Set M} {b : M}

/-- The representation on the punctured completion of the curve, obtained by
including the curve and changing the base point along the chosen path. -/
def curveRestrictedRepresentation (ρ : FundamentalGroup M b →* (Z ≃ᵢ Z))
    {S : PuncturedRiemannSurface R n} {x₀ : S.carrier} (e : S.carrier ≃ₜ C)
    (p : Path (algebraicCurveInclusion C (e x₀)) b) :
    FundamentalGroup S.carrier x₀ →* (Z ≃ᵢ Z) :=
  subvarietyRepresentation ρ
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map ((algebraicCurveInclusion C).comp ⟨e, e.continuous⟩) x₀))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
  [ConnectedSpace M] {B : SmoothQuasiProjectiveStructure E M}

/-- A choice of smooth punctured completion and base point for a curve in `𝒞`,
with its monodromy identified with the restriction of the ambient monodromy.
The corresponding flat bundle is the restriction of the ambient flat bundle
via `associatedBundle_subvariety_sections`. -/
structure CurveHarmonicModel (B : SmoothQuasiProjectiveStructure E M) (C : Set M)
    (ρ : FundamentalGroup M b →* (Z ≃ᵢ Z)) (A : PuncturedSurfaceRepresentation R Z n) where
  memFamily : C ∈ piOneSurjectiveCurves B
  identify : A.surface.carrier ≃ₜ C
  holomorphic : ∃ f : R → M,
    MDifferentiableOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, E)) f A.surface.regularSet ∧
      ∀ x : A.surface.carrier, f x = (identify x : M)
  basePath : Path (algebraicCurveInclusion C (identify A.basepoint)) b
  restricted : A.rho = curveRestrictedRepresentation ρ identify basePath

variable {ρ : FundamentalGroup M b →* (Z ≃ᵢ Z)}
  {A : PuncturedSurfaceRepresentation R Z n}
  {Rt : Type*} [EMetricSpace Rt] [SimplyConnectedSpace Rt] [ChartedSpace ℂ Rt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Rt]
  [IsManifold (𝓘(ℝ, ℂ)) 1 Rt] [MeasurableSpace Rt] [BorelSpace Rt]
  [SecondCountableTopology Rt]
  [RiemannianBundle (fun x : Rt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Rt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Rt]

/-- The space `ℋ_C` of harmonic sections of the restricted flat bundle, with
logarithmic energy growth at the punctures, in the equivariant-map presentation. -/
abbrev CurveHarmonicSections (_D : CurveHarmonicModel B C ρ A)
    (U : PuncturedSurfaceCover A Rt) := ↥U.harmonicSections

theorem curveHarmonicSections_eq (D : CurveHarmonicModel B C ρ A)
    (U : PuncturedSurfaceCover A Rt) :
    CurveHarmonicSections D U =
      {f : PuncturedSurfaceSection U //
        IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ f.toFun ∧ f.HasLogarithmicEnergyGrowth} := rfl

/-- Evaluation over a point of the curve in the flat-bundle fiber presentation. -/
def curveHarmonicEvaluation (D : CurveHarmonicModel B C ρ A)
    (U : PuncturedSurfaceCover A Rt) (x : C) :
    CurveHarmonicSections D U → U.Fiber (D.identify.symm x) :=
  U.harmonicEvaluation (D.identify.symm x)

variable (D : CurveHarmonicModel B C ρ A) (U : PuncturedSurfaceCover A Rt)
  (hmetric : ∀ x : Rt, ∃ s : ℝ, 0 < s ∧
    ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
      let L := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
        (fun y : Rt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : R) (U.projection y : R)) x
      inner ℝ v w = s * inner ℝ (L v) (L w))
  (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
    Isometry (fun x : Rt => γ • x))

/-- The metric on `ℋ_C` induced by evaluation at the chosen lift of the base point. -/
@[instance_reducible] noncomputable def curveHarmonicSectionMetric : MetricSpace (CurveHarmonicSections D U) :=
  U.harmonicSectionMetric hmetric hdeck

theorem curveHarmonicSectionMetric_dist (h k : CurveHarmonicSections D U) :
    letI := curveHarmonicSectionMetric D U hmetric hdeck
    dist h k = dist (h.val.toFun U.baseLift.val) (k.val.toFun U.baseLift.val) := rfl

theorem curveHarmonicSections_nonempty_bounded_complete_catZero [Nonempty Z] :
    letI := curveHarmonicSectionMetric D U hmetric hdeck
    Nonempty (CurveHarmonicSections D U) ∧
      Bornology.IsBounded (Set.univ : Set (CurveHarmonicSections D U)) ∧
      CompleteSpace (CurveHarmonicSections D U) ∧
      IsCATZeroSpace (CurveHarmonicSections D U) := by
  obtain ⟨_, sectionMap, _⟩ := (U.harmonicEvaluation_range hmetric hdeck U.baseLift).1
  exact ⟨⟨sectionMap⟩, U.harmonicSections_bounded_complete_catZero hmetric hdeck⟩

/-- Evaluation at every point of `C` is an isometry with closed convex image.
The image properties are expressed in the isometric coordinate of a lift. -/
theorem curveHarmonicEvaluation_isometry_closed_convex [Nonempty Z] (x : C)
    (e : U.projection ⁻¹' {D.identify.symm x}) :
    letI := curveHarmonicSectionMetric D U hmetric hdeck
    letI := U.fiberMetric e
    Isometry (curveHarmonicEvaluation D U x) ∧
      IsClosed (Set.range (U.fiberEquiv e ∘ curveHarmonicEvaluation D U x)) ∧
      Metric.IsGeodesicallyConvex
        (Set.range (U.fiberEquiv e ∘ curveHarmonicEvaluation D U x)) := by
  exact ⟨U.isometry_harmonicEvaluation hmetric hdeck e,
    (U.harmonicEvaluation_range hmetric hdeck e).2.2⟩