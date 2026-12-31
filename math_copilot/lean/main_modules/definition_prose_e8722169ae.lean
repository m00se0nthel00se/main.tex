-- definition_prose_e8722169ae: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e8722169ae_4c1a0ebd) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry TopologicalSpace MeasureTheory
open scoped Manifold

universe u

/-- The normal-annulus model in base coordinates. `a` is the coordinate
area density, while `d.kappa` is the coefficient of the restricted Levi form. -/
noncomputable def PoincareTubeScalars.modelAnnulusIntegral
    (d : PoincareTubeScalars) (a : ℂ → ℝ) {X : Type u} [MetricSpace X]
    (g : X ≃ᵢ X) (U : Set ℂ) (r₁ r₂ : ℝ) : ℝ :=
  let t₁ := Real.log (1 / r₁)
  let t₂ := Real.log (1 / r₂)
  circleEnergy g * (∫ u in U, a u) * (t₁ - t₂) -
    (circleEnergy g / 2) * (∫ u in U, d.kappa u) * Real.log (t₁ / t₂)

theorem PoincareTubeScalars.modelAnnulusIntegral_eq
    (d : PoincareTubeScalars) (a : ℂ → ℝ) {X : Type u} [MetricSpace X]
    (g : X ≃ᵢ X) (U : Set ℂ) (r₁ r₂ : ℝ) :
    d.modelAnnulusIntegral a g U r₁ r₂ =
      circleEnergy g * (∫ u in U, a u) * (Real.log (1 / r₁) - Real.log (1 / r₂)) -
        (circleEnergy g / 2) * (∫ u in U, d.kappa u) *
          Real.log (Real.log (1 / r₁) / Real.log (1 / r₂)) := rfl

/-- The model integral of `U ×ˢ complexAnnulus r₁ r₂` in the smooth-point
patch `D`, used for measurable `U ⊆ Ω` and `0 < r₁ < r₂ ≤ R` in the chart's
radius range. `g` is the positive normal meridian holonomy. -/
noncomputable abbrev PoincareTubeCoordinates.modelAnnulusIntegral
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
    {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}
    {P : C.PoincareKahlerInput N} {K : C.PoincareKahler P}
    {j : Fin B.numComponents} {Ω : Set ℂ}
    (D : PoincareTubeCoordinates K j Ω) {X : Type u} [MetricSpace X]
    (g : X ≃ᵢ X) (U : Set ℂ) (r₁ r₂ : ℝ) : ℝ :=
  D.scalars.modelAnnulusIntegral D.lambda g U r₁ r₂