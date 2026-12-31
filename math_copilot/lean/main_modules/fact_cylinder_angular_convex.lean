-- fact_cylinder_angular_convex: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_cylinder_angular_convex_d61ab2ee) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open MeasureTheory Set Manifold Bundle TauCeti InnerProductSpace Laplacian
open scoped Manifold ContDiff

local instance ksCylinderContinuousMetric :
    IsContinuousRiemannianBundle ℂ (fun z : ℂ => TangentSpace 𝓘(ℝ, ℂ) z) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := 1)

/-- Real interval of cylinder heights, with possibly infinite ends. -/
def ksCylinderInterval (a b : EReal) : Set ℝ :=
  {t | a < (t : EReal) ∧ (t : EReal) < b}

/-- The covering strip in coordinates `z = t + iψ`. -/
def ksCylinderStrip (a b : EReal) : Set ℂ :=
  {z | z.re ∈ ksCylinderInterval a b}

/-- One angular period of the covering strip. -/
def ksCylinderFundamentalStrip (a b : EReal) : Set ℂ :=
  {z ∈ ksCylinderStrip a b | z.im ∈ Ioc 0 (2 * Real.pi)}

/-- Harmonicity on the covering strip. Only the values of the ambient map on the
strip matter: local harmonic representatives avoid requiring a continuous
extension of the map across the ends of the strip. -/
structure IsKSCylinderHarmonic {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsCATZeroSpace X] (a b : EReal) (u : ℂ → X) : Prop where
  hasLocallyFiniteKSEnergy : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (ksCylinderStrip a b) u
  locally_harmonic : ∀ z ∈ ksCylinderStrip a b, ∃ V : Set ℂ,
    IsOpen V ∧ z ∈ V ∧ V ⊆ ksCylinderStrip a b ∧
    ∃ w : ℂ → X, EqOn w u V ∧ IsKSHarmonicOn 𝓘(ℝ, ℂ) V w

/-- Equivariance for the deck translations, with generator acting on the target by `I`. -/
def IsKSCylinderEquivariant {X : Type*} [MetricSpace X] (I : X ≃ᵢ X)
    (a b : EReal) (u : ℂ → X) : Prop :=
  ∀ n : ℤ, ∀ z ∈ ksCylinderStrip a b,
    u (z + ⟨0, (n : ℝ) * (2 * Real.pi)⟩) = (I ^ n) (u z)

/-- The KS tensor diagonal in the `t` direction (index 0) or the `ψ` direction (index 1). -/
noncomputable def ksCylinderDirectionalEnergy {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {a b : EReal} {u : ℂ → X}
    (hu : IsKSCylinderHarmonic a b u) (i : Fin 2) (z : ℂ) : ℝ :=
  ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, ℂ) hu.hasLocallyFiniteKSEnergy).form z)
    (![1, Complex.I] i)

/-- Integrate a directional energy density over one angular period at height `t`. -/
noncomputable def ksCylinderSliceEnergy (e : ℂ → ℝ) (t : ℝ) : ℝ :=
  ∫ ψ in Ioc 0 (2 * Real.pi), e ⟨t, ψ⟩

/-- The cylinder distributional inequality, with test functions written as
periodic smooth lifts whose support lies over a compact set of heights. -/
def IsKSWeaklySubharmonicOnCylinder (a b : EReal) (e : ℂ → ℝ) : Prop :=
  LocallyIntegrableOn e (ksCylinderStrip a b) volume ∧
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → Function.Periodic φ (⟨0, 2 * Real.pi⟩ : ℂ) →
    (∃ K : Set ℝ, IsCompact K ∧ K ⊆ ksCylinderInterval a b ∧
      tsupport φ ⊆ Complex.re ⁻¹' K) → (∀ z, 0 ≤ φ z) →
    0 ≤ ∫ z in ksCylinderFundamentalStrip a b, e z * laplacian φ z

/-- The two coordinate energy densities of an equivariant harmonic map are
periodic almost everywhere and weakly subharmonic on the flat cylinder. -/
theorem ksCylinder_directionalEnergy_subharmonic
    {X : Type*} [MetricSpace X] [CompleteSpace X] [IsCATZeroSpace X]
    (I : X ≃ᵢ X) {a b : EReal} (hab : a < b) {u : ℂ → X}
    (hu : IsKSCylinderHarmonic a b u) (hequiv : IsKSCylinderEquivariant I a b u)
    (i : Fin 2) :
    let e := ksCylinderDirectionalEnergy hu i
    (∀ n : ℤ, ∀ᵐ z ∂(volume.restrict (ksCylinderStrip a b)),
      e (z + ⟨0, (n : ℝ) * (2 * Real.pi)⟩) = e z) ∧
    IsKSWeaklySubharmonicOnCylinder a b e := by
  sorry

/-- The circle integrals of the angular and radial energy densities each have
a convex representative on the open interval of cylinder heights. -/
theorem ksCylinder_sliceEnergy_ae_eq_convex
    {X : Type*} [MetricSpace X] [CompleteSpace X] [IsCATZeroSpace X]
    (I : X ≃ᵢ X) {a b : EReal} (hab : a < b) {u : ℂ → X}
    (hu : IsKSCylinderHarmonic a b u) (hequiv : IsKSCylinderEquivariant I a b u)
    (i : Fin 2) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ (ksCylinderInterval a b) g ∧
      ksCylinderSliceEnergy (ksCylinderDirectionalEnergy hu i) =ᵐ[
        volume.restrict (ksCylinderInterval a b)] g := by
  sorry