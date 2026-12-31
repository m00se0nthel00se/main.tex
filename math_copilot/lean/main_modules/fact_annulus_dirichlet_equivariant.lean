-- fact_annulus_dirichlet_equivariant: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_annulus_dirichlet_equivariant_16942bfc) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set Manifold
open scoped Manifold

/-- The closed logarithmic lift of the annulus with inner radius `r` and outer
radius `1`, in the Euclidean coordinates of `diskHalfCylinder`. -/
def diskClosedAnnulusStrip (r : ℝ) : Set ℂ :=
  {p | 0 ≤ p.re ∧ p.re ≤ diskLogRadius r}

/-- The annulus Dirichlet problem in lift coordinates. The holonomy is imposed
by the positive angular generator, and harmonicity of the section is tested on
the open lift. The maps are ambient representatives for the KS API. -/
theorem exists_equivariant_annulus_dirichlet {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [TauCeti.IsCATZeroSpace Z] (I : Z ≃ᵢ Z)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (k : ℂ → Z) (hk : LocallyLipschitzOn (diskClosedAnnulusStrip r) k)
    (hkI : ∀ p ∈ diskClosedAnnulusStrip r, k (p + ⟨0, 2 * Real.pi⟩) = I (k p)) :
    ∃ (u : ℂ → Z) (hu : HasFiniteKSEnergy 𝓘(ℝ, ℂ) (diskAnnulusRect r 1) u),
      (∀ p ∈ diskClosedAnnulusStrip r, u (p + ⟨0, 2 * Real.pi⟩) = I (u p)) ∧
      ContinuousOn u (diskClosedAnnulusStrip r) ∧
      (∀ θ : ℝ, u ⟨0, θ⟩ = k ⟨0, θ⟩ ∧
        u ⟨diskLogRadius r, θ⟩ = k ⟨diskLogRadius r, θ⟩) ∧
      IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) u ∧
      ∀ (w : ℂ → Z) (hw : HasFiniteKSEnergy 𝓘(ℝ, ℂ) (diskAnnulusRect r 1) w),
        (∀ p ∈ diskClosedAnnulusStrip r, w (p + ⟨0, 2 * Real.pi⟩) = I (w p)) →
        ContinuousOn w (diskClosedAnnulusStrip r) →
        (∀ θ : ℝ, w ⟨0, θ⟩ = k ⟨0, θ⟩ ∧
          w ⟨diskLogRadius r, θ⟩ = k ⟨diskLogRadius r, θ⟩) →
        ksEnergy 𝓘(ℝ, ℂ) hu.localEnergy (diskAnnulusRect r 1) ≤
          ksEnergy 𝓘(ℝ, ℂ) hw.localEnergy (diskAnnulusRect r 1) := by
  sorry