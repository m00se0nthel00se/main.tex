-- corollary_disk_converse: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ncorollary_disk_converse_91d958d6) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set Manifold TauCeti
open scoped Manifold ENNReal

/-- The three estimates of the punctured disk Dirichlet theorem, in unit disk coordinates. -/
def diskDirichletEstimates {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsCATZeroSpace X] (I : X ≃ᵢ X) (U : ℂ → X)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ r r₀ : ℝ, 0 < r → r < r₀ → r₀ ≤ 1 →
      let E := ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect r r₀)
      ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ E ∧
        E ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C)) ∧
    (∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ θ : ℝ,
      diskRadialUpperSpeedSq U r θ ≤ C / (r ^ 2 * (-Real.log r))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ θ : ℝ, (-Real.log r) * r ^ 2 * diskRadialUpperSpeedSq U r θ < ε)

theorem DiskSection.dirichlet_converse {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsCATZeroSpace X] {I : X ≃ᵢ X} (hI : Metric.IsSemisimple I)
    (u : DiskSection 1 I) (U : ℂ → X) (hU : u.IsClosedLift U)
    (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U)
    (hb : ∃ L : NNReal, LipschitzOnWith L (fun θ : ℝ => U ⟨diskLogRadius 1, θ⟩)
      (Icc 0 (2 * Real.pi)))
    (hg : u.HasSublogarithmicGrowth) :
    diskDirichletEstimates I U (hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) := by
  sorry

/-- The same estimates on any strictly smaller punctured disk, after rescaling it to radius one. -/
theorem DiskSection.dirichlet_converse_smaller {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsCATZeroSpace X] {I : X ≃ᵢ X} (hI : Metric.IsSemisimple I)
    {R : ℝ} (u : DiskSection R I)
    (hu : ∀ p ∈ diskHalfCylinder R, ∃ (V : Set ℂ) (F : ℂ → X),
      IsOpen V ∧ p ∈ V ∧ V ⊆ diskHalfCylinder R ∧
        EqOn F u.ambient V ∧ IsKSHarmonicOn 𝓘(ℝ, ℂ) V F)
    (hg : u.HasSublogarithmicGrowth) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (U : ℂ → X) (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U),
      (∀ p : diskHalfCylinder r,
        U ⟨p.1.re - diskLogRadius r, p.1.im⟩ = (u.restrict hr hrR).toFun p) ∧
      diskDirichletEstimates I U hf := by
  sorry