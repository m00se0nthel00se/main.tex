-- fact_dm_radial_estimate: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_dm_radial_estimate_907166de) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal

/-- The radial unit vector on the base lifts to the real vector `-1 / |z|`
at the chosen log-polar coordinate of `z`. -/
noncomputable def diskRadialDirectionalEnergy {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {F : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F) (z : ℂ) : ℝ :=
  ksDirectionalEnergy
    ((ksPullbackTensor 𝓘(ℝ, ℂ) hf).form ⟨-Real.log ‖z‖, Complex.arg z⟩)
    ((-1 / ‖z‖ : ℝ) : ℂ)

/-- An ambient representative of the section extending to the outer circle.
Continuity, including at the outer circle, is supplied by harmonicity of the representative. -/
def DiskSection.IsClosedLift {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z}
    (u : DiskSection 1 I) (F : ℂ → Z) : Prop :=
  (∀ p : diskHalfCylinder 1, F p.1 = u.toFun p) ∧
  ∀ p : ℂ, diskLogRadius 1 ≤ p.re → F (p + ⟨0, 2 * Real.pi⟩) = I (F p)

/-- The one-sided energy bound on annuli with outer radius one. -/
def diskHasOuterLogarithmicEnergyBound {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {F : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (I : Z ≃ᵢ Z) (C₀ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 →
    ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect r 1) ≤
      ENNReal.ofReal (circleEnergy I * Real.log (1 / r) + C₀)

theorem DiskSection.radial_energy_estimate (C₀ : ℝ) :
    ∃ C : ℝ, ∀ {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
      (ρ : PuncturedDiscFundamentalGroup →* (Z ≃ᵢ Z)),
      let I := puncturedDiscMonodromy ρ
      ∀ (_hI : Metric.IsSemisimple I) (u : DiskSection 1 I) (F : ℂ → Z)
        (_hF : u.IsClosedLift F) (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F),
        let hf := hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
        diskHasOuterLogarithmicEnergyBound hf I C₀ →
        ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) (1 / 4) \ {0}),
          diskRadialDirectionalEnergy hf z ≤ C / (‖z‖ ^ 2 * (-Real.log ‖z‖)) := by sorry

theorem DiskSection.radial_energy_vanishes {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] (ρ : PuncturedDiscFundamentalGroup →* (Z ≃ᵢ Z))
    (hI : Metric.IsSemisimple (puncturedDiscMonodromy ρ))
    (u : DiskSection 1 (puncturedDiscMonodromy ρ)) (F : ℂ → Z)
    (hF : u.IsClosedLift F) (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F) (C₀ : ℝ)
    (hE : diskHasOuterLogarithmicEnergyBound (hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
      (puncturedDiscMonodromy ρ) C₀) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) r₀ \ {0}),
        (-Real.log ‖z‖) * ‖z‖ ^ 2 *
          diskRadialDirectionalEnergy (hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) z ≤ ε := by sorry