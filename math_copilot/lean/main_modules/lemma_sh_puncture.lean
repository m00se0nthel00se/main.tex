-- lemma_sh_puncture: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_sh_puncture_7dd56d23) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set Filter Manifold TauCeti
open scoped Topology Manifold ENNReal

/-- A subharmonic function with sublogarithmic upper growth at the puncture is
bounded above throughout the punctured disk by its maximum on the outer circle. -/
theorem subharmonicOn_puncturedDisc_le_boundaryMax {R : ℝ} (hR : 0 < R)
    {ν : ℂ → ℝ}
    (hsub : SubharmonicOn ν (Metric.ball (0 : ℂ) R \ {0}))
    (hcont : ContinuousOn ν (Metric.closedBall (0 : ℂ) R \ {0}))
    (hzero : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun z : ℂ => ν z + ε * Real.log ‖z‖) (𝓝[≠] (0 : ℂ)) atBot) :
    ∃ m : ℝ, IsGreatest (ν '' Metric.sphere (0 : ℂ) R) m ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, ν z ≤ m := by
  sorry

/-- The full angular lift of the annulus, in logarithmic coordinates. -/
def diskAnnulusLift (r R : ℝ) : Set ℂ :=
  {p ∈ diskHalfCylinder R | p.re < diskLogRadius r}

theorem diskAnnulusRect_subset_lift (r R : ℝ) :
    diskAnnulusRect r R ⊆ diskAnnulusLift r R := by
  intro p hp
  exact ⟨hp.1.1, hp.1.2⟩

theorem diskAnnulusRect_subset_halfCylinder (r R : ℝ) :
    diskAnnulusRect r R ⊆ diskHalfCylinder R := by
  intro p hp
  exact hp.1.1

/-- The vertical Korevaar–Schoen energy of a finite-energy annular section into a
complete CAT(0) space bounds the circle energy of its holonomy times the logarithmic
width of the annulus. `DiskSection.energy` uses logarithmic coordinates on the
radius-`R` annulus, with the same normalization as on the rescaled unit disk. -/
theorem DiskSection.circleEnergy_mul_log_le_energy {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (f : DiskSection R I)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskAnnulusLift r R) f.ambient)
    (hfin : f.energy hf r R (diskAnnulusRect_subset_lift r R)
      (diskAnnulusRect_subset_halfCylinder r R) < ⊤) :
    ENNReal.ofReal (circleEnergy I * Real.log (R / r)) ≤
      f.energy hf r R (diskAnnulusRect_subset_lift r R)
        (diskAnnulusRect_subset_halfCylinder r R) := by
  sorry