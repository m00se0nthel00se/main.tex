-- definition_disk_growth: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Filter Asymptotics Manifold TauCeti

open scoped Manifold ENNReal

/-- Distance to `P` is little-oh of `t = log (1 / |z|)` on the chosen lift of the sector. -/
def DiskSection.IsSublogarithmicAt {Z : Type*} [MetricSpace Z]
    {R : ℝ} {I : Z ≃ᵢ Z} (f : DiskSection R I) (P : Z) : Prop :=
  let t : diskHalfCylinder R → ℝ := fun x => x.1.re
  (fun x => dist (f.toFun x) P) =o[comap t atTop ⊓ 𝓟 (diskSector R)] t

/-- Sub-logarithmic growth of the lift on a full angular sector. -/
def DiskSection.HasSublogarithmicGrowth {Z : Type*} [MetricSpace Z]
    {R : ℝ} {I : Z ≃ᵢ Z} (f : DiskSection R I) : Prop :=
  ∃ P : Z, f.IsSublogarithmicAt P

/-- The annular logarithmic energy bounds with additive constant `C`.
`circleEnergy I` is the energy of the positive meridian holonomy. -/
def DiskSection.HasLogarithmicEnergyBound {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (f : DiskSection 1 I)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f.ambient)
    (C : ℝ) : Prop :=
  ∀ (r r₀ : ℝ) (hr : 0 < r) (hrr₀ : r < r₀) (hr₀ : r₀ ≤ 1 / 2),
    let hsub : diskAnnulusRect r r₀ ⊆ diskHalfCylinder 1 := by
      intro x hx
      have h₀ : 0 < r₀ := lt_trans hr hrr₀
      have h₁ : r₀ ≤ 1 := le_trans hr₀ (by norm_num)
      have hlog : diskLogRadius 1 ≤ diskLogRadius r₀ :=
        Real.log_le_log (by norm_num) (one_div_le_one_div_of_le h₀ h₁)
      exact hlog.trans_lt (diskAnnulusRect_subset_halfCylinder r r₀ hx)
    let E := f.energy hf r r₀ hsub hsub
    ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ E ∧
    E ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C)

/-- Logarithmic energy growth of a section on the punctured unit disk. -/
def DiskSection.HasLogarithmicEnergyGrowth {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (f : DiskSection 1 I) : Prop :=
  ∃ hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f.ambient,
    ∃ C : ℝ, f.HasLogarithmicEnergyBound hf C

theorem DiskSection.isSublogarithmicAt_iff {Z : Type*} [MetricSpace Z]
    {R : ℝ} {I : Z ≃ᵢ Z} (f : DiskSection R I) (P Q : Z) :
    f.IsSublogarithmicAt P ↔ f.IsSublogarithmicAt Q := by
  have key : ∀ P Q : Z, f.IsSublogarithmicAt P → f.IsSublogarithmicAt Q := by
    intro P Q h
    unfold DiskSection.IsSublogarithmicAt at *
    intro t
    have ht : Tendsto t (comap t atTop ⊓ 𝓟 (diskSector R)) atTop :=
      tendsto_comap.mono_left inf_le_left
    have hc : (fun _ : diskHalfCylinder R => dist P Q) =o[comap t atTop ⊓ 𝓟 (diskSector R)] t :=
      (isLittleO_const_id_atTop (dist P Q)).comp_tendsto ht
    refine IsBigO.trans_isLittleO ?_ (h.add hc)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
    exact dist_triangle _ _ _
  exact ⟨key P Q, key Q P⟩

theorem DiskSection.hasSublogarithmicGrowth_iff {Z : Type*} [MetricSpace Z]
    {R : ℝ} {I : Z ≃ᵢ Z} (f : DiskSection R I) :
    f.HasSublogarithmicGrowth ↔
      ∃ P : Z,
        let t : diskHalfCylinder R → ℝ := fun x => x.1.re
        (fun x => dist (f.toFun x) P) =o[comap t atTop ⊓ 𝓟 (diskSector R)] t :=
  Iff.rfl

theorem DiskSection.hasLogarithmicEnergyGrowth_iff {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (f : DiskSection 1 I) :
    f.HasLogarithmicEnergyGrowth ↔
      ∃ hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f.ambient,
        ∃ C : ℝ, ∀ (r r₀ : ℝ), 0 < r → r < r₀ → r₀ ≤ 1 / 2 →
          ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤
            ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect r r₀) ∧
          ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect r r₀) ≤
            ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C) :=
  Iff.rfl