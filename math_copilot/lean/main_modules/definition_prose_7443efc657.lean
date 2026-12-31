-- definition_prose_7443efc657: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_7443efc657_d10edff4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- The fundamental group of the punctured unit disk, based at the point `1/2`. -/
abbrev PuncturedDiscFundamentalGroup :=
  FundamentalGroup ↥(Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ)) TauCeti.puncturedDiscBasepoint

/-- The positive meridian acts by this isometry. Its class generates the fundamental group
by `TauCeti.zpowers_puncturedDiscCircle_eq_top` and corresponds to the positive period of
the exponential covering (`Complex.isAddQuotientCoveringMap_exp`) restricted to the left
half-plane. The period identification uses simple connectedness of that half-plane:
`IsAddQuotientCoveringMap.fundamentalGroupEquiv` upgrades the endpoint homomorphism
`IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite` for a simply connected source.
Here `ρ` is evaluated directly on the meridian class, so no covering equivalence is needed
to define its meridian isometry. -/
noncomputable def puncturedDiscMonodromy {X : Type*} [MetricSpace X]
    (ρ : PuncturedDiscFundamentalGroup →* (X ≃ᵢ X)) : X ≃ᵢ X :=
  ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk TauCeti.puncturedDiscCircle))

/-- The circle energy attached to an isometry, namely its squared translation length divided
by the circle's circumference `2π`. The formula itself does not require semisimplicity. -/
noncomputable def circleEnergy {X : Type*} [MetricSpace X] (g : X ≃ᵢ X) : ℝ :=
  Metric.translationLength g ^ 2 / (2 * Real.pi)

/-- The circle energy of the meridian isometry of `ρ`. In the semisimple setting the
hypothesis is `Metric.IsSemisimple (puncturedDiscMonodromy ρ)`. -/
noncomputable def puncturedDiscEnergy {X : Type*} [MetricSpace X]
    (ρ : PuncturedDiscFundamentalGroup →* (X ≃ᵢ X)) : ℝ :=
  circleEnergy (puncturedDiscMonodromy ρ)

/-- The coefficient `c_ρ`, obtained by dividing the circle energy by `2π`. -/
noncomputable def puncturedDiscEnergyCoefficient {X : Type*} [MetricSpace X]
    (ρ : PuncturedDiscFundamentalGroup →* (X ≃ᵢ X)) : ℝ :=
  puncturedDiscEnergy ρ / (2 * Real.pi)

/-- The complex annulus with strict inner and outer radial inequalities. -/
def complexAnnulus (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R}

theorem circleEnergy_formula {X : Type*} [MetricSpace X] (g : X ≃ᵢ X)
    (ρ : PuncturedDiscFundamentalGroup →* (X ≃ᵢ X)) :
    circleEnergy g = Metric.translationLength g ^ 2 / (2 * Real.pi) ∧
      puncturedDiscEnergy ρ = circleEnergy (puncturedDiscMonodromy ρ) ∧
      puncturedDiscEnergyCoefficient ρ = puncturedDiscEnergy ρ / (2 * Real.pi) :=
  ⟨rfl, rfl, rfl⟩

theorem circleEnergy_nonneg_and_zero_iff {X : Type*} [MetricSpace X]
    (g : X ≃ᵢ X) (hg : Metric.IsSemisimple g) :
    0 ≤ circleEnergy g ∧ (circleEnergy g = 0 ↔ Metric.IsElliptic g) := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨div_nonneg (sq_nonneg _) hp.le, ?_⟩
  have hzero : circleEnergy g = 0 ↔ Metric.translationLength g = 0 := by
    simp [circleEnergy, div_eq_zero_iff, hp.ne']
  rw [hzero]
  refine ⟨?_, Metric.IsElliptic.translationLength_eq_zero⟩
  intro h
  obtain ⟨x, hx⟩ := hg
  exact ⟨x, (dist_eq_zero.mp ((Metric.mem_minSet_iff.mp hx).trans h)).symm⟩

theorem circleEnergy_eq_of_translationLength_eq {X : Type*} [MetricSpace X]
    (g h : X ≃ᵢ X) (hlen : Metric.translationLength g = Metric.translationLength h) :
    circleEnergy g = circleEnergy h := by
  simp only [circleEnergy, hlen]