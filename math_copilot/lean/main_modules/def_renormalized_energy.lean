-- def_renormalized_energy: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_renormalized_energy_acae2b92) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped Manifold ENNReal Topology BigOperators

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt} {F : Set Mt}

/-- Energy on the core obtained by deleting the radius-`r` disks. -/
noncomputable def PuncturedSurfaceSection.coreEnergy (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (r : ℝ) : ℝ≥0∞ :=
  sectionEnergy 𝓘(ℝ, ℂ) (fun x => (U.projection x : M)) (ρ := A.rho) f.equivariant
    f.locallyFiniteEnergy hF (A.surface.core r)

/-- Core energy minus the real logarithmic model, computed in `EReal`. -/
noncomputable def PuncturedSurfaceSection.coreEnergyExcess (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (r : ℝ) : EReal :=
  (f.coreEnergy hF r : EReal) - ((∑ j : Fin n, A.energy j * Real.log (1 / r) : ℝ) : EReal)

/-- The renormalized energy `J₀`, with positive radii tending to zero. -/
noncomputable def PuncturedSurfaceSection.renormalizedEnergy (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) : EReal :=
  liminf (f.coreEnergyExcess hF) (nhdsWithin (0 : ℝ) (Set.Ioi 0))

theorem PuncturedSurfaceSection.renormalizedEnergy_eq (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) :
    f.renormalizedEnergy hF =
      liminf (fun r : ℝ => (f.coreEnergy hF r : EReal) -
        ((∑ j : Fin n, A.energy j * Real.log (1 / r) : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := rfl

/-- The real model is cast only after summation, and its subtraction leaves infinite
core energy infinite. -/
theorem PuncturedSurfaceSection.renormalizedEnergy_eq_top (f : PuncturedSurfaceSection U)
    (hF : IsFundamentalDomain (FundamentalGroup A.surface.carrier A.basepoint) F
      (riemannianVolume 𝓘(ℝ, ℂ) Mt)) (r : ℝ) :
    f.coreEnergyExcess hF r = (f.coreEnergy hF r : EReal) -
      ((∑ j : Fin n, A.energy j * Real.log (1 / r) : ℝ) : EReal) ∧
    (f.coreEnergy hF r = ⊤ → f.coreEnergyExcess hF r = ⊤) := by
  refine ⟨rfl, fun h => ?_⟩
  unfold PuncturedSurfaceSection.coreEnergyExcess
  rw [h]
  exact EReal.top_sub_coe _