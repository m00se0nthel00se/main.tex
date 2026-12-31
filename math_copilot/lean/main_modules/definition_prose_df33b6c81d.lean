-- definition_prose_df33b6c81d: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_df33b6c81d_cf27caf4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold

universe u v w

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M]
  {n : ℕ} {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type w} [EMetricSpace Mt] [SimplyConnectedSpace Mt] [ChartedSpace ℂ Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]

/-- The fiber over `p`, presented by compatible target coordinates in all lifts of `p`. -/
def PuncturedSurfaceCover.Fiber (U : PuncturedSurfaceCover A Mt) (p : A.surface.carrier) :
    Type (max w v) :=
  { f : (U.projection ⁻¹' {p}) → Z //
    ∀ γ x y, y.val = γ • x.val →
      f y = A.deckRepresentation U.quotientCover U.baseLift γ (f x) }

/-- Evaluation at a chosen lift identifies the flat-bundle fiber with the target. -/
noncomputable def PuncturedSurfaceCover.fiberEquiv (U : PuncturedSurfaceCover A Mt)
    {p : A.surface.carrier} (e : U.projection ⁻¹' {p}) : U.Fiber p ≃ Z := by
  let q := U.quotientCover.fiberEquivGroup e
  let ρ := A.deckRepresentation U.quotientCover U.baseLift
  refine Equiv.ofBijective (fun f => f.val e) ⟨?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    funext x
    exact (f.property (q x) e x (U.quotientCover.fiberEquivGroup_smul_self e).symm).trans
      ((congrArg (ρ (q x)) h).trans
        (g.property (q x) e x (U.quotientCover.fiberEquivGroup_smul_self e).symm).symm)
  · intro z
    refine ⟨⟨fun x => ρ (q x) z, ?_⟩, ?_⟩
    · intro γ x y h
      have hq : q y = γ * q x := (U.quotientCover.fiberEquivGroup_eq_iff e y _).2 (by
        rw [mul_smul, U.quotientCover.fiberEquivGroup_smul_self e]
        exact h)
      change ρ (q y) z = ρ γ (ρ (q x) z)
      rw [hq, map_mul]
      rfl
    · change ρ (q e) z = z
      rw [show q e = 1 from U.quotientCover.fiberEquivGroup_self e, map_one]
      rfl

variable [IsManifold (𝓘(ℝ, ℂ)) 1 Mt] [MeasurableSpace Mt] [BorelSpace Mt]
  [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]

/-- The harmonic sections with logarithmic energy growth, in the upstairs-map presentation. -/
def PuncturedSurfaceCover.harmonicSections (U : PuncturedSurfaceCover A Mt) :
    Set (PuncturedSurfaceSection U) :=
  { f | IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ f.toFun ∧ f.HasLogarithmicEnergyGrowth }

theorem PuncturedSurfaceCover.harmonicSections_harmonic_equivariant
    {U : PuncturedSurfaceCover A Mt} {f : PuncturedSurfaceSection U}
    (hf : f ∈ U.harmonicSections) :
    IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ f.toFun ∧
      ∀ γ x, f.toFun (γ • x) = A.deckRepresentation U.quotientCover U.baseLift γ (f.toFun x) := by
  refine ⟨hf.1, fun γ x => ?_⟩
  have hγ : (U.quotientCover.fundamentalGroupEquiv U.baseLift).symm
      (MulEquiv.inv' _ γ) = γ :=
    (MulEquiv.symm_apply_eq _).2 (U.endpoint γ).symm
  change f.toFun (γ • x) = A.rho
    ((U.quotientCover.fundamentalGroupEquiv U.baseLift).symm (MulEquiv.inv' _ γ)) (f.toFun x)
  rw [hγ]
  exact f.equivariant γ x

theorem PuncturedSurfaceCover.harmonicSections_logarithmicGrowth
    {U : PuncturedSurfaceCover A Mt} {f : PuncturedSurfaceSection U}
    (hf : f ∈ U.harmonicSections) : f.HasLogarithmicEnergyGrowth := hf.2