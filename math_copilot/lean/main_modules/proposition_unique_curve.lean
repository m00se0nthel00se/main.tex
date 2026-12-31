-- proposition_unique_curve: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_unique_curve_0d654333) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson UniformSpace Bundle
open scoped Manifold ContDiff

/-- Two equivariant WP-harmonic maps on the universal cover of a smooth connected
algebraic curve coincide if both have logarithmic energy growth in the WP completion. -/
theorem wp_harmonic_eq_of_logarithmic_growth_curve
    {g : ℕ} [Fact (2 ≤ g)] {E X : Type} {G : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 1)
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X]
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (x₀ : GrowthQuotient G X) (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* MappingClassGroup g)
    (hρ : MonoidHom.IsSufficientlyLarge (g := g) ρ) :
    letI : IsManifold (modelWithCornersSelf ℝ E) ⊤ X := IsManifold.restrictScalars ℝ (inferInstance : IsManifold (modelWithCornersSelf ℂ E) ⊤ X)
    ∀ [RiemannianBundle (fun x : X => TangentSpace (modelWithCornersSelf ℝ E) x)]
      [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) 1 E
        (fun x : X => TangentSpace (modelWithCornersSelf ℝ E) x)],
    letI := wpCompletion_isCATZeroSpace g
    let r := growthDeckRepresentation hp e ((mcgWPIsometryHom g).comp ρ)
    let ρbar := (mcgCompletionAction g).comp ρ
    let hs : HasSemisimpleLocalMonodromies hp e ρbar S := by
      intro f hf he a
      exact mcgCompletionAction_isSemisimple _
    ∀ (form : SmoothTwoForm (modelWithCornersSelf ℝ E) X),
      KahlerFormInducesMetric form →
      ∀ (u v : MulActionHom (⇑r) X (TeichmullerSpace g)),
      TauCeti.Manifold.IsHarmonicMap (modelWithCornersSelf ℝ E) (teichmullerRealModel g) (⇑u) →
      TauCeti.Manifold.IsHarmonicMap (modelWithCornersSelf ℝ E) (teichmullerRealModel g) (⇑v) →
      (∀ w ∈ ({u, v} : Set (MulActionHom (⇑r) X (TeichmullerSpace g))),
        IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs
          (u := fun x => Completion.coe' (w x)) (by
            intro γ x
            change Completion.coe' (w (γ • x)) = (growthDeckRepresentation hp e ρbar) γ (Completion.coe' (w x))
            rw [show w (γ • x) = r γ (w x) from w.map_smul' γ x]
            exact (mcgCompletionAction_coe _ _).symm)) →
      u = v := by sorry