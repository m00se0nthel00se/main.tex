-- theorem_unique: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_unique_830d201b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson UniformSpace Bundle
open scoped Manifold ContDiff

attribute [local instance] IsometryEquiv.instMulAction

/-- A sufficiently large mapping-class representation admits at most one equivariant
pluriharmonic map to Teichmüller space of logarithmic energy growth. The base variety
is presented as the orbit quotient of its simply connected holomorphic cover. -/
theorem wp_pluriharmonic_eq_of_logarithmic_growth
    {g : ℕ} [hg : Fact (2 ≤ g)] {E X : Type} {G : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X]
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (x₀ : GrowthQuotient G X) (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* MappingClassGroup g)
    (hρ : MonoidHom.IsSufficientlyLarge (g := g) ρ) :
    letI := wpCompletion_isCATZeroSpace g
    letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
        (TeichmullerSpace g) := teichmullerIsManifold g hg.out
    letI := (instWPIsContMDiffRiemannianBundle g).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    let r := growthDeckRepresentation hp e ((mcgWPIsometryHom g).comp ρ)
    let ρbar := (mcgCompletionAction g).comp ρ
    let hs : HasSemisimpleLocalMonodromies hp e ρbar S := by
      intro f hf he a
      exact mcgCompletionAction_isSemisimple _
    ∀ (u v : MulActionHom (⇑r) X (TeichmullerSpace g)),
      IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑u) →
      IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑v) →
      (∀ w ∈ ({u, v} : Set (MulActionHom (⇑r) X (TeichmullerSpace g))),
        IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs
          (u := fun x => Completion.coe' (w x)) (by
            intro γ x
            change Completion.coe' (w (γ • x)) =
              (growthDeckRepresentation hp e ρbar) γ (Completion.coe' (w x))
            rw [show w (γ • x) = r γ (w x) from w.map_smul' γ x]
            exact (mcgCompletionAction_coe _ _).symm)) →
      u = v := by sorry