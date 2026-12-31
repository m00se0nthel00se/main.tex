-- remark_d6dc6eb3c7: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nremark_d6dc6eb3c7_884883a3) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- A holomorphic map on the conjugate source is antiholomorphic on the original source. -/
theorem mdifferentiable_conjugate_source_iff {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    (u : M → N) :
    let c := conjugateComplexStructure E M
    let Anti := Complex.IsAntiholomorphic E M F N u
    letI : ChartedSpace E M := c.chartedSpace
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) u ↔ Anti := by sorry

/-- A biholomorphism with conjugate source is anti-biholomorphic in both directions
for the original charts. -/
theorem conjugate_source_biholomorph_is_anti {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [cM : ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace N] [cN : ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N] :
    let c := conjugateComplexStructure E M
    letI : ChartedSpace E M := c.chartedSpace
    ∀ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) M N ⊤,
      @Complex.IsAntiholomorphic E M F N _ _ _ cM _ _ _ cN e ∧
      @Complex.IsAntiholomorphic F N E M _ _ _ cN _ _ _ cM e.symm := by sorry

/-- The original deck transformations are holomorphic also for the conjugate atlas. -/
theorem conjugate_deck_action {G E X : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction G X] [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X] :
    let c := conjugateComplexStructure E X
    letI : ChartedSpace E X := c.chartedSpace
    ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X := by sorry

/-- The conjugate source uses the same contractible covering space, properly
 discontinuous deck action, projection, and complex model dimension. The algebraic
 model and compactification are conjugated over `Spec ℂ`; the orbit atlas is
 formed upstairs using the conjugate charts. -/
theorem conjugate_source_maximality_and_growth {G E X Z : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [ContractibleSpace X] [MulAction G X] [ProperlyDiscontinuousSMul G X]
    [ContinuousConstSMul G X] [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (C : QPCompactification S) (x : X)
    (ρ : FundamentalGroup (GrowthQuotient G X) (growthProjection G X x) →* (Z ≃ᵢ Z))
    (hs : HasSemisimpleLocalMonodromies
      (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G)) ⟨x, rfl⟩ ρ S) :
    let hp : IsQuotientCoveringMap (growthProjection G X) G :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    let e : (growthProjection G X) ⁻¹' {growthProjection G X x} := ⟨x, rfl⟩
    let Max := C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient G X) (growthProjection G X x)))
    let OldGrowth := fun (u : X → Z) (hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u) =>
      IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρ S hs hu
    let XbarAlg := PaperLib.AlgebraicGeometry.complexConjugateScheme C.Xbar_alg
    let XAlg := PaperLib.AlgebraicGeometry.complexConjugateScheme S.X_alg
    let oldPoint : GrowthQuotient G X → QPComplexPoint XAlg := fun y => (S.iota y).conjugate
    let c := conjugateComplexStructure E X
    let hm := c.isManifold
    let hc := conjugate_deck_action (G := G) (E := E) (X := X)
    letI : ChartedSpace E X := c.chartedSpace
    letI : IsManifold 𝓘(ℂ, E) ⊤ X := hm
    letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X := hc
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection G X) ∧
    ∃ (Sbar : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
      (Cbar : QPCompactification Sbar)
      (j : Sbar.X_alg ≅ XAlg)
      (_k : Cbar.Xbar_alg ≅ XbarAlg),
      (∀ y, (Sbar.iota y).val ≫ j.hom = (oldPoint y).val) ∧
      (Cbar.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient G X) (growthProjection G X x))) ↔ Max) ∧
      ∃ hsbar : HasSemisimpleLocalMonodromies hp e ρ Sbar,
        ∀ (u : X → Z) (hu : IsRhoEquivariant (growthDeckRepresentation hp e ρ) u),
          IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρ Sbar hsbar hu ↔ OldGrowth u hu := by sorry

/-- In logarithmic coordinates complex conjugation reflects the angle, taking
 the holonomy to its inverse and preserving the annular KS energy. -/
theorem diskSection_reflection_logarithmic_growth {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (s : DiskSection 1 I) :
    ∃ t : DiskSection 1 I⁻¹,
      (∀ (w : diskHalfCylinder 1) (v : diskHalfCylinder 1),
        v.val = star w.val → t.toFun w = s.toFun v) ∧
      Metric.translationLength I⁻¹ = Metric.translationLength I ∧
      (t.HasLogarithmicEnergyGrowth ↔ s.HasLogarithmicEnergyGrowth) ∧
      ∀ (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient),
        ∃ ht : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) t.ambient,
          ∀ (r r₀ : ℝ), 0 < r → r < r₀ → r₀ ≤ 1 →
            ksEnergy 𝓘(ℝ, ℂ) ht (diskAnnulusRect r r₀) =
              ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r r₀) := by sorry