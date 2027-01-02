-- introtheorem_hr: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_hr_0369ab77) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson
open scoped Manifold ContDiff

/-- The restricted action supplies the freeness instance for the orbit manifold. -/
theorem hrSourceRestrictedFree {g : ℕ} {X : Type} [TopologicalSpace X]
    [MulAction (MappingClassGroup g) X] [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] : IsCancelSMul H X := by
  sorry

/-- A maximal smooth quasiprojective quotient of the contractible Kähler source, in
complex dimension at least that of Teichmüller space, gives equivariant rigidity. -/
theorem hauptRigidity {g : ℕ} (hg : 2 ≤ g)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [ContractibleSpace X] [MulAction (MappingClassGroup g) X]
    [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (hHol : ∀ a : MappingClassGroup g,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : X => a • x))
    (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H]
    (hKahler : letI := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ⊤ X)
      ∃ form : SmoothTwoForm 𝓘(ℝ, E) X,
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E) :
    letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun a => (hHol a.val).contMDiff⟩
    letI : ContinuousConstSMul H X := ⟨fun a => (hHol a.val).continuous⟩
    letI : IsCancelSMul H X := hrSourceRestrictedFree H
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    letI : IsManifold 𝓘(ℂ, E) ⊤ (GrowthQuotient H X) := TauCeti.instIsManifoldQuotient
    ∀ (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X))
      (C : QPCompactification S) (x : X),
      C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))) →
      letI := teichmullerChartedSpace g hg
      letI := teichmullerIsManifold g hg
      (∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤,
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) ∨
      (∃ e : X ≃ₜ TeichmullerSpace g,
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) (⇑e) ∧
        Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E X (⇑e.symm) ∧
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) := by
  sorry