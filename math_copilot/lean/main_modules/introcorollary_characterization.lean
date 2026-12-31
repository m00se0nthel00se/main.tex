-- introcorollary_characterization: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrocorollary_characterization_f95aa594) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson
open scoped Manifold ContDiff

/-- Under the hypotheses of holomorphic rigidity, equivariant holomorphic or
antiholomorphic identification with Teichmüller space is equivalent to maximality
of the quotient with its identity fundamental-group representation. -/
theorem hauptRigidity_iff_maximal {g : ℕ} (hg : 2 ≤ g)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [ContractibleSpace X] [MulAction (MappingClassGroup g) X]
    [ProperlyDiscontinuousSMul (MappingClassGroup g) X]
    (hHol : ∀ a : MappingClassGroup g,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : X => a • x))
    (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H]
    (_hKahler : letI := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ⊤ X)
      ∃ form : SmoothTwoForm 𝓘(ℝ, E) X,
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (_hDim : 3 * g - 3 ≤ Module.finrank ℂ E) :
    letI : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun a => (hHol a.val).contMDiff⟩
    letI : ContinuousConstSMul H X := ⟨fun a => (hHol a.val).continuous⟩
    letI : IsCancelSMul H X := hrSourceRestrictedFree H
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    letI : IsManifold 𝓘(ℂ, E) ⊤ (GrowthQuotient H X) := TauCeti.instIsManifoldQuotient
    ∀ (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X))
      (C : QPCompactification S) (x : X),
      letI := teichmullerChartedSpace g hg
      letI := teichmullerIsManifold g hg
      ((∃ e : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) X (TeichmullerSpace g) ⊤,
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y) ∨
      (∃ e : X ≃ₜ TeichmullerSpace g,
        Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g) (⇑e) ∧
        Complex.IsAntiholomorphic (TeichmullerComplexModel g) (TeichmullerSpace g) E X (⇑e.symm) ∧
        ∀ (a : MappingClassGroup g) (y : X), e (a • y) = a • e y)) ↔
      C.IsMaximal (MonoidHom.id (FundamentalGroup (GrowthQuotient H X) (growthProjection H X x))) := by
  intro S C x
  let : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X := ⟨fun gamma ↦ (hHol gamma.val).contMDiff⟩
  let : ContinuousConstSMul H X := ⟨fun gamma ↦ (hHol gamma.val).continuous⟩
  let : IsCancelSMul H X := hrSourceRestrictedFree H
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  constructor
  · intro he
    refine quotient_isMaximal_of_equivariant_biholomorphism_or_antibiholomorphism
      hg H (E := E) (U := X) S ?_ C (growthProjection H X x)
    rcases he with ⟨equiv, hequiv⟩ | ⟨equiv, hForward, hBackward, hequiv⟩
    · exact Or.inl ⟨equiv, fun gamma y ↦ hequiv gamma.val y⟩
    · exact Or.inr ⟨equiv, hForward, hBackward, fun gamma y ↦ hequiv gamma.val y⟩
  · exact hauptRigidity hg hHol H _hKahler _hDim S C x