-- def_conjugate_structure: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_conjugate_structure_d1588015) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
universe u v u' v'

/-- The conjugate complex structure uses the original space and topology, with
charts postcomposed by a complex-antilinear change of model coordinates. -/
structure ConjugateComplexStructure (E : Type u) (M : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [c : ChartedSpace E M] where
  modelConj : E ≃ₜ E
  modelConj_add : ∀ x y : E, modelConj (x + y) = modelConj x + modelConj y
  modelConj_smul : ∀ (a : ℂ) (x : E), modelConj (a • x) = (starRingEnd ℂ a) • modelConj x
  chartedSpace : ChartedSpace E M
  atlas_eq : @atlas E _ M _ chartedSpace =
    (fun e : OpenPartialHomeomorph M E => e.trans modelConj.toOpenPartialHomeomorph) ''
      @atlas E _ M _ c
  chartAt_eq : ∀ x : M, @chartAt E _ M _ chartedSpace x =
    (@chartAt E _ M _ c x).trans modelConj.toOpenPartialHomeomorph
  isManifold : @IsManifold ℂ _ E _ _ E _ (modelWithCornersSelf ℂ E) ⊤ M _ chartedSpace
  isAntiholomorphic_id : @Complex.IsAntiholomorphic E M E M _ _ _ c _ _ _ chartedSpace id

/-- The conjugate complex manifold of a complex manifold. -/
noncomputable def conjugateComplexStructure (E : Type u) (M : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] :
    ConjugateComplexStructure E M := sorry

/-- An antiholomorphic map into the original complex manifold is holomorphic
when its target is given the conjugate complex structure. -/
theorem mdifferentiable_into_conjugateComplexStructure
    {E : Type u} {M : Type v} {E' : Type u'} {N : Type v'}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold (modelWithCornersSelf ℂ E') ⊤ N]
    {f : N → M} (hf : Complex.IsAntiholomorphic E' N E M f) :
    letI : ChartedSpace E M := (conjugateComplexStructure E M).chartedSpace
    MDifferentiable (modelWithCornersSelf ℂ E') (modelWithCornersSelf ℂ E) f := sorry