-- fact_proper_fiber_subvariety: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_proper_fiber_subvariety_db0e9e87) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open PaperLib.Geometry.Complex.Analytic
open scoped Manifold

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E' N]
  [IsManifold (modelWithCornersSelf ℂ E') ⊤ N]
  {f : M → N}

/-- The analytic singleton used to instantiate the library pullback. -/
theorem proper_holomorphic_fiber_target_singleton_analytic (y : N) :
    IsMComplexAnalyticSet E' ({y} : Set N) := by
  sorry

omit [T2Space M] in
/-- The analytic-set witness used to take the dimension of the fiber. -/
theorem proper_holomorphic_fiber_isAnalytic
    (hh : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E') f)
    (y : N) : IsMComplexAnalyticSet E (f ⁻¹' {y}) :=
  (proper_holomorphic_fiber_target_singleton_analytic y).preimage hh.contMDiff

/-- The global irreducible components of the compact fiber form a finite family
of compact irreducible analytic subsets. The fiber itself is compact by
`IsProperMap.isCompact_preimage` applied to `isCompact_singleton`. -/
theorem proper_holomorphic_fiber_components
    (_hf : IsProperMap f)
    (hh : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E') f)
    (y : N) {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) :
    let d := analyticDimensionData e (proper_holomorphic_fiber_isAnalytic hh y)
    d.comp.Finite ∧ ∀ C ∈ d.comp,
      C ⊆ f ⁻¹' {y} ∧ C.Nonempty ∧ IsCompact C ∧ IsMComplexAnalyticSet E C ∧
        (∀ A B : Set M, IsMComplexAnalyticSet E A → IsMComplexAnalyticSet E B →
          C = A ∪ B → C = A ∨ C = B) := by
  sorry

/-- A proper holomorphic fiber has positive dimension exactly when one of its components does. -/
theorem proper_holomorphic_fiber_dim_pos_iff
    (_hf : IsProperMap f)
    (hh : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E') f)
    (y : N) {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) :
    let hA := proper_holomorphic_fiber_isAnalytic hh y
    let d := analyticDimensionData e hA
    0 < d.dim ↔ ∃ C : d.comp, 0 < (analyticDimensionData e
      (analyticComponent_analytic_nonempty e hA C.property).1).dim := by
  sorry

/-- A nonempty zero-dimensional fiber of a proper holomorphic map is discrete. -/
theorem proper_holomorphic_fiber_discrete_finite_of_dim_zero
    (_hf : IsProperMap f)
    (hh : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E') f)
    (y : N) (_hne : (f ⁻¹' ({y} : Set N)).Nonempty)
    {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (_hd : (analyticDimensionData e (proper_holomorphic_fiber_isAnalytic hh y)).dim = 0) :
    DiscreteTopology ↥(f ⁻¹' ({y} : Set N)) := by
  sorry