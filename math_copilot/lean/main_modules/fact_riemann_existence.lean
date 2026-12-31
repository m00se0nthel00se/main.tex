-- fact_riemann_existence: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_riemann_existence_439a6369) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry
open scoped Manifold ContDiff

/-- A finite topological cover of a connected smooth quasiprojective manifold in
its complex analytic topology admits an algebraization. Its complex charts make
the covering projection locally biholomorphic. -/
theorem riemann_existence_topological {E X Y : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [ConnectedSpace X] [ConnectedSpace Y]
    (S : SmoothQuasiProjectiveStructure E X) (p : Y → X)
    (hp : @IsCoveringMap Y (S.X_alg.Analytification ℂ) _ inferInstance
      (fun y => ⟨(S.iota (p y)).val, (S.iota (p y)).property⟩))
    (hfin : ∀ x : X, (p ⁻¹' {x}).Finite) :
    ∃ c : ChartedSpace E Y, ∃ m : @IsManifold ℂ _ E _ _ E _ (modelWithCornersSelf ℂ E) ⊤ Y _ c,
      letI : ChartedSpace E Y := c
      letI : IsManifold (modelWithCornersSelf ℂ E) ⊤ Y := m
      ∃ T : SmoothQuasiProjectiveStructure E Y,
        IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ⊤ p ∧
        IsFiniteMap (.ofQuasiProjective T) (.ofQuasiProjective S) p ∧
        IsEtaleMap (.ofQuasiProjective T) (.ofQuasiProjective S) p := by
  sorry

/-- Algebraization retains the given complex structure on a finite covering whose
projection is locally biholomorphic. For an orbit projection to
`MulAction.orbitRel.Quotient G M`, use `MulAction.instChartedSpaceQuotient` and
`TauCeti.instIsManifoldQuotient`; the covering and local biholomorphism hypotheses
come from `isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul` and
`TauCeti.isLocalDiffeomorph_quotientMk`, respectively, identifying the base
manifold with its analytification for the covering hypothesis. -/
theorem riemann_existence {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    (S : SmoothQuasiProjectiveStructure E X) (p : Y → X)
    (hp : @IsCoveringMap Y (S.X_alg.Analytification ℂ) _ inferInstance
      (fun y => ⟨(S.iota (p y)).val, (S.iota (p y)).property⟩))
    (hfin : ∀ x : X, (p ⁻¹' {x}).Finite)
    (hhol : IsLocalDiffeomorph (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) ⊤ p) :
    ∃ T : SmoothQuasiProjectiveStructure F Y,
      IsFiniteMap (.ofQuasiProjective T) (.ofQuasiProjective S) p ∧
      IsEtaleMap (.ofQuasiProjective T) (.ofQuasiProjective S) p := by
  sorry

/-- Full faithfulness: a holomorphic map over the base between algebraized connected
finite covers is algebraic. -/
theorem riemann_existence_full_faithfulness {E F G X Y Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Y]
    [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold (modelWithCornersSelf ℂ G) ⊤ Z]
    [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
    (S : SmoothQuasiProjectiveStructure E X) (T : SmoothQuasiProjectiveStructure F Y)
    (U : SmoothQuasiProjectiveStructure G Z) (p : Y → X) (q : Z → X)
    (hp : IsFiniteMap (.ofQuasiProjective T) (.ofQuasiProjective S) p)
    (hpe : IsEtaleMap (.ofQuasiProjective T) (.ofQuasiProjective S) p)
    (hq : IsFiniteMap (.ofQuasiProjective U) (.ofQuasiProjective S) q)
    (hqe : IsEtaleMap (.ofQuasiProjective U) (.ofQuasiProjective S) q)
    (f : Y → Z) (hf : MDifferentiable (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ G) f)
    (hover : q ∘ f = p) :
    IsAlgebraicMap (.ofQuasiProjective T) (.ofQuasiProjective U) f := by
  sorry

open CategoryTheory in
/-- Two algebraizations of the same holomorphic covering are uniquely isomorphic
 over the base by a lift of the identity on the covering manifold. -/
theorem riemann_existence_unique {E F X Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    (S : SmoothQuasiProjectiveStructure E X) (T U : SmoothQuasiProjectiveStructure F Y)
    (p : Y → X)
    (hT : IsFiniteMap (.ofQuasiProjective T) (.ofQuasiProjective S) p)
    (hTe : IsEtaleMap (.ofQuasiProjective T) (.ofQuasiProjective S) p)
    (hU : IsFiniteMap (.ofQuasiProjective U) (.ofQuasiProjective S) p)
    (hUe : IsEtaleMap (.ofQuasiProjective U) (.ofQuasiProjective S) p) :
    ∃! l : AlgebraicMapLift (.ofQuasiProjective T) (.ofQuasiProjective U) id,
      IsIso l.hom ∧ l.hom ≫ hU.isAlgebraicMap.schemeLift.hom = hT.isAlgebraicMap.schemeLift.hom := by
  sorry