-- fact_jk_finite_etale: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_jk_finite_etale_bb31f052) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff

/-- Borel hyperbolicity descends along a surjective finite étale morphism
between smooth complex quasiprojective varieties (Javanpeykar–Kucharczyk).
For the smooth test sources in `IsBorelHyperbolic`, the finite étale pullback
of a test source is again smooth; one applies hyperbolicity to its connected
components. -/
theorem IsBorelHyperbolic.of_surjective_finite_etale
    {E F Y Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y] [ConnectedSpace Y]
    [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold (modelWithCornersSelf ℂ F) ⊤ Z] [ConnectedSpace Z]
    (qY : SmoothQuasiProjectiveStructure E Y) (qZ : SmoothQuasiProjectiveStructure F Z)
    (f : Y → Z) (hsurj : Function.Surjective f)
    (hfin : IsFiniteMap (ComplexAlgebraicModel.ofQuasiProjective qY)
      (ComplexAlgebraicModel.ofQuasiProjective qZ) f)
    (het : IsEtaleMap (ComplexAlgebraicModel.ofQuasiProjective qY)
      (ComplexAlgebraicModel.ofQuasiProjective qZ) f)
    (hY : IsBorelHyperbolic qY) : IsBorelHyperbolic qZ := by
  sorry