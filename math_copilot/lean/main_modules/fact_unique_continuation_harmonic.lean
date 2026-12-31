-- fact_unique_continuation_harmonic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_unique_continuation_harmonic_192e23ea) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle in
/-- A harmonic map on a connected Riemannian manifold that is constant on a nonempty open set has that same value everywhere. -/
theorem harmonicMap_eq_const_of_eqOn_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold (modelWithCornersSelf ℝ E) 2 M]
    [IsManifold (modelWithCornersSelf ℝ F) 2 N]
    [ConnectedSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [Bundle.RiemannianBundle (fun y : N => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) 1 E
      (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun y : N => TangentSpace (modelWithCornersSelf ℝ F) y)]
    {f : M → N} (hf : TauCeti.Manifold.IsHarmonicMap (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) f)
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) {y : N}
    (hconst : ∀ x ∈ U, f x = y) : ∀ x : M, f x = y := by
  sorry