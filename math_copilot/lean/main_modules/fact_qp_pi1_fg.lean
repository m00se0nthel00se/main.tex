-- fact_qp_pi1_fg: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_qp_pi1_fg_39d143b8) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry Topology
open scoped Manifold ContDiff

/-- The assumed finite-presentation theorem for connected spaces of finite CW type. -/
theorem fundamentalGroup_finitelyPresented_of_finiteCWType
    {X : Type} [TopologicalSpace X] [ConnectedSpace X] [TauCeti.FiniteCWType X]
    (x : X) : Group.IsFinitelyPresented (FundamentalGroup X x) := by
  sorry

/-- The fundamental group of a connected closed subvariety is finitely presented.
Finite CW type is obtained by applying `AlgebraicGeometry.exists_triangulation_complexProjectiveZeroLoci`
to the projective closure and its boundary, then using
`AbstractSimplicialComplex.instFiniteCWTypeComplement` and `Homeomorph.finiteCWType`. -/
theorem IsClosedSubvariety.fundamentalGroup_finitelyPresented
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    (Q : SmoothQuasiProjectiveStructure E M) {Y : Set M}
    (hY : IsClosedSubvariety (V := Q.X_alg) (Q.iota '' Y)) (hc : IsConnected Y) (y : Y) :
    Group.IsFinitelyPresented (FundamentalGroup Y y) := by
  sorry

/-- The fundamental group of a connected closed subvariety is finitely generated. -/
theorem IsClosedSubvariety.fundamentalGroup_fg
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    (Q : SmoothQuasiProjectiveStructure E M) {Y : Set M}
    (hY : IsClosedSubvariety (V := Q.X_alg) (Q.iota '' Y)) (hc : IsConnected Y) (y : Y) :
    Group.FG (FundamentalGroup Y y) := by
  sorry