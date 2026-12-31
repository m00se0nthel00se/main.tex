-- fact_branch_smooth_criterion: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_branch_smooth_criterion_e3f3f410) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

/-- An embedded reduced irreducible curve germ, presented by an analytic-space
representative and a disk normalization as in `holomorphic_disk_image_normalization`. -/
structure EmbeddedCurveBranchNormalization {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    (U : Opens (ComplexAnalyticSpace.ofManifold E M).carrier)
    (B : ComplexAnalyticSpace) (b : B) {r : ℝ} (hr : 0 < r)
    (i : B ⟶ (ComplexAnalyticSpace.ofManifold E M).restrictOpen U)
    (ν : curveGermDiskSpace r ⟶ B) : Prop where
  closedEmbedding : Topology.IsClosedEmbedding i.toLRSHom.base
  stalkSurjective : ∀ y : B, Function.Surjective (i.toLRSHom.stalkMap y).hom
  domain : IsDomain (B.presheaf.stalk b)
  dimension : ringKrullDim (B.presheaf.stalk b) = 1
  center : ν.toLRSHom.base (curveGermDiskCenter hr) = b
  finiteQuotient : CurveGermHasFiniteNormalizationQuotient ν (curveGermDiskCenter hr)

/-- A branch whose maximal ideal is principal is a DVR with zero delta invariant;
its stalk is the normalized disk stalk. -/
theorem branch_localRing_of_principal_maximalIdeal {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {U : Opens (ComplexAnalyticSpace.ofManifold E M).carrier}
    {B : ComplexAnalyticSpace} {b : B} {r : ℝ} {hr : 0 < r}
    {i : B ⟶ (ComplexAnalyticSpace.ofManifold E M).restrictOpen U}
    {ν : curveGermDiskSpace r ⟶ B}
    (h : EmbeddedCurveBranchNormalization U B b hr i ν)
    (_hprincipal : (IsLocalRing.maximalIdeal (B.presheaf.stalk b)).IsPrincipal) :
    let D := curveGermDiskSpace r
    let o := curveGermDiskCenter hr
    letI : IsDomain (B.presheaf.stalk b) := h.domain
    letI : Algebra ℂ (D.presheaf.stalk o) := (D.stalkComplexHom o).hom.toAlgebra
    letI : Algebra ℂ (B.presheaf.stalk (ν.toLRSHom.base o)) :=
      (B.stalkComplexHom (ν.toLRSHom.base o)).hom.toAlgebra
    let φ := curveGermStalkPullback ν o
    IsDiscreteValuationRing (B.presheaf.stalk b) ∧
      Module.finrank ℂ ((D.presheaf.stalk o) ⧸ φ.range.toSubmodule) = 0 ∧
      Function.Bijective φ := by sorry

/-- Near its center, a branch with principal maximal ideal is flattened by an
ambient biholomorphic chart to an open subset of a complex line. In those
coordinates the normalization is a biholomorphism from a neighborhood of zero. -/
theorem branch_smooth_of_principal_maximalIdeal {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    {U : Opens (ComplexAnalyticSpace.ofManifold E M).carrier}
    {B : ComplexAnalyticSpace} {b : B} {r : ℝ} {hr : 0 < r}
    {i : B ⟶ (ComplexAnalyticSpace.ofManifold E M).restrictOpen U}
    {ν : curveGermDiskSpace r ⟶ B}
    (_h : EmbeddedCurveBranchNormalization U B b hr i ν)
    (_hprincipal : (IsLocalRing.maximalIdeal (B.presheaf.stalk b)).IsPrincipal) :
    let X := ComplexAnalyticSpace.ofManifold E M
    let D := curveGermDiskSpace r
    let j : B → M := (i ≫ X.ofRestrictOpen U).toLRSHom.base
    ∃ (N : Opens M) (V : Opens E) (L : Submodule ℂ E)
      (c : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) N V ⊤),
      j b ∈ N ∧ Module.finrank ℂ L = 1 ∧
      (∀ x : N, (x : M) ∈ Set.range j ↔ (c x : E) ∈ L) ∧
      ∃ (P : Opens (curveGermDisk r)) (Q : Opens B.carrier) (T : Opens L)
        (e : D.restrictOpen P ≅ B.restrictOpen Q)
        (d : Diffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ L) P T ⊤),
        curveGermDiskCenter hr ∈ P ∧ b ∈ Q ∧
        (Q : Set B) = j ⁻¹' (N : Set M) ∧
        (T : Set L) = (Subtype.val : L → E) ⁻¹' (V : Set E) ∧
        e.hom ≫ B.ofRestrictOpen Q = D.ofRestrictOpen P ≫ ν ∧
        ∀ z : P, ∃ x : N, (x : M) = j (ν.toLRSHom.base z.val) ∧
          (c x : E) = ((d z : L) : E) := by sorry