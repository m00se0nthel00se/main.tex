-- fact_local_homotopy_invariance: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_local_homotopy_invariance_2e610141) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory TauCeti

universe u v

/-- Pullback by a homotopy equivalence induces an isomorphism on direct singular
cohomology with real local coefficients in every degree. -/
theorem local_system_cohomology_pullback_isIso_of_homotopyEquiv
    {X Y : TopCat.{u}} (L : LocalCoefficientSystem.{0, u, v} ℝ Y)
    (e : ContinuousMap.HomotopyEquiv X Y) (d : ℕ) :
    IsIso (LocalCoefficientSystem.cohomologyPullback
      (TopCat.ofHom e.toFun) L d) := by
  sorry

/-- Homotopy invariance for the real local system presented by a quotient covering
and a deck-group representation. The shared universe in `associatedLocalSystem`
is fixed to level zero by the scalar type `ℝ`. -/
theorem local_cohomology_pullback_isIso_of_homotopyEquiv
    {X Y E : TopCat.{0}} {G : Type} [Group G] [MulAction G E]
    {p : E ⟶ Y} (hG : IsQuotientCoveringMap p G) (V : Rep ℝ G)
    (e : ContinuousMap.HomotopyEquiv X Y) (d : ℕ) :
    IsIso (LocalCoefficientSystem.cohomologyPullback
      (TopCat.ofHom e.toFun) (hG.associatedLocalSystem ℝ V) d) := by
  sorry