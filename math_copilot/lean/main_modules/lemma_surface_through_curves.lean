-- lemma_surface_through_curves: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_surface_through_curves_deab9da7) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- A finite family of the designated curves lies, after taking Zariski closures, on
an irreducible normal projective surface in the compactification. Containment of
its reduced union is expressed on supports, since the closed subschemes in
question are reduced. Normality is the scheme predicate in
`AlgebraicGeometry.Scheme.isNormalScheme_iff_satisfiesSerreR_one_and_satisfiesSerreS_two`,
whose ring counterpart is
`TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two`.
The complete-intersection argument supplies (S₂) via
`AlgebraicGeometry.Scheme.IsLocallyCompleteIntersection.toIsCohenMacaulay` and
`AlgebraicGeometry.Scheme.isCohenMacaulay_iff_isLocallyNoetherian_and_forall_satisfiesSerreS`.
For the dimension bound on components, the affine dimension comparison uses
`TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType`,
`TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType` and
`PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim`, followed by
`Ideal.height_span_le_card_of_span_ne_top` and
`Ideal.height_add_ringKrullDim_quotient_of_finiteType`. The local dimension comparison uses
`TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents`
and `TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure`;
the regular sequence and Cohen–Macaulay quotient steps use
`Module.IsCohenMacaulay.isRegular_iff_supportDim_add_length_eq_supportDim` and
`Module.isCohenMacaulay_quotient_ofList_smul_iff`.
For regularity in codimension one, the local Jacobian step uses
`TauCeti.formallySmooth_of_ker_eq_span_of_sum_mul_mem_sq` for formal smoothness
and `AlgebraicGeometry.Scheme.Hom.smoothLocus` with
`AlgebraicGeometry.exists_smooth_of_formallySmooth_stalk` for a smooth neighborhood.
The dimension of the regular local quotient is computed using
`IsRegularLocalRing.ringKrullDim_quotient_add_card_eq` or its regular-system form
`IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem`;
`AlgebraicGeometry.Smooth.iff_forall_exists_isStandardSmooth` together with
`TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq`
identifies the relative dimension on a smooth chart at a closed point.
These are proof ingredients, not extra hypotheses or conclusions about the surface. -/
theorem exists_normal_projective_surface_through_curves
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    (Q : SmoothQuasiProjectiveStructure E M) (K : QPCompactification Q)
    (hSmooth : K.IsSmooth) (hSNC : K.IsSNCBoundary)
    (hn : 2 ≤ Module.finrank ℂ E) {m : ℕ}
    (C : Fin m → Set M) (hC : ∀ i, C i ∈ piOneSurjectiveCurves Q) :
    letI : LocallyOfFiniteType (K.Xbar_alg ↘ Spec (.of ℂ)) := by
      change LocallyOfFiniteType K.denseCompactification.obj.p
      infer_instance
    letI : QuasiCompact (K.Xbar_alg ↘ Spec (.of ℂ)) := by
      change QuasiCompact K.denseCompactification.obj.p
      infer_instance
    ∃ S : ClosedSubvariety K.Xbar_alg, S.IsIrreducible ∧ S.IsNormal ∧
      IsProjective (S.Z ↘ Spec (.of ℂ)) ∧ S.HasDimension 2 ∧
      ∀ (i : Fin m) (A : ClosedSubvariety Q.X_alg),
        A.manifoldPoints Q = C i →
          closure (Set.range (A.ι ≫ K.j).base) ⊆ Set.range S.ι.base := by
  sorry