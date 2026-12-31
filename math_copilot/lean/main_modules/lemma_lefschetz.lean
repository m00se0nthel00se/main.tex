-- lemma_lefschetz: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_lefschetz_d5ed0486) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The analytic points of the closed subscheme cut out by an ideal on the compactification. -/
noncomputable def QPCompactification.divisorAnalyticPoints (C : QPCompactification S)
    (I : C.Xbar_alg.IdealSheafData) : Set C.analyticSpace :=
  letI : I.subscheme.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))⟩
  letI : Scheme.Hom.IsOver I.subschemeι (Spec (.of ℂ)) := ⟨rfl⟩
  Set.range (fun y : QPComplexPoint I.subscheme ↦ C.kappa (y.map I.subschemeι))

/-- The open part of the divisor, viewed as a subset of `M` via the compactification map. -/
noncomputable def QPCompactification.openDivisor (C : QPCompactification S)
    (I : C.Xbar_alg.IdealSheafData) : Set M :=
  C.inclusion ⁻¹' C.divisorAnalyticPoints I

/-- Quasiprojective Lefschetz theorem. The very ample divisor is presented as the zero
scheme of a section of a very ample line bundle. Simultaneous SNC coordinates at its
points assert smoothness and transversality to every boundary stratum. -/
theorem QPCompactification.fundamentalGroup_map_openDivisor_surjective
    (C : QPCompactification S) (D : C.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E)
    (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (s : Γ(L.obj, ⊤))
    (hsmooth : Smooth ((L.zeroLocusIdealSheaf s).subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
    (htrans : ∀ x ∈ C.divisorAnalyticPoints (L.zeroLocusIdealSheaf s),
      Nonempty (C.SNCBoundaryChart
        (Fin.cons (C.divisorAnalyticPoints (L.zeroLocusIdealSheaf s)) D.component) x))
    (y : C.openDivisor (L.zeroLocusIdealSheaf s)) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap (C.openDivisor (L.zeroLocusIdealSheaf s)) M) y) := by
  sorry