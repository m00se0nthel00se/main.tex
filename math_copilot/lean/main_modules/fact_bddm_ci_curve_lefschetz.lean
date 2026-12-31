-- fact_bddm_ci_curve_lefschetz: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_ci_curve_lefschetz_39774a46) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M}

/-- Simultaneous SNC coordinates for the hypersurfaces and the original boundary. -/
def QPCompactification.IsSNCWithHypersurfaces (C : QPCompactification S)
    (D : C.SNCBoundary) {k : ℕ} (I : Fin k → C.Xbar_alg.IdealSheafData) : Prop :=
  let A := Fin.append (fun i => C.divisorAnalyticPoints (I i)) D.component
  ∀ x ∈ ⋃ j, A j, Nonempty (C.SNCBoundaryChart A x)

instance QPCompactification.locallyOfFiniteType_overComplex (C : QPCompactification S) :
    LocallyOfFiniteType (C.Xbar_alg ↘ Spec (.of ℂ)) := by
  rw [← comp_over C.embedding (Spec (.of ℂ))]
  infer_instance

instance QPCompactification.quasiCompact_overComplex (C : QPCompactification S) :
    QuasiCompact (C.Xbar_alg ↘ Spec (.of ℂ)) := by
  rw [← comp_over C.embedding (Spec (.of ℂ))]
  infer_instance

/-- The reduced common zero locus on the compactification. -/
noncomputable def QPCompactification.completeIntersectionCurve (C : QPCompactification S)
    {k : ℕ} (I : Fin k → C.Xbar_alg.IdealSheafData) : ClosedSubvariety C.Xbar_alg :=
  ClosedSubvariety.ofClosedSupport (⨆ i, I i).support

/-- The common zero locus with the compactification boundary removed, as a subset of M. -/
noncomputable def QPCompactification.completeIntersectionCurveOpen (C : QPCompactification S)
    {k : ℕ} (I : Fin k → C.Xbar_alg.IdealSheafData) : Set M :=
  C.inclusion ⁻¹' (C.kappa '' (C.completeIntersectionCurve I).complexPoints)

theorem QPCompactification.completeIntersectionCurve_geometry (C : QPCompactification S)
    (D : C.SNCBoundary) (n : ℕ) (hn : 2 ≤ n)
    (hd : topologicalKrullDim (C.Xbar_alg : Type) = n)
    (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (s : Fin (n - 1) → Γ(L.obj, ⊤)) (hs : ∀ i, s i ≠ 0)
    (hSmooth : ∀ i, Smooth ((L.zeroLocusIdealSheaf (s i)).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ))))
    (hSNC : C.IsSNCWithHypersurfaces D (fun i => L.zeroLocusIdealSheaf (s i))) :
    let I := fun i => L.zeroLocusIdealSheaf (s i)
    let Rbar := C.completeIntersectionCurve I
    C.kappa '' Rbar.complexPoints = ⋂ i, C.divisorAnalyticPoints (I i) ∧
      Rbar.IsSmooth ∧ Rbar.HasDimension 1 ∧
      Disjoint (C.kappa '' Rbar.complexPoints) D.crossings := by sorry

theorem QPCompactification.completeIntersectionCurve_lefschetz (C : QPCompactification S)
    (D : C.SNCBoundary) (n : ℕ) (hn : 2 ≤ n)
    (hd : topologicalKrullDim (C.Xbar_alg : Type) = n)
    (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ)
    (s : Fin (n - 1) → Γ(L.obj, ⊤)) (hs : ∀ i, s i ≠ 0)
    (hSmooth : ∀ i, Smooth ((L.zeroLocusIdealSheaf (s i)).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ))))
    (hSNC : C.IsSNCWithHypersurfaces D (fun i => L.zeroLocusIdealSheaf (s i))) :
    let R := C.completeIntersectionCurveOpen (fun i => L.zeroLocusIdealSheaf (s i))
    ∀ r : R, Function.Surjective (FundamentalGroup.map
      (algebraicCurveInclusion R) r) := by sorry