-- fact_hironaka: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_hironaka_0c9bf31f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open TauCeti (Compactification)
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M]

/-- Hironaka's smooth projective compactification with simple normal crossing boundary. -/
theorem SmoothQuasiProjectiveStructure.exists_smooth_snc_compactification
    (S : SmoothQuasiProjectiveStructure E M) :
    ∃ C : QPCompactification S, C.IsSmooth ∧ C.IsSNCBoundary := by
  sorry

/-- A given projective compactification admits an SNC resolution by boundary blow-ups. -/
theorem QPCompactification.exists_smooth_snc_boundaryBlowup
    {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S) :
    ∃ (C' : QPCompactification S) (μ : C'.Xbar_alg ⟶ C.Xbar_alg),
      C'.IsSmooth ∧ C'.IsSNCBoundary ∧ C'.IsBoundaryBlowup C μ := by
  sorry

/-- A boundary blow-up step whose center is smooth over the base. -/
def QPCompactification.IsSmoothCenterBoundaryBlowupStep
    {X B : Scheme.{0}} {f : X ⟶ B}
    (C₁ C₀ : Compactification f) (ν : C₁ ⟶ C₀) : Prop :=
  ∃ (I : C₀.Xbar.IdealSheafData) (hI : C₀.IsBoundarySupported I)
    (hfg : ∀ U : C₀.Xbar.affineOpens, (I.ideal U).FG)
    (e : C₁ ≅ C₀.blowupAtBoundary I hI hfg),
    Smooth (I.subschemeι ≫ C₀.p) ∧ ν = e.hom ≫ C₀.blowupAtBoundaryToSelf I hI hfg

/-- A boundary blow-up presented by a finite sequence of steps with smooth centers. -/
def QPCompactification.IsSmoothCenterBoundaryBlowup
    {S : SmoothQuasiProjectiveStructure E M} (C₁ C₀ : QPCompactification S)
    (μ : C₁.Xbar_alg ⟶ C₀.Xbar_alg) : Prop :=
  ∃ ν : C₁.toCompactification ⟶ C₀.toCompactification,
    BoundaryBlowupComposite (A := id) QPCompactification.IsSmoothCenterBoundaryBlowupStep
      C₁.toCompactification C₀.toCompactification ν ∧ ν.hom.h = μ

/-- Elimination of indeterminacy by blowing up smooth centers over the boundary. -/
theorem QPCompactification.exists_boundaryBlowup_resolving_morphism
    {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S) (hC : C.IsSmooth)
    (Y : Scheme.{0}) [Y.Over (Spec (.of ℂ))] [IsIntegral Y]
    [IsProjective (Y ↘ Spec (.of ℂ))]
    (F : S.X_alg ⟶ Y) [F.IsOver (Spec (.of ℂ))] :
    ∃ (C' : QPCompactification S) (μ : C'.Xbar_alg ⟶ C.Xbar_alg)
      (G : C'.Xbar_alg ⟶ Y),
      C'.IsSmooth ∧ C'.IsSmoothCenterBoundaryBlowup C μ ∧
        G.IsOver (Spec (.of ℂ)) ∧ C'.j ≫ G = F := by
  sorry