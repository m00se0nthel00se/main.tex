-- def_qp_structure: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- Complex points, represented by morphisms over `Spec ℂ`. -/
abbrev QPComplexPoint (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Type :=
  {p : Spec (.of ℂ) ⟶ X // p ≫ (X ↘ Spec (.of ℂ)) = 𝟙 _}

/-- The scheme point underlying a complex point. -/
def QPComplexPoint.point {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (p : QPComplexPoint X) : X :=
  p.val (IsLocalRing.closedPoint ℂ)

/-- Evaluate a regular section at a complex point using its map of residue fields. -/
noncomputable def QPComplexPoint.eval {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (p : QPComplexPoint X) (U : X.Opens) (h : p.point ∈ U) (g : Γ(X, U)) : ℂ :=
  (X.evaluation U p.point h ≫ p.val.residueFieldMap (IsLocalRing.closedPoint ℂ) ≫
    (Scheme.Spec.residueFieldIsoOfField (IsLocalRing.closedPoint ℂ)).hom) g

/-- A smooth quasiprojective structure on a connected complex manifold, with the
point identification and the three concrete analytic compatibility conditions. -/
structure SmoothQuasiProjectiveStructure (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
    [ConnectedSpace M] where
  X_alg : Scheme.{0}
  [overComplex : X_alg.Over (Spec (.of ℂ))]
  [integral : IsIntegral X_alg]
  [smooth : Smooth (X_alg ↘ Spec (.of ℂ))]
  [quasiProjective : IsQuasiProjective (X_alg ↘ Spec (.of ℂ))]
  iota : M ≃ QPComplexPoint X_alg
  isOpen_preimage : ∀ U : X_alg.Opens, IsOpen {x : M | (iota x).point ∈ U}
  holomorphic_eval : ∀ (U : X_alg.Opens) (g : Γ(X_alg, U)),
    let V : TopologicalSpace.Opens M := ⟨{x : M | (iota x).point ∈ U}, isOpen_preimage U⟩
    MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ)
      (fun x : V => (iota x.val).eval U x.property g)
  local_coordinates : ∀ x : M,
    ∃ (U : X_alg.Opens) (_ : IsAffineOpen U) (V : TopologicalSpace.Opens M)
      (_ : x ∈ V) (hV : ∀ y : V, (iota y.val).point ∈ U)
      (g : Fin (Module.finrank ℂ E) → Γ(X_alg, U))
      (W : TopologicalSpace.Opens (Fin (Module.finrank ℂ E) → ℂ))
      (e : Diffeomorph (modelWithCornersSelf ℂ E)
        (modelWithCornersSelf ℂ (Fin (Module.finrank ℂ E) → ℂ)) V W ⊤),
      ∀ (y : V) (j : Fin (Module.finrank ℂ E)),
        (e y).val j = (iota y.val).eval U (hV y) (g j)

attribute [instance] SmoothQuasiProjectiveStructure.overComplex SmoothQuasiProjectiveStructure.integral
  SmoothQuasiProjectiveStructure.smooth SmoothQuasiProjectiveStructure.quasiProjective

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M]

theorem SmoothQuasiProjectiveStructure.algebraic_properties
    (S : SmoothQuasiProjectiveStructure E M) :
    IsIntegral S.X_alg ∧ Smooth (S.X_alg ↘ Spec (.of ℂ)) ∧
      IsQuasiProjective (S.X_alg ↘ Spec (.of ℂ)) :=
  ⟨S.integral, S.smooth, S.quasiProjective⟩

theorem SmoothQuasiProjectiveStructure.zariski_preimage_open
    (S : SmoothQuasiProjectiveStructure E M) (U : S.X_alg.Opens) :
    IsOpen {x : M | (S.iota x).point ∈ U} :=
  S.isOpen_preimage U