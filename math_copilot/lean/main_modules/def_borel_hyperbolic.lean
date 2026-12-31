-- def_borel_hyperbolic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_borel_hyperbolic_f010b084) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ⊤ Y]
  [ConnectedSpace Y]

/-- Borel hyperbolicity tested on smooth quasiprojective varieties, using the
connected smooth quasiprojective models of the blueprint. -/
def IsBorelHyperbolic (T : SmoothQuasiProjectiveStructure F Y) : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [ConnectedSpace X] (S : SmoothQuasiProjectiveStructure E X) (f : X → Y),
    MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) f →
      IsAlgebraicMap (ComplexAlgebraicModel.ofQuasiProjective S)
        (ComplexAlgebraicModel.ofQuasiProjective T) f

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
  [ConnectedSpace X]

/-- Holomorphic maps from smooth quasiprojective varieties to a Borel hyperbolic
 target are algebraic. -/
theorem IsAlgebraicMap.mdifferentiable_of_quasiProjective
    {T : SmoothQuasiProjectiveStructure F Y} (h : IsBorelHyperbolic T)
    (S : SmoothQuasiProjectiveStructure E X) {f : X → Y}
    (hf : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) f) :
    IsAlgebraicMap (ComplexAlgebraicModel.ofQuasiProjective S)
      (ComplexAlgebraicModel.ofQuasiProjective T) f := h S f hf

/-- The holomorphic map is induced by a scheme morphism over `Spec ℂ`. -/
theorem IsBorelHyperbolic.isAlgebraicMap {T : SmoothQuasiProjectiveStructure F Y}
    (h : IsBorelHyperbolic T) (S : SmoothQuasiProjectiveStructure E X) {f : X → Y}
    (hf : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) f) :
    ∃ φ : S.X_alg ⟶ T.X_alg, Scheme.Hom.IsOver φ (Spec (.of ℂ)) ∧
      ∀ x : X, (S.iota x).val ≫ φ = (T.iota (f x)).val := by
  obtain ⟨lift⟩ := h S f hf
  exact ⟨lift.hom, lift.isOver, fun x => congrArg Subtype.val (lift.onPoints x)⟩