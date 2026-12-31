-- def_morphism_finite: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_morphism_finite_40e5ef24) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry

/-- A map between the given algebraic models is finite if it is algebraic and
its realizing scheme morphism is finite. -/
def IsFiniteMap {X Y : Type} (A : ComplexAlgebraicModel X)
    (B : ComplexAlgebraicModel Y) (f : X → Y) : Prop :=
  ∃ ha : IsAlgebraicMap A B f, AlgebraicGeometry.IsFinite ha.schemeLift.hom

theorem IsFiniteMap.isAlgebraicMap {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsFiniteMap A B f) :
    IsAlgebraicMap A B f := by
  rcases h with ⟨ha, _⟩
  exact ha

theorem isFiniteMap_iff {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsAlgebraicMap A B f) :
    IsFiniteMap A B f ↔ AlgebraicGeometry.IsFinite h.schemeLift.hom := by
  constructor
  · rintro ⟨ha, hh⟩
    exact hh
  · intro hf
    exact ⟨h, hf⟩