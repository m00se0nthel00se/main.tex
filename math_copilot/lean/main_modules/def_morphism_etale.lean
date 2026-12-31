-- def_morphism_etale: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_morphism_etale_edb8ccae) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry

/-- A map between the given algebraic models is étale if it is algebraic and
its realizing scheme morphism is étale. -/
def IsEtaleMap {X Y : Type} (A : ComplexAlgebraicModel X)
    (B : ComplexAlgebraicModel Y) (f : X → Y) : Prop :=
  ∃ ha : IsAlgebraicMap A B f, AlgebraicGeometry.Etale ha.schemeLift.hom

theorem IsEtaleMap.isAlgebraicMap {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsEtaleMap A B f) :
    IsAlgebraicMap A B f :=
  h.choose

theorem isEtaleMap_iff {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (ha : IsAlgebraicMap A B f) :
    IsEtaleMap A B f ↔ AlgebraicGeometry.Etale ha.schemeLift.hom := by
  constructor
  · rintro ⟨hb, h⟩
    exact h
  · intro h
    exact ⟨ha, h⟩