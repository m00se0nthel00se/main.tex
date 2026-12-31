-- def_morphism_quasi_finite: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_morphism_quasi_finite_0222e883) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry

/-- A map is quasi-finite if it is algebraic for the given models and its scheme lift
is locally quasi-finite. -/
def IsQuasiFiniteMap {X Y : Type} (A : ComplexAlgebraicModel X)
    (B : ComplexAlgebraicModel Y) (f : X → Y) : Prop :=
  ∃ ha : IsAlgebraicMap A B f, AlgebraicGeometry.LocallyQuasiFinite ha.schemeLift.hom

theorem IsQuasiFiniteMap.isAlgebraicMap {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsQuasiFiniteMap A B f) :
    IsAlgebraicMap A B f := by
  obtain ⟨ha, _⟩ := h
  exact ha

theorem isQuasiFiniteMap_iff {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (ha : IsAlgebraicMap A B f) :
    IsQuasiFiniteMap A B f ↔ AlgebraicGeometry.LocallyQuasiFinite ha.schemeLift.hom := by
  constructor
  · rintro ⟨hb, hh⟩
    exact hh
  · exact fun hh => ⟨ha, hh⟩

/-- An algebraic map is quasi-finite exactly when every fiber over a scheme point
of the target has a finite underlying set. -/
theorem isQuasiFiniteMap_iff_finite_preimage_singleton {X Y : Type}
    {A : ComplexAlgebraicModel X} {B : ComplexAlgebraicModel Y} {f : X → Y}
    (ha : IsAlgebraicMap A B f) :
    IsQuasiFiniteMap A B f ↔ ∀ y : B.scheme, (ha.schemeLift.hom ⁻¹' {y}).Finite := by
  have hcomp : CategoryTheory.CategoryStruct.comp ha.schemeLift.hom (B.scheme ↘ Spec (.of ℂ)) =
      A.scheme ↘ Spec (.of ℂ) :=
    CategoryTheory.comp_over ha.schemeLift.hom (Spec (.of ℂ))
  haveI hlft : LocallyOfFiniteType ha.schemeLift.hom := by
    haveI : LocallyOfFiniteType
        (CategoryTheory.CategoryStruct.comp ha.schemeLift.hom (B.scheme ↘ Spec (.of ℂ))) := by
      rw [hcomp]; infer_instance
    exact locallyOfFiniteType_of_comp ha.schemeLift.hom (B.scheme ↘ Spec (.of ℂ))
  haveI : CompactSpace A.scheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.scheme ↘ Spec (.of ℂ))
  haveI : IsLocallyNoetherian A.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian (A.scheme ↘ Spec (.of ℂ))
  haveI : IsNoetherian A.scheme := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace A.scheme := IsNoetherian.noetherianSpace
  haveI hqc : QuasiCompact ha.schemeLift.hom := by
    refine ⟨fun U _ _ => ?_⟩
    exact TopologicalSpace.NoetherianSpace.isCompact _
  rw [isQuasiFiniteMap_iff ha]
  exact locallyQuasiFinite_iff_finite_preimage_singleton