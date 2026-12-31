-- fact_conjugate_qp: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_conjugate_qp_acb84f2b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.AffineDistanceVanishing
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
open PaperLib.AlgebraicGeometry

noncomputable def complexConjugationSpec : Spec (.of ℂ) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (starRingEnd ℂ))

/-- The library's canonical point bijection in the subtype presentation of complex points. -/
noncomputable def QPComplexPoint.conjugate {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (p : QPComplexPoint X) : QPComplexPoint (complexConjugateScheme X) :=
  let h := Spec.map_id (CommRingCat.of ℂ)
  let q := complexConjugatePointEquiv X ⟨p.val, p.property.trans h.symm⟩
  ⟨q.hom, q.comp_eq.trans h⟩

/-- On an affine over ℂ, the conjugate scheme is the spectrum of the same
ring with structure map precomposed with complex conjugation. The library
constructs the scheme by pullback; analytic comparison is not asserted here. -/
theorem complexConjugateScheme_affine (A : CommRingCat.{0})
    (f : CommRingCat.of ℂ ⟶ A) :
    letI : (Spec A).Over (Spec (.of ℂ)) := ⟨Spec.map f⟩
    ∃ e : complexConjugateScheme (Spec A) ≅ Spec A,
      e.hom ≫ (Spec.map f ≫ complexConjugationSpec) =
        (complexConjugateScheme (Spec A) ↘ Spec (.of ℂ)) ∧
      e.hom = pullback.fst (Spec.map f) specComplexConj := by sorry

/-- Projection to the original affine scheme sends the conjugate point to
its original point precomposed with complex conjugation. -/
theorem QPComplexPoint.conjugate_fst {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (p : QPComplexPoint X) :
    p.conjugate.val ≫ pullback.fst (X ↘ Spec (.of ℂ)) specComplexConj =
      complexConjugationSpec ≫ p.val := by sorry