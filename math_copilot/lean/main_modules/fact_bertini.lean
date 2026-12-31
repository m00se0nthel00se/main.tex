-- fact_bertini: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_eee61ee2) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- On a projective space of lines, a nonempty homogeneous principal open is
Zariski open and dense. This predicate states that such an open consists of good parameters. -/
def BertiniGeneral {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Projectivization ℂ V → Prop) : Prop :=
  ∃ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (e : ℕ) (F : MvPolynomial (Fin r) ℂ),
    F.IsHomogeneous e ∧
    (∃ p : Projectivization ℂ V, MvPolynomial.eval (b.repr p.rep) F ≠ 0) ∧
    ∀ p : Projectivization ℂ V, MvPolynomial.eval (b.repr p.rep) F ≠ 0 → P p

noncomputable abbrev bertiniAmbientGrading (N : ℕ) :=
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).quotientGrading

theorem bertiniAmbientTwist_invertible (N : ℕ) (d : ℤ) :
    TauCeti.SheafOfModules.IsInvertible (Proj.twistingSheaf (bertiniAmbientGrading N) d) := by sorry

noncomputable def bertiniAmbientTwist (N : ℕ) (d : ℤ) :
    InvertibleSheaf (projectiveSpace ℂ N) :=
  ⟨Proj.twistingSheaf (bertiniAmbientGrading N) d, bertiniAmbientTwist_invertible N d⟩

/-- The restriction of the ambient twisting line bundle. -/
noncomputable def QPCompactification.bertiniTwist (C : QPCompactification S) (d : ℕ) :
    InvertibleSheaf C.Xbar_alg :=
  (InvertibleSheaf.pullback C.embedding).obj (bertiniAmbientTwist C.N d)

/-- The scheme cut out by a degree `d` ambient equation. -/
noncomputable def QPCompactification.bertiniAmbientIdeal (C : QPCompactification S) (d : ℕ)
    (f : bertiniAmbientGrading C.N d) : C.Xbar_alg.IdealSheafData :=
  ((bertiniAmbientTwist C.N d).zeroLocusIdealSheaf
    (Proj.toTwistingSheaf (bertiniAmbientGrading C.N) rfl ⊤ f)).comap C.embedding

/-- Good sections have simultaneous holomorphic coordinates for the section and all
incident boundary components. The extra coordinate is transverse to every boundary
intersection; deleting it gives the SNC coordinates on the section. -/
def QPCompactification.IsBertiniSection (C : QPCompactification S)
    (D : C.SNCBoundary) (I : C.Xbar_alg.IdealSheafData) : Prop :=
  let π := I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))
  letI : I.subscheme.Over (Spec (.of ℂ)) := ⟨π⟩
  letI : Scheme.Hom.IsOver I.subschemeι (Spec (.of ℂ)) := ⟨rfl⟩
  let Z : Set C.analyticSpace := Set.range (fun y : QPComplexPoint I.subscheme ↦
    C.kappa (y.map I.subschemeι))
  Smooth π ∧
  ∀ x ∈ Z, Nonempty (C.SNCBoundaryChart (Fin.cons Z D.component) x)

/-- Bertini for the hyperplanes of the given complex projective embedding.
Irreducibility is not part of this Bertini assertion: hyperplane connectedness
comes separately from
`PaperLib.AlgebraicGeometry.Cohomology.Etale.connectedSpace_hyperplaneSection`,
and a connected smooth variety is irreducible. -/
theorem QPCompactification.bertini (C : QPCompactification S) (D : C.SNCBoundary)
    (hn : 2 ≤ Module.finrank ℂ E) :
    BertiniGeneral (fun p : Projectivization ℂ (bertiniAmbientGrading C.N 1) ↦
      C.IsBertiniSection D (C.bertiniAmbientIdeal 1 p.rep)) := by sorry

/-- Bertini for the complete linear system of the very ample restricted twisting
line bundle. These are hyperplane sections for the embedding defined by all its
sections, including those that need not extend to the ambient projective space. -/
theorem QPCompactification.bertini_completeLinearSystem (C : QPCompactification S)
    (D : C.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E) (d : ℕ) (hd : 1 ≤ d) :
    let L := C.bertiniTwist d
    let V := Γ(L.obj, ⊤)
    letI : Algebra ℂ Γ(C.Xbar_alg, ⊤) :=
      (Scheme.Modules.baseRingToGlobalSections ℂ C.Xbar_alg).toAlgebra
    letI : Module ℂ V := Module.compHom V (Scheme.Modules.baseRingToGlobalSections ℂ C.Xbar_alg)
    BertiniGeneral (fun p : Projectivization ℂ V ↦
      C.IsBertiniSection D (L.zeroLocusIdealSheaf p.rep)) := by sorry