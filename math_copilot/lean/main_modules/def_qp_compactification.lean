-- def_qp_compactification: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M]

/-- The homogeneous prime at a scheme point of projective space, pulled back
from the quotient-by-zero presentation of the homogeneous coordinate ring. -/
noncomputable def qpProjectivePointIdeal {n : ℕ} (z : projectiveSpace ℂ n) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  Ideal.comap (Ideal.Quotient.mk _) z.asHomogeneousIdeal.toIdeal

/-- The saturated homogeneous ideal of the reduced closed image in projective space. -/
noncomputable def qpEmbeddingIdeal {X : Scheme.{0}} {n : ℕ} (i : X ⟶ projectiveSpace ℂ n) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  ⨅ x : X, qpProjectivePointIdeal (i x)

/-- The complex projective zero locus of the homogeneous equations. -/
abbrev qpProjectiveZeroLocus {n : ℕ} {m : ℕ} (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) :
    Set (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus p

/-- Push forward a complex point along a morphism over `Spec ℂ`. -/
noncomputable def QPComplexPoint.map {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [Y.Over (Spec (.of ℂ))] (f : X ⟶ Y) [hf : Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (x : QPComplexPoint X) : QPComplexPoint Y :=
  ⟨x.val ≫ f, by rw [Category.assoc, (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp hf, x.property]⟩

abbrev qpCompactificationOver {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (C : TauCeti.DenseCompactification (X ↘ Spec (.of ℂ))) : C.obj.Xbar.Over (Spec (.of ℂ)) :=
  ⟨C.obj.p⟩

theorem qpCompactificationJOver {X : Scheme.{0}} [hX : X.Over (Spec (.of ℂ))]
    (C : TauCeti.DenseCompactification (X ↘ Spec (.of ℂ))) :
    @Scheme.Hom.IsOver _ _ C.obj.j (Spec (.of ℂ)) hX (qpCompactificationOver C) := by
  letI := qpCompactificationOver C
  exact (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mpr C.obj.obj.ι_π

noncomputable def qpCompactificationInteriorPoint {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (C : TauCeti.DenseCompactification (X ↘ Spec (.of ℂ))) (x : QPComplexPoint X) :
    @QPComplexPoint C.obj.Xbar (qpCompactificationOver C) :=
  letI := qpCompactificationOver C
  letI := qpCompactificationJOver C
  x.map C.obj.j

/-- A projective compactification of the chosen algebraic model of `M`. The target is
allowed to be singular. Its analytic carrier is the projective zero locus of finite
homogeneous generators of the ideal of the reduced embedded image. The coordinate
condition specifies the identification of complex points on the entire compactification. -/
structure QPCompactification (S : SmoothQuasiProjectiveStructure E M) where
  denseCompactification : TauCeti.DenseCompactification (S.X_alg ↘ Spec (.of ℂ))
  [reduced : IsReduced denseCompactification.obj.Xbar]
  [projective : IsProjective denseCompactification.obj.p]
  N : ℕ
  embedding : denseCompactification.obj.Xbar ⟶ projectiveSpace ℂ N
  [embeddingOver : @Scheme.Hom.IsOver _ _ embedding (Spec (.of ℂ))
    (qpCompactificationOver denseCompactification) inferInstance]
  [embeddingClosed : IsClosedImmersion embedding]
  equationCount : ℕ
  equations : Fin equationCount → MvPolynomial (Fin (N + 1)) ℂ
  equationDegrees : Fin equationCount → ℕ
  equations_homogeneous : ∀ a, (equations a).IsHomogeneous (equationDegrees a)
  equations_generate : Ideal.span (Set.range equations) = qpEmbeddingIdeal embedding
  kappa : @QPComplexPoint denseCompactification.obj.Xbar (qpCompactificationOver denseCompactification)
    ≃ qpProjectiveZeroLocus equations
  kappa_coordinates : ∀ (q : @QPComplexPoint denseCompactification.obj.Xbar
      (qpCompactificationOver denseCompactification)) (v : Fin (N + 1) → ℂ)
    (hv : v ≠ 0), Projectivization.mk ℂ v hv = (kappa q).val →
    ∀ (d : ℕ) (f : MvPolynomial (Fin (N + 1)) ℂ), f.IsHomogeneous d →
      (f ∈ qpProjectivePointIdeal (embedding
        (@QPComplexPoint.point _ (qpCompactificationOver denseCompactification) q)) ↔
        MvPolynomial.eval v f = 0)
  interior_open : IsOpen (Set.range (fun x => kappa (qpCompactificationInteriorPoint denseCompactification (S.iota x))))
  interior_dense : DenseRange (fun x => kappa (qpCompactificationInteriorPoint denseCompactification (S.iota x)))
  interior_embedding : Topology.IsEmbedding (fun x => kappa (qpCompactificationInteriorPoint denseCompactification (S.iota x)))
  interior_holomorphic : MDifferentiable (modelWithCornersSelf ℂ E)
    (modelWithCornersSelf ℂ (Fin N → ℂ))
    (fun x => (kappa (qpCompactificationInteriorPoint denseCompactification (S.iota x))).val)
  interior_test_holomorphic : ∀ {F B : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace B] [ChartedSpace F B]
    [IsManifold (modelWithCornersSelf ℂ F) ⊤ B] (b : B → M),
    MDifferentiable (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ E) b ↔
      MDifferentiable (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ (Fin N → ℂ))
        (fun y => (kappa (qpCompactificationInteriorPoint denseCompactification (S.iota (b y)))).val)

abbrev QPCompactification.Xbar_alg {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : Scheme.{0} := C.denseCompactification.obj.Xbar

instance QPCompactification.overComplex {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : C.Xbar_alg.Over (Spec (.of ℂ)) :=
  qpCompactificationOver C.denseCompactification

abbrev QPCompactification.j {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : S.X_alg ⟶ C.Xbar_alg := C.denseCompactification.obj.j

instance QPCompactification.jOver {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : Scheme.Hom.IsOver C.j (Spec (.of ℂ)) :=
  qpCompactificationJOver C.denseCompactification

instance QPCompactification.jOpen {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : IsOpenImmersion C.j :=
  inferInstanceAs (IsOpenImmersion C.denseCompactification.obj.j)

attribute [instance] QPCompactification.reduced QPCompactification.projective
  QPCompactification.embeddingOver QPCompactification.embeddingClosed

abbrev QPCompactification.analyticSpace {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : Type := qpProjectiveZeroLocus C.equations

theorem QPCompactification.zeroLocusClosed {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : IsClosed (qpProjectiveZeroLocus C.equations) :=
  TauCeti.isClosed_complexProjectiveZeroLocus C.equations

instance QPCompactification.compactSpace {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : CompactSpace C.analyticSpace :=
  isCompact_iff_compactSpace.mp C.zeroLocusClosed.isCompact

theorem QPCompactification.zeroLocusAnalytic {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : PaperLib.Geometry.Complex.Analytic.IsMComplexAnalyticSet
      (Fin C.N → ℂ) (qpProjectiveZeroLocus C.equations) :=
  TauCeti.isMComplexAnalyticSet_complexProjectiveZeroLocus C.equations_homogeneous

noncomputable def QPCompactification.inclusion {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) (x : M) : C.analyticSpace := C.kappa ((S.iota x).map C.j)

def QPCompactification.ambientMap {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) (x : C.analyticSpace) : Projectivization ℂ (Fin (C.N + 1) → ℂ) :=
  x.val

def QPCompactification.IsHolomorphic {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) {F B : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace B] [ChartedSpace F B]
    [IsManifold (modelWithCornersSelf ℂ F) ⊤ B] (a : B → C.analyticSpace) : Prop :=
  MDifferentiable (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ (Fin C.N → ℂ))
    (C.ambientMap ∘ a)

def QPCompactification.IsSmooth {S : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification S) : Prop := Smooth (C.Xbar_alg ↘ Spec (.of ℂ))