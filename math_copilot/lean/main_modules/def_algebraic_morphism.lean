-- def_algebraic_morphism: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_algebraic_morphism_7905f9fc) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- Common point-comparison data for a quasiprojective structure or a projective
compactification. The adapters below retain the given algebraic model. -/
structure ComplexAlgebraicModel (X : Type) where
  scheme : Scheme.{0}
  [overComplex : scheme.Over (Spec (.of ℂ))]
  [reduced : IsReduced scheme]
  [locallyOfFiniteType : LocallyOfFiniteType (scheme ↘ Spec (.of ℂ))]
  [quasiCompact : QuasiCompact (scheme ↘ Spec (.of ℂ))]
  iota : X ≃ QPComplexPoint scheme

attribute [instance] ComplexAlgebraicModel.overComplex ComplexAlgebraicModel.reduced
  ComplexAlgebraicModel.locallyOfFiniteType ComplexAlgebraicModel.quasiCompact

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] in
/-- The point-comparison data of the given quasiprojective structure. -/
noncomputable def ComplexAlgebraicModel.ofQuasiProjective
    (S : SmoothQuasiProjectiveStructure E M) : ComplexAlgebraicModel M where
  scheme := S.X_alg
  overComplex := S.overComplex
  iota := S.iota

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] in
/-- The point-comparison data of the given compactification, including when singular. -/
noncomputable def ComplexAlgebraicModel.ofCompactification
    {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S) :
    ComplexAlgebraicModel C.analyticSpace where
  scheme := C.Xbar_alg
  overComplex := C.overComplex
  locallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType C.denseCompactification.obj.p)
  quasiCompact := inferInstanceAs (QuasiCompact C.denseCompactification.obj.p)
  iota := C.kappa.symm

/-- The given point identification, composed with the library's identification of
complex points with closed points. -/
noncomputable def ComplexAlgebraicModel.iotaClosedPoints {X : Type}
    (A : ComplexAlgebraicModel X) : X ≃ closedPoints A.scheme :=
  A.iota.trans (pointEquivClosedPoint (A.scheme ↘ Spec (.of ℂ)))

/-- A scheme morphism over `Spec ℂ` inducing the specified map on complex points. -/
structure AlgebraicMapLift {X Y : Type} (A : ComplexAlgebraicModel X)
    (B : ComplexAlgebraicModel Y) (f : X → Y) where
  hom : A.scheme ⟶ B.scheme
  [isOver : Scheme.Hom.IsOver hom (Spec (.of ℂ))]
  onPoints (x : X) : (A.iota x).map hom = B.iota (f x)

attribute [instance] AlgebraicMapLift.isOver

/-- A map is algebraic if it is induced on complex points by a scheme morphism over ℂ.
The closed-point interpretation uses `AlgebraicGeometry.pointEquivClosedPoint`.
The uniqueness argument for the quasiprojective or projective models is external
 to this definition: `AlgebraicGeometry.ext_of_apply_closedPoint_eq` identifies
 the point morphisms, and closed-point extensionality on the reduced source
 identifies the realizing morphisms. -/
def IsAlgebraicMap {X Y : Type} (A : ComplexAlgebraicModel X)
    (B : ComplexAlgebraicModel Y) (f : X → Y) : Prop :=
  Nonempty (AlgebraicMapLift A B f)

/-- The lift `φ_f` associated to an algebraic map. -/
noncomputable def IsAlgebraicMap.schemeLift {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsAlgebraicMap A B f) :
    AlgebraicMapLift A B f := Classical.choice h

/-- The identity is realized by the identity scheme morphism. -/
theorem isAlgebraicMap_id {X : Type} (A : ComplexAlgebraicModel X) :
    IsAlgebraicMap A A id := by
  refine ⟨{ hom := 𝟙 A.scheme, onPoints := ?_ }⟩
  intro x
  apply Subtype.ext
  exact Category.comp_id _

/-- The realizing morphism induces the original map on complex points. -/
theorem IsAlgebraicMap.schemeLift_spec {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsAlgebraicMap A B f) (x : X) :
    (A.iota x).map h.schemeLift.hom = B.iota (f x) :=
  h.schemeLift.onPoints x