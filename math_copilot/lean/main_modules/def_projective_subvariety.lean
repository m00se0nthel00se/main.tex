-- def_projective_subvariety: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_projective_subvariety_9c306d4f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open scoped Manifold ContDiff

variable {V : Scheme.{0}} [V.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [QuasiCompact (V ↘ Spec (.of ℂ))]

/-- A reduced closed subscheme presenting a closed subvariety by its set of complex points. -/
abbrev ClosedSubvariety (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [QuasiCompact (V ↘ Spec (.of ℂ))] : Type 1 :=
  {A : Over V // IsReduced A.left ∧ IsClosedImmersion A.hom}

abbrev ClosedSubvariety.Z (A : ClosedSubvariety V) : Scheme.{0} := A.val.left

abbrev ClosedSubvariety.ι (A : ClosedSubvariety V) : A.Z ⟶ V := A.val.hom

instance ClosedSubvariety.overComplex (A : ClosedSubvariety V) :
    A.Z.Over (Spec (.of ℂ)) := ⟨A.ι ≫ (V ↘ Spec (.of ℂ))⟩

instance ClosedSubvariety.reduced (A : ClosedSubvariety V) : IsReduced A.Z := A.property.1

instance ClosedSubvariety.ιOver (A : ClosedSubvariety V) :
    Scheme.Hom.IsOver A.ι (Spec (.of ℂ)) := ⟨rfl⟩

instance ClosedSubvariety.closed (A : ClosedSubvariety V) :
    IsClosedImmersion A.ι := A.property.2

noncomputable def ClosedSubvariety.complexPoints (A : ClosedSubvariety V) :
    Set (QPComplexPoint V) :=
  Set.range (QPComplexPoint.map A.ι)

/-- The canonical reduced closed subscheme on a given closed scheme-theoretic support. -/
noncomputable def ClosedSubvariety.ofClosedSupport (T : TopologicalSpace.Closeds V) :
    ClosedSubvariety V :=
  ⟨Over.mk (Scheme.IdealSheafData.vanishingIdeal T).subschemeι,
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T,
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal T).subschemeι)⟩

/-- Subsets of the complex points represented by reduced closed subschemes. -/
def IsClosedSubvariety (s : Set (QPComplexPoint V)) : Prop :=
  ∃ A : ClosedSubvariety V, A.complexPoints = s

theorem isClosedSubvariety_iff (s : Set (QPComplexPoint V)) :
    IsClosedSubvariety s ↔ ∃ A : ClosedSubvariety V, Set.range (QPComplexPoint.map A.ι) = s :=
  Iff.rfl

/-- The identity immersion presents the whole reduced ambient variety. -/
def ClosedSubvariety.whole (V : Scheme.{0}) [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [QuasiCompact (V ↘ Spec (.of ℂ))]
    [IsReduced V] : ClosedSubvariety V :=
  ⟨Over.mk (𝟙 V), inferInstanceAs (IsReduced V), inferInstanceAs (IsClosedImmersion (𝟙 V))⟩

theorem isClosedSubvariety_univ [IsReduced V] :
    IsClosedSubvariety (Set.univ : Set (QPComplexPoint V)) := by
  refine ⟨ClosedSubvariety.whole V, Set.eq_univ_of_forall ?_⟩
  intro x
  refine ⟨⟨x.val, ?_⟩, ?_⟩
  · change x.val ≫ (𝟙 V ≫ (V ↘ Spec (.of ℂ))) = 𝟙 _
    simpa only [Category.id_comp] using x.property
  · apply Subtype.ext
    exact Category.comp_id x.val

def ClosedSubvariety.IsSmooth (A : ClosedSubvariety V) : Prop :=
  Smooth (A.Z ↘ Spec (.of ℂ))

def ClosedSubvariety.IsIrreducible (A : ClosedSubvariety V) : Prop :=
  IrreducibleSpace A.Z

def ClosedSubvariety.IsNormal (A : ClosedSubvariety V) : Prop :=
  IsNormalScheme A.Z

def ClosedSubvariety.HasDimension (A : ClosedSubvariety V) (d : ℕ) : Prop :=
  topologicalKrullDim (A.Z : Type) = d

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M]

/-- The point set in the manifold, using its chosen algebraic model. -/
noncomputable def ClosedSubvariety.manifoldPoints (S : SmoothQuasiProjectiveStructure E M)
    (A : ClosedSubvariety S.X_alg) : Set M := S.iota ⁻¹' A.complexPoints

/-- Projectivity in a given compactification requires the composite immersion to be closed.
Its image is automatically contained in the open algebraic model. -/
def ClosedSubvariety.IsProjectiveIn {S : SmoothQuasiProjectiveStructure E M}
    (A : ClosedSubvariety S.X_alg) (C : QPCompactification S) : Prop :=
  IsClosedImmersion (A.ι ≫ C.j)

/-- Require closedness in a projective compactification of the same algebraic model,
not just closedness in the manifold. -/
def ClosedSubvariety.IsProjective {S : SmoothQuasiProjectiveStructure E M}
    (A : ClosedSubvariety S.X_alg) : Prop :=
  ∃ C : QPCompactification S, A.IsProjectiveIn C