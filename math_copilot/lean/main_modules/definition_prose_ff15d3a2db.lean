-- definition_prose_ff15d3a2db: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_ff15d3a2db_114a4281) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M]

/-- The inclusion of a subset with its subspace topology. -/
def algebraicCurveInclusion (C : Set M) : ContinuousMap (↥C) M :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Closed smooth connected algebraic curves whose inclusion is surjective on
fundamental groups, expressed using the point comparison of the ambient model.
The induced map is on the based fundamental groups themselves; no identification
with the deck group of a general quotient covering is used. -/
noncomputable def piOneSurjectiveCurvesOfModel (B : ComplexAlgebraicModel M) : Set (Set M) :=
  { C | IsClosed C ∧ IsConnected C ∧
    (∃ A : ClosedSubvariety B.scheme,
      B.iota ⁻¹' A.complexPoints = C ∧ A.IsSmooth ∧ A.HasDimension 1) ∧
    ∀ c : C, Function.Surjective (FundamentalGroup.map (algebraicCurveInclusion C) c) }

/-- The family `𝒞` in the chosen smooth quasiprojective structure on `M`.
The family is defined in all dimensions, including ambient dimension at least two. -/
noncomputable abbrev piOneSurjectiveCurves {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] [ConnectedSpace M]
    (S : SmoothQuasiProjectiveStructure E M) : Set (Set M) :=
  piOneSurjectiveCurvesOfModel (ComplexAlgebraicModel.ofQuasiProjective S)

/-- Each member is closed in the ambient space. -/
theorem piOneSurjectiveCurves_isClosed {B : ComplexAlgebraicModel M}
    {C : Set M} (hC : C ∈ piOneSurjectiveCurvesOfModel B) : IsClosed C :=
  hC.1

/-- The inclusion of a member induces a surjection on fundamental groups. -/
theorem piOneSurjectiveCurves_surjective {B : ComplexAlgebraicModel M}
    {C : Set M} (hC : C ∈ piOneSurjectiveCurvesOfModel B) (c : C) :
    Function.Surjective (FundamentalGroup.map (algebraicCurveInclusion C) c) :=
  hC.2.2.2 c