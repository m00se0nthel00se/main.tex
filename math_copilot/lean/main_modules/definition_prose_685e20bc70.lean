-- definition_prose_685e20bc70: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_685e20bc70_56933aba) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold

attribute [local instance] IsometryEquiv.instMulAction

/-- Sections of the flat bundle associated to `ρ`, presented by their equivariant
lifts on the universal cover `X` with its left deck action. In the quotient
description, the section corresponding to `f` sends `[x]` to `[x, f x]`. -/
abbrev FlatBundleSection {G : Type*} [Group G] {Z : Type*} [MetricSpace Z]
    (ρ : G →* (Z ≃ᵢ Z)) (X : Type*) [MulAction G X] :=
  MulActionHom (⇑ρ) X Z

/-- The equivariant lift of a section, in the equivariant-map presentation. -/
def FlatBundleSection.lift {G : Type*} [Group G] {Z : Type*} [MetricSpace Z]
    {ρ : G →* (Z ≃ᵢ Z)} {X : Type*} [MulAction G X]
    (s : FlatBundleSection ρ X) : MulActionHom (⇑ρ) X Z := s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [EMetricSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {G : Type*} [Group G] [MulAction G X] {ρ : G →* (Z ≃ᵢ Z)}

/-- A section of the flat bundle is harmonic if its equivariant lift is KS harmonic
on the Riemannian universal cover. -/
def IsHarmonicSection (s : FlatBundleSection ρ X) : Prop :=
  IsKSHarmonicOn I Set.univ (s.lift : X → Z)

 theorem isHarmonicSection_iff (s : FlatBundleSection ρ X) :
    IsHarmonicSection I s ↔ IsKSHarmonicOn I Set.univ (s.lift : X → Z) := Iff.rfl