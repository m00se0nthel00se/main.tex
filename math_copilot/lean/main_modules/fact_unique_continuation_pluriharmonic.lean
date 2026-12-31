-- fact_unique_continuation_pluriharmonic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_unique_continuation_pluriharmonic_dd8550b2) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff TauCeti TauCeti.ComplexManifold
open TauCeti Bundle

variable {E E' M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Y] [ChartedSpace E' Y]

/-- The pointwise `(0,1)` part of a map differential, evaluated on a real tangent vector. -/
noncomputable def pluriharmonicMapPartialBar (u : M → Y) (x : M)
    (v : TangentSpace (modelWithCornersSelf ℝ E) x) :
    TangentSpace (modelWithCornersSelf ℝ E') (u x) :=
  let D : E →L[ℝ] E' := mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') u x
  let w : E := v
  show E' from (2⁻¹ : ℂ) • (D w + Complex.I • D (Complex.I • w))

/-- The pointwise `(1,0)` part of a map differential, evaluated on a real tangent vector. -/
noncomputable def pluriharmonicMapPartial (u : M → Y) (x : M)
    (v : TangentSpace (modelWithCornersSelf ℝ E) x) :
    TangentSpace (modelWithCornersSelf ℝ E') (u x) :=
  let D : E →L[ℝ] E' := mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') u x
  let w : E := v
  show E' from (2⁻¹ : ℂ) • (D w - Complex.I • D (Complex.I • w))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ E']
  [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [IsManifold (modelWithCornersSelf ℂ E') ⊤ Y] [ConnectedSpace M]
  [RiemannianBundle (fun y : Y => TangentSpace (modelWithCornersSelf ℝ E') y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E') 1 E'
    (fun y : Y => TangentSpace (modelWithCornersSelf ℝ E') y)]

/-- If `∂̄u` vanishes on a nonempty open set, it vanishes globally and `u` is holomorphic. -/
theorem pluriharmonic_partialBar_unique_continuation
    (form : SmoothTwoForm (modelWithCornersSelf ℝ E') Y)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E' Y))
    (hmetric : KahlerFormInducesMetric form) {u : M → Y}
    (hu : IsKahlerPluriharmonicMap (E := E) (F := E') u)
    {s : Set M} (hs : IsOpen s) (hne : s.Nonempty)
    (hz : ∀ x ∈ s, ∀ v, pluriharmonicMapPartialBar (E := E) (E' := E') u x v = 0) :
    (∀ x v, pluriharmonicMapPartialBar (E := E) (E' := E') u x v = 0) ∧
      MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E') u := by sorry

/-- If `∂u` vanishes on a nonempty open set, it vanishes globally and `u` is antiholomorphic. -/
theorem pluriharmonic_partial_unique_continuation
    (form : SmoothTwoForm (modelWithCornersSelf ℝ E') Y)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E' Y))
    (hmetric : KahlerFormInducesMetric form) {u : M → Y}
    (hu : IsKahlerPluriharmonicMap (E := E) (F := E') u)
    {s : Set M} (hs : IsOpen s) (hne : s.Nonempty)
    (hz : ∀ x ∈ s, ∀ v, pluriharmonicMapPartial (E := E) (E' := E') u x v = 0) :
    (∀ x v, pluriharmonicMapPartial (E := E) (E' := E') u x v = 0) ∧
      Complex.IsAntiholomorphic E M E' Y u := by sorry