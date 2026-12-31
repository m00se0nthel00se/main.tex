-- fact_chern_weil_normal_degree: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_chern_weil_normal_degree_33c92e1b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open TauCeti AlgebraicGeometry.Kollar TopologicalSpace MeasureTheory Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold BigOperators

/-- The coordinate first Chern form in the chart at `x`, using the squared
length of the indicated frame. Only its germ at the chart point is used. -/
noncomputable def firstChernFormInFrame {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    {L : HolomorphicLineBundle ℂ C} (h : HermitianLineMetric L) (i : L.ι)
    (x : C) : Complex.CoordOneOneForm 1 := by
  classical
  exact Complex.coordFirstChernForm fun z =>
    if hz : (chartAt ℂ x).symm (z 0) ∈ L.cover i then
      h.weight i ⟨(chartAt ℂ x).symm (z 0), hz⟩ else 1

/-- The first Chern form on real tangent vectors, obtained by evaluating the
coordinate coefficient in the basis `dz ∧ dbar z`. The local formula is
`Complex.coordFirstChernForm_def`; frame changes use
`Complex.coordFirstChernForm_gauge_invariant`. -/
noncomputable def firstChernFormValue {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    {L : HolomorphicLineBundle ℂ C} (h : HermitianLineMetric L) (x : C) (v w : ℂ) : ℝ := by
  classical
  let hi := L.exists_mem_cover x
  exact (firstChernFormInFrame h hi.choose x (fun _ => chartAt ℂ x x) 0 0 *
    (v * (star w) - w * (star v))).re

/-- Integrate a real two-form in the complex orientation, using an auxiliary metric. -/
noncomputable def integralComplexCurveTwoForm {C : Type} [TopologicalSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ⊤ C] [MeasurableSpace C] [BorelSpace C]
    [LindelofSpace C]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : C => TangentSpace 𝓘(ℝ, ℂ) x))
    (formValue : C → ℂ → ℂ → ℝ) : ℝ :=
  letI : RiemannianBundle (fun x : C => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle ℂ (fun x : C => TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  ∫ x : C, formValue x 1 Complex.I /
    Real.sqrt (g.inner x (1 : ℂ) (1 : ℂ) * g.inner x Complex.I Complex.I -
      (g.inner x (1 : ℂ) Complex.I)^2)
    ∂(riemannianVolume 𝓘(ℝ, ℂ) C)

/-- Local coefficients of a smooth section in the holomorphic frame atlas. -/
structure SmoothComplexLineSection {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    (L : HolomorphicLineBundle ℂ C) where
  coeff : ∀ i : L.ι, L.cover i → ℂ
  smooth_coeff : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (coeff i)
  compat : ∀ i j (x : C) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j),
    coeff i ⟨x, hi⟩ = L.cocycle i j x * coeff j ⟨x, hj⟩

/-- The signed count of a transverse zero set, with the signs taken in complex orientations. -/
def SmoothComplexLineSection.HasZeroCount {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    {L : HolomorphicLineBundle ℂ C} (s : SmoothComplexLineSection L) (n : ℤ) : Prop :=
  ∃ (F : Finset C) (ε : C → ℤ),
    (∀ i (x : L.cover i), s.coeff i x = 0 ↔ x.1 ∈ F) ∧
    (∀ i (x : L.cover i), x.1 ∈ F →
      let d := LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (s.coeff i) x).toLinearMap
      (0 < d ∧ ε x.1 = 1) ∨ (d < 0 ∧ ε x.1 = -1)) ∧
    n = ∑ x ∈ F, ε x

/-- The degree of a line bundle on a compact Riemann surface, read by counting the
zeros of transverse smooth sections (the Euler number of the underlying oriented plane bundle). -/
noncomputable def holomorphicLineBundleDegree {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    (L : HolomorphicLineBundle ℂ C) : ℤ :=
  sInf {n | ∃ s : SmoothComplexLineSection L, s.HasZeroCount n}

 theorem integral_chernForm_eq_degree {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ C] [T2Space C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C]
    (L : HolomorphicLineBundle ℂ C) (h : HermitianLineMetric L)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : C => TangentSpace 𝓘(ℝ, ℂ) x)) :
    integralComplexCurveTwoForm g (firstChernFormValue h) =
      (holomorphicLineBundleDegree L : ℝ) := by sorry

/-- A presentation of `O(D)|_D`: the frames come from local reduced defining
functions on the ambient surface, and their ratios give the transition cocycle. -/
structure CurveDivisorRestriction {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    (D : Set A) [ChartedSpace ℂ D] where
  isClosed : IsClosed D
  inclusion_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (Subtype.val : D → A)
  line : HolomorphicLineBundle ℂ D
  ambientOpen : line.ι → Opens A
  cover_eq : ∀ i, (line.cover i : Set D) = Subtype.val ⁻¹' (ambientOpen i : Set A)
  equation : line.ι → A → ℂ
  holo_equation : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (equation i) (ambientOpen i)
  zero_equation : ∀ i x, x ∈ ambientOpen i → (equation i x = 0 ↔ x ∈ D)
  submersion : ∀ i (x : D), x.1 ∈ ambientOpen i →
    Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (equation i) x.1)
  tangent_eq_ker : ∀ i (x : D), x.1 ∈ ambientOpen i →
    LinearMap.range (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (Subtype.val : D → A) x).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (equation i) x.1).toLinearMap
  equation_ratio : ∀ i j : line.ι, ∃ u : A → ℂ,
    MDifferentiableOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) u (ambientOpen i ⊓ ambientOpen j : Opens A) ∧
    (∀ x ∈ ambientOpen i ⊓ ambientOpen j, u x ≠ 0 ∧ equation i x = u x * equation j x) ∧
    (∀ x : D, x ∈ line.cover i → x ∈ line.cover j → line.cocycle i j x = u x.1)

/-- The coframe of the normal line induced by the derivative of a defining equation. -/
def CurveDivisorRestriction.normalCoordinate {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (P : CurveDivisorRestriction D) (i : P.line.ι) (x : P.line.cover i) :
    LinearMap (RingHom.id ℂ) (complexCurveNormalSpace x.1) ℂ :=
  Submodule.liftQ _ (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (P.equation i) x.1.1).toLinearMap
    (by
      have he := P.tangent_eq_ker i x.1 ((Set.ext_iff.mp (P.cover_eq i) x.1).mp x.2)
      exact fun v hv => he ▸ hv)

/-- Degree of the normal bundle computed by signed zeros of sections of the tangent quotient,
using its holomorphic coframes induced by the local defining functions. -/
noncomputable def CurveDivisorRestriction.normalDegree {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (P : CurveDivisorRestriction D) : ℤ :=
  sInf {n | ∃ (ν : ∀ x : D, complexCurveNormalSpace x)
    (s : SmoothComplexLineSection P.line),
    (∀ i (x : P.line.cover i), s.coeff i x = P.normalCoordinate i x (ν x.1)) ∧
    s.HasZeroCount n}

/-- Geometric self-intersection: signed intersections with a transverse smooth map
homotopic to the inclusion. The holomorphic equations give the positive normal orientation. -/
noncomputable def CurveDivisorRestriction.selfIntersection {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (P : CurveDivisorRestriction D) : ℤ :=
  sInf {n | ∃ (f : C(D, A)) (F : Finset D) (ε : D → ℤ),
    f.Homotopic ⟨Subtype.val, continuous_subtype_val⟩ ∧
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f ∧
    (∀ x : D, x ∈ F ↔ f x ∈ D) ∧
    (∀ x ∈ F, ∀ i, f x ∈ P.ambientOpen i →
      let d := LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.equation i ∘ f) x).toLinearMap
      (0 < d ∧ ε x = 1) ∨ (d < 0 ∧ ε x = -1)) ∧
    n = ∑ x ∈ F, ε x}

 theorem divisorRestriction_degree_eq_normal_degree {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] [IsManifold 𝓘(ℂ, ℂ × ℂ) ⊤ A] [T2Space A] [CompactSpace A]
    {D : Set A} [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ⊤ D]
    (P : CurveDivisorRestriction D) :
    holomorphicLineBundleDegree P.line = P.normalDegree := by sorry

 theorem normal_degree_eq_selfIntersection {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] [IsManifold 𝓘(ℂ, ℂ × ℂ) ⊤ A] [T2Space A] [CompactSpace A]
    {D : Set A} [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ⊤ D]
    (P : CurveDivisorRestriction D) :
    P.normalDegree = P.selfIntersection := by sorry