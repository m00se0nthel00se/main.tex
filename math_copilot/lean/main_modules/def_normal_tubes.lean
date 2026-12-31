-- def_normal_tubes: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_normal_tubes_afd98934) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The complex normal line, as the quotient by the image of the tangent to the component. -/
abbrev complexCurveNormalSpace {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    {D : Set A} [ChartedSpace ℂ D] (x : D) :=
  (ℂ × ℂ) ⧸ LinearMap.range (mfderiv (modelWithCornersSelf ℂ ℂ)
    (modelWithCornersSelf ℂ (ℂ × ℂ)) (Subtype.val : D → A) x).toLinearMap

/-- A unit normal disk tube given by smooth unitary product charts. The Hermitian
metric is recorded by squared length. The product maps extend compatibly past the
unit circle, so the tube map also identifies the radius-one disk boundaries. -/
structure UnitaryNormalTube {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    (D : Set A) [ChartedSpace ℂ D] where
  region : Opens A
  projection : C(↥region, D)
  base : D → Opens D
  base_mem : ∀ x, x ∈ base x
  productChart : D → OpenPartialHomeomorph (D × ℂ) A
  source_eq : ∀ x, (productChart x).source =
    (base x : Set D) ×ˢ Metric.ball (0 : ℂ) 1
  target_eq : ∀ x, (productChart x).target = {y | ∃ t : region,
    (t : A) = y ∧ projection t ∈ base x}
  smooth_product : ∀ x, ContMDiffOn ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
    (modelWithCornersSelf ℝ (ℂ × ℂ)) ∞ (productChart x) (productChart x).source
  smooth_product_inv : ∀ x, ContMDiffOn (modelWithCornersSelf ℝ (ℂ × ℂ))
    ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ)) ∞
    (productChart x).symm (productChart x).target
  projection_eq : ∀ x (t : region), (t : A) ∈ (productChart x).target →
    ((productChart x).symm (t : A)).1 = projection t
  zero_section : ∀ x (b : D), b ∈ base x → productChart x (b, 0) = (b : A)
  normSq : ∀ b : D, complexCurveNormalSpace b → ℝ
  frame : ∀ x (b : base x), ℂ ≃ₗ[ℂ] complexCurveNormalSpace b.1
  normSq_frame : ∀ x (b : base x) z, normSq b.1 (frame x b z) = ‖z‖ ^ 2
  frame_eq_derivative : ∀ x (b : base x) z, frame x b z =
    (LinearMap.range (mfderiv (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ (ℂ × ℂ)) (Subtype.val : D → A) b.1).toLinearMap).mkQ
      (mfderiv ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
        (modelWithCornersSelf ℝ (ℂ × ℂ)) (productChart x) (b.1, (0 : ℂ)) ((0 : ℂ), z))
  transition : ∀ x x' (b : D) (hb : b ∈ base x) (hb' : b ∈ base x')
    (z : ℂ), ‖z‖ < 1 →
    ((productChart x').symm (productChart x (b, z))).2 =
      (frame x' ⟨b, hb'⟩).symm (frame x ⟨b, hb⟩ z)
  smooth_transition : ∀ x x', ∃ g : D → ℂ,
    ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ g
      ((base x : Set D) ∩ (base x' : Set D)) ∧
    ∀ (b : D) (hb : b ∈ base x) (hb' : b ∈ base x'),
      ‖g b‖ = 1 ∧ g b = (frame x' ⟨b, hb'⟩).symm (frame x ⟨b, hb⟩ 1)
  local_phase : ∀ x x' (b : D), b ∈ base x → b ∈ base x' →
    ∃ (U : Opens D) (θ : D → ℝ), b ∈ U ∧
      (U : Set D) ⊆ (base x : Set D) ∩ (base x' : Set D) ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ∞ θ (U : Set D) ∧
      ∀ (c : D), c ∈ U → ∀ (hc : c ∈ base x) (hc' : c ∈ base x'),
        (frame x' ⟨c, hc'⟩).symm (frame x ⟨c, hc⟩ 1) =
          Complex.exp ((θ c : ℂ) * Complex.I)
  extensionRadius : ℝ
  one_lt_extensionRadius : 1 < extensionRadius
  extendedRegion : Opens A
  extendedProjection : C(↥extendedRegion, D)
  extendedChart : D → OpenPartialHomeomorph (D × ℂ) A
  extended_source_eq : ∀ x, (extendedChart x).source =
    (base x : Set D) ×ˢ Metric.ball (0 : ℂ) extensionRadius
  extended_target_eq : ∀ x, (extendedChart x).target = {y | ∃ t : extendedRegion,
    (t : A) = y ∧ extendedProjection t ∈ base x}
  extended_projection_eq : ∀ x (t : extendedRegion), (t : A) ∈ (extendedChart x).target →
    ((extendedChart x).symm (t : A)).1 = extendedProjection t
  extended_agrees : ∀ x, Set.EqOn (extendedChart x) (productChart x) (productChart x).source
  extended_smooth : ∀ x, ContMDiffOn
    ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
    (modelWithCornersSelf ℝ (ℂ × ℂ)) ∞ (extendedChart x) (extendedChart x).source
  extended_smooth_inv : ∀ x, ContMDiffOn (modelWithCornersSelf ℝ (ℂ × ℂ))
    ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ)) ∞
    (extendedChart x).symm (extendedChart x).target
  extended_transition : ∀ x x' (b : D) (hb : b ∈ base x) (hb' : b ∈ base x')
    (z : ℂ), ‖z‖ < extensionRadius →
    extendedChart x (b, z) =
      extendedChart x' (b, (frame x' ⟨b, hb'⟩).symm (frame x ⟨b, hb⟩ z))

/-- The complex fiber coordinate, in the indicated smooth unitary product chart. -/
def UnitaryNormalTube.normalCoordinate {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (x : D) (y : (T.productChart x).target) : ℂ :=
  ((T.productChart x).symm y.1).2

/-- The fiber coordinate on the image of a closed-disk product, including its circle. -/
def UnitaryNormalTube.closedNormalCoordinate {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (x : D)
    (y : ((T.extendedChart x : D × ℂ → A) ''
      ((T.base x : Set D) ×ˢ Metric.closedBall (0 : ℂ) 1))) : ℂ :=
  ((T.extendedChart x).symm y.1).2

/-- The image of the closed unit normal disk bundle. -/
def UnitaryNormalTube.closedRegion {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) : Set A :=
  ⋃ x : D, (T.extendedChart x : D × ℂ → A) ''
    ((T.base x : Set D) ×ˢ Metric.closedBall (0 : ℂ) 1)

/-- The radius-`s` level in the closed tube; for `s = 1` this is the unit circle bundle. -/
def UnitaryNormalTube.level {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (s : ℝ) : Set A :=
  ⋃ x : D, (T.extendedChart x : D × ℂ → A) ''
    ((T.base x : Set D) ×ˢ (Metric.closedBall (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) s))

/-- The open radius-`s` tube inside the unit tube. -/
def UnitaryNormalTube.radiusRegion {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (s : ℝ) : Set A :=
  ⋃ x : D, (T.productChart x : D × ℂ → A) ''
    ((T.base x : Set D) ×ˢ (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (0 : ℂ) s))

/-- Points where two distinct components of the boundary meet. -/
def QPCompactification.SNCBoundary.crossings {C : QPCompactification S}
    (B : C.SNCBoundary) : Set C.analyticSpace :=
  {x | ∃ i j : Fin B.numComponents, i ≠ j ∧ x ∈ B.component i ∧ x ∈ B.component j}

/-- A holomorphic crossing chart. The index of an incident component records the
coordinate that vanishes on it. -/
structure QPCompactification.CrossingBidisk {C : QPCompactification S} (B : C.SNCBoundary)
    [ChartedSpace (ℂ × ℂ) C.analyticSpace] (p : B.crossings) where
  chart : OpenPartialHomeomorph C.analyticSpace (ℂ × ℂ)
  firstRadius : ℝ
  secondRadius : ℝ
  firstRadius_pos : 0 < firstRadius
  secondRadius_pos : 0 < secondRadius
  target_eq : chart.target = Metric.ball (0 : ℂ) firstRadius ×ˢ Metric.ball (0 : ℂ) secondRadius
  holo : MDifferentiableOn (modelWithCornersSelf ℂ (ℂ × ℂ))
    (modelWithCornersSelf ℂ (ℂ × ℂ)) chart chart.source
  holo_inv : MDifferentiableOn (modelWithCornersSelf ℂ (ℂ × ℂ))
    (modelWithCornersSelf ℂ (ℂ × ℂ)) chart.symm chart.target
  center_mem : p.1 ∈ chart.source
  center_eq : chart p.1 = 0
  axis : {j : Fin B.numComponents // p.1 ∈ B.component j} ≃ Bool
  component_eq : ∀ j (y : chart.source), y.1 ∈ B.component j.1 ↔
    (if axis j then (chart y.1).2 else (chart y.1).1) = 0
  absent : ∀ j, p.1 ∉ B.component j → Disjoint (B.component j) chart.source

/-- Compatible smooth disk tubes and holomorphic crossing bidisks on the specified
analytic compactification. The manifold atlas on the ambient carrier presents its
existing complex analytic structure. -/
structure QPCompactification.NormalTubes {C : QPCompactification S} (B : C.SNCBoundary) where
  [ambientCharts : ChartedSpace (ℂ × ℂ) C.analyticSpace]
  [ambientComplex : IsManifold (modelWithCornersSelf ℂ (ℂ × ℂ)) ⊤ C.analyticSpace]
  [ambientReal : IsManifold (modelWithCornersSelf ℝ (ℂ × ℂ)) ∞ C.analyticSpace]
  analytic_compatibility : ∀ {F P : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace P] [ChartedSpace F P]
    [IsManifold (modelWithCornersSelf ℂ F) ⊤ P] (a : P → C.analyticSpace),
    MDifferentiable (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ (ℂ × ℂ)) a ↔
      C.IsHolomorphic (F := F) a
  [componentCharts : ∀ j : Fin B.numComponents, ChartedSpace ℂ (B.component j)]
  [componentComplex : ∀ j : Fin B.numComponents,
    IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ (B.component j : Type)]
  [componentReal : ∀ j : Fin B.numComponents,
    IsManifold (modelWithCornersSelf ℝ ℂ) ∞ (B.component j : Type)]
  component_holo : ∀ j, MDifferentiable (modelWithCornersSelf ℂ ℂ)
    (modelWithCornersSelf ℂ (ℂ × ℂ)) (Subtype.val : B.component j → C.analyticSpace)
  tube : ∀ j : Fin B.numComponents, UnitaryNormalTube (B.component j)
  crossingChart : ∀ p : B.crossings, QPCompactification.CrossingBidisk B p
  crossing_disjoint : ∀ p q : B.crossings, p ≠ q →
    Disjoint (crossingChart p).chart.source (crossingChart q).chart.source
  crossing_tube_disjoint : ∀ (p : B.crossings) (j : Fin B.numComponents),
    p.1 ∉ B.component j → Disjoint (tube j).closedRegion (crossingChart p).chart.source
  disjoint_components_tubes : ∀ i j : Fin B.numComponents,
    Disjoint (B.component i) (B.component j) →
      Disjoint ((tube i).region : Set C.analyticSpace) ((tube j).region : Set C.analyticSpace)
  tube_overlap : ∀ i j : Fin B.numComponents, i ≠ j →
    ((tube i).region : Set C.analyticSpace) ∩ ((tube j).region : Set C.analyticSpace) ⊆
      ⋃ p : {p : B.crossings // p.1 ∈ B.component i ∧ p.1 ∈ B.component j},
        (crossingChart p.1).chart.source
  crossingProductBase : ∀ (p : B.crossings)
    (j : {i : Fin B.numComponents // p.1 ∈ B.component i}), B.component j.1
  crossing_product_mem : ∀ (p : B.crossings)
    (j : {i : Fin B.numComponents // p.1 ∈ B.component i})
    (y : (crossingChart p).chart.source), y.1 ∈ (tube j.1).region →
    y.1 ∈ ((tube j.1).productChart (crossingProductBase p j)).target
  crossing_product : ∀ (p : B.crossings)
    (j : {i : Fin B.numComponents // p.1 ∈ B.component i})
    (y : (crossingChart p).chart.source) (hy : y.1 ∈ (tube j.1).region),
    let c := (crossingChart p).chart
    let a := (crossingChart p).axis j
    let x := crossingProductBase p j
    (tube j.1).normalCoordinate x ⟨y.1, crossing_product_mem p j y hy⟩ =
      (if a then (c y.1).2 else (c y.1).1) ∧
    (↑(((tube j.1).productChart x).symm y.1).1 : C.analyticSpace) =
      c.symm (if a then ((c y.1).1, 0) else (0, (c y.1).2))
  crossing_radius : ∀ (p : B.crossings)
    (j : {i : Fin B.numComponents // p.1 ∈ B.component i})
    (s : ℝ), 0 < s → s ≤ 1 → ∀ y ∈ (crossingChart p).chart.source,
      let z := (crossingChart p).chart y
      y ∈ (tube j.1).radiusRegion s ↔
        ‖if (crossingChart p).axis j then z.2 else z.1‖ < s
  crossing_overlap : ∀ (p : B.crossings)
    (j : {i : Fin B.numComponents // p.1 ∈ B.component i}) (x : B.component j.1),
    let c := (crossingChart p).chart
    let a := (crossingChart p).axis j
    let d := crossingProductBase p j
    let T := tube j.1
    ∃ g : B.component j.1 → ℂ,
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ g
        ((T.base d : Set (B.component j.1)) ∩ (T.base x : Set (B.component j.1))) ∧
      (∀ (b : B.component j.1) (hd : b ∈ T.base d) (hx : b ∈ T.base x),
        ‖g b‖ = 1 ∧ g b = (T.frame x ⟨b, hx⟩).symm (T.frame d ⟨b, hd⟩ 1)) ∧
      ∀ (y : c.source) (hy : y.1 ∈ (T.productChart x).target),
        let b := ((T.productChart x).symm y.1).1
        T.normalCoordinate x ⟨y.1, hy⟩ = g b * (if a then (c y.1).2 else (c y.1).1) ∧
        ‖T.normalCoordinate x ⟨y.1, hy⟩‖ = ‖if a then (c y.1).2 else (c y.1).1‖ ∧
        (b : C.analyticSpace) = c.symm (if a then ((c y.1).1, 0) else (0, (c y.1).2))

/-- Choose Hermitian normal metrics, unit disk tubes, and compatible crossing charts
for a smooth projective surface with SNC boundary. The opaque choice concerns the
simultaneous compatibility. The single-component smooth normal exponential disk theorem
is `TauCeti.SmoothEmbedding.exists_isClosedEmbedding_normalExp_disc`; its positive
radius can be normalized by fiberwise rescaling. -/
noncomputable def QPCompactification.normalTubes {C : QPCompactification S}
    (B : C.SNCBoundary) (_hSurface : Module.finrank ℂ E = 2) : C.NormalTubes B :=
  sorry