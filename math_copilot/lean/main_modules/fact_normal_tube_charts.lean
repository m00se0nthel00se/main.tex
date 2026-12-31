-- fact_normal_tube_charts: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_normal_tube_charts_cf04afe6) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open TopologicalSpace
open scoped Manifold ContDiff

/-- The open tube of radius `s` in the unitary normal tube. -/
def UnitaryNormalTube.openRegionAtRadius {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (s : ℝ) : Set A :=
  ⋃ x : D, {y : A | ∃ hy : y ∈ (T.productChart x).target,
    ‖T.normalCoordinate x ⟨y, hy⟩‖ < s}

/-- The product parametrization identifies the radial disks and their boundary circles,
including the unit circle, where the extension of the tube map is used. -/
theorem UnitaryNormalTube.productChart_radialLevels {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (x : D) (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
    let f := T.extendedChart x
    let V := (T.base x : Set D)
    let U := f '' (V ×ˢ Metric.ball (0 : ℂ) s)
    let K := f '' (V ×ˢ Metric.closedBall (0 : ℂ) 1)
    U = T.openRegionAtRadius s ∩ (T.productChart x).target ∧
    f '' (V ×ˢ Metric.sphere (0 : ℂ) s) =
      {y : A | ∃ hy : y ∈ K, ‖T.closedNormalCoordinate x ⟨y, hy⟩‖ = s} ∧
    f '' (V ×ˢ Metric.sphere (0 : ℂ) s) = T.level s ∩ K ∧
    f '' (V ×ˢ Metric.sphere (0 : ℂ) s) = frontier U ∩ K := by
  sorry

/-- A change of unitary trivialization rotates each fiber. The rotation is smooth
on the base overlap and has a smooth real phase locally. -/
theorem UnitaryNormalTube.productChart_transition_rotation {A : Type} [TopologicalSpace A]
    [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]
    (T : UnitaryNormalTube D) (x x' : D) :
    let V := (T.base x : Set D) ∩ (T.base x' : Set D)
    (∀ (b : D) (hb : b ∈ T.base x) (hb' : b ∈ T.base x'),
      let u := (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1)
      ‖u‖ = 1 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        let w := ((T.extendedChart x').symm (T.extendedChart x (b, z))).2
        w = u * z ∧ ‖w‖ = ‖z‖) ∧
    (∃ g : D → ℂ,
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ g V ∧
      ∀ (b : D) (hb : b ∈ T.base x) (hb' : b ∈ T.base x'),
        ‖g b‖ = 1 ∧ g b = (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1)) ∧
    (∀ b ∈ V, ∃ (W : Opens D) (φ : D → ℝ), b ∈ W ∧ (W : Set D) ⊆ V ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ)
        ∞ φ (W : Set D) ∧
      ∀ p ∈ W, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        let w := ((T.productChart x').symm (T.productChart x (p, z))).2
        w = Complex.exp ((φ p : ℂ) * Complex.I) * z ∧ ‖w‖ = ‖z‖) := by
  sorry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary}

/-- In an adapted bidisk, each incident tube is cut out by its transverse coordinate.
A product trivialization has that fiber coordinate, and any other unitary
trivialization on the overlap differs by a smooth rotation. -/
theorem QPCompactification.NormalTubes.crossingChart_radialDisks (T : C.NormalTubes B)
    (p : B.crossings) (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
    letI := T.ambientCharts
    letI := T.componentCharts
    let c := (T.crossingChart p).chart
    let U := fun j : Fin B.numComponents => (T.tube j).openRegionAtRadius s
    (∀ j : {j : Fin B.numComponents // p.1 ∈ B.component j},
      U j.1 ∩ c.source = {y | y ∈ c.source ∧
        ‖if (T.crossingChart p).axis j then (c y).2 else (c y).1‖ < s}) ∧
    (∀ (j : {j : Fin B.numComponents // p.1 ∈ B.component j})
        (x : B.component j.1) (Ω : Opens (B.component j.1)),
      let t := T.tube j.1
      let a := (T.crossingChart p).axis j
      let f := t.productChart x
      (Ω : Set (B.component j.1)) ⊆ (t.base x : Set (B.component j.1)) →
      (∀ (b : B.component j.1), b ∈ Ω → ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f (b, z) ∈ c.source →
        (b : C.analyticSpace) ∈ c.source ∧
        c (f (b, z)) = (if a then ((c b).1, z) else (z, (c b).2))) →
      (∀ (y : c.source) (hy : y.1 ∈ f.target), (f.symm y.1).1 ∈ Ω →
        t.normalCoordinate x ⟨y.1, hy⟩ = (if a then (c y.1).2 else (c y.1).1) ∧
        (↑((f.symm y.1).1) : C.analyticSpace) =
          c.symm (if a then ((c y.1).1, 0) else (0, (c y.1).2))) ∧
      (∀ (x' : B.component j.1),
        let V := (Ω : Set (B.component j.1)) ∩ (t.base x' : Set (B.component j.1))
        ∃ g : B.component j.1 → ℂ,
          ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ g V ∧
          (∀ (b : B.component j.1), b ∈ V →
            ∀ (hb : b ∈ t.base x) (hb' : b ∈ t.base x'),
              ‖g b‖ = 1 ∧ g b = (t.frame x' ⟨b, hb'⟩).symm (t.frame x ⟨b, hb⟩ 1)) ∧
          ∀ (y : c.source), y.1 ∈ f.target → (f.symm y.1).1 ∈ Ω →
            ∀ (hy' : y.1 ∈ (t.productChart x').target),
              let b := (f.symm y.1).1
              let z := if a then (c y.1).2 else (c y.1).1
              let w := t.normalCoordinate x' ⟨y.1, hy'⟩
              b ∈ V ∧ w = g b * z ∧ ‖w‖ = ‖z‖)) := by
  sorry