-- fact_snc_blowup: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_snc_blowup_950b98ed) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- Smooth centers cut out by a nonempty set of coordinate functions in coordinates
adapted to all incident boundary components. -/
def QPCompactification.IsSNCBlowupCenter (C : QPCompactification S)
    (D : C.SNCBoundary) (I : C.Xbar_alg.IdealSheafData) : Prop :=
  Smooth (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))) ∧
    ∀ x ∈ C.divisorAnalyticPoints I,
      ∃ (c : C.SNCBoundaryChart D.component x) (J : Finset (Fin c.reference.dim)),
        J.Nonempty ∧ ∀ y ∈ c.chart.source,
          y ∈ C.divisorAnalyticPoints I ↔ ∀ j ∈ J, c.chart y j = 0

/-- The closed point is given its reduced scheme structure. -/
theorem QPCompactification.isSNCBlowupCenter_closedPoint (C : QPCompactification S)
    (D : C.SNCBoundary) (hd : 0 < topologicalKrullDim C.Xbar_alg)
    (p : C.Xbar_alg) (hp : IsClosed ({p} : Set C.Xbar_alg)) :
    (∃ q : QPComplexPoint C.Xbar_alg, q.point = p) ∧
    C.IsSNCBlowupCenter D (Scheme.IdealSheafData.vanishingIdeal ⟨{p}, hp⟩) := by sorry

/-- The support of the strict transform, using the open complement of the center. -/
def blowupStrictTransform {X Y : Type*} [TopologicalSpace Y]
    (π : Y → X) (Z A : Set X) : Set Y :=
  closure (π ⁻¹' (A \ Z))

/-- Each strict transform and the full inverse image of the center are unions of
components of the reduced total transform. -/
def IsReducedBlowupTransform {X Y : Type*} [TopologicalSpace Y] {m n : ℕ}
    (π : Y → X) (Z : Set X) (D : Fin m → Set X) (F : Fin n → Set Y) : Prop :=
  (⋃ k, F k) = π ⁻¹' (Z ∪ ⋃ j, D j) ∧
  (∃ J : Set (Fin n), π ⁻¹' Z = ⋃ k ∈ J, F k) ∧
  ∀ j, ∃ J : Set (Fin n), blowupStrictTransform π Z (D j) = ⋃ k ∈ J, F k

/-- SNC coordinates in a projective presentation, without fixing its open complement.
This is the chart test of `QPCompactification.SNCBoundaryChart`. -/
def DiskProjectiveTarget.HasSNCComponents (P : DiskProjectiveTarget) {n : ℕ}
    (D : Fin n → Set P.complexPoints) : Prop :=
  (∀ j, IsClosed (D j) ∧ IsConnected (D j)) ∧
  ∀ x ∈ ⋃ j, D j,
    ∃ (ref : QPProjectiveSubmanifoldChart P.N (qpProjectiveZeroLocus P.equations))
      (c : OpenPartialHomeomorph P.complexPoints (Fin ref.dim → ℂ))
      (i : {j : Fin n // x ∈ D j} ↪ Fin ref.dim),
      c.source ⊆ ref.intrinsic.source ∧ x ∈ c.source ∧ c x = 0 ∧
      MDifferentiableOn (𝓘(ℂ, Fin ref.dim → ℂ)) (𝓘(ℂ, Fin ref.dim → ℂ))
        (c ∘ ref.intrinsic.symm) (ref.intrinsic.target ∩ ref.intrinsic.symm ⁻¹' c.source) ∧
      MDifferentiableOn (𝓘(ℂ, Fin ref.dim → ℂ)) (𝓘(ℂ, Fin P.N → ℂ))
        (Subtype.val ∘ c.symm) c.target ∧
      (∀ (j : {j : Fin n // x ∈ D j}) (y : P.complexPoints), y ∈ c.source →
        (y ∈ D j.1 ↔ c y (i j) = 0)) ∧
      ∀ j, x ∉ D j → Disjoint (D j) c.source

/-- Smoothness and the reduced SNC transform for a center that need not be supported
in the boundary. The exceptional support is the full inverse image of the center,
even in codimension one. Projectivity is supplied separately by
`AlgebraicGeometry.IsProjective.comp_blowupToBase`. For surface point blow-ups,
the algebraic inputs to the SNC comparison are the two surface blow-up theorems
used in `QPCompactification.surface_point_blowup_snc`. -/
theorem QPCompactification.snc_blowup (C : QPCompactification S) (D : C.SNCBoundary)
    (I : C.Xbar_alg.IdealSheafData) (hI : C.IsSNCBlowupCenter D I) :
    Smooth (I.blowupToBase ≫ (C.Xbar_alg ↘ Spec (.of ℂ))) ∧
    ∃ (P : DiskProjectiveTarget) (e : P.V ≅ I.blowup)
      (hπ : (e.hom ≫ I.blowupToBase).IsOver (Spec (.of ℂ))),
      letI := hπ
      let π := fun y : P.complexPoints => C.kappa ((P.kappa.symm y).map (e.hom ≫ I.blowupToBase))
      ∃ (n : ℕ) (F : Fin n → Set P.complexPoints),
        P.HasSNCComponents F ∧ IsReducedBlowupTransform π (C.divisorAnalyticPoints I) D.component F := by sorry

/-- For a surface point blow-up in a projective presentation, the algebraic inputs
are regularity of the actual blow-up and regular normal crossings of the radical
of the product of the pulled-back divisor and exceptional ideals. They are supplied
by `AlgebraicGeometry.isRegular_and_dim_pointBlowup` and
`AlgebraicGeometry.isRegularNormalCrossings_pointBlowup_mul_radical`, respectively
(the latter applied to the regular-normal-crossings ideal of the old boundary).
The conclusion passes to smoothness over ℂ and global SNC coordinates for that
reduced total transform, using the component test of `QPCompactification.SNCBoundary`. -/
theorem QPCompactification.surface_point_blowup_snc (C : QPCompactification S)
    (D : C.SNCBoundary) (B : C.Xbar_alg.IdealSheafData)
    (hB : C.divisorAnalyticPoints B = ⋃ j, D.component j)
    (p : C.Xbar_alg) (hdim : topologicalKrullDim C.Xbar_alg ≤ 2) (hp : Order.coheight p = 2) :
    let I := pointIdeal C.Xbar_alg p (isClosed_singleton_of_coheight_eq_two hdim hp)
    let T : I.blowup.IdealSheafData :=
      ((B.comap I.blowupToBase) * (I.comap I.blowupToBase)).radical
    TauCeti.AlgebraicGeometry.IsRegular I.blowup → T.IsRegularNormalCrossings →
    Smooth (I.blowupToBase ≫ (C.Xbar_alg ↘ Spec (.of ℂ))) ∧
    ∀ (P : DiskProjectiveTarget) (e : P.V ≅ I.blowup)
      (hπ : (e.hom ≫ I.blowupToBase).IsOver (Spec (.of ℂ))),
      letI := hπ
      let π := fun y : P.complexPoints => C.kappa ((P.kappa.symm y).map (e.hom ≫ I.blowupToBase))
      ∃ (n : ℕ) (F : Fin n → Set P.complexPoints),
        (⋃ k, F k) = {y | e.hom (P.kappa.symm y).point ∈ (T.support : Set I.blowup)} ∧
        P.HasSNCComponents F ∧ IsReducedBlowupTransform π (C.divisorAnalyticPoints I) D.component F := by sorry

/-- The library boundary blow-up has a smooth projective presentation with the
reduced SNC transform as boundary. Preservation of the open variety is supplied
by `TauCeti.Compactification.blowupAtBoundaryJ_blowupToBase` and
`TauCeti.Compactification.opensRange_blowupAtBoundaryJ`. -/
theorem QPCompactification.exists_snc_boundary_blowup_step (C : QPCompactification S)
    (D : C.SNCBoundary) (I : C.Xbar_alg.IdealSheafData)
    (hI : C.IsSNCBlowupCenter D I) (hs : C.toCompactification.IsBoundarySupported I) :
    ∃ (hfg : ∀ U : C.Xbar_alg.affineOpens, (I.ideal U).FG)
      (C' : QPCompactification S) (D' : C'.SNCBoundary)
      (e : C'.toCompactification ≅ C.toCompactification.blowupAtBoundary I hs hfg),
      let ν := e.hom ≫ C.toCompactification.blowupAtBoundaryToSelf I hs hfg
      let μ := ν.hom.h
      ∃ hμ : C'.IsBoundaryBlowup C μ,
        letI := hμ.isOver
        IsReducedBlowupTransform (C'.boundaryBlowupAnalyticMap C μ)
          (C.divisorAnalyticPoints I) D.component D'.component := by sorry

/-- A step with a specified compatible center on the old SNC compactification. -/
def QPCompactification.IsSNCBoundaryBlowupStep (C' C : QPCompactification S)
    (μ : C'.Xbar_alg ⟶ C.Xbar_alg) : Prop :=
  ∃ (D : C.SNCBoundary) (I : C.Xbar_alg.IdealSheafData)
    (_ : C.IsSNCBlowupCenter D I) (hs : C.toCompactification.IsBoundarySupported I)
    (hfg : ∀ U : C.Xbar_alg.affineOpens, (I.ideal U).FG)
    (e : C'.toCompactification ≅ C.toCompactification.blowupAtBoundary I hs hfg),
    μ = (e.hom ≫ C.toCompactification.blowupAtBoundaryToSelf I hs hfg).hom.h

/-- Any finite composite of the admissible steps remains over the original open
variety and has smooth SNC source. Projectivity of blow-up towers is supplied by
`AlgebraicGeometry.IsBlowupTower.isProjective_over`. -/
theorem QPCompactification.isBoundaryBlowup_of_snc_steps (C' C : QPCompactification S)
    (μ : C'.Xbar_alg ⟶ C.Xbar_alg) (hC : C.IsSNCBoundary)
    (hμ : BoundaryBlowupComposite (A := QPCompactification.Xbar_alg)
      QPCompactification.IsSNCBoundaryBlowupStep C' C μ) :
    C'.IsSmooth ∧ C'.IsSNCBoundary ∧ C'.IsBoundaryBlowup C μ := by sorry