-- fact_resolution_surfaces: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_resolution_surfaces_aceb20b9) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
open scoped Manifold ContDiff BigOperators

/-- Componentwise SNC coordinates, as for `QPCompactification.SNCBoundaryChart`,
    but for a divisor that need not be the boundary of a specified open subvariety. -/
structure SurfaceSNCChart (Y : ComplexAnalyticSpace) {n : ℕ}
    (D : Fin n → Set Y.carrier) (x : Y.carrier) where
  source : Opens Y.carrier
  target : Opens (Fin 2 → ℂ)
  chart : Y.restrictOpen source ≅
    (ComplexAnalyticSpace.ofManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).restrictOpen target
  center : (Y.restrictOpen source).carrier
  center_eq : (Y.ofRestrictOpen source).toLRSHom.base center = x
  center_zero : (chart.hom ≫ (ComplexAnalyticSpace.ofManifold
    (Fin 2 → ℂ) (Fin 2 → ℂ)).ofRestrictOpen target).toLRSHom.base center = (0 : Fin 2 → ℂ)
  coordinate : {j : Fin n // x ∈ D j} ↪ Fin 2
  component_eq : ∀ (j : {j : Fin n // x ∈ D j}) (y : (Y.restrictOpen source).carrier),
    (Y.ofRestrictOpen source).toLRSHom.base y ∈ D j.1 ↔
      (chart.hom ≫ (ComplexAnalyticSpace.ofManifold (Fin 2 → ℂ)
        (Fin 2 → ℂ)).ofRestrictOpen target).toLRSHom.base y (coordinate j) = 0
  absent : ∀ j : Fin n, x ∉ D j → Disjoint (D j) (source : Set Y.carrier)

/-- The underlying Zariski-closed set of a reduced closed subvariety. -/
def ClosedSubvariety.schemePoints {S : Scheme.{0}} [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [QuasiCompact (S ↘ Spec (.of ℂ))]
    (A : ClosedSubvariety S) : Set S := Set.range A.ι.base

/-- The closure of the inverse image of the curve over the isomorphism locus of the modification. -/
def surfaceCurveTransform {S T : Scheme.{0}} [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [QuasiCompact (S ↘ Spec (.of ℂ))]
    (μ : T ⟶ S) (C : ClosedSubvariety S) : Set T :=
  closure (μ.base ⁻¹' (C.schemePoints ∩ (μ.maxIsoOpen : Set S)))

/-- The reduced structure on the strict transform of a curve. -/
noncomputable def surfaceCurveTransformReduced {S T : Scheme.{0}}
    [S.Over (Spec (.of ℂ))] [LocallyOfFiniteType (S ↘ Spec (.of ℂ))]
    [QuasiCompact (S ↘ Spec (.of ℂ))] [T.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (T ↘ Spec (.of ℂ))] [QuasiCompact (T ↘ Spec (.of ℂ))]
    (μ : T ⟶ S) (C : ClosedSubvariety S) : ClosedSubvariety T :=
  ClosedSubvariety.ofClosedSupport ⟨surfaceCurveTransform μ C, isClosed_closure⟩

/-- The ideal family indexed with the boundary first, for simultaneous log resolution. -/
def surfaceResolutionIdeals {S : Scheme.{0}} [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [QuasiCompact (S ↘ Spec (.of ℂ))]
    (B : ClosedSubvariety S) {m : ℕ} (C : Fin m → ClosedSubvariety S) :
    Fin (m + 1) → S.IdealSheafData :=
  Fin.cons (α := fun _ ↦ S.IdealSheafData) B.ι.ker (fun i ↦ (C i).ι.ker)

/-- Pure surface dimension over `ℂ`: the local ring at every complex point has
Krull dimension two. The global Krull dimension alone would allow components of
smaller dimension, at which surface coordinates do not exist. -/
def IsPureComplexSurface (T : Scheme.{0}) [T.Over (Spec (.of ℂ))] : Prop :=
  ∀ p : QPComplexPoint T, ringKrullDim (T.presheaf.stalk p.point) = 2

/-- The strict transforms in the simultaneous log-resolution data of
`AlgebraicGeometry.exists_simultaneous_logResolution_fin_of_charZero` are reduced
components both of the resolved divisor (which includes the entire exceptional
locus) and of the reduced total inverse image. At intersections with the reduced
inverse image of `B`, the two curves are distinct axes in centered surface coordinates.
Smoothness of the reduced components is supplied separately by
`AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.smooth_irreducibleComponent`. -/
theorem exists_projective_surface_resolution_snc (S : Scheme.{0})
    [S.Over (Spec (.of ℂ))] [IsReduced S] [IsProjective (S ↘ Spec (.of ℂ))]
    (hd : IsPureComplexSurface S) (B : ClosedSubvariety S) (hB : B.HasDimension 1)
    {m : ℕ} (C : Fin m → ClosedSubvariety S)
    (hC : ∀ i, (C i).IsIrreducible ∧ (C i).HasDimension 1 ∧
      (¬ ∃ Z ∈ irreducibleComponents B.Z, (C i).schemePoints = B.ι.base '' Z) ∧
      ((C i).schemePoints ∩ S.regularLocus).Nonempty)
    (hDense : ∀ j, Dense ((surfaceResolutionIdeals B C j).support.compl : Set S))
    {T : Scheme.{0}} [T.Over (Spec (.of ℂ))] [IsProjective (T ↘ Spec (.of ℂ))]
    (μ : T ⟶ S) [μ.IsOver (Spec (.of ℂ))]
    (hμProj : IsProjective μ) (hμLog : IsLogResolution ℂ (∏ j, surfaceResolutionIdeals B C j) μ)
    (k : ℕ) (hTower : IsBlowupTower k μ)
    (E : T.IdealSheafData) (hE : E.IsNormalCrossings ℂ)
    (hEsupp : (E.support : Set T) = μ.exceptionalLocus)
    (hTotal : ((∏ j, (surfaceResolutionIdeals B C j).comap μ) * E).radical.IsNormalCrossings ℂ)
    (hIndividual : ∀ j, ((surfaceResolutionIdeals B C j).comap μ).IsEffectiveCartier ∧
      ((surfaceResolutionIdeals B C j).comap μ).radical.IsNormalCrossings ℂ)
    (hDenseIso : Dense (μ.maxIsoOpen : Set S))
    (hDenseCurve : ∀ i, closure ((C i).schemePoints ∩ (μ.maxIsoOpen : Set S)) =
      (C i).schemePoints) :
    let G := (∏ j, (surfaceResolutionIdeals B C j).comap μ).radical
    let F := ((∏ j, (surfaceResolutionIdeals B C j).comap μ) * E).radical
    ∀ i,
      let D := surfaceCurveTransformReduced μ (C i)
      (∃ Z ∈ irreducibleComponents F.subscheme, D.schemePoints = F.subschemeι.base '' Z) ∧
      (∃ Z ∈ irreducibleComponents G.subscheme, D.schemePoints = G.subschemeι.base '' Z) ∧
      let Y := analytifyScheme T
      let e := (isAnalyticSpaceAnalytification_analytifyScheme T).topHomeomorph.val
      let A : Fin 2 → Set Y.carrier := ![e ⁻¹' D.complexPoints,
        e ⁻¹' (ClosedSubvariety.ofClosedSupport (B.ι.ker.comap μ).support).complexPoints]
      ∀ x ∈ A 0 ∩ A 1, Nonempty (SurfaceSNCChart Y A x) := by
  sorry

/-- Algebraic-to-analytic bridge for a reduced normal-crossings divisor on a smooth
projective complex surface. The centered holomorphic coordinates come from regular
parameters by the holomorphic inverse function theorem. The componentwise equations
make each component a smooth complex curve and give the product equation for the union. -/
theorem surface_normalCrossings_analyticSNC (T : Scheme.{0})
    [T.Over (Spec (.of ℂ))] [IsProjective (T ↘ Spec (.of ℂ))]
    (hSmooth : Smooth (T ↘ Spec (.of ℂ))) (hd : IsPureComplexSurface T)
    (D : T.IdealSheafData) (hReduced : D.radical = D) (hD : D.IsNormalCrossings ℂ) :
    let Y := analytifyScheme T
    let e := (isAnalyticSpaceAnalytification_analytifyScheme T).topHomeomorph.val
    ∃ (n : ℕ) (a : Fin n ≃ {Z : Set D.subscheme // Z ∈ irreducibleComponents D.subscheme}),
      let A : Fin n → Set Y.carrier := fun j ↦ e ⁻¹'
        (ClosedSubvariety.ofClosedSupport ⟨D.subschemeι.base '' (a j).val,
          D.subschemeι.isClosedEmbedding.isClosedMap _
            (isClosed_of_mem_irreducibleComponents _ (a j).property)⟩).complexPoints
      (⋃ j, A j) = e ⁻¹' (ClosedSubvariety.ofClosedSupport D.support).complexPoints ∧
      ∀ x ∈ ⋃ j, A j, Nonempty (SurfaceSNCChart Y A x) := by
  sorry