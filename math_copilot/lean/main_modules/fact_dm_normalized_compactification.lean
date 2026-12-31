-- fact_dm_normalized_compactification: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_dm_normalized_compactification_237359d2) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory Limits Opposite WeilPetersson TauCeti Manifold UniformSpace
open TauCeti.AlgebraicGeometry (SchemePresheaf IsNormalScheme)
open PaperLib.AlgebraicGeometry.Stack PaperLib.CategoryTheory.Pseudofunctor
open PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
open scoped Manifold ContDiff

/-- The full mapping class group quotient, without imposing a manifold atlas at its orbifold points. -/
abbrev teichmullerCoarseQuotient (g : ℕ) :=
  teichmullerSubgroupQuotient (⊤ : Subgroup (MappingClassGroup g))

/-- The analytic topology on augmented moduli is the orbit quotient topology from the
Weil–Petersson completion. -/
@[instance_reducible] noncomputable def augmentedModuliAction (g : ℕ) [Fact (2 ≤ g)] :
    MulAction (MappingClassGroup g) (Completion (TeichmullerSpace g)) :=
  MulAction.compHom _ (mcgCompletionAction g)

noncomputable abbrev augmentedModuliQuotient (g : ℕ) [Fact (2 ≤ g)] :=
  letI := augmentedModuliAction g
  MulAction.orbitRel.Quotient (MappingClassGroup g) (Completion (TeichmullerSpace g))

noncomputable def augmentedModuliProjection (g : ℕ) [Fact (2 ≤ g)] :
    TeichmullerSpace g → augmentedModuliQuotient g :=
  letI := augmentedModuliAction g
  fun x => Quotient.mk _ (Completion.coe' x)

/-- Holomorphic scalar functions in an analytic chart-free presentation: evaluations
of sections of its analytic structure sheaf, transported to the specified point space. -/
def IsModuliAnalyticFunction {P : Type} [TopologicalSpace P] (A : ComplexAnalyticSpace)
    (e : A.carrier ≃ₜ P) (U : TopologicalSpace.Opens P) (f : U → ℂ) : Prop :=
  let V : TopologicalSpace.Opens A.carrier := ⟨e ⁻¹' (U : Set P), U.isOpen.preimage e.continuous⟩
  ∃ s : A.presheaf.obj (op V), ∀ z : V,
    A.evalAt V z.val z.property s = f ⟨e z.val, z.property⟩

/-- The holomorphic-function test on the inverse image of an open set in Teichmüller space. -/
def ModuliPullbackHolomorphic {g : ℕ} (hg : 2 ≤ g) {P : Type}
    [TopologicalSpace P] (p : TeichmullerSpace g → P)
    (U : TopologicalSpace.Opens P) (f : U → ℂ) : Prop :=
  letI := teichmullerChartedSpace g hg
  letI := Classical.propDecidable
  MDifferentiableOn (modelWithCornersSelf ℂ (TeichmullerComplexModel g))
    (modelWithCornersSelf ℂ ℂ) (fun x => if h : p x ∈ U then f ⟨p x, h⟩ else 0)
    (p ⁻¹' (U : Set P))

/-- Analytification of the underlying unpointed stable curve. -/
noncomputable def stableModuliCurveAnalytification {g : ℕ}
    (C : StablePointedFamily g 0 (Spec (.of ℂ))) : ComplexAnalyticSpace :=
  letI : C.obj.total.Over (Spec (.of ℂ)) := ⟨C.obj.toBase⟩
  letI : LocallyOfFiniteType (C.obj.total ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType C.obj.toBase)
  analytifyScheme C.obj.total

/-- The stable coarse moduli space is the complex base change of the coarse space of
`stableCurvesStack g 0`. The classifying transformation uses the pullback functor of
that stack, and its naturality expresses compatibility with base change on all bases. -/
structure DeligneMumfordCompactification (g : ℕ) where
  smoothModel : ComplexAlgebraicModel (teichmullerCoarseQuotient g)
  smoothPoints : teichmullerCoarseQuotient g ≃ₜ smoothModel.scheme.Analytification ℂ
  smoothPoints_eq : smoothPoints.toEquiv = smoothModel.iota
  stableScheme : Scheme.{0}
  [overComplex : stableScheme.Over (Spec (.of ℂ))]
  [integral : IsIntegral stableScheme]
  [normal : IsNormalScheme stableScheme]
  [projective : stableScheme.IsProjectiveOver ℂ]
  [finiteType : LocallyOfFiniteType (stableScheme ↘ Spec (.of ℂ))]
  inclusion : smoothModel.scheme ⟶ stableScheme
  [inclusionOver : inclusion.IsOver (Spec (.of ℂ))]
  [inclusionOpen : IsOpenImmersion inclusion]
  inclusionDense : DenseRange inclusion.base
  coarseSpace : SchemePresheaf.{0}
  classifying : isoClassPresheaf (stableCurvesStack.{0} g 0) ⟶ coarseSpace ⋙ uliftFunctor.{1, 0}
  isCoarse : IsCoarseModuliAlgSpace (stableCurvesStack.{0} g 0) classifying
  complexBaseChange : yoneda.obj stableScheme ≅ Limits.prod coarseSpace (yoneda.obj (Spec (.of ℂ)))
  complexProjection : complexBaseChange.hom ≫ Limits.prod.snd =
    yoneda.map (stableScheme ↘ Spec (.of ℂ))
  boundary_spec (C : StablePointedFamily g 0 (Spec (.of ℂ)))
      (x : stableScheme.Analytification ℂ)
      (hx : (complexBaseChange.hom ≫ Limits.prod.fst).app (op (Spec (.of ℂ))) x.val =
        (classifying.app (op (Spec (.of ℂ))) (IsoClass.mk (Core.mk C))).down) :
    x ∉ Set.range inclusion.analytificationMap ↔
      ∃ z : C.obj.total, z ∉ C.obj.toBase.smoothLocus
  augmentedComparison (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    stableScheme.Analytification ℂ ≃ₜ augmentedModuliQuotient g
  augmentedComparison_smooth (hg : 2 ≤ g) (x : TeichmullerSpace g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    augmentedComparison hg (inclusion.analytificationMap (smoothPoints (Quotient.mk _ x))) =
      augmentedModuliProjection g x
  smooth_quotient_holomorphic (hg : 2 ≤ g)
      (U : TopologicalSpace.Opens (smoothModel.scheme.Analytification ℂ)) (f : U → ℂ) :
    IsModuliAnalyticFunction (analytifyScheme smoothModel.scheme)
      (isAnalyticSpaceAnalytification_analytifyScheme smoothModel.scheme).topHomeomorph.val U f ↔
    ModuliPullbackHolomorphic hg (fun x => smoothPoints (Quotient.mk _ x)) U f
  /-- The normal analytic structure on augmented moduli can be specified by its
  continuous scalar functions that are holomorphic on the open stratum. -/
  augmented_quotient_holomorphic (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    ∀ (U : TopologicalSpace.Opens (augmentedModuliQuotient g)) (f : U → ℂ),
      IsModuliAnalyticFunction (analytifyScheme stableScheme)
        ((isAnalyticSpaceAnalytification_analytifyScheme stableScheme).topHomeomorph.val.trans
          (augmentedComparison hg)) U f ↔
      Continuous f ∧ ModuliPullbackHolomorphic hg (augmentedModuliProjection g) U f
  /-- An analytic representative of the unmarked nodal curve class at an augmented point. -/
  augmentedCurve (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    augmentedModuliQuotient g → ComplexAnalyticSpace
  augmentedComparison_curve (hg : 2 ≤ g) (C : StablePointedFamily g 0 (Spec (.of ℂ)))
      (x : stableScheme.Analytification ℂ) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    ∀ z : augmentedModuliQuotient g,
      ((complexBaseChange.hom ≫ Limits.prod.fst).app (op (Spec (.of ℂ))) x.val =
          (classifying.app (op (Spec (.of ℂ))) (IsoClass.mk (Core.mk C))).down →
        (augmentedComparison hg x = z ↔
          Nonempty (stableModuliCurveAnalytification C ≅ augmentedCurve hg z)))
  augmentedCurve_smooth (hg : 2 ≤ g) (S : MarkedClosedSurface g)
      (c : PaperLib.Complex.ComplexSurfaceAtlas (TeichmullerReferenceSurface g hg))
      (hc : IsTeichmullerUniformization hg S
        (Quotient.mk (PaperLib.Complex.teichmullerSetoid _) c)) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := c.toChartedSpace
    letI := c.isManifold
    letI : IsManifold (modelWithCornersSelf ℂ ℂ) 1 (TeichmullerReferenceSurface g hg) :=
      IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
    Nonempty (ComplexAnalyticSpace.ofManifold ℂ (TeichmullerReferenceSurface g hg) ≅
      augmentedCurve hg (augmentedModuliProjection g (mkTeichmuller S)))

attribute [instance] DeligneMumfordCompactification.overComplex
  DeligneMumfordCompactification.integral DeligneMumfordCompactification.normal
  DeligneMumfordCompactification.projective DeligneMumfordCompactification.finiteType
  DeligneMumfordCompactification.inclusionOver DeligneMumfordCompactification.inclusionOpen

/-- The normalization of `Y` in the function field of a dominant integral cover, with
its structural morphism to `Y`. -/
noncomputable abbrev moduliNormalizationMap {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :=
  (Spec.map f.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y)).fromNormalization

/-- The coarse space of stable genus-`g` curves is an integral normal projective
compactification of the smooth coarse moduli space. -/
theorem exists_deligneMumford_compactification (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (DeligneMumfordCompactification g) := by
  sorry

/-- SGA 1: analytic finiteness of a separated morphism of finite type over ℂ
implies algebraic finiteness. The map of complex points uses the analytic topology. -/
theorem isFinite_of_analytificationMap {X Y : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (hp : IsProperMap (f.analytificationMap (K := ℂ)))
    (hf : ∀ y : Y.Analytification ℂ,
      (f.analytificationMap (K := ℂ) ⁻¹' {y}).Finite) : IsFinite f := by
  sorry