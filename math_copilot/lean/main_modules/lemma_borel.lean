-- lemma_borel: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_borel_d5bdcf9c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti Manifold Topology
open scoped Manifold ContDiff

open AlgebraicGeometry CategoryTheory in
/-- A morphism of complex schemes locally of finite type is locally quasi-finite as soon as
every complex point has finitely many complex points above it. -/
theorem borelAux_locallyQuasiFinite {X Y : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [hover : Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (hf : ∀ y : QPComplexPoint Y, {x : QPComplexPoint X | x.map f = y}.Finite) :
    LocallyQuasiFinite f := by
  have hcomp : f ≫ (Y ↘ Spec (.of ℂ)) = X ↘ Spec (.of ℂ) :=
    (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp hover
  have hft : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of ℂ))) := by rw [hcomp]; infer_instance
    exact locallyOfFiniteType_of_comp f (Y ↘ Spec (.of ℂ))
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  -- complex points are the closed points
  let eX := pointEquivClosedPoint (X ↘ Spec (.of ℂ))
  let eY := pointEquivClosedPoint (Y ↘ Spec (.of ℂ))
  have hmap : ∀ q : QPComplexPoint X, (eY (q.map f)).val = f (eX q).val := fun q ↦
    Scheme.Hom.comp_apply q.val f _
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  -- the complement of the quasi-finite locus contains a closed point
  have hZ : ((f.quasiFiniteLocus : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact hne (TopologicalSpace.Opens.ext (by simpa using h))
  obtain ⟨x, hxZ, hx⟩ := nonempty_inter_closedPoints hZ
    f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  apply hxZ
  change f.QuasiFiniteAt x
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  -- the fibre through a closed point has only finitely many closed points
  let p : QPComplexPoint X := eX.symm ⟨x, hx⟩
  have hp : (eX p).val = x := congrArg Subtype.val (eX.apply_symm_apply ⟨x, hx⟩)
  have hfx : IsClosed {f x} := by
    have h := (eY (p.map f)).property
    rwa [hmap, hp] at h
  have hclosedι : Topology.IsClosedEmbedding (f.fiberι (f x)) :=
    ⟨(f.fiberι (f x)).isEmbedding, by
      rw [Scheme.Hom.range_fiberι]
      exact hfx.preimage f.continuous⟩
  have hfin : (closedPoints (f.fiber (f x))).Finite := by
    refine (((hf (p.map f)).image fun q ↦ (eX q).val).preimage
      hclosedι.injective.injOn).subset fun c hc ↦ ?_
    have hcX : f.fiberι (f x) c ∈ closedPoints X := by
      rw [← hclosedι.preimage_closedPoints] at hc
      exact hc
    have hq : (eX (eX.symm ⟨_, hcX⟩)).val = f.fiberι (f x) c :=
      congrArg Subtype.val (eX.apply_symm_apply ⟨_, hcX⟩)
    refine ⟨eX.symm ⟨_, hcX⟩, eY.injective (Subtype.ext ?_), hq⟩
    rw [hmap, hmap, hq, hp]
    have : f.fiberι (f x) c ∈ f ⁻¹' {f x} := by
      rw [← Scheme.Hom.range_fiberι]
      exact ⟨c, rfl⟩
    exact this
  have hdisc : DiscreteTopology (f.fiber (f x)) := JacobsonSpace.discreteTopology hfin
  exact isOpen_discrete _

/-- An algebraic map whose scheme lift has finite complex fibres is quasi-finite. -/
theorem borelAux_isQuasiFiniteMap {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (ha : IsAlgebraicMap A B f)
    (hf : ∀ y : Y, (ha.schemeLift.complexFiber y).Finite) : IsQuasiFiniteMap A B f := by
  refine ⟨ha, borelAux_locallyQuasiFinite ha.schemeLift.hom fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := B.iota.surjective y
  exact hf z

/-- Finite maps are quasi-finite. -/
theorem borelAux_isQuasiFiniteMap_of_isFiniteMap {X Y : Type} {A : ComplexAlgebraicModel X}
    {B : ComplexAlgebraicModel Y} {f : X → Y} (h : IsFiniteMap A B f) :
    IsQuasiFiniteMap A B f := by
  obtain ⟨ha, hfin⟩ := h
  exact ⟨ha, inferInstance⟩

/-- The projection between intermediate moduli covers is surjective. -/
theorem borelAux_orbitProjection_surjective {g : ℕ} (K H : Subgroup (MappingClassGroup g))
    (hKH : K ≤ H) : Function.Surjective (teichmullerSubgroupOrbitProjection K H hKH) := by
  rintro ⟨x⟩
  exact ⟨Quotient.mk _ x, rfl⟩

/-- The Fricke quotient topology on the moduli cover. -/
abbrev moduliCoverTopology {g : ℕ} (H : Subgroup (MappingClassGroup g)) :
    TopologicalSpace (teichmullerSubgroupQuotient H) :=
  @instTopologicalSpaceQuotient (TeichmullerSpace g) (MulAction.orbitRel H (TeichmullerSpace g))
    (instTopologicalSpaceTeichmullerSpace g)

/-- The H-entry of the compatible family, retaining the instances in that family's type. -/
noncomputable abbrev moduliQuasiProjectiveStructure {g : ℕ} [hg : Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [hi : H.FiniteIndex] [ht : IsMulTorsionFree H] :=
  let Q := (exists_compatible_moduliQuasiProjectiveStructures g hg.out).choose
  @Q H hi ht

/-- The normed additive structure used by the compatible family of moduli covers. -/
noncomputable abbrev moduliCoverModelNormedAddCommGroup (g : ℕ) :
    NormedAddCommGroup (TeichmullerComplexModel g) :=
  @PiLp.normedAddCommGroup 2 (Fin (3 * g - 3)) (fun _ => ℂ)
    fact_one_le_two_ennreal (Fin.fintype _) (fun _ => Complex.instNormedAddCommGroup)

/-- The complex normed space structure used by the compatible family of moduli covers. -/
noncomputable abbrev moduliCoverModelNormedSpace (g : ℕ) :
    NormedSpace ℂ (TeichmullerComplexModel g) :=
  @PiLp.normedSpace 2 ℂ (Fin (3 * g - 3)) (fun _ => ℂ)
    fact_one_le_two_ennreal (Fin.fintype _) Complex.instNormedField
    (fun _ => (instCommCStarAlgebraComplex.toNormedCommRing).toSeminormedCommRing.toNonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.toSeminormedAddCommGroup)
    (fun _ => instCommCStarAlgebraComplex.toNonUnitalCommCStarAlgebra.toNonUnitalCStarAlgebra.toNormedSpace)

/-- The level-three moduli cover is Borel hyperbolic, through its quasi-finite Torelli map
to the Siegel modular variety with level-three structure. -/
theorem borelAux_levelThree {g : ℕ} [hg : Fact (2 ≤ g)]
    [hi : (level3Subgroup g).FiniteIndex] [ht : IsMulTorsionFree (level3Subgroup g)] :
    @IsBorelHyperbolic (TeichmullerComplexModel g) (teichmullerSubgroupQuotient (level3Subgroup g))
      (moduliCoverModelNormedAddCommGroup g) (moduliCoverModelNormedSpace g) _
      (moduliCoverTopology (level3Subgroup g))
      (@teichmullerSubgroupChartedSpace g hg (level3Subgroup g) ht)
      (@teichmullerSubgroupIsManifold g hg (level3Subgroup g) ht)
      (@teichmullerSubgroupConnectedSpace g hg (level3Subgroup g))
      (@moduliQuasiProjectiveStructure g hg (level3Subgroup g) hi ht) := by
  let := @teichmullerSubgroupChartedSpace g hg
  have := @teichmullerSubgroupIsManifold g hg
  have := @teichmullerSubgroupConnectedSpace g hg
  have hqf : IsQuasiFiniteMap
      (.ofQuasiProjective (moduliQuasiProjectiveStructure (level3Subgroup g)))
      (.ofQuasiProjective (siegelLevelThreeQuasiProjective g))
      (levelThreeTorelli g hg.out).val :=
    borelAux_isQuasiFiniteMap (levelThreeTorelli g hg.out).property.1
      fun y ↦ (levelThreeTorelli_fiber_ncard_le_two g hg.out y).1
  exact @IsBorelHyperbolic.of_quasiFiniteMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hqf
    (@siegelLevelThree_isBorelHyperbolic g)

/-- The moduli cover is Borel hyperbolic: holomorphic maps from smooth quasiprojective
varieties to this cover are algebraic. -/
theorem moduliCover_isBorelHyperbolic {g : ℕ} [hg : Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [hi : H.FiniteIndex] [ht : IsMulTorsionFree H] :
    @IsBorelHyperbolic (TeichmullerComplexModel g) (teichmullerSubgroupQuotient H)
      (moduliCoverModelNormedAddCommGroup g) (moduliCoverModelNormedSpace g) _
      (moduliCoverTopology H) (@teichmullerSubgroupChartedSpace g hg H ht)
      (@teichmullerSubgroupIsManifold g hg H ht) (@teichmullerSubgroupConnectedSpace g hg H)
      (@moduliQuasiProjectiveStructure g hg H hi ht) := by
  let := @teichmullerSubgroupChartedSpace g hg
  have := @teichmullerSubgroupIsManifold g hg
  have := @teichmullerSubgroupConnectedSpace g hg
  have h3i := (levelThreeTorelliSubgroupProperties g).1
  have h3t := (levelThreeTorelliSubgroupProperties g).2
  -- the common cover `Γ'' = Γ' ∩ Γ(3)`
  have hKt : IsMulTorsionFree (H ⊓ level3Subgroup g : Subgroup (MappingClassGroup g)) :=
    Function.Injective.isMulTorsionFree
      (Subgroup.inclusion (inf_le_left : H ⊓ level3Subgroup g ≤ H))
      (Subgroup.inclusion_injective _)
  have spec := (exists_compatible_moduliQuasiProjectiveStructures g hg.out).choose_spec
  have h3 := spec (level3Subgroup g) (H ⊓ level3Subgroup g) inf_le_right
  have hH := spec H (H ⊓ level3Subgroup g) inf_le_left
  have hqf : IsQuasiFiniteMap
      (.ofQuasiProjective (moduliQuasiProjectiveStructure (H ⊓ level3Subgroup g)))
      (.ofQuasiProjective (moduliQuasiProjectiveStructure (level3Subgroup g)))
      (teichmullerSubgroupOrbitProjection (H ⊓ level3Subgroup g) (level3Subgroup g)
        inf_le_right) :=
    borelAux_isQuasiFiniteMap_of_isFiniteMap h3.2.1
  have hK : IsBorelHyperbolic (moduliQuasiProjectiveStructure (H ⊓ level3Subgroup g)) :=
    @IsBorelHyperbolic.of_quasiFiniteMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hqf
      (@borelAux_levelThree g hg h3i h3t)
  exact @IsBorelHyperbolic.of_surjective_finite_etale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (moduliQuasiProjectiveStructure (H ⊓ level3Subgroup g)) (moduliQuasiProjectiveStructure H)
    (teichmullerSubgroupOrbitProjection (H ⊓ level3Subgroup g) H inf_le_left)
    (borelAux_orbitProjection_surjective _ _ inf_le_left) hH.2.1 hH.2.2 @hK

/-- In the holomorphic case, including after reduction by conjugation, the standing map
is algebraic for the given source structure and the compatible target structure. -/
theorem hrPluriharmonicDescent_isAlgebraicMap {g : ℕ} [hg : Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [ht : IsMulTorsionFree H] [hi : H.FiniteIndex]
    {E X : Type} [nE : NormedAddCommGroup E] [sE : NormedSpace ℂ E] [dE : FiniteDimensional ℂ E]
    [tX : TopologicalSpace X] [cX : ChartedSpace E X] [mX : IsManifold 𝓘(ℂ, E) ⊤ X]
    [aX : MulAction H X] [pX : ProperlyDiscontinuousSMul H X] [csX : ContinuousConstSMul H X]
    [fX : IsCancelSMul H X] [hX : T2Space X] [lX : LocallyCompactSpace X]
    [scX : SimplyConnectedSpace X] [sX : ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X) :
    letI := moduliCoverTopology H
    letI := @teichmullerSubgroupChartedSpace g hg H ht
    letI := moduliCoverModelNormedAddCommGroup g
    letI := moduliCoverModelNormedSpace g
    let u : GrowthQuotient H X → teichmullerSubgroupQuotient H :=
      (@hrPluriharmonicDescent g hg H ht E X nE sE dE tX cX mX aX pX csX fX hX lX scX sX hi S x).map.toFun
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TeichmullerComplexModel g) u →
    IsAlgebraicMap (ComplexAlgebraicModel.ofQuasiProjective S)
      (@ComplexAlgebraicModel.ofQuasiProjective (TeichmullerComplexModel g) (teichmullerSubgroupQuotient H)
        (moduliCoverModelNormedAddCommGroup g) (moduliCoverModelNormedSpace g) _
        (moduliCoverTopology H) (@teichmullerSubgroupChartedSpace g hg H ht)
        (@teichmullerSubgroupIsManifold g hg H ht) (@teichmullerSubgroupConnectedSpace g hg H)
        (@moduliQuasiProjectiveStructure g hg H hi ht)) u := by
  intro u hu
  exact moduliCover_isBorelHyperbolic H S u hu