import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.RingTheory.Coherent.Basic
import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.RingTheory.Nagata
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_algebraic_morphism_7905f9fc
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_morphism_finite_40e5ef24
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_proper_discontinuous_10fb6c2d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_level3_subgroup_ab0ba66a
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_biholomorphic_047197dd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_855e7ba4a5_f1a713a4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_morphism_etale_edb8ccae
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_siegel_level3_737d4a00
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_moduli_cover_qp_54ef8eb4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nremark_d6dc6eb3c7_884883a3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_hol_2d24244e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_borel_hyperbolic_f010b084
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_morphism_quasi_finite_0222e883
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_torelli_level3_52013fbe
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_borel_extension_27c5158a
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_jk_quasi_finite_a43b2799
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_jk_finite_etale_bb31f052
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_riemann_existence_439a6369
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_torelli_quasi_finite_7df57b30
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_borel_d5bdcf9c : String := "f9f1c147eef74fec8a4e76530836b7d0"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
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
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_borel_d5bdcf9c"
  let nodes := parse "AwmState"
  let stamps := parse "AwmBuild"
  -- The module's own constants, and the index of the module that holds them: imported, the
  -- module's; at the end of its own source (`inline`), none, as Lean has for whatever the
  -- file being elaborated declares.
  let _ := modName
  let ownIdx : Option ModuleIdx := Option.none
  let ownNames : Array Name := env.constants.map₂.toList.toArray.map (·.1)
  let moduleNames := env.header.moduleNames
  -- Everything a constant refers to, a theorem's proof included: the compiled module holds it.
  let refsOf : ConstantInfo → Array Name := fun ci =>
    let base := ci.type.getUsedConstants
    let more : Array Name :=
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else if let .thmInfo tv := ci then tv.value.getUsedConstants
      else if let .inductInfo iv := ci then iv.ctors.toArray ++ iv.all.toArray
      else if let .ctorInfo cv := ci then #[cv.induct]
      else if let .recInfo rv := ci then rv.all.toArray
        ++ (rv.rules.toArray.map (fun r => r.rhs.getUsedConstants.push r.ctor)).flatten
      else #[]
    base ++ more
  -- A theorem Lean made up for another declaration (an equation lemma, a matcher's, a
  -- `simp` auxiliary, a proof it abstracted out of a definition) is no declaration of the
  -- text: it is written wherever it is first needed, so which module holds it depends on
  -- what that module imports, and Lean lets several modules hold the same one (only while
  -- they state the same: one kept from a declaration's earlier body is refused beside the
  -- new one, see below and `STALE_AXIOMS_QUERY`). It has no
  -- place in the source and its name extends the declaration's; it stands for that
  -- declaration here.
  let baseOf : Name → Option Name := fun c => Id.run do
    for start in [c, privateToUserName c] do
      let mut p := start.getPrefix
      for _ in [0:64] do
        if p.isAnonymous then break
        if env.contains p then return Option.some p
        p := p.getPrefix
    return Option.none
  let isAux : Name → CommandElabM Bool := fun c => do
    if !((env.find? c).any (fun ci => ci matches .thmInfo _)) then return false
    if (← findDeclarationRanges? c).isSome then return false
    return (baseOf c).isSome
  -- An interface twin (`name.mcInterface`) is how `name` was read off its signature: a proof
  -- Lean abstracted out of that signature is written under the twin, and `name`'s type cites
  -- it, so a proof restating that type refers to it (2026-11-29, project 28). It is `name`'s.
  let written : Name → CommandElabM Name := fun c => do
    let mut r := c
    for _ in [0:8] do
      if let .str p "mcInterface" := r then
        r := p
        continue
      if !(← isAux r) then break
      r := (baseOf r).getD r
    return r
  let mut decls : Array (Name × ConstantInfo) := #[]
  -- Of `decls`, those Lean made up for a declaration and wrote no source for (a `match`'s
  -- auxiliary definition, a recursor): their names depend on what the environment already
  -- held, so two builds of one text on different imports may name them differently
  -- (2026-12-21, project 48: `….match_1_1` on every earlier node, `….match_1_3` on the
  -- nodes the text names). Reported apart; no fingerprint covers the list.
  let mut generated : NameSet := {}
  let mut openData : NameSet := {}
  let mut ownRefs : Array (Name × Array Name) := #[]
  let mut seen : NameSet := {}
  let mut used : Array (Name × Name) := #[]
  -- Of each own constant naming `sorryAx`: the declaration it stands for, whether the `sorry`
  -- is in that declaration's own type, and whether it is synthetic (`sorryAx _ true`, Lean's
  -- mark for a term it failed to elaborate). Only words the refusal; `sorried` is the verdict.
  let mut sorryParts : Array (Name × Bool × Bool) := #[]
  for (c, ci) in ownNames.filterMap (fun c => (env.find? c).map (fun ci => (c, ci))) do
    -- the module's stamp is the build's, not the text's
    if stamps.isPrefixOf c then continue
    -- nor are the twins the interface commands elaborate to read a type off
    if (`McInterface).isPrefixOf c then continue
    if let .str _ "mcInterface" := c then continue
    let mut owner := c
    if ← isAux c then
      -- A proof Lean took out of one of this module's declarations is part of it: what the
      -- proof refers to, the declaration does (2026-11-25, project 9: a definition used an
      -- earlier node's theorem only inside such a proof, and the node was not imported).
      owner ← written c
      if owner == c then continue
    else
      decls := decls.push (c, ci)
      if (← findDeclarationRanges? c).isNone && (baseOf c).isSome then
        generated := generated.insert c
      if let .axiomInfo _ := ci then
        if !(← liftTermElabM (Meta.isProp ci.type)) then
          openData := openData.insert c
    -- One Lean made up here for a declaration of another module (an equation lemma a proof
    -- here unfolded it by) states that declaration as it was when this module was built, and
    -- whatever imports this module reads it so. So what it refers to, this module rests on,
    -- the declaration itself above all, though no term of this module names either: a
    -- definitional unfolding leaves no trace in a proof (2026-12-18, project 48:
    -- `SymSurface.kappaM.eq_1`, kept from the definition's earlier body by a close that
    -- did not move when it was redrafted, and refused beside a module built on the new
    -- one). It is no declaration of this module, so nothing else here counts it.
    if owner == c || env.getModuleIdxFor? owner == ownIdx then
      ownRefs := ownRefs.push (owner, refsOf ci)
      if (refsOf ci).contains ``sorryAx then
        let val? : Option Expr :=
          if let .defnInfo dv := ci then Option.some dv.value
          else if let .opaqueInfo ov := ci then Option.some ov.value
          else if let .thmInfo tv := ci then Option.some tv.value
          else Option.none
        sorryParts := sorryParts.push (owner, owner == c && ci.type.hasSorry,
          ci.type.hasSyntheticSorry || val?.any (·.hasSyntheticSorry))
    for r0 in refsOf ci do
      let r ← written r0
      if seen.contains r then continue
      seen := seen.insert r
      if let Option.some j := env.getModuleIdxFor? r then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          used := used.push (moduleNames[j.toNat]!, r)
  -- A made-up theorem a term refers to counts by what it states, not by its name: Lean
  -- shares one abstracted proof among every declaration of a module that needs the same
  -- fact, under the name of whichever came first, so the name says what else the module
  -- holds (2026-11-25, project 3: a definition's term named a proof of the line above it in
  -- the draft and one of a helper the close added). Every term hashed below refers only to
  -- the constants listed here.
  let mut auxKeys : Std.HashMap Name UInt64 := {}
  let mut looked : NameSet := {}
  for (_, rs) in ownRefs ++ (used.filterMap fun (_, r) => (env.find? r).map ((r, refsOf ·))) do
    for r in rs do
      if looked.contains r then continue
      looked := looked.insert r
      if ← isAux r then
        if let Option.some ci := env.find? r then
          auxKeys := auxKeys.insert r (mixHash 13 (hash ci.type))
  let binfo : BinderInfo → UInt64 := fun bi =>
    if bi matches .default then 1 else if bi matches .implicit then 2
    else if bi matches .strictImplicit then 3 else 4
  let kids : Expr → List Expr := fun e =>
    if let .app f a := e then [f, a] else if let .lam _ t b _ := e then [t, b]
    else if let .forallE _ t b _ := e then [t, b]
    else if let .letE _ t v b _ := e then [t, v, b] else if let .mdata _ b := e then [b]
    else if let .proj _ _ b := e then [b] else []
  -- A binder Lean named itself (`[Fintype n]`) has a name made from where the text stood,
  -- another one in every text: only the name as written is the declaration's.
  let bname : Name → UInt64 := fun n => hash n.eraseMacroScopes
  let node : Expr → List UInt64 → UInt64 := fun x hs =>
    let sub := hs.foldl mixHash 31
    if let .bvar i := x then mixHash 1 (hash i)
    else if let .fvar f := x then mixHash 2 (hash f.name)
    else if let .mvar m := x then mixHash 3 (hash m.name)
    else if let .sort l := x then mixHash 4 (hash l)
    else if let .const n ls := x then mixHash 5 (mixHash ((auxKeys.get? n).getD (hash n)) (hash ls))
    else if x matches .app .. then mixHash 6 sub
    else if let .lam n _ _ bi := x then mixHash 7 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .forallE n _ _ bi := x then mixHash 8 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .letE n _ _ _ nd := x then mixHash 9 (mixHash (bname n) (mixHash (hash nd) sub))
    else if let .lit l := x then mixHash 10 (hash l)
    else if x matches .mdata .. then sub
    else if let .proj s i _ := x then mixHash 12 (mixHash (hash s) (mixHash (hash i) sub))
    else sub   -- unreachable: every constructor of `Expr` is above
  let _strictBEq : BEq Expr := ⟨Expr.equal⟩
  let strict : Expr → StateM (Std.HashMap Expr UInt64) (Option UInt64) := fun e => do
    let mut stack : List (Expr × Bool) := [(e, false)]
    for _ in [0:4000000] do
      if let (x, ready) :: rest := stack then
        stack := rest
        let memo ← get
        if memo.contains x then continue
        let ks := kids x
        if !ready && !ks.isEmpty then
          stack := (ks.map (·, false)) ++ ((x, true) :: stack)
        else
          let hs := ks.filterMap memo.get?
          if hs.length != ks.length then return Option.none
          modify (·.insert x (node x hs))
      else
        break
    if !stack.isEmpty then return Option.none
    return (← get).get? e
  let constHash : Name → ConstantInfo → StateM (Std.HashMap Expr UInt64) (Option UInt64) :=
    fun c ci => do
      let ty? ← strict ci.type
      if ty?.isNone then return Option.none
      let base := mixHash (hash c) (mixHash (ty?.getD 0) (hash ci.levelParams))
      let mut kindPart : UInt64 := 28           -- `.quotInfo`
      if let .defnInfo dv := ci then
        let v? ← strict dv.value
        if v?.isNone then return Option.none
        kindPart := mixHash 21 (mixHash (v?.getD 0) (hash (dv.safety == .safe, dv.safety == .unsafe)))
      else if let .opaqueInfo ov := ci then
        let v? ← strict ov.value
        if v?.isNone then return Option.none
        kindPart := mixHash 22 (mixHash (v?.getD 0) (hash ov.isUnsafe))
      -- proved or assumed: the same to whoever uses it
      else if ci matches .thmInfo _ then
        kindPart := 23
      else if let .axiomInfo av := ci then
        kindPart := if av.isUnsafe then 24 else 23
      else if let .inductInfo iv := ci then
        kindPart := mixHash 25 (mixHash (hash (iv.numParams, iv.numIndices,
            iv.isRec, iv.isUnsafe, iv.numNested)) (mixHash (hash iv.ctors) (hash iv.all)))
      else if let .ctorInfo cv := ci then
        kindPart := mixHash 26 (hash (cv.induct, cv.cidx, cv.numParams, cv.numFields))
      else if let .recInfo rv := ci then
        kindPart := mixHash 27 (hash (rv.numParams, rv.numIndices, rv.numMotives,
            rv.numMinors, rv.k))
      return Option.some (mixHash base kindPart)
  let show_ : Option UInt64 → Json := fun h? =>
    if let Option.some h := h? then Json.str (toString h) else Json.str ""
  let mut memo : Std.HashMap Expr UInt64 := {}
  let mut declares : Array (String × Json) := #[]
  let mut unknown : Array Json := #[]
  for (c, ci) in decls do
    let (h, memo') := (constHash c ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString c))
    declares := declares.push (toString c, show_ h)
  let mut uses : Array Json := #[]
  for (m, r, ci) in used.filterMap (fun (m, r) => (env.find? r).map (fun ci => (m, r, ci))) do
    let (h, memo') := (constHash r ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString r))
    uses := uses.push (Json.mkObj [("module", Json.str (toString m)),
      ("name", Json.str (toString r)), ("fingerprint", show_ h)])
  -- A declaration whose terms still name `sorryAx` (a `sorry` that was not built as its axiom)
  -- is no module: everything that imports it would rest on `sorry` without a word.
  let mut sorried : NameSet := {}
  for (c, rs) in ownRefs do
    if rs.contains ``sorryAx then sorried := sorried.insert c
  let mut sorryKinds : Std.HashMap Name (Bool × Bool) := {}
  for (c, inType, synth) in sorryParts do
    let was := (sorryKinds.get? c).getD (false, false)
    sorryKinds := sorryKinds.insert c (was.1 || inType, was.2 || synth)
  -- what rests on open data, here: its fingerprint moves with theirs
  let mut grew := !openData.isEmpty
  while grew do
    grew := false
    for (c, rs) in ownRefs do
      if !openData.contains c && rs.any openData.contains then
        openData := openData.insert c
        grew := true
  -- The library constants the module's declarations name in their statements and in their
  -- definitions' bodies (not in proofs, and not Lean's core): which of the plan's carriers a
  -- text uses, for carrier tracking (owner, 2026-12-15). Read by `read_library_refs`; no
  -- fingerprint covers it, so adding it moved no recorded verdict.
  let mut libRefs : NameSet := {}
  for (_, ci) in decls do
    let rs := ci.type.getUsedConstants ++ (
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else #[])
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !nodes.isPrefixOf mn && !stamps.isPrefixOf mn && !(`Init).isPrefixOf mn
            && !(`Std).isPrefixOf mn && !(`Lean).isPrefixOf mn then
          libRefs := libRefs.insert r
  -- The modules declaring what the module's own constants refer to, proofs included, that
  -- the prelude does not bring (it and what it imports, Lean's core with them) and that are
  -- no node's nor stamp: the library modules the text needs imported of its own (owner,
  -- 2026-12-22). Read by `read_library_modules`; no fingerprint covers it.
  let prelude := parse "AwmPrelude"
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:moduleNames.size] do
    index := index.insert moduleNames[i]! i
  let mut base : NameSet := {}
  let mut todo : Array Name := moduleNames.filter (prelude.isPrefixOf ·)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if base.contains m then continue
    base := base.insert m
    if let Option.some i := index.get? m then
      for imp in env.header.moduleData[i]!.imports do
        if !base.contains imp.module then todo := todo.push imp.module
  let mut libMods : NameSet := {}
  for (_, rs) in ownRefs do
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !base.contains mn && !nodes.isPrefixOf mn && !stamps.isPrefixOf mn then
          libMods := libMods.insert mn
  -- The axioms of other node modules the module's declarations rest on, as Lean collects
  -- them (`collectAxioms`, which for an imported constant reads what its module kept), and
  -- every axiom among the module's own constants. A module keeps the axioms its
  -- declarations reached when it was built, and was elaborated with them opaque: once one
  -- is a definition or a theorem in its owner's module, the module is built again (owner,
  -- 2026-12-27, project 59; `axiom_record`). Read by `read_axiom_record`; no fingerprint
  -- covers either list.
  let mut ownAxioms : NameSet := {}
  for c in ownNames do
    if stamps.isPrefixOf c then continue
    if let Option.some (.axiomInfo _) := env.find? c then
      ownAxioms := ownAxioms.insert c
  let mut reached : NameSet := {}
  for (c, _) in decls do
    for a in (← collectAxioms c) do
      if reached.contains a then continue
      if let Option.some j := env.getModuleIdxFor? a then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          reached := reached.insert a
  let reachedJson : Array Json := reached.toArray.filterMap fun a =>
    (env.getModuleIdxFor? a).map fun j => Json.mkObj [
      ("module", Json.str (toString moduleNames[j.toNat]!)), ("name", Json.str (toString a))]
  IO.println (Json.compress (Json.mkObj [("awm_module_facts", Json.num 1),
    ("axioms", Json.arr (ownAxioms.toArray.map (fun c => Json.str (toString c)))),
    ("reached_axioms", Json.arr reachedJson),
    ("declares", Json.mkObj declares.toList), ("uses", Json.arr uses),
    ("unknown", Json.arr unknown), ("open_data", Json.arr (openData.toArray.map (fun c => Json.str (toString c)))),
    ("sorried", Json.arr (sorried.toArray.map (fun c => Json.str (toString c)))),
    ("sorry_kinds", Json.mkObj (sorryKinds.toList.map (fun p => (toString p.1,
      Json.mkObj [("type", Json.bool p.2.1), ("synthetic", Json.bool p.2.2)])))),
    ("library_refs", Json.arr (libRefs.toArray.map (fun c => Json.str (toString c)))),
    ("library_modules", Json.arr (libMods.toArray.map (fun c => Json.str (toString c)))),
    ("generated", Json.arr (generated.toArray.map (fun c => Json.str (toString c))))]))
