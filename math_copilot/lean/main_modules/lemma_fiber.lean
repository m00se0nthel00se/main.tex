import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.AlgebraicGeometry.WeilRestriction.ComplexToReal
import PaperLib.Geometry.Complex.Analytic.AnalyticSet
import PaperLib.Geometry.Complex.KobayashiIsometry
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.RingTheory.AdicRing.Basic
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Topology.ComplexProjectiveSpace.Basic
import TauCeti.RingTheory.Nagata
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_qp_kahler_504bdbb1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e6be7f1618_16d2f3eb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_conjugate_structure_d1588015
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_maximality_3936f146
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3d8145da4a_ec4b9f4f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_analytic_dimension_442c03fd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_conjugate_qp_acb84f2b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_analytic_dimension_basic_6fd595dc
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_maxproper_ac089da5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nremark_d6dc6eb3c7_884883a3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_hol_2d24244e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_subvariety_class_97a4fe13
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_proper_fiber_subvariety_db0e9e87
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_proper_6c69a10f
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_fiber_e19b51ee : String := "7b276a5fd76a45e3a4178a5e3d9e1771"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson Topology
open scoped Manifold

section FiberHomology

open CategoryTheory

/-- A map with constant value kills positive-degree real singular homology: it factors
through a one-point space. -/
theorem fiberConst_realSingularHomology_map_eq_zero {V N : Type} [TopologicalSpace V]
    [TopologicalSpace N] (f : TopCat.of V ⟶ TopCat.of N) (y : N) (hf : ∀ v : V, f v = y)
    {n : ℕ} (hn : n ≠ 0) (c : (realSingularHomology n).obj (TopCat.of V)) :
    (realSingularHomology n).map f c = 0 := by
  let p : TopCat.of V ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const V PUnit.unit)
  let s : TopCat.of PUnit.{1} ⟶ TopCat.of N := TopCat.ofHom (ContinuousMap.const PUnit y)
  have hfac : f = p ≫ s := by
    ext v
    exact hf v
  have hzero : Limits.IsZero ((realSingularHomology n).obj (TopCat.of PUnit.{1})) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n _ _ hn
  have hp : (realSingularHomology n).map p = 0 := hzero.eq_of_tgt _ _
  rw [hfac, Functor.map_comp, hp, Limits.zero_comp]
  rfl

/-- Homotopy equivalences are injective on real singular homology. -/
theorem fiberHomotopyEquiv_realSingularHomology_injective {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (e : ContinuousMap.HomotopyEquiv M N) (n : ℕ) :
    Function.Injective ((realSingularHomology n).map (TopCat.ofHom e.toFun)) := by
  have h : IsIso ((realSingularHomology n).map (TopCat.ofHom e.toFun)) := by
    have hiso := (e.singularHomologyIso (ModuleCat.of ℝ ℝ) n).isIso_hom
    rwa [e.singularHomologyIso_hom] at hiso
  exact (ConcreteCategory.bijective_of_isIso
    ((realSingularHomology n).map (TopCat.ofHom e.toFun))).1

end FiberHomology

section FiberComponents

open PaperLib.Geometry.Complex.Analytic

/-- A compact irreducible analytic set is one of its own irreducible components. -/
theorem fiberIrreducible_mem_own_components {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ⊤ M] {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {C : Set M}
    (hC : IsMComplexAnalyticSet E C) (hne : C.Nonempty) (hc : IsCompact C)
    (hirr : ∀ A B : Set M, IsMComplexAnalyticSet E A → IsMComplexAnalyticSet E B →
      C = A ∪ B → C = A ∨ C = B) :
    C ∈ (analyticDimensionData e hC).comp := by
  have hsUnion := sUnion_analyticComponents e hC
  have hfin : (analyticDimensionData e hC).comp.Finite := by
    have h := (analyticComponents_locallyFinite e hC).finite_nonempty_inter_compact hc
    rw [← Set.finite_coe_iff]
    refine Set.finite_univ_iff.mp (h.subset fun D _ => ?_)
    obtain ⟨z, hz⟩ := (analyticComponent_analytic_nonempty e hC D.property).2
    refine ⟨z, hz, ?_⟩
    rw [← hsUnion]
    exact ⟨D.val, D.property, hz⟩
  have key : ∀ T : Set (Set M), T.Finite → T ⊆ (analyticDimensionData e hC).comp →
      C = ⋃₀ T → C ∈ T := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty =>
      intro _ h
      rw [Set.sUnion_empty] at h
      exact absurd h hne.ne_empty
    | @insert D T _ hT ih =>
      intro hsub h
      rw [Set.sUnion_insert] at h
      have hD := (analyticComponent_analytic_nonempty e hC (hsub (Set.mem_insert D T))).1
      have hU : IsMComplexAnalyticSet E (⋃₀ T) := by
        rw [Set.sUnion_eq_biUnion]
        exact IsMComplexAnalyticSet.biUnion hT fun B hB =>
          (analyticComponent_analytic_nonempty e hC (hsub (Set.mem_insert_of_mem D hB))).1
      rcases hirr D (⋃₀ T) hD hU h with h' | h'
      · exact h' ▸ Set.mem_insert C T
      · exact Set.mem_insert_of_mem D (ih (fun B hB => hsub (Set.mem_insert_of_mem D hB)) h')
  exact key _ hfin subset_rfl hsUnion.symm

/-- A proper holomorphic homotopy equivalence from a quasiprojective manifold has finite
fibers: a positive-dimensional component of a fiber would have a nonzero fundamental class
killed by the map. -/
theorem fiberFinite_of_proper_holomorphic_homotopyEquiv {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [ConnectedSpace M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    (S : SmoothQuasiProjectiveStructure E M) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) (hp : IsProperMap f)
    (e : ContinuousMap.HomotopyEquiv M N) (he : ⇑e.toFun = f) (y : N) :
    (f ⁻¹' ({y} : Set N)).Finite := by
  let e₀ : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hdim : (analyticDimensionData e₀ (proper_holomorphic_fiber_isAnalytic hf y)).dim = 0 := by
    by_contra hpos
    obtain ⟨⟨C, hC⟩, hCpos⟩ := (proper_holomorphic_fiber_dim_pos_iff hp hf y e₀).mp
      (Nat.pos_of_ne_zero hpos)
    obtain ⟨hCsub, hCne, hCc, hCan, hCirr⟩ :=
      (proper_holomorphic_fiber_components hp hf y e₀).2 C hC
    have hown := fiberIrreducible_mem_own_components e₀ hCan hCne hCc hCirr
    obtain ⟨-, -, -, -, -, -, -, form, -, -, hform⟩ := S.exists_kahler_form
    obtain ⟨c, -, -, hcne⟩ := analytic_subvariety_fundamental_class form hform e₀ C hCan hCc
      hown _ rfl hCpos
    refine hcne (fiberHomotopyEquiv_realSingularHomology_injective e _ ?_)
    rw [map_zero, ← CategoryTheory.ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp]
    refine fiberConst_realSingularHomology_map_eq_zero _ y (fun v => ?_) (by omega) c
    change e.toFun v.val = y
    rw [he]
    exact hCsub v.property
  rcases (f ⁻¹' ({y} : Set N)).eq_empty_or_nonempty with h | h
  · rw [h]
    exact Set.finite_empty
  · have hdisc := proper_holomorphic_fiber_discrete_finite_of_dim_zero hp hf y h e₀ hdim
    exact (hp.isCompact_preimage isCompact_singleton).finite ⟨hdisc⟩

end FiberComponents

section FiberLift

/-- Finite fibers for a proper homotopy equivalence of a quotient whose lift is holomorphic. The
only complex structure on the source is the one descended from `X`, so this applies verbatim to
the conjugate structure. -/
theorem fiberFinite_of_holomorphic_lift {G E F X Y N : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [ConnectedSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ G X]
    [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace N] [T2Space N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    {q : Y → N} (hq : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, F) q)
    {L : X → Y} (hL : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) L)
    {u : GrowthQuotient G X → N} (hcomm : u ∘ growthProjection G X = q ∘ L)
    (hp : IsProperMap u) (e : ContinuousMap.HomotopyEquiv (GrowthQuotient G X) N)
    (he : ⇑e.toFun = u) (y : N) :
    (u ⁻¹' ({y} : Set N)).Finite := by
  have hu : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) u := by
    intro m
    obtain ⟨s, hs, hsec⟩ := maxproper_local_section (E := E)
      (isLocalDiffeomorph_quotientMk (G := G) (M := X) (I := 𝓘(ℂ, E)) (n := ⊤))
      Quotient.mk_surjective m
    refine ((hq (L (s m))).comp m ((hL (s m)).comp m hs)).congr_of_eventuallyEq ?_
    filter_upwards [hsec] with m' hm'
    exact (congrArg u hm').symm.trans (congrFun hcomm (s m'))
  exact fiberFinite_of_proper_holomorphic_homotopyEquiv S hu hp e he y

end FiberLift

section FiberAntiholomorphic

attribute [local instance] hrTeichComplex hrTeichCompletionCAT hrTeichProper hrTeichContinuous
  hrTeichFree hrTeichLocallyCompact hrTeichComplexAction hrTeichQuotientComplex

/-- The antiholomorphic case, by passing to the conjugate complex structure on the source. -/
theorem fiberFinite_of_antiholomorphic_lift {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S)
    (hanti : Complex.IsAntiholomorphic E X (TeichmullerComplexModel g) (TeichmullerSpace g)
      (hrPluriharmonicDescent H S x).lift)
    (hp : IsProperMap (⇑(hrPluriharmonicDescent H S x).map))
    (e : ContinuousMap.HomotopyEquiv (GrowthQuotient H X) (hrTeichQuotient H))
    (he : e.toFun = (hrPluriharmonicDescent H S x).map) (y : hrTeichQuotient H) :
    Set.Finite ((⇑(hrPluriharmonicDescent H S x).map) ⁻¹' ({y} : Set (hrTeichQuotient H))) := by
  obtain ⟨-, Sbar, -⟩ := conjugate_source_maximality_and_growth S C x
    (hrCompletionRepresentation H x) (hrSemisimpleMonodromy H x S)
  have hL := (mdifferentiable_conjugate_source_iff (E := E) (F := TeichmullerComplexModel g)
    (hrPluriharmonicDescent H S x).lift).mpr hanti
  have hq : MDifferentiable 𝓘(ℂ, TeichmullerComplexModel g) 𝓘(ℂ, TeichmullerComplexModel g)
      (hrTeichProjection H) :=
    (hrTeichProjection_localBiholomorphism H).contMDiff.mdifferentiable (by simp)
  exact @fiberFinite_of_holomorphic_lift H E (TeichmullerComplexModel g) X (TeichmullerSpace g)
    (hrTeichQuotient H) _ _ _ _ _ _ _ _ (conjugateComplexStructure E X).chartedSpace
    (conjugateComplexStructure E X).isManifold _ _ _ _ _ _ _
    (conjugate_deck_action (G := H) (E := E) (X := X)) _ _ _ _ _ _ Sbar _ hq _ hL _
    (hrPluriharmonicDescent_commutes H S x) hp e (congrArg DFunLike.coe he) y

end FiberAntiholomorphic

attribute [local instance] hrTeichComplex hrTeichProper hrTeichContinuous hrTeichFree
  hrTeichLocallyCompact hrTeichQuotientComplex in
/-- The standing pluriharmonic descent has finite fibers, given properness and a homotopy
equivalence. -/
theorem fiberFinite_hrPluriharmonicDescent {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S)
    (hp : IsProperMap (⇑(hrPluriharmonicDescent H S x).map)) (y : hrTeichQuotient H) :
    Set.Finite ((⇑(hrPluriharmonicDescent H S x).map) ⁻¹' ({y} : Set (hrTeichQuotient H))) := by
  obtain ⟨⟨e, he⟩, ⟨hhol, -⟩ | ⟨-, hanti⟩⟩ :=
    hrPluriharmonicDescent_holomorphic_or_antiholomorphic H S x
  · exact fiberFinite_of_proper_holomorphic_homotopyEquiv S hhol hp e (congrArg DFunLike.coe he) y
  · exact fiberFinite_of_antiholomorphic_lift H S x C hanti hp e he y

/-- The standing pluriharmonic descent has finite fibers. -/
theorem hrPluriharmonicDescent_finite_fibers {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S) (hMax : C.IsMaximal (hrBasedRepresentation H x))
    (y : hrTeichQuotient H) :
    Set.Finite ((⇑(hrPluriharmonicDescent H S x).map) ⁻¹' ({y} : Set (hrTeichQuotient H))) := by
  exact fiberFinite_hrPluriharmonicDescent H S x C
    (hrPluriharmonicDescent_isProperMap H S x C hMax) y
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_fiber_e19b51ee"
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
