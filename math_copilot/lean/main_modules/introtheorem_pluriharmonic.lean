import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Nagata
import TauCeti.Topology.MetricSpace.CATZero
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_teich_complex_e79706e3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_large_1132924c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3bf9acde7c_ddfd55ef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wp_kahler_negative_f66606e1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_qp_kahler_504bdbb1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_unique_830d201b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_existence_ea4f3428
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_pluriharmonic_4549b660 : String := "96f9ba05c7d94a8bb628ac45f600730d"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Manifold TauCeti WeilPetersson UniformSpace Bundle

open scoped Manifold ContDiff

attribute [local instance] IsometryEquiv.instMulAction

theorem wpUq_cover {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [Group H] [MulAction G X] [MulAction H X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    (μ : H ≃* G) (hμ : ∀ (h : H) (x : X), h • x = μ h • x) : IsQuotientCoveringMap p H := by
  rw [isQuotientCoveringMap_iff_isCoveringMap_and] at hp ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  refine ⟨h1, h2, ⟨fun h => ?_⟩, ⟨?_⟩, ?_⟩
  · simpa only [hμ] using h3.continuous_const_smul (μ h)
  · intro a b x hab
    rw [hμ, hμ] at hab
    exact μ.injective (IsCancelSMul.right_cancel _ _ _ hab)
  · intro a b
    rw [h5]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨μ.symm g, ?_⟩
      simpa [hμ] using hg
    · rintro ⟨h, hh⟩
      exact ⟨μ h, by simpa [hμ] using hh⟩

/-- The fundamental group identified with the left deck group. -/
noncomputable def wpUq_deck {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    {y : Y} (e : p ⁻¹' {y}) : FundamentalGroup Y y ≃* G :=
  ((MulEquiv.inv' G).trans (hp.fundamentalGroupEquiv e).symm).symm

theorem wpUq_deck_apply {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    {y : Y} (e : p ⁻¹' {y}) (γ : FundamentalGroup Y y) :
    wpUq_deck hp e γ = (MulOpposite.unop (hp.fundamentalGroupEquiv e γ))⁻¹ := by
  apply (wpUq_deck hp e).symm.injective
  rw [MulEquiv.symm_apply_apply]
  simp [wpUq_deck]

theorem wpUq_endpoint {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → Y} (hp : IsQuotientCoveringMap p G)
    {y : Y} (e : p ⁻¹' {y}) [MulAction (FundamentalGroup Y y) X]
    (hμ : ∀ (h : FundamentalGroup Y y) (x : X), h • x = wpUq_deck hp e h • x)
    (hq : IsQuotientCoveringMap p (FundamentalGroup Y y)) (γ : FundamentalGroup Y y) :
    hq.fundamentalGroupEquiv e γ = MulOpposite.op γ⁻¹ := by
  change hq.fundamentalGroupToMulOpposite e γ = _
  rw [hq.fundamentalGroupToMulOpposite_apply_eq_iff, MulOpposite.unop_op, hμ, map_inv,
    wpUq_deck_apply, inv_inv]
  exact hp.unop_fundamentalGroupToMulOpposite_smul

theorem wpUq_section_congr {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I I' : Z ≃ᵢ Z} (h : I = I') (s : DiskSection 1 I) (s' : DiskSection 1 I')
    (hf : s.toFun = s'.toFun) (hs : s.HasLogarithmicEnergyGrowth) :
    s'.HasLogarithmicEnergyGrowth := by
  subst h
  cases s
  cases s'
  cases hf
  exact hs

theorem wpUq_growth {G H : Type*} {X : Type} [Group G] [Group H] [TopologicalSpace X]
    [MulAction G X] [MulAction H X] {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (hq : IsQuotientCoveringMap (growthProjection H X) H) (μ : H ≃* G)
    (hμ : ∀ (h : H) (x : X), h • x = μ h • x) (r : G →* (Z ≃ᵢ Z)) (r' : H →* (Z ≃ᵢ Z))
    (hr : ∀ h, r (μ h) = r' h) {u : X → Z} (hu : IsRhoEquivariant r u)
    (hu' : IsRhoEquivariant r' u)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (F : PuncturedDiskLift f)
    {d : C(LocalMonodromyDisc 1, GrowthQuotient H X)} (l : PuncturedDiskLift d)
    (hl : l.toContinuousMap = F.toContinuousMap)
    (h : (l.pullbackSection hq r' hu').HasLogarithmicEnergyGrowth) :
    (F.pullbackSection hp r hu).HasLogarithmicEnergyGrowth := by
  refine wpUq_section_congr ?_ _ _ ?_ h
  · rw [← hr]
    congr 1
    symm
    rw [localMonodromy_eq_iff_shift hp zero_lt_one f F.baseLift F.toContinuousMap F.projects rfl]
    intro w
    rw [← hμ, ← hl]
    exact (localMonodromy_eq_iff_shift hq zero_lt_one d l.baseLift l.toContinuousMap
      l.projects rfl _).mp rfl w
  · funext z
    change u (l.toContinuousMap _) = u (F.toContinuousMap _)
    rw [hl]

theorem wpUq_exists_lift {G H : Type*} {X : Type} [Group G] [Group H] [TopologicalSpace X]
    [MulAction G X] [MulAction H X]
    (hq : IsQuotientCoveringMap (growthProjection G X) H)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (F : PuncturedDiskLift f) :
    ∃ (d : C(LocalMonodromyDisc 1, GrowthQuotient H X)) (l : PuncturedDiskLift d),
      l.toContinuousMap = F.toContinuousMap ∧ (curveOrbitQuotientDescend hq) ∘ d = f := by
  let h := (curveOrbitDescend_isHomeomorph hq).homeomorph
  let d : C(LocalMonodromyDisc 1, GrowthQuotient H X) :=
    ⟨h.symm ∘ f, h.symm.continuous.comp f.continuous⟩
  refine ⟨d, ⟨F.toContinuousMap, ?_⟩, rfl, ?_⟩
  · funext w
    apply h.injective
    change growthProjection G X (F.toContinuousMap w) = h (h.symm (f (localMonodromyExp 1 zero_lt_one w)))
    rw [h.apply_symm_apply]
    exact congrFun F.projects w
  · funext z
    exact h.apply_symm_apply (f z)

/-- A sufficiently large mapping class group representation admits exactly one
WP-pluriharmonic equivariant map of logarithmic energy growth, measured in the WP completion. -/
theorem existsUnique_wp_equivariant_pluriharmonic_map
    {g : ℕ} [hg : Fact (2 ≤ g)] {E X : Type} {G : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X]
    (hp : IsQuotientCoveringMap (growthProjection G X) G)
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient G X))
    (x₀ : GrowthQuotient G X) (e : {y : X // growthProjection G X y = x₀})
    (ρ : FundamentalGroup (GrowthQuotient G X) x₀ →* MappingClassGroup g)
    (hρ : MonoidHom.IsSufficientlyLarge (g := g) ρ) :
    letI := wpCompletion_isCATZeroSpace g
    letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
        (TeichmullerSpace g) := teichmullerIsManifold g hg.out
    letI := (instWPIsContMDiffRiemannianBundle g).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    let r := growthDeckRepresentation hp e ((mcgWPIsometryHom g).comp ρ)
    let ρbar := (mcgCompletionAction g).comp ρ
    let hs : HasSemisimpleLocalMonodromies hp e ρbar S := by
      intro f hf he a
      exact mcgCompletionAction_isSemisimple _
    ∃! u : MulActionHom (⇑r) X (TeichmullerSpace g),
      IsKahlerPluriharmonicMap (E := E) (F := TeichmullerComplexModel g) (⇑u) ∧
      IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs
        (u := fun x => Completion.coe' (u x)) (by
          intro γ x
          change Completion.coe' (u (γ • x)) =
            (growthDeckRepresentation hp e ρbar) γ (Completion.coe' (u x))
          rw [show u (γ • x) = r γ (u x) from u.map_smul' γ x]
          exact (mcgCompletionAction_coe _ _).symm) := by
  letI := wpCompletion_isCATZeroSpace g
  letI : IsManifold (modelWithCornersSelf ℂ (TeichmullerComplexModel g)) ⊤
      (TeichmullerSpace g) := teichmullerIsManifold g hg.out
  letI := (instWPIsContMDiffRiemannianBundle g).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  intro r ρbar hs
  let μ := wpUq_deck hp e
  letI act : MulAction (FundamentalGroup (GrowthQuotient G X) x₀) X :=
    MulAction.compHom X μ.toMonoidHom
  have hμ : ∀ (h : FundamentalGroup (GrowthQuotient G X) x₀) (x : X), h • x = μ h • x :=
    fun _ _ => rfl
  have hq := wpUq_cover hp μ hμ
  have hr : ∀ {Z : Type} [MetricSpace Z]
      (σ : FundamentalGroup (GrowthQuotient G X) x₀ →* (Z ≃ᵢ Z)) γ,
      growthDeckRepresentation hp e σ (μ γ) = σ γ := by
    intro Z _ σ γ
    exact congrArg σ (μ.symm_apply_apply γ)
  obtain ⟨u, -, hpl, hu, hgr⟩ := exists_wp_equivariant_pluriharmonic_map_of_sufficientlyLarge
    S ρ hρ (q := growthProjection G X) isLocalDiffeomorph_quotientMk hq e
    (wpUq_endpoint hp e hμ hq)
  let u' : MulActionHom (⇑r) X (TeichmullerSpace g) := ⟨u, fun γ x => by
    obtain ⟨h, rfl⟩ := μ.surjective γ
    have h1 := u.map_smul' h x
    rw [hμ] at h1
    refine h1.trans ?_
    exact congrArg (fun i : TeichmullerSpace g ≃ᵢ TeichmullerSpace g => i (u x)) (hr _ h).symm⟩
  have hug : ∀ hu' : IsRhoEquivariant (growthDeckRepresentation hp e ρbar)
      (fun x => Completion.coe' (u' x)),
      IsRhoEquivariant.HasLogarithmicEnergyGrowth hp e ρbar S hs hu' := by
    intro hu' f hf he F
    obtain ⟨d, l, hl, hd⟩ := wpUq_exists_lift hq F
    exact wpUq_growth hp (curveOrbitQuotientCover hq) μ hμ _ _ (hr _) hu' hu F l hl
      (hgr d (by rw [hd]; exact hf) (by rw [hd]; exact he) l)
  refine ⟨u', ⟨hpl, hug _⟩, ?_⟩
  rintro v ⟨hv, hvg⟩
  refine wp_pluriharmonic_eq_of_logarithmic_growth hp S x₀ e ρ hρ v u' hv hpl ?_
  intro w hw
  rcases hw with h | h
  · subst h
    exact hvg
  · have h' : w = u' := h
    subst h'
    exact hug _

/- scratch

set_option pp.proofs true in
#print IsQuotientCoveringMap.fiberEquivGroup
example {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [MulAction G X] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) {y : Y} (e : p ⁻¹' {y}) [SimplyConnectedSpace X]
    (γ : FundamentalGroup Y y) :
    (hp.fundamentalGroupEquiv e γ).unop • (e : X) = 0 := by
  unfold IsQuotientCoveringMap.fundamentalGroupEquiv
  unfold IsQuotientCoveringMap.fundamentalGroupToMulOpposite
  simp
  trace_state
  sorry
#print IsQuotientCoveringMap
#print IsQuotientCoveringMap.fundamentalGroupEquiv
#print IsQuotientCoveringMap.fundamentalGroupToMulOpposite
#print ContMDiffConstSMul
#print GrowthQuotient
example {E X : Type} {G : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) ⊤ X]
    [MulAction G X] [ProperlyDiscontinuousSMul G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [T2Space X] [LocallyCompactSpace X] [SimplyConnectedSpace X]
    [ContMDiffConstSMul (modelWithCornersSelf ℂ E) ⊤ G X] :
  IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (growthProjection G X) := by
  have i : ChartedSpace E (GrowthQuotient G X) := by infer_instance
  show_term have i : ChartedSpace E (GrowthQuotient G X) := by infer_instance
  exact?

-/
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nintrotheorem_pluriharmonic_4549b660"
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
