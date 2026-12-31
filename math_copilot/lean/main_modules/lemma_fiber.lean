-- lemma_fiber: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_fiber_e19b51ee) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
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