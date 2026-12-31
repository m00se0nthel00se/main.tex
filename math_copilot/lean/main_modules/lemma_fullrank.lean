-- lemma_fullrank: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_fullrank_f698e8f7) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold TauCeti WeilPetersson Topology

open scoped Manifold

open PaperLib.Geometry.Complex.Analytic in
theorem surjFullRegular_interior_aux {F N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N]
    {n : ℕ} (e : F ≃L[ℂ] (Fin n → ℂ)) {s : Set N}
    (h : (complexAnalyticRegLocus e n s Set.univ).Nonempty) : (interior s).Nonempty := by
  obtain ⟨y, hys, W, -, hy, -, hsub⟩ := h
  refine ⟨y, mem_interior_iff_mem_nhds.mpr ?_⟩
  let c := extChartAt 𝓘(ℂ, F) y
  have hyc : y ∈ c.source := mem_extChartAt_source y
  have ha : IsAnalyticSubmanifold n ((e ∘ c) '' (s ∩ W ∩ c.source)) := hsub.2 y ⟨hys,hy⟩
  have hm : (e ∘ c) y ∈ (e ∘ c) '' (s ∩ W ∩ c.source) := ⟨y, ⟨⟨hys,hy⟩,hyc⟩, rfl⟩
  obtain ⟨d, hd, ⟨-, -, h₃⟩⟩ := ha.3 _ hm
  have hc : ContinuousAt (e ∘ c) y := e.continuous.continuousAt.comp (continuousAt_extChartAt y)
  filter_upwards [hc (d.open_source.mem_nhds hd), extChartAt_source_mem_nhds (I := 𝓘(ℂ, F)) y] with z hz hzc
  have hz' : (e ∘ c) z ∈ (e ∘ c) '' (s ∩ W ∩ c.source) := by
    exact (h₃ hz).mp fun i hi => False.elim ((Nat.not_le_of_lt i.isLt) hi)
  obtain ⟨w, ⟨⟨hw, -⟩, hwc⟩, he⟩ := hz'
  exact c.injOn hwc hzc (e.injective he) ▸ hw

open PaperLib.Geometry.Complex.Analytic in
theorem surjAnalytic_interior_closed {F N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] {s : Set N}
    (h : IsMComplexAnalyticSet F s) : IsClosed (interior s) := by
  apply isClosed_of_closure_subset
  intro y hy
  let c := extChartAt 𝓘(ℂ, F) y
  obtain ⟨W, hw, m, f, hf, heq⟩ := h y
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hw
  let B := Metric.ball (c y) r
  have hB : IsOpen B := Metric.isOpen_ball
  have hcy : c y ∈ B := Metric.mem_ball_self hr
  have hsource : c.source ∈ 𝓝 y := extChartAt_source_mem_nhds y
  have hpre : c ⁻¹' B ∈ 𝓝 y := continuousAt_extChartAt y (hB.mem_nhds hcy)
  obtain ⟨z, ⟨hz, hzb⟩, hzi⟩ := mem_closure_iff_nhds.mp hy _ (Filter.inter_mem hsource hpre)
  have hzin : c.symm ⁻¹' s ∈ 𝓝 (c z) := by
    have hc : ContinuousAt c.symm (c z) := continuousAt_extChartAt_symm' hz
    apply hc.preimage_mem_nhds
    rw [c.left_inv hz]
    exact mem_interior_iff_mem_nhds.mp hzi
  have hzero (i : Fin m) : Set.EqOn (f i) (fun _ => 0) B := by
    apply ((hf i).mono hrW).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (show c z ∈ B from hzb)
    filter_upwards [hzin, hB.mem_nhds (show c z ∈ B from hzb)] with v hv hvb
    have hv' : v ∈ (extChartAt 𝓘(ℂ, F) y).symm ⁻¹' s ∩ W := ⟨hv, hrW hvb⟩
    rw [heq] at hv'
    exact hv'.1 i
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hsource, hpre] with w hw₁ hw₂
  have hw' : c w ∈ (extChartAt 𝓘(ℂ, F) y).symm ⁻¹' s ∩ W := by
    rw [heq]
    exact ⟨fun i => hzero i hw₂, hrW hw₂⟩
  have hsw : c.symm (c w) ∈ s := hw'.1
  rwa [c.left_inv hw₁] at hsw

open PaperLib.Geometry.Complex.Analytic in
theorem surjProperFiniteHol {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [Nonempty M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ⊤ N] [PreconnectedSpace N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) (hp : IsProperMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (hd : Module.finrank ℂ F ≤ Module.finrank ℂ E) :
    Function.Surjective f := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let e' := (Module.finBasis ℂ F).equivFun.toContinuousLinearEquiv
  have hs := proper_holomorphic_range_isAnalytic hf hp
  have he : (analyticDimensionData e' hs).dim = Module.finrank ℂ F := by
    apply le_antisymm (analyticDimension_le_finrank _ _)
    rw [proper_holomorphic_range_dimension_of_finite_fibers hf hp hfin e e', analyticDimension_univ]
    exact hd
  have hreg : (complexAnalyticRegLocus e' (analyticDimensionData e' hs).dim (Set.range f) Set.univ).Nonempty :=
    ((analyticDimensionData e' hs).dim_spec (Set.range_nonempty _)).1
  rw [he] at hreg
  have hcl : IsClopen (interior (Set.range f)) := ⟨surjAnalytic_interior_closed hs, isOpen_interior⟩
  have heq := hcl.eq_univ (surjFullRegular_interior_aux e' hreg)
  intro y
  exact interior_subset (s := Set.range f) (by rw [heq]; exact Set.mem_univ y)

/-- Under the standing hypotheses, including the complex dimension bound (iii), the descended map is surjective. -/
theorem hrPluriharmonicDescent_surjective {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H] [Subgroup.FiniteIndex H]
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ⊤ X]
    [MulAction H X] [ProperlyDiscontinuousSMul H X] [ContinuousConstSMul H X]
    [IsCancelSMul H X] [T2Space X] [LocallyCompactSpace X] [ContractibleSpace X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ⊤ H X]
    (S : SmoothQuasiProjectiveStructure E (GrowthQuotient H X)) (x : X)
    (C : QPCompactification S) (hMax : C.IsMaximal (hrBasedRepresentation H x))
    (hDim : 3 * g - 3 ≤ Module.finrank ℂ E) :
    Function.Surjective (⇑(hrPluriharmonicDescent H S x).map) := by
  letI := hrTeichProper H
  letI := hrTeichContinuous H
  letI := hrTeichFree H
  letI := hrTeichLocallyCompact (g := g)
  letI := hrTeichQuotientComplex H
  letI : ConnectedSpace (hrTeichQuotient H) := teichmullerSubgroupConnectedSpace H
  have hp := hrPluriharmonicDescent_isProperMap H S x C hMax
  have hfin := hrPluriharmonicDescent_finite_fibers H S x C hMax
  have hd : Module.finrank ℂ (TeichmullerComplexModel g) ≤ Module.finrank ℂ E := by
    simpa [TeichmullerComplexModel] using hDim
  rcases (hrPluriharmonicDescent_holomorphic_or_antiholomorphic H S x).2 with
    ⟨hf, -⟩ | ⟨ha, -⟩
  · exact surjProperFiniteHol hf hp hfin hd
  · have hf := mdifferentiable_into_conjugateComplexStructure ha
    let c := conjugateComplexStructure (TeichmullerComplexModel g) (hrTeichQuotient H)
    have hm := c.isManifold
    letI := c.chartedSpace
    letI := hm
    exact surjProperFiniteHol hf hp hfin hd


#print IsMAnalyticSubmanifold
#print PaperLib.Geometry.Complex.Analytic.MComplexAnalyticAt
#check hrTeichQuotientComplex
#check teichmullerSubgroupConnectedSpace
#print PaperLib.Geometry.Complex.Analytic.complexAnalyticRegLocus
#print PaperLib.Geometry.Complex.Analytic.IsMComplexAnalyticSet
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check Module.Basis.equivFun
#check Module.finBasis
#check LinearEquiv.toContinuousLinearEquiv