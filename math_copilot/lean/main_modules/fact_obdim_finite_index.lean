-- fact_obdim_finite_index: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_obdim_finite_index_7dfdbff0) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Group in
/-- Away from the finite and two-ended cases, obstructor dimension is invariant under quasi-isometries for word metrics. -/
theorem obdim_eq_of_quasiIsometry {G H : Type*} [Group G] [Group H]
    [Group.FG G] [Group.FG H] {S : Set G} {T : Set H}
    (hS : IsFiniteSymmGenSet S) (hT : IsFiniteSymmGenSet T)
    (h : ∃ (f : G → H) (L C : ℝ),
      @Metric.IsQuasiIsometry G H hS.wordMetricSpace.toPseudoMetricSpace
        hT.wordMetricSpace.toPseudoMetricSpace L C f)
    (hG : Group.groupEndCount G ∉ ({0, 2} : Set ENat))
    (hH : Group.groupEndCount H ∉ ({0, 2} : Set ENat)) :
    obdim G = obdim H := by sorry