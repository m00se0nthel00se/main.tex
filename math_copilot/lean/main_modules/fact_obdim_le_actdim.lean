-- fact_obdim_le_actdim: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_obdim_le_actdim_5e1dbe40) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
/-- The Bestvina–Kapovich–Kleiner obstructor dimension is a lower bound for action dimension. -/
theorem obdim_le_actdim (G : Type*) [Group G] [Group.FG G] :
    obdim G ≤ actdim G := by
  sorry