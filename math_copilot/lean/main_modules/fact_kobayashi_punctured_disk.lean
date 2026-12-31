-- fact_kobayashi_punctured_disk: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kobayashi_punctured_disk_4baf16e9) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped ENNReal Manifold
open TopologicalSpace TauCeti

/-- The infinitesimal Poincaré metric of the punctured disk. -/
theorem kobayashiRoyden_puncturedDisc (z : puncturedUnitDiskOpen) (v : ℂ) :
    Complex.kobayashiRoyden ℂ puncturedUnitDiskOpen z v =
      ‖v‖ / (-2 * ‖z.val‖ * Real.log ‖z.val‖) := by
  sorry