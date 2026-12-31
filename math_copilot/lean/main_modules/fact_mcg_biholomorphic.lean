-- fact_mcg_biholomorphic: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_mcg_biholomorphic_047197dd) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold
open Manifold

/-- Change of marking is holomorphic in the Teichmüller complex structure. -/
theorem mcg_smul_mdifferentiable {g : ℕ} (hg : 2 ≤ g)
    (γ : WeilPetersson.MappingClassGroup g) :
    letI := teichmullerChartedSpace g hg
    letI := WeilPetersson.instMulActionMappingClassGroupTeichmuller g
    MDifferentiable (modelWithCornersSelf ℂ (TeichmullerComplexModel g))
      (modelWithCornersSelf ℂ (TeichmullerComplexModel g))
      (fun x : WeilPetersson.TeichmullerSpace g => γ • x) := by
  sorry