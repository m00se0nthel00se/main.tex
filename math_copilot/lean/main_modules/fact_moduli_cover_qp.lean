-- fact_moduli_cover_qp: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_moduli_cover_qp_54ef8eb4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti Manifold
open scoped Manifold

/-- The intermediate projection on the original orbit quotients. Its fibers are
those of `TauCeti.stabilizerOrbitRelQuotientEquivOrbitRelMapFiber`. -/
def teichmullerSubgroupOrbitProjection {g : ℕ} (K H : Subgroup (MappingClassGroup g))
    (hKH : K ≤ H) : teichmullerSubgroupQuotient K → teichmullerSubgroupQuotient H :=
  Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := TeichmullerSpace g) hKH)

/-- Connectedness instance for the complex orbit quotient. -/
theorem teichmullerSubgroupConnectedSpace {g : ℕ} [Fact (2 ≤ g)]
    (H : Subgroup (MappingClassGroup g)) : ConnectedSpace (teichmullerSubgroupQuotient H) := by
  obtain ⟨e⟩ := teichmuller_contractible g (Fact.out : 2 ≤ g)
  letI : ConnectedSpace (TeichmullerSpace g) := e.symm.surjective.connectedSpace e.symm.continuous
  infer_instance

/-- There is a simultaneous choice of smooth quasiprojective structures on the
complex Teichmüller quotients of the closed genus-`g` surface (`2 ≤ g`) by
 torsion-free finite-index subgroups, for which all intermediate covering
projections are finite étale algebraic morphisms.
The covering is the descent given by `IsQuotientCoveringMap.isCoveringMap_of_comp`,
and the orbit projections are local biholomorphisms by
`teichmullerSubgroupProjection_isLocalDiffeomorph`. -/
theorem exists_compatible_moduliQuasiProjectiveStructures (g : ℕ) (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := @teichmullerSubgroupChartedSpace g _
    letI := @teichmullerSubgroupIsManifold g _
    letI := @teichmullerSubgroupConnectedSpace g _
    ∃ Q : ∀ (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H],
        SmoothQuasiProjectiveStructure (TeichmullerComplexModel g) (teichmullerSubgroupQuotient H),
      ∀ (H K : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [K.FiniteIndex]
        [IsMulTorsionFree H] [IsMulTorsionFree K] (hKH : K ≤ H),
        IsCoveringMap (teichmullerSubgroupOrbitProjection K H hKH) ∧
        IsFiniteMap (.ofQuasiProjective (Q K)) (.ofQuasiProjective (Q H))
          (teichmullerSubgroupOrbitProjection K H hKH) ∧
        IsEtaleMap (.ofQuasiProjective (Q K)) (.ofQuasiProjective (Q H))
          (teichmullerSubgroupOrbitProjection K H hKH) := by
  sorry