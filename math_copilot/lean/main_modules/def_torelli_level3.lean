-- def_torelli_level3: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_torelli_level3_52013fbe) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti Manifold Matrix UpperHalfPlane TauCeti.SurfaceGroup
open scoped Manifold MatrixGroups

/-- Transfer the library's level-three congruence theorem along the inclusion
of the mapping class group into the peripheral outer automorphism group. -/
theorem levelThreeTorelliSubgroupProperties (g : ℕ) :
    (level3Subgroup g).FiniteIndex ∧ IsMulTorsionFree (level3Subgroup g) := by
  rw [level3Subgroup_normal g]
  let K := (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) 3).comap
    (Orientable.cappedHomologyRep g 0)
  have hK := Orientable.normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod
    (g := g) (r := 0) (ℓ := 3) (Nat.zero_le 1) le_rfl
  letI : K.FiniteIndex := hK.2.1
  letI : IsMulTorsionFree K := hK.2.2
  let ι := mcgPeripheralOuterHom g
  change (K.comap ι).FiniteIndex ∧ IsMulTorsionFree (K.comap ι)
  refine ⟨inferInstance, ?_⟩
  let f : K.comap ι →* K := (ι.comp (K.comap ι).subtype).codRestrict K
    (fun x => x.property)
  apply Function.Injective.isMulTorsionFree f
  intro a b h
  exact Subtype.ext (mcgPeripheralOuterHom_injective g (congrArg Subtype.val h))

/-- The normalized period matrix of the curve uniformized by `S`. On the simply
connected upper half-plane the normalized holomorphic differentials have primitives
`F i`; their increments under marked deck transformations are their periods. -/
def IsTorelliPeriodMatrix {g : ℕ} (S : MarkedClosedSurface g)
    (Z : SiegelUpperHalfSpace (Fin g)) : Prop :=
  ∃ F : Fin g → ℂ → ℂ,
    (∀ i, DifferentiableOn ℂ (F i) {z : ℂ | 0 < z.im}) ∧
    (∀ i (γ : S.group) (z w : ℍ),
      F i (↑((γ : PSL(2, ℝ)) • z) : ℂ) - F i (z : ℂ) =
      F i (↑((γ : PSL(2, ℝ)) • w) : ℂ) - F i (w : ℂ)) ∧
    ∀ i j (z : ℍ),
      F i (↑((S.marking (Orientable.a g 0 j) : PSL(2, ℝ)) • z) : ℂ) - F i (z : ℂ) =
        (if i = j then 1 else 0) ∧
      F i (↑((S.marking (Orientable.b g 0 j) : PSL(2, ℝ)) • z) : ℂ) - F i (z : ℂ) =
        Z.val i j

/-- The level-three Torelli morphism, with its algebraic realization. The
normalized period matrix represents the Jacobian with its canonical principal
polarization; the integral marking gives the level structure by reduction
modulo three, and the target projection forgets the choice of integral lift.
The algebraic realization transports the classical Torelli morphism of fine
moduli schemes to the indicated quasiprojective models. -/
noncomputable def levelThreeTorelli (g : ℕ) (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := @teichmullerSubgroupChartedSpace g _
    letI := @teichmullerSubgroupIsManifold g _
    letI := @teichmullerSubgroupConnectedSpace g _
    letI := (levelThreeTorelliSubgroupProperties g).1
    letI := (levelThreeTorelliSubgroupProperties g).2
    let Q := (exists_compatible_moduliQuasiProjectiveStructures g hg).choose
    { j : teichmullerSubgroupQuotient (level3Subgroup g) → SiegelLevelThree g //
      IsAlgebraicMap (.ofQuasiProjective (Q (level3Subgroup g)))
        (.ofQuasiProjective (siegelLevelThreeQuasiProjective g)) j ∧
      ∀ S : MarkedClosedSurface g, ∃ Z : SiegelUpperHalfSpace (Fin g),
        IsTorelliPeriodMatrix S Z ∧
        j (teichmullerSubgroupProjection (level3Subgroup g) (mkTeichmuller S)) =
          siegelLevelThreeProjection g Z } :=
  sorry