-- def_level3_subgroup: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_level3_subgroup_ab0ba66a) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti.SurfaceGroup TauCeti.SurfaceGroup.Orientable

def mcgOuterOnAut (g : ℕ) : orientableAutSubgroup g →* MulAut.OutAut (Orientable g 0) :=
  (MulAut.outAutMk (Orientable g 0)).comp (orientableAutSubgroup g).subtype

theorem mcgOuterOnAut_ker (g : ℕ) : (mcgOuterOnAut g).ker = innerAutSubgroup g := by
  rw [mcgOuterOnAut, ← MonoidHom.comap_ker, MulAut.ker_outAutMk]
  rfl

/-- The orientation-preserving mapping class group included in the peripheral outer group of the closed surface. -/
noncomputable def mcgPeripheralOuterHom (g : ℕ) : MappingClassGroup g →* peripheralOuterSubgroup g 0 :=
  (QuotientGroup.lift (innerAutSubgroup g) (mcgOuterOnAut g)
    (mcgOuterOnAut_ker g ▸ le_rfl)).codRestrict _ (by
      intro x
      induction x using QuotientGroup.induction_on with
      | _ x =>
        change MulAut.outAutMk (Orientable g 0) x.val ∈ peripheralOuterSubgroup g 0
        apply (outAutMk_mem_peripheralOuterSubgroup_iff x.val).2
        simp [peripheralSubgroupFamily])

theorem mcgPeripheralOuterHom_injective (g : ℕ) : Function.Injective (mcgPeripheralOuterHom g) := by
  have hker := (mcgOuterOnAut_ker g).symm
  have hlift := (QuotientGroup.injective_lift_iff (innerAutSubgroup g) (mcgOuterOnAut g)
    hker.le).mpr hker
  intro left right heq
  exact hlift (congrArg Subtype.val heq)

/-- The kernel of the mapping class group action on first homology modulo `3`. -/
noncomputable def level3Subgroup (g : ℕ) : Subgroup (MappingClassGroup g) :=
  ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) 3).comap
    (cappedHomologyRep g 0)).comap (mcgPeripheralOuterHom g)

theorem level3Subgroup_normal (g : ℕ) :
    level3Subgroup g =
      ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) 3).comap
        (cappedHomologyRep g 0)).comap (mcgPeripheralOuterHom g) := rfl

theorem level3Subgroup_finiteIndex (g : ℕ) (x : MappingClassGroup g) :
    x ∈ level3Subgroup g ↔ cappedHomologyRep g 0 (mcgPeripheralOuterHom g x) ∈
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) 3 := Iff.rfl

theorem level3Subgroup_isNormal (g : ℕ) : (level3Subgroup g).Normal := by
  letI := (normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod
    (g := g) (r := 0) (ℓ := 3) (Nat.zero_le 1) le_rfl).1
  exact Subgroup.normal_comap (mcgPeripheralOuterHom g)

theorem level3Subgroup_hasFiniteIndex (g : ℕ) : (level3Subgroup g).FiniteIndex := by
  letI := (normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod
    (g := g) (r := 0) (ℓ := 3) (Nat.zero_le 1) le_rfl).2.1
  rw [level3Subgroup]
  infer_instance

theorem level3Subgroup_isMulTorsionFree (g : ℕ) : IsMulTorsionFree (level3Subgroup g) := by
  letI := isMulTorsionFree_comap_principalCongruenceSubgroupZMod
    (g := g) (r := 0) (ℓ := 3) (Nat.zero_le 1) le_rfl
  exact Function.Injective.isMulTorsionFree ((mcgPeripheralOuterHom g).subgroupComap _)
    ((mcgPeripheralOuterHom g).subgroupComap_injective _ (mcgPeripheralOuterHom_injective g))