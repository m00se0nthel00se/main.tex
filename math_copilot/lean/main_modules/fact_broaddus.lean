-- fact_broaddus: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_broaddus_9b5b6333) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory AlgebraicTopology TauCeti
open scoped TensorProduct

/-- The curve complex, with nonempty finite multicurves as faces. -/
noncomputable def curveSimplicialComplex (g : ℕ) : AbstractSimplicialComplex (Curve g) where
  faces := {s | s.Nonempty ∧ IsMulticurve s}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, Set.Pairwise.mono (Finset.coe_subset.mpr hts) hs.2⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    simp [IsMulticurve]

/-- The geometric realization of the curve complex with its weak topology. -/
abbrev CurveComplexRealization (g : ℕ) := (curveSimplicialComplex g).Realization

/-- Reduced integral homology of the curve complex. -/
noncomputable def curveComplexReducedHomology (g n : ℕ) : ModuleCat ℤ :=
  (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) n).obj (TopCat.of (CurveComplexRealization g))

/-- The integral Steinberg module. -/
noncomputable abbrev SteinbergModule (g : ℕ) := curveComplexReducedHomology g (2 * g - 2)

/-- Harer's homotopy-type theorem. -/
theorem curveComplex_homotopyEquiv_wedge_spheres (g : ℕ) (hg : 2 ≤ g) :
    ∃ ι : Type, Nonempty ι ∧
      Nonempty (ContinuousMap.HomotopyEquiv (CurveComplexRealization g)
        (sphereWedge ι (2 * g - 2))) := by sorry

theorem curveComplex_reducedHomology_vanishes (g : ℕ) (hg : 2 ≤ g)
    (n : ℕ) (hn : n ≠ 2 * g - 2) : Subsingleton (curveComplexReducedHomology g n) := by sorry

theorem steinbergModule_free_nonzero (g : ℕ) (hg : 2 ≤ g) :
    Module.Free ℤ (SteinbergModule g) ∧ Nontrivial (SteinbergModule g) := by sorry

/-- The dualizing module with integral group-ring coefficients. -/
noncomputable def mappingClassDualizingModule {g : ℕ}
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) : ModuleCat ℤ :=
  groupCohomology (Rep.of (Representation.ofMulAction ℤ H H)) (4 * g - 5)

/-- The Harer–Ivanov identification of the dualizing module as an abelian group. -/
theorem mappingClassDualizingModule_equiv_steinberg {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H] :
    Nonempty (mappingClassDualizingModule H ≃ₗ[ℤ] SteinbergModule g) := by sorry

theorem mappingClassDualizingModule_free_nonzero {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H] :
    Module.Free ℤ (mappingClassDualizingModule H) ∧ Nontrivial (mappingClassDualizingModule H) := by sorry

theorem mappingClassDualizingModule_real_nonzero {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H] :
    Nontrivial (mappingClassDualizingModule H ⊗[ℤ] ℝ) := by sorry