-- fact_harer_ivanov: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_harer_ivanov_5bbc66f4) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory Limits

/-- The left regular representation on the integral group ring. -/
noncomputable def integralRegularRep (G : Type) [Group G] : Rep ℤ G :=
  Rep.of (Representation.ofMulAction ℤ G G)

/-- Type FP over the integers: the trivial module has a finite resolution by
finitely generated projective modules over the integral group ring. -/
def GroupTypeFP (G : Type*) [Group G] : Prop :=
  ∃ P : ProjectiveResolution (Rep.trivial ℤ G ℤ),
    (∀ n, Module.Finite (MonoidAlgebra ℤ G)
      ((Rep.equivalenceModuleMonoidAlgebra (k := ℤ) (G := G)).functor.obj (P.complex.X n))) ∧
    ∃ N : ℕ, ∀ n > N, IsZero (P.complex.X n)

/-- The underlying integral module of the dualizing cohomology in degree `d`. -/
noncomputable def integralDualizingModule (G : Type) [Group G] (d : ℕ) : ModuleCat ℤ :=
  groupCohomology (integralRegularRep G) d

/-- The integral group-ring cohomology characterization of a duality group. -/
def IsIntegralDualityGroup (G : Type) [Group G] (d : ℕ) : Prop :=
  GroupTypeFP G ∧
    (∀ k : ℕ, k ≠ d → Subsingleton (groupCohomology (integralRegularRep G) k)) ∧
    IsAddTorsionFree (integralDualizingModule G d) ∧
    Nontrivial (integralDualizingModule G d)

/-- Harer's duality theorem for torsion-free finite-index subgroups. -/
theorem mcg_finiteIndex_isIntegralDualityGroup {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex]
    [IsMulTorsionFree H] : IsIntegralDualityGroup H (4 * g - 5) := by sorry

theorem mcg_finiteIndex_typeFP {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex]
    [IsMulTorsionFree H] : GroupTypeFP H := by sorry

theorem mcg_finiteIndex_integralRegular_cohomology_vanishes {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex]
    [IsMulTorsionFree H] {k : ℕ} (hk : k ≠ 4 * g - 5) :
    Subsingleton (groupCohomology (integralRegularRep H) k) := by sorry

theorem mcg_finiteIndex_dualizingModule_torsionFree {g : ℕ} (hg : 2 ≤ g)
    (H : Subgroup (WeilPetersson.MappingClassGroup g)) [H.FiniteIndex]
    [IsMulTorsionFree H] : IsAddTorsionFree (integralDualizingModule H (4 * g - 5)) := by sorry