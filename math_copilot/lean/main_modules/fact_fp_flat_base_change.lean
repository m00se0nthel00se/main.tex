-- fact_fp_flat_base_change: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_fp_flat_base_change_53614da1) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open CategoryTheory Limits
open scoped TensorProduct

universe u v w w'

/-- The integral regular representation tensored with `A`, on which the group
acts trivially. Universe lifts transport the ring and group along their canonical
equivalences, since `groupCohomology` puts the ring, group, and carrier in one universe. -/
noncomputable def integralRegularTensorRep (G : Type u) [Group G]
    (A : Type v) [AddCommGroup A] [Module ℤ A] :
    Rep (ULift.{max u v} ℤ) (ULift.{v} G) :=
  Rep.of (X := MonoidAlgebra (ULift.{max u v} ℤ) (ULift.{v} G) ⊗[ULift.{max u v} ℤ] A)
    ((Representation.ofMulAction (ULift.{max u v} ℤ) (ULift.{v} G) (ULift.{v} G)).tprod
      (Representation.trivial (ULift.{max u v} ℤ) (ULift.{v} G) A))

/-- In each degree, integral group cohomology of a type FP group preserves
filtered colimits of integral group modules. The type FP hypothesis is written
as a bounded finitely generated projective resolution in the universe of `G`.
The scalar lift is for universe compatibility with `groupCohomology.functor`. -/
theorem groupCohomology_preservesFilteredColimits_of_typeFP
    (G : Type u) [Group G]
    (hG : ∃ (P : ProjectiveResolution (Rep.trivial ℤ G (ULift.{u} ℤ))) (N : ℕ),
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X n).ρ.asModule) ∧
      ∀ n, N < n → IsZero (P.complex.X n))
    (d : ℕ) :
    PreservesFilteredColimitsOfSize.{w', w}
      (groupCohomology.functor (ULift.{u} ℤ) G d ⋙
        ModuleCat.restrictScalars (ULift.ringEquiv (R := ℤ)).symm.toRingHom) := by sorry

/-- Flat integral base change for cohomology with regular coefficients of a
 type FP group. -/
theorem groupCohomology_integral_regular_flat_baseChange
    (G : Type u) [Group G]
    (hG : ∃ (P : ProjectiveResolution (Rep.trivial ℤ G (ULift.{u} ℤ))) (N : ℕ),
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X n).ρ.asModule) ∧
      ∀ n, N < n → IsZero (P.complex.X n))
    (d : ℕ) (A : Type v) [AddCommGroup A] [Module ℤ A] [Module.Flat ℤ A] :
    Nonempty (groupCohomology (integralRegularTensorRep G A) d ≃ₗ[ℤ]
      (groupCohomology (Rep.of (Representation.ofMulAction (ULift.{u} ℤ) G G)) d ⊗[ℤ] A)) := by sorry

/-- Real base change for regular coefficients of a type FP group. The copies
of `ℝ` and `ℤ` are lifted to the universe of `G` to apply `groupCohomology`. -/
theorem groupCohomology_real_regular_baseChange
    (G : Type u) [Group G]
    (hG : ∃ (P : ProjectiveResolution (Rep.trivial ℤ G (ULift.{u} ℤ))) (N : ℕ),
      (∀ n, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X n).ρ.asModule) ∧
      ∀ n, N < n → IsZero (P.complex.X n))
    (d : ℕ) :
    Nonempty (groupCohomology (Rep.of (Representation.ofMulAction (ULift.{u} ℝ) G G)) d ≃ₗ[ℤ]
      (groupCohomology (Rep.of (Representation.ofMulAction (ULift.{u} ℤ) G G)) d ⊗[ℤ] ℝ)) := by sorry