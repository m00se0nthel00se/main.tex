-- def_dehn_twist: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_dehn_twist_b3b13739) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson UpperHalfPlane TauCeti.SurfaceGroup
open scoped MatrixGroups

/-- A positive (left) annular twist, expressed on the universal cover of the reference
surface. In oriented logarithmic coordinates `z = x + iy` on a lifted collar of
height `r`, the left unit shear is `z ↦ z − y/r`, modulo unit translations.
The deck transformation for translation by one represents the unoriented core `c`. -/
def IsPositiveDehnTwist {g : ℕ} (hg : 2 ≤ g) (c : Curve g)
    (T : WeilPetersson.MappingClassGroup g) : Prop :=
  let Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg
  let e := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroupMulEquiv hg
  ∃ (a : {v : Orientable g 0 // IsEssentialElement v})
    (ψ : orientableAutSubgroup g) (F : ℍ ≃ₜ ℍ) (r : ℝ) (u : ℂ → ℍ),
    Quotient.mk (unorientedConjSetoid g 0) a = c.val.toEssentialCurve ∧
    QuotientGroup.mk' (innerAutSubgroup g) ψ = T ∧
    IsOrientationPreservingHomeomorph F ∧
    (∀ (γ : Γ) (p : ℍ), F (γ.val • p) = (e.symm (ψ.val (e γ))).val • F p) ∧
    0 < r ∧
    let B : Set ℂ := {z | z.im ∈ Set.Icc 0 r}
    ContinuousOn u B ∧ Set.InjOn u B ∧
    DifferentiableOn ℂ (fun z => (u z : ℂ)) {z | z.im ∈ Set.Ioo 0 r} ∧
    (∀ z ∈ B, u (z + 1) = (e.symm a.val).val • u z) ∧
    (∀ z ∈ B, ∀ w ∈ B,
      (∃ γ : Γ, γ.val • u z = u w) ↔ ∃ n : ℤ, w = z + (n : ℂ)) ∧
    (∀ z ∈ B, ∃ γ : Γ, γ.val • F (u z) = u (z - (↑(z.im / r) : ℂ))) ∧
    (∀ p : ℍ, (¬ ∃ z ∈ B, ∃ γ : Γ, γ.val • u z = p) →
      ∃ γ : Γ, γ.val • F p = p)

/-- A mapping class specified by the positive annular twist about `c`. -/
structure DehnTwistData {g : ℕ} (c : Curve g) where
  mappingClass : WeilPetersson.MappingClassGroup g
  isPositive (hg : 2 ≤ g) : IsPositiveDehnTwist hg c mappingClass

/-- Builder for the positive Dehn twist about a curve. -/
noncomputable def dehnTwistData {g : ℕ} (c : Curve g) : DehnTwistData c := sorry

/-- The positive (left) Dehn twist `T_c` in the mapping class group. -/
noncomputable def dehnTwist {g : ℕ} (c : Curve g) : WeilPetersson.MappingClassGroup g :=
  (dehnTwistData c).mappingClass