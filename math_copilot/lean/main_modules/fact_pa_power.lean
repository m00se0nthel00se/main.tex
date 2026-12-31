-- fact_pa_power: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_pa_power_ad337027) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson UpperHalfPlane TauCeti.UpperHalfPlane

/-- Unfolding in the half-translation atlas presentation: the real and imaginary
coordinates give the transverse measured foliations, with transverse measures
scaled by `r` and `r⁻¹`, respectively. -/
theorem isPseudoAnosov_iff {g : ℕ} {f : MappingClassGroup g} :
    IsPseudoAnosov f ↔
      ∃ (hg : 2 ≤ g) (φ : orientableAutSubgroup g) (F : ℍ ≃ₜ ℍ)
        (S : Set ℍ) (A : Set (OpenPartialHomeomorph ℍ ℂ)) (r : ℝ),
        QuotientGroup.mk' (innerAutSubgroup g) φ = f ∧
        IsOrientationPreservingHomeomorph F ∧
        (∀ (δ : hyperbolicSurfaceGroup hg) (x : ℍ),
          F (δ.val • x) =
            ((hyperbolicSurfaceGroupMulEquiv hg).symm
              (φ.val (hyperbolicSurfaceGroupMulEquiv hg δ))).val • F x) ∧
        IsPseudoAnosovFlatAtlas S A ∧ 1 < r ∧
        (∀ (δ : hyperbolicSurfaceGroup hg) (x : ℍ), δ.val • x ∈ S ↔ x ∈ S) ∧
        (∀ (δ : hyperbolicSurfaceGroup hg), ∀ c ∈ A, ∀ d ∈ A,
          ∀ x ∈ c.source, δ.val • x ∈ d.source →
            IsPseudoAnosovAffineIn c d (fun y => δ.val • y) id x) ∧
        (∀ x : ℍ, F x ∈ S ↔ x ∈ S) ∧
        (∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source, F x ∈ d.source →
          IsPseudoAnosovAffineIn c d F (fun z => Complex.mk (r * z.re) (r⁻¹ * z.im)) x) := by
  sorry