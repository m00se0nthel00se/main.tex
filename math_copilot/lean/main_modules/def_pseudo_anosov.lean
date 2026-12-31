-- def_pseudo_anosov: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_pseudo_anosov_53783a12) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson UpperHalfPlane TauCeti.UpperHalfPlane Filter Topology
open scoped MatrixGroups

/-- In the given source and target charts, the germ of `f` at `x` has the prescribed
linear part up to a common sign and an arbitrary translation. -/
def IsPseudoAnosovAffineIn (c d : OpenPartialHomeomorph ℍ ℂ)
    (f : ℍ → ℍ) (L : ℂ → ℂ) (x : ℍ) : Prop :=
  ∃ s b : ℂ, (s = 1 ∨ s = -1) ∧
    ∀ᶠ y in 𝓝 x, d (f y) = s * L (c y) + b

/-- A half-translation atlas upstairs. The real and imaginary coordinates give the two
transverse measured foliations. At each singularity the punctured chart has natural
coordinates given, up to translation and sign, by local branches of `z^(k/2)`. -/
def IsPseudoAnosovFlatAtlas (S : Set ℍ) (A : Set (OpenPartialHomeomorph ℍ ℂ)) : Prop :=
  (∀ c ∈ A, Disjoint c.source S) ∧
  (∀ x ∉ S, ∃ c ∈ A, x ∈ c.source) ∧
  (∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source ∩ d.source,
    IsPseudoAnosovAffineIn c d id id x) ∧
  (∀ x ∈ S, ∃ (e : OpenPartialHomeomorph ℍ ℂ) (k : ℕ),
    x ∈ e.source ∧ e x = 0 ∧ 3 ≤ k ∧ e.source ∩ S = {x} ∧
    ∀ c ∈ A, ∀ y ∈ c.source ∩ e.source, ∃ b : ℂ,
      ∀ᶠ z in 𝓝 y, (c z - b)^2 = (e z)^k)

/-- A class represented by a pseudo-Anosov homeomorphism of the closed surface.
The lifted homeomorphism induces the given outer automorphism and expands one of the
flat coordinates while contracting the other by the reciprocal factor. The deck action
preserves the half-translation structure, so the measured foliations descend. -/
@[irreducible] def IsPseudoAnosov {g : ℕ} (γ : MappingClassGroup g) : Prop :=
  ∃ (hg : 2 ≤ g) (φ : orientableAutSubgroup g) (f : ℍ ≃ₜ ℍ)
    (S : Set ℍ) (A : Set (OpenPartialHomeomorph ℍ ℂ)) (r : ℝ),
    QuotientGroup.mk' (innerAutSubgroup g) φ = γ ∧
    IsOrientationPreservingHomeomorph f ∧
    (∀ (δ : hyperbolicSurfaceGroup hg) (x : ℍ),
      f (δ.val • x) =
        ((hyperbolicSurfaceGroupMulEquiv hg).symm
          (φ.val (hyperbolicSurfaceGroupMulEquiv hg δ))).val • f x) ∧
    IsPseudoAnosovFlatAtlas S A ∧ 1 < r ∧
    (∀ (δ : hyperbolicSurfaceGroup hg) (x : ℍ), δ.val • x ∈ S ↔ x ∈ S) ∧
    (∀ (δ : hyperbolicSurfaceGroup hg), ∀ c ∈ A, ∀ d ∈ A,
      ∀ x ∈ c.source, δ.val • x ∈ d.source →
        IsPseudoAnosovAffineIn c d (fun y => δ.val • y) id x) ∧
    (∀ x : ℍ, f x ∈ S ↔ x ∈ S) ∧
    (∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source, f x ∈ d.source →
      IsPseudoAnosovAffineIn c d f (fun z => Complex.mk (r * z.re) (r⁻¹ * z.im)) x)