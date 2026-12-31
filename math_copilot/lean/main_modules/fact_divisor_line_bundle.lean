-- fact_divisor_line_bundle: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_divisor_line_bundle_00477cd7) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Manifold

universe u v

/-- A reduced defining equation for a smooth hypersurface: a holomorphic equation
whose differential does not vanish on the zero locus. -/
def IsReducedHypersurfaceEquation {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    (D U : Set M) (f : M → ℂ) : Prop :=
  IsOpen U ∧ MDifferentiableOn (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ) f U ∧
    (∀ x ∈ U, f x = 0 ↔ x ∈ D) ∧
    (∀ x ∈ U ∩ D, mfderiv (modelWithCornersSelf ℂ E)
      (modelWithCornersSelf ℂ ℂ) f x ≠ 0)

/-- A holomorphic line bundle presented by an open atlas of local frames. The
transition scalar multiplies the second frame relative to the first. -/
structure HolomorphicLineBundleAtlas (E : Type u) (M : Type v) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] where
  Fiber : M → Type
  frameLinear : ∀ x, AddCommGroup (Fiber x)
  frameModule : ∀ x, @Module ℂ (Fiber x) _ (frameLinear x).toAddCommMonoid
  Index : Type v
  domain : Index → Set M
  isOpen_domain : ∀ i, IsOpen (domain i)
  covers : ∀ x, ∃ i, x ∈ domain i
  frame : ∀ i x, x ∈ domain i → letI := frameLinear x; letI := frameModule x; ℂ ≃ₗ[ℂ] Fiber x
  transition : Index → Index → M → ℂ
  holomorphic_transition : ∀ i j, MDifferentiableOn (modelWithCornersSelf ℂ E)
    (modelWithCornersSelf ℂ ℂ) (transition i j) (domain i ∩ domain j)
  transition_ne_zero : ∀ i j x, x ∈ domain i ∩ domain j → transition i j x ≠ 0
  transition_frame : ∀ i j x (hi : x ∈ domain i) (hj : x ∈ domain j) (z : ℂ),
    frame j x hj z = frame i x hi (transition i j x * z)

/-- The divisor line bundle with its canonical holomorphic section, presented in
frames indexed by reduced defining equations. The last identity specifies the
holomorphic extension of the quotient of equations to the entire overlap. -/
theorem exists_divisor_line_bundle {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ M] (D : Set M) (hD : IsClosed D)
    (hs : ∀ x ∈ D, ∃ U f, x ∈ U ∧ IsReducedHypersurfaceEquation (E := E) D U f) :
    ∃ (L : HolomorphicLineBundleAtlas E M) (σ : ∀ x, L.Fiber x) (f : L.Index → M → ℂ),
      (∀ x, letI := L.frameLinear x; σ x = 0 ↔ x ∈ D) ∧
      (∀ i, IsReducedHypersurfaceEquation (E := E) D (L.domain i) (f i)) ∧
      (∀ i x (hx : x ∈ L.domain i), σ x = L.frame i x hx (f i x)) ∧
      (∀ U g, IsReducedHypersurfaceEquation (E := E) D U g →
        ∃ i, L.domain i = U ∧ f i = g) ∧
      (∀ i j x, x ∈ L.domain i ∩ L.domain j →
        L.transition i j x * f j x = f i x) := by
  sorry