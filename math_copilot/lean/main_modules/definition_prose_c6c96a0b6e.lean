-- definition_prose_c6c96a0b6e: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff BigOperators TauCeti TauCeti.ComplexManifold
open Bundle

/-- A smooth map is pluriharmonic when its composition with every holomorphic disk
(or, equivalently, every holomorphic map from an open subset of the complex plane)
is harmonic for the Euclidean source metric and the given target metric. In the Kähler
setting the latter is the metric of the target Kähler form. This test does not use
 the source Kähler form and has no lower dimension cutoff. The equivalence with the
 mixed exterior covariant derivative equation belongs to the Kähler calculus. -/
def IsKahlerPluriharmonicMap {E F M Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ∞ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    (u : M → Y) : Prop :=
  ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞ u ∧
    ∀ (U : TopologicalSpace.Opens ℂ) (φ : U → M),
      MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) φ →
      TauCeti.Manifold.IsHarmonicMap (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ F) (u ∘ φ)

theorem IsPluriharmonicMap.isHarmonicMap_comp {E F M Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ∞ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (modelWithCornersSelf ℂ F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ F) 1 F
      (fun y : Y => TangentSpace (modelWithCornersSelf ℝ F) y)]
    {u : M → Y} (h : IsKahlerPluriharmonicMap (E := E) (F := F) u)
    {U : TopologicalSpace.Opens ℂ} {φ : U → M}
    (hφ : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ E) φ) :
    TauCeti.Manifold.IsHarmonicMap (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ F) (u ∘ φ) :=
  h.2 U φ hφ

/-- Wirtinger differentiation of a local scalar coefficient, with the two summands
 indexing holomorphic and antiholomorphic directions respectively. The arguments
 `e j` are the complex coordinate frame vectors. -/
noncomputable def pluriharmonicWirtinger {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (e : ι → V) (f : V → ℂ) (x : V) : ι ⊕ ι → ℂ :=
  Sum.elim
    (fun j => (fderiv ℝ f x (e j) - Complex.I * fderiv ℝ f x (Complex.I • e j)) / 2)
    (fun j => (fderiv ℝ f x (e j) + Complex.I * fderiv ℝ f x (Complex.I • e j)) / 2)

/-- Local coefficients of the `T^{1,0}Y` component of the differential of the
coordinate expression of `u`. Restrict the direction to `inl` for `∂u` and to
`inr` for `∂̄u`. -/
noncomputable def pluriharmonicDifferential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι α : Type*} (e : ι → V) (u : V → α → ℂ) (x : V) (d : ι ⊕ ι) (a : α) : ℂ :=
  pluriharmonicWirtinger e (fun y => u y a) x d

/-- Pull back the target Levi-Civita connection in a holomorphic coordinate frame.
 `Γ y c a b` is the coefficient of `e_b` in `∇_(e_c) e_a`; the connection has
 no antiholomorphic matrix coefficients in that frame before pullback. -/
noncomputable def pluriharmonicPullbackConnection {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι α : Type*} [Fintype α]
    (e : ι → V) (u : V → α → ℂ) (Γ : (α → ℂ) → α → α → α → ℂ)
    (x : V) (d : ι ⊕ ι) (a b : α) : ℂ :=
  ∑ c, pluriharmonicDifferential e u x d c * Γ (u x) c a b

/-- A local directional covariant derivative of the coefficients of an `E'`-valued form.
Antisymmetrization in the form slots gives exterior covariant differentiation;
 the type of the added covector selects `∂_{E'}` or `∂̄_{E'}`. -/
noncomputable def pluriharmonicCovariantDerivative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι α : Type*} [Fintype α]
    (e : ι → V) (A : V → (ι ⊕ ι) → α → α → ℂ) (s : V → α → ℂ)
    (x : V) (d : ι ⊕ ι) (b : α) : ℂ :=
  pluriharmonicWirtinger e (fun y => s y b) x d + ∑ a, A x d a b * s x a

/-- The `(j, bar k)` coefficient of `∂_{E'} ∂̄u`, in a local holomorphic
 coordinate frame. -/
noncomputable def pluriharmonicMixedDerivative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι α : Type*} [Fintype α]
    (e : ι → V) (u : V → α → ℂ) (Γ : (α → ℂ) → α → α → α → ℂ)
    (x : V) (j k : ι) (b : α) : ℂ :=
  pluriharmonicCovariantDerivative e (pluriharmonicPullbackConnection e u Γ)
    (fun y a => pluriharmonicDifferential e u y (Sum.inr k) a) x (Sum.inl j) b

/-- Local vanishing of the mixed exterior covariant derivative. -/
def PluriharmonicMixedDerivativeVanishesOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι α : Type*} [Fintype α]
    (e : ι → V) (u : V → α → ℂ) (Γ : (α → ℂ) → α → α → α → ℂ) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ j k b, pluriharmonicMixedDerivative e u Γ x j k b = 0

/-- The local Hermitian pairing of bundle-valued forms, linear in the first form.
 `wedgeConj` is scalar wedge product with the conjugate of the second form. -/
noncomputable def pluriharmonicFormPairing {α P Q R : Type*} [Fintype α]
    [AddCommMonoid R] [SMul ℂ R] (h : α → α → ℂ) (wedgeConj : P → Q → R)
    (ψ : α → P) (ξ : α → Q) : R :=
  ∑ a, ∑ b, h a b • wedgeConj (ψ a) (ξ b)