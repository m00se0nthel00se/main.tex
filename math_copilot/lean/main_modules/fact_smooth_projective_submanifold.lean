-- fact_smooth_projective_submanifold: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_smooth_projective_submanifold_3bca3176) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- An ambient holomorphic chart flattening a projective subset, together with its
restriction to the subset in the first `dim` coordinates. -/
structure QPProjectiveSubmanifoldChart (n : ℕ)
    (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) where
  dim : ℕ
  dim_le : dim ≤ n
  U : TopologicalSpace.Opens (Projectivization ℂ (Fin (n + 1) → ℂ))
  V : TopologicalSpace.Opens (Fin n → ℂ)
  flatten : Diffeomorph (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, Fin n → ℂ)) U V ⊤
  flatten_zero : ∀ u : U, u.val ∈ Z ↔ ∀ j : Fin n, dim ≤ j.val → (flatten u).val j = 0
  intrinsic : OpenPartialHomeomorph Z (Fin dim → ℂ)
  intrinsic_source : intrinsic.source = Subtype.val ⁻¹' (U : Set _)
  intrinsic_apply : ∀ (z : Z) (hz : z.val ∈ U) (j : Fin dim),
    intrinsic z j = (flatten ⟨z.val, hz⟩).val (Fin.castLE dim_le j)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/- The algebraic input: local homogeneous equations of the expected codimension
with surjective cone Jacobian at the given complex point. -/
open TauCeti Projectivization in
theorem qpSmoothProjective_local_polynomial_rank (C : QPCompactification S) (hs : C.IsSmooth)
    (x : C.analyticSpace) :
    ∃ (d : ℕ) (_ : d ≤ C.N) (i : Fin (C.N + 1))
      (V : TopologicalSpace.Opens (Projectivization ℂ (Fin (C.N + 1) → ℂ)))
      (p : Fin (C.N - d) → MvPolynomial (Fin (C.N + 1)) ℂ)
      (degrees : Fin (C.N - d) → ℕ),
      (d : WithBot ℕ∞) = ringKrullDim (C.Xbar_alg.presheaf.stalk (C.kappa.symm x).point) ∧
      (∀ j, (p j).IsHomogeneous (degrees j)) ∧
      C.ambientMap x ∈ V ∧ (V : Set _) ⊆ affineOpen (K := ℂ) i ∧
      (∀ z ∈ V, z ∈ qpProjectiveZeroLocus C.equations ↔ z ∈ complexProjectiveZeroLocus p) ∧
      Function.Surjective (jacobiMatrixAt p (C.ambientMap x).rep).mulVec := by
  sorry

open TauCeti Projectivization in
/-- Restrict the library's projective slice chart to a neighborhood on which the
local equations agree with the given projective subset. The slice and analyticity
properties come from `isSliceChart_complexProjectiveZeroLocusSliceChart`,
`contMDiffOn_complexProjectiveZeroLocusSliceChart` and
`contMDiffOn_complexProjectiveZeroLocusSliceChart_symm`. -/
theorem qpProjective_local_slice_chart {n c : ℕ}
    {Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ))}
    {L : Projectivization ℂ (Fin (n + 1) → ℂ)} {i : Fin (n + 1)}
    {p : Fin c → MvPolynomial (Fin (n + 1)) ℂ} {degrees : Fin c → ℕ}
    (V : TopologicalSpace.Opens (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (hV : L ∈ V) (hagree : ∀ z ∈ V, z ∈ Z ↔ z ∈ complexProjectiveZeroLocus p)
    (hp : ∀ j, (p j).IsHomogeneous (degrees j)) (hL : L ∈ complexProjectiveZeroLocus p)
    (hi : L ∈ affineOpen i) (hrank : Function.Surjective (jacobiMatrixAt p L.rep).mulVec) :
    let e := (complexProjectiveZeroLocusSliceChart hp hL hi hrank).restrOpen (V : Set _) V.isOpen
    L ∈ e.source ∧
      IsSliceChart e
        ((Set.univ : Set (Fin (n - Fintype.card (Fin c)) → ℂ)) ×ˢ ({0} : Set (Fin c → ℂ))) Z ∧
      ContMDiffOn 𝓘(ℂ, Fin n → ℂ)
        𝓘(ℂ, (Fin (n - Fintype.card (Fin c)) → ℂ) × (Fin c → ℂ)) ω e e.source ∧
      ContMDiffOn 𝓘(ℂ, (Fin (n - Fintype.card (Fin c)) → ℂ) × (Fin c → ℂ))
        𝓘(ℂ, Fin n → ℂ) ω e.symm e.target := by
  sorry

/-- The projective slice charts give local submanifold charts of the stalk dimension. -/
theorem qpSmoothProjective_submanifold (C : QPCompactification S) (hs : C.IsSmooth)
    (x : C.analyticSpace) :
    ∃ c : QPProjectiveSubmanifoldChart C.N (qpProjectiveZeroLocus C.equations),
      C.ambientMap x ∈ c.U ∧
      (c.dim : WithBot ℕ∞) = ringKrullDim (C.Xbar_alg.presheaf.stalk (C.kappa.symm x).point) := by
  sorry

set_option maxHeartbeats 1600000 in
theorem qpSmoothProjective_holomorphic_iff (C : QPCompactification S) (hs : C.IsSmooth)
    {F B : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace B] [ChartedSpace F B] [IsManifold (𝓘(ℂ, F)) ⊤ B]
    (f : B → C.analyticSpace) :
    (Continuous f ∧ ∀ c : QPProjectiveSubmanifoldChart C.N (qpProjectiveZeroLocus C.equations),
      MDifferentiableOn (𝓘(ℂ, F)) (𝓘(ℂ, Fin c.dim → ℂ))
        (fun b => c.intrinsic (f b)) (f ⁻¹' c.intrinsic.source)) ↔ C.IsHolomorphic (F := F) f := by
  sorry