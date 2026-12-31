-- fact_qp_kahler: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_qp_kahler_504bdbb1) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff TauCeti.ComplexManifold BigOperators
open TauCeti

/-- The affine-chart characterization of the Fubini–Study form, normalized by
 the local potential `log (1 + ∑ j, |z j|²)` with the convention `(i/2) ∂∂̄`. -/
def IsQPFubiniStudyForm {n : ℕ}
    (F : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n)) : Prop :=
  ∀ (k : Fin (n + 1)) (z u v : Fin n → ℂ),
    let q : (Fin n → ℂ) → ComplexProjectiveSpace n := (ComplexProjectiveSpace.affineChart k).symm
    let D := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) q z
    let d : ℂ := 1 + ∑ j, star (z j) * z j
    F.1 (q z) ![D u, D v] =
      ((∑ j, star (u j) * v j) / d -
        (∑ j, star (u j) * z j) * (∑ j, star (z j) * v j) / d ^ 2).im

/-- The analytification of a smooth quasiprojective complex variety embeds in
complex projective space as a complex submanifold, not necessarily closed, and
admits a Kähler form by restriction of the Fubini–Study form. -/
theorem SmoothQuasiProjectiveStructure.exists_kahler_form
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [ConnectedSpace M] (_S : SmoothQuasiProjectiveStructure E M) :
    ∃ (n : ℕ) (ι : M → ComplexProjectiveSpace n),
      Topology.IsEmbedding ι ∧
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ι ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ι x)) ∧
      ∃ (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞ ι)
        (F : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n))
        (form : SmoothTwoForm 𝓘(ℝ, E) M),
        IsQPFubiniStudyForm F ∧
        form = SmoothForm.mpullback ι hι F ∧
        form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  sorry