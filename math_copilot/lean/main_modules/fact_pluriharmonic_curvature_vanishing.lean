-- fact_pluriharmonic_curvature_vanishing: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_pluriharmonic_curvature_vanishing_48f692ee) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open TauCeti Manifold Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-- Siu's curvature density vanishes pointwise for smooth pluriharmonic maps
between Kähler manifolds, with no curvature sign or compactness assumption. -/
theorem siu_curvatureDensity_eq_zero_of_pluriharmonic
    {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : Y => TangentSpace 𝓘(ℝ, F) y)]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (targetForm : SmoothTwoForm 𝓘(ℝ, F) Y)
    (_htarget : IsSiuKahlerMetric (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) targetForm)
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (_hpluri : IsKahlerPluriharmonicMap (E := E) (F := F) u)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ)) :
    ∀ x, siuCurvatureDensity form (RiemannianBundle.g (E := fun y : Y => TangentSpace 𝓘(ℝ, F) y)) u e b x = 0 := by
  sorry