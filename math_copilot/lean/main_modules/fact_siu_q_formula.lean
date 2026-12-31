-- fact_siu_q_formula: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_siu_q_formula_b713e19f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open TauCeti Manifold Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold BigOperators

/-- The mixed component of `du(e_i) ∧ du(e_j)`, in the target holomorphic
coordinates used by `siuCurvatureDensity`. -/
noncomputable def siuMixedDifferentialTensor {M Y E F : Type*} {n m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Y] [ChartedSpace F Y]
    (u : M → Y) (e : E ≃L[ℂ] (Fin n → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (x : M) (i j : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ)
    (fun z => b (extChartAt 𝓘(ℂ, F) (u x) (u z))) x
  let v := fun k : Fin n => e.symm (Pi.single k 1)
  let A := fun (k : Fin n) (a : Fin m) => (L (v k) a - Complex.I * L (Complex.I • v k) a) / 2
  let B := fun (k : Fin n) (a : Fin m) => (L (v k) a + Complex.I * L (Complex.I • v k) a) / 2
  siuTestTensor (A i) (B j) (A j) (B i)

/-- In a unitary frame, the Siu curvature density is a positive multiple of
minus the sum of the curvature values on the mixed differential tensors. -/
theorem siu_curvatureDensity_eq_neg_sum {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (h : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y) (_hη : IsSiuKahlerMetric h η)
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ)) (x : M)
    (_he : ∀ v t : E, SmoothBundleForm.eval₂ form x v t =
      -2 * (∑ a : Fin (d + 2), e v a * star (e t a)).im) :
    ∃ c : ℝ, 0 < c ∧ siuCurvatureDensity form h u e b x =
      c * (-(∑ ij ∈ (Finset.univ : Finset (Fin (d + 2) × Fin (d + 2))).filter
        (fun ij => ij.1 < ij.2),
        siuCurvatureValue (siuKahlerCurvatureAt h b (u x))
          (siuMixedDifferentialTensor u e b x ij.1 ij.2))) := by
  sorry

/-- Strong nonpositivity gives the sign of each individual summand. -/
theorem siu_mixedDifferentialTensor_curvature_nonneg {M Y E F : Type*} {n m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Y] [ChartedSpace F Y]
    (h : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (u : M → Y) (e : E ≃L[ℂ] (Fin n → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (x : M) (_hR : IsSiuStronglyNonpositiveAt h b (u x)) (i j : Fin n) :
    0 ≤ -siuCurvatureValue (siuKahlerCurvatureAt h b (u x))
      (siuMixedDifferentialTensor u e b x i j) := by
  sorry