-- lemma_siu_q: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_siu_q_0f8a84ee) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open TauCeti Manifold Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold BigOperators

/-- Evaluation of a wedge of `k` one-forms with `w^r/r!`. The `2^r`
accounts for the two alternating slots in each copy of `w`. -/
noncomputable def siuWedgeWithKahlerPower {V : Type*} {k r : ℕ}
    (a : Fin k → V → ℂ) (w : V → V → ℝ) (v : Fin (k + 2 * r) → V) : ℂ :=
  (∑ σ : Equiv.Perm (Fin (k + 2 * r)),
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      (∏ j : Fin k, a j (v (σ (Fin.castAdd (2 * r) j)))) *
      (∏ j : Fin r, (w (v (σ ⟨k + 2 * j.val, by omega⟩))
        (v (σ ⟨k + 2 * j.val + 1, by omega⟩)) : ℂ))) /
    ((2 : ℂ) ^ r * (r.factorial : ℂ))

/-- Siu's coefficient `Q` of the curvature wedge relative to `ω^n/n!`.
The four one-forms are evaluated in the order `∂u^l`, `∂̄ū^k`, `∂̄u^i`,
`∂ū^j`. Both top-degree forms are evaluated on the same real tangent frame. -/
noncomputable def siuCurvatureDensity {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (h : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (u : M → Y) (e : E ≃L[ℂ] (Fin (d + 2) → ℂ))
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : M) : ℝ :=
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ)
    (fun z => b (extChartAt 𝓘(ℂ, F) (u x) (u z))) x
  let A := fun (v : E) (j : Fin m) => (L v j - Complex.I * L (Complex.I • v) j) / 2
  let B := fun (v : E) (j : Fin m) => (L v j + Complex.I * L (Complex.I • v) j) / 2
  let R := siuKahlerCurvatureAt h b (u x)
  let w := fun v t : E => SmoothBundleForm.eval₂ form x v t
  let v := fun a : Fin (4 + 2 * d) =>
    e.symm (Pi.single (⟨a.val / 2, by omega⟩ : Fin (d + 2))
      (if a.val % 2 = 0 then 1 else Complex.I))
  let vol := siuWedgeWithKahlerPower (k := 0) (r := d + 2) Fin.elim0 w
    (fun j => v (Fin.cast (by omega) j))
  let num := -∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, ∑ k : Fin m,
    R i j l k * siuWedgeWithKahlerPower (k := 4) (r := d)
      ![fun t => A t l, fun t => star (A t k), fun t => B t i, fun t => star (B t j)] w v
  (num / vol).re

/-- Coefficients of `∂u` (`bar = false`) and `bar∂u` (`bar = true`) in the
coframe `e` and target holomorphic coordinates `b` at `u x`. -/
noncomputable def siuDifferentialCoeffs {M Y E F : Type*} {n m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace Y] [ChartedSpace F Y]
    (u : M → Y) (e : E ≃L[ℂ] (Fin n → ℂ))
    (b : F ≃L[ℂ] (Fin m → ℂ)) (x : M) (bar : Bool) (a : Fin n) : Fin m → ℂ :=
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ)
    (fun z => b (extChartAt 𝓘(ℂ, F) (u x) (u z))) x
  let v := e.symm (Pi.single a 1)
  fun j => (L v j + (if bar then Complex.I else -Complex.I) * L (Complex.I • v) j) / 2

/-- In a unitary coframe (normalized by `ω = i Σ θᵃ ∧ bar θᵃ`), the wedge
coefficient is a sum of Siu contractions over pairs of source directions. -/
lemma siu_curvatureDensity_eq_sum {M Y E F : Type*} {d m : ℕ}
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
    let A := siuDifferentialCoeffs u e b x false
    let B := siuDifferentialCoeffs u e b x true
    let R := siuKahlerCurvatureAt h b (u x)
    siuCurvatureDensity form h u e b x =
      ∑ a : Fin (d + 2), ∑ c ∈ Finset.univ.filter (fun c : Fin (d + 2) => a < c),
        -siuCurvatureValue R (siuTestTensor (A a) (B c) (A c) (B a)) := by sorry

lemma siu_curvatureDensity_nonneg {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (_hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (h : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y) (_hη : IsSiuKahlerMetric h η)
    (u : M → Y) (_hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ))
    (_hR : ∀ y, IsSiuStronglyNonpositiveAt h b y) :
    ∀ x, 0 ≤ siuCurvatureDensity form h u e b x := by sorry