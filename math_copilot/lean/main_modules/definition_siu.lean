-- definition_siu: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_siu_43bab61d) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ContDiff BigOperators Matrix TauCeti.ComplexManifold
open Manifold TauCeti

/-- Kähler curvature in holomorphic coordinates. Raising the indices as
`h^{p q̄}` gives entry `q,p` of the ordinary inverse of `(h_{p q̄})`. -/
noncomputable def siuCurvatureCoeffs {n : ℕ}
    (h : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    Fin n → Fin n → Fin n → Fin n → ℂ :=
  fun i j k l =>
    -wirtingerDeriv (fun w => conjWirtingerDeriv (fun t => h t k l) w (Pi.single j 1)) z
        (Pi.single i 1) +
      ∑ p, ∑ q, (@Inv.inv (Matrix (Fin n) (Fin n) ℂ) Matrix.inv (h z)) q p *
        wirtingerDeriv (fun w => h w k q) z (Pi.single i 1) *
        conjWirtingerDeriv (fun w => h w p l) z (Pi.single j 1)

/-- The mixed-type tensor `A ⊗ B̄ - C ⊗ D̄` in a holomorphic frame. -/
def siuTestTensor {n : ℕ} (A B C D : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i * star (B j) - C i * star (D j)

/-- The Siu contraction. The conjugated factor has transposed indices. For
Kähler curvature the complex sum itself is real, so its real part gives the
quantity to be compared with zero. -/
noncomputable def siuCurvatureValue {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * Z i j * star (Z l k)).re

/-- Siu strong nonpositivity of the curvature tensor at one point. -/
def IsSiuStronglyNonpositive {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) : Prop :=
  ∀ A B C D : Fin n → ℂ, siuCurvatureValue R (siuTestTensor A B C D) ≤ 0

/-- Siu strong negativity, with strictness tested on nonzero tensors rather
than nonzero quadruples. -/
def IsSiuStronglyNegative {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) : Prop :=
  ∀ A B C D : Fin n → ℂ, siuTestTensor A B C D ≠ 0 →
    siuCurvatureValue R (siuTestTensor A B C D) < 0

theorem isSiuStronglyNonpositive_iff {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) :
    IsSiuStronglyNonpositive R ↔
      ∀ A B C D : Fin n → ℂ,
        let Z := siuTestTensor A B C D
        (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * Z i j * star (Z l k)).re ≤ 0 :=
  Iff.rfl

theorem isSiuStronglyNegative_iff {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) :
    IsSiuStronglyNegative R ↔
      ∀ A B C D : Fin n → ℂ,
        let Z := siuTestTensor A B C D
        Z ≠ 0 → (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * Z i j * star (Z l k)).re < 0 :=
  Iff.rfl

/-- The real metric of a Kähler form, with convention `h(v,w) = ω(v,Jw)`. -/
def IsSiuKahlerMetric {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [topology : TopologicalSpace M] [atlas : ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ⊤ M]
    (h : Bundle.RiemannianMetric (fun y : M => TangentSpace 𝓘(ℝ, E) y))
    (form : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
  ∀ (y : M) (v w : E), h.inner y v w = SmoothBundleForm.eval₂ form y v (Complex.I • w)

/-- Pair holomorphic and antiholomorphic coordinate vectors using the
complex-bilinear extension of the real metric. The inverse chart is
differentiated over `ℂ` using the specified atlas. -/
noncomputable def siuMetricCoeffs {n : ℕ} {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [topology : TopologicalSpace M] [atlas : ChartedSpace E M]
    (h : Bundle.RiemannianMetric (fun y : M => TangentSpace 𝓘(ℝ, E) y))
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : M)
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let c := extChartAt 𝓘(ℂ, E) x
  let chartInv := fun w : Fin n → ℂ => c.symm (e.symm w)
  let L := mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) chartInv z
  let g := h.inner (chartInv z)
  Matrix.of fun i j =>
    let v := L (Pi.single i 1)
    let w : E := L (Pi.single j 1)
    ((g v w : ℂ) + Complex.I * (g v (Complex.I • w) : ℂ)) / 2

/-- Curvature at `x` in `extChartAt` of the specified complex atlas followed
by the linear coordinates `e`. The metric is assumed Kähler when applying
this formula. -/
noncomputable def siuKahlerCurvatureAt {n : ℕ} {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [topology : TopologicalSpace M] [atlas : ChartedSpace E M]
    (h : Bundle.RiemannianMetric (fun y : M => TangentSpace 𝓘(ℝ, E) y))
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : M) : Fin n → Fin n → Fin n → Fin n → ℂ :=
  siuCurvatureCoeffs (siuMetricCoeffs (atlas := atlas) h e x) (e (extChartAt 𝓘(ℂ, E) x x))

/-- Siu strong nonpositivity at a point of a Kähler manifold, in the specified frame. -/
def IsSiuStronglyNonpositiveAt {n : ℕ} {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [topology : TopologicalSpace M] [atlas : ChartedSpace E M]
    (h : Bundle.RiemannianMetric (fun y : M => TangentSpace 𝓘(ℝ, E) y))
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : M) : Prop :=
  IsSiuStronglyNonpositive (siuKahlerCurvatureAt (atlas := atlas) h e x)

/-- Siu strong negativity at a point of a Kähler manifold, in the specified frame. -/
def IsSiuStronglyNegativeAt {n : ℕ} {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [topology : TopologicalSpace M] [atlas : ChartedSpace E M]
    (h : Bundle.RiemannianMetric (fun y : M => TangentSpace 𝓘(ℝ, E) y))
    (e : E ≃L[ℂ] (Fin n → ℂ)) (x : M) : Prop :=
  IsSiuStronglyNegative (siuKahlerCurvatureAt (atlas := atlas) h e x)

/-- Equal curvature tensors, expressed in the same frame at the point, give
identical sign tests. -/
theorem siuCurvature_conditions_congr {n : ℕ}
    {R S : Fin n → Fin n → Fin n → Fin n → ℂ}
    (h : ∀ i j k l, R i j k l = S i j k l) :
    (IsSiuStronglyNonpositive R ↔ IsSiuStronglyNonpositive S) ∧
    (IsSiuStronglyNegative R ↔ IsSiuStronglyNegative S) := by
  have he : R = S := funext fun i => funext fun j => funext fun k => funext (h i j k)
  subst S
  exact ⟨Iff.rfl, Iff.rfl⟩