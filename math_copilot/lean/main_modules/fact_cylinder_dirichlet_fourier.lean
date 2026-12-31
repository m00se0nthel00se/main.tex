-- fact_cylinder_dirichlet_fourier: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_cylinder_dirichlet_fourier_041d8b11) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set MeasureTheory InnerProductSpace
open scoped BigOperators

/-- Fourier coefficients in the angular coordinate of period `2π`. -/
noncomputable def cylinderFourierCoeff (ψ : AddCircle (2 * Real.pi) → ℝ) (n : ℤ) : ℂ :=
  (1 / ((2 * Real.pi : ℝ) : ℂ)) *
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ψ (θ : AddCircle (2 * Real.pi)) : ℂ) * Complex.exp (-(n : ℂ) * Complex.I * θ))

/-- The nonzero Fourier mode in the cylinder Dirichlet expansion. -/
noncomputable def cylinderDirichletMode (T : ℝ) (ψ : AddCircle (2 * Real.pi) → ℝ)
    (n : {n : ℤ // n ≠ 0}) (t θ : ℝ) : ℂ :=
  cylinderFourierCoeff ψ n.val *
    ((Real.sinh ((n.val.natAbs : ℝ) * t) / Real.sinh ((n.val.natAbs : ℝ) * T) : ℝ) : ℂ) *
    Complex.exp ((n.val : ℂ) * Complex.I * θ)

/-- The Dirichlet conditions on the closed cylinder, with harmonicity tested in the
Euclidean coordinates of its covering strip. -/
def IsCylinderDirichletSolution (T : ℝ) (ψ : AddCircle (2 * Real.pi) → ℝ)
    (h : Icc (0 : ℝ) T × AddCircle (2 * Real.pi) → ℝ) : Prop :=
  Continuous h ∧
  HarmonicOnNhd (fun z : ℂ =>
    if ht : z.re ∈ Icc (0 : ℝ) T then h (⟨z.re, ht⟩, (z.im : AddCircle (2 * Real.pi))) else 0)
    {z : ℂ | z.re ∈ Ioo (0 : ℝ) T} ∧
  (∀ t θ, t.val = 0 → h (t, θ) = 0) ∧
  (∀ t θ, t.val = T → h (t, θ) = ψ θ)

/-- Interior expansion of a given Dirichlet solution. Existence and uniqueness are
not asserted here: on the annulus they follow from
`TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere`
and `TauCeti.SubharmonicOn.le_of_le_frontier`, respectively. -/
theorem cylinderDirichletSolution_fourier {T : ℝ} (hT : 0 < T)
    {ψ : AddCircle (2 * Real.pi) → ℝ} (hψ : Continuous ψ)
    {h : Icc (0 : ℝ) T × AddCircle (2 * Real.pi) → ℝ}
    (hh : IsCylinderDirichletSolution T ψ h) :
    ∀ (t : Icc (0 : ℝ) T) (θ : ℝ), t.val < T →
      (h (t, (θ : AddCircle (2 * Real.pi))) : ℂ) =
        cylinderFourierCoeff ψ 0 * ((t.val / T : ℝ) : ℂ) +
          ∑' n, cylinderDirichletMode T ψ n t.val θ := by sorry

/-- Uniform Cauchy criterion for the series of norms on each truncated cylinder.
The quantification over real angles tests all points of the circle. -/
theorem cylinderDirichletMode_uniform_absolute {T : ℝ} (hT : 0 < T)
    {ψ : AddCircle (2 * Real.pi) → ℝ} (hψ : Continuous ψ) :
    ∀ δ > 0, ∀ ε > 0, ∃ s : Finset {n : ℤ // n ≠ 0},
      ∀ u : Finset {n : ℤ // n ≠ 0}, Disjoint u s →
        ∀ t ∈ Icc (0 : ℝ) (T - δ), ∀ θ : ℝ,
          (∑ n ∈ u, ‖cylinderDirichletMode T ψ n t θ‖) < ε := by sorry