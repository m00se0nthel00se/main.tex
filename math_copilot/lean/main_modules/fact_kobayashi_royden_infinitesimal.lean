-- fact_kobayashi_royden_infinitesimal: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_kobayashi_royden_infinitesimal_5f41457e) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold ENNReal
open Bundle MeasureTheory

/-- The Royden pseudometric is upper semicontinuous. Covering invariance is not
assumed here: lifting and projecting pointed holomorphic disks and applying the
chain rule identify the admissible scalings in the two Royden infima. -/
theorem kobayashiRoyden_upperSemicontinuous {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] :
    UpperSemicontinuous (fun v : TangentBundle 𝓘(ℂ, E) M =>
      Complex.kobayashiRoyden E M v.proj v.snd) := by sorry

/-- A path on `[0,1]` with a finite subdivision into `C¹` pieces, in the real
manifold charts underlying the complex charts. -/
def IsKobayashiPiecewiseC1 {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (γ : ℝ → M) : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  ContinuousOn γ (Set.Icc 0 1) ∧
    ∃ (n : ℕ) (t : ℕ → ℝ), 0 < n ∧ t 0 = 0 ∧ t n = 1 ∧
      ∀ i < n, t i < t (i + 1) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Set.Icc (t i) (t (i + 1)))

/-- Royden length using the real velocity in the underlying real charts.
Values at the finitely many subdivision points do not affect the integral. -/
noncomputable def kobayashiRoydenPathLength {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (γ : ℝ → M) : ℝ≥0∞ :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  ∫⁻ t in Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal (Complex.kobayashiRoyden E M (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)))

theorem kobayashiManifoldDist_eq_iInf_roydenLength {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (x y : M) :
    Complex.kobayashiManifoldDist E M x y =
      ⨅ γ : {γ : ℝ → M // γ 0 = x ∧ γ 1 = y ∧ IsKobayashiPiecewiseC1 (E := E) γ},
        kobayashiRoydenPathLength (E := E) γ.val := by sorry

theorem teichmuller_kobayashiRoyden_continuous (g : ℕ) (hg : 2 ≤ g) :
    letI := teichmullerChartedSpace g hg
    letI := teichmullerIsManifold g hg
    Continuous (fun v : TangentBundle 𝓘(ℂ, TeichmullerComplexModel g)
        (WeilPetersson.TeichmullerSpace g) =>
      Complex.kobayashiRoyden (TeichmullerComplexModel g)
        (WeilPetersson.TeichmullerSpace g) v.proj v.snd) := by sorry

/-- On a compact subset of Teichmüller space, the Royden norm dominates a positive
multiple of the norm of any continuous Hermitian metric. -/
theorem teichmuller_kobayashiRoyden_compact_lower_bound (g : ℕ) (hg : 2 ≤ g) :
    letI := teichmullerChartedSpace g hg
    letI := teichmullerIsManifold g hg
    ∀ (K : Set (WeilPetersson.TeichmullerSpace g)), IsCompact K →
    ∀ (h : ∀ x : WeilPetersson.TeichmullerSpace g,
        TangentSpace 𝓘(ℂ, TeichmullerComplexModel g) x →L[ℂ]
        (TangentSpace 𝓘(ℂ, TeichmullerComplexModel g) x →L⋆[ℂ] ℂ)),
      (∀ x u v, h x u v = star (h x v u)) →
      (∀ x v, v ≠ 0 → 0 < (h x v v).re) →
      Continuous (fun v : TangentBundle 𝓘(ℂ, TeichmullerComplexModel g)
        (WeilPetersson.TeichmullerSpace g) => (h v.proj v.snd v.snd).re) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v,
        c * Real.sqrt (h x v v).re ≤ Complex.kobayashiRoyden
          (TeichmullerComplexModel g) (WeilPetersson.TeichmullerSpace g) x v := by sorry