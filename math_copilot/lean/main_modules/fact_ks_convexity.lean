-- fact_ks_convexity: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_convexity_a9737987) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {f₀ f₁ : M → Z}

/-- Evaluation at a common parameter in the family of pointwise segments. -/
def ksGeodesicInterpolation (γ : M → ℝ → Z) (s : ℝ) : M → Z := fun x => γ x s

/-- Korevaar–Schoen (2.2vi): global Sobolev membership and strong convexity on a
Lipschitz domain with compact closure. The squared weak gradient of the distance
is integrated on the left to avoid subtraction in `ℝ≥0∞`. -/
theorem ksEnergy_geodesic_convexity
    (hU : IsKSLipschitzDomain I U) (hUc : IsCompact (closure U))
    (h₀ : HasFiniteKSEnergy I U f₀) (h₁ : HasFiniteKSEnergy I U f₁)
    {γ : M → ℝ → Z} (hγ : ∀ x ∈ U, IsGeodesicSegment (γ x) (f₀ x) (f₁ x))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ hi : HasFiniteKSEnergy I U (ksGeodesicInterpolation γ s),
      ∃ A : (x : M) → TangentSpace I x →L[ℝ] ℝ,
        IsRiemannianW12Differential I U (fun x => dist (f₀ x) (f₁ x)) A ∧
          ksEnergy I hi.localEnergy U + ENNReal.ofReal (s * (1 - s)) *
            (∫⁻ x in U, ENNReal.ofReal (ksCotangentNormSq I (A x))
              ∂(riemannianVolume I M)) ≤
          ENNReal.ofReal (1 - s) * ksEnergy I h₀.localEnergy U +
            ENNReal.ofReal s * ksEnergy I h₁.localEnergy U := by sorry

/-- Korevaar–Schoen (2.2v): the pointwise four-endpoint squared-distance inequality. -/
theorem ks_dist_sq_geodesic_convexity
    {a₀ a₁ b₀ b₁ : Z} {α β : ℝ → Z}
    (hα : IsGeodesicSegment α a₀ a₁) (hβ : IsGeodesicSegment β b₀ b₁)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (α s) (β s) ^ 2 ≤
      (1 - s) * dist a₀ b₀ ^ 2 + s * dist a₁ b₁ ^ 2 -
        s * (1 - s) * (dist a₀ a₁ - dist b₀ b₁) ^ 2 := by sorry

/-- CAT(0) distance convexity (Poulsen, Proposition 3.4.2). -/
theorem ks_dist_geodesic_convexity
    {a₀ a₁ b₀ b₁ : Z} {α β : ℝ → Z}
    (hα : IsGeodesicSegment α a₀ a₁) (hβ : IsGeodesicSegment β b₀ b₁)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (α s) (β s) ≤ (1 - s) * dist a₀ b₀ + s * dist a₁ b₁ := by sorry