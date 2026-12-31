-- def_ks_pullback: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_pullback_d283db9d) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped ENNReal Manifold TensorProduct

universe u v w z

/-- The KS tensor is a possibly degenerate real bilinear form. Its diagonal is
characterized by local `L¹` limits of squared metric difference quotients in
constant chart directions. The Riemannian metric here is the one on the domain,
not the (possibly degenerate) pullback tensor. -/
structure KSPullbackTensor
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type w} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type z} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (U : Set M) (f : M → Z) where
  form : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)
  ae_symm_nonneg : ∀ᵐ x ∂(riemannianVolume I M).restrict U,
    (∀ v w, form x v w = form x w v) ∧ (∀ v, 0 ≤ form x v v)
  directional_limit : ∀ (a : M) (v : E) (K : Set M), IsCompact K →
    K ⊆ U ∩ ((extChartAt I a).source ∩
      (extChartAt I a) ⁻¹' interior (extChartAt I a).target) →
    Tendsto (fun t : ℝ => ∫⁻ x in K,
      let e := extChartAt I a
      let V := mfderiv (modelWithCornersSelf ℝ E) I e.symm (e x) v
      ENNReal.ofReal |dist (f ((e.symm) (e x + t • v))) (f x) ^ 2 / t ^ 2 -
        form x V V| ∂(riemannianVolume I M))
      (𝓝[>] 0) (𝓝 0)

/-- The a.e.-defined Korevaar–Schoen pullback tensor, with arbitrary values
allowed off the set of definition. The hypothesis is local KS Sobolev membership
on the open Riemannian domain `U`: energy is finite on each relatively compact
subdomain, measured using the domain metric, without assuming finite energy on all of `U`. -/
noncomputable def ksPullbackTensor
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type w} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type z} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set M} {f : M → Z} (_hf : HasLocallyFiniteKSEnergy I U f) :
    KSPullbackTensor I U f := sorry

/-- Squared directional energy, the diagonal of the real KS form. -/
def ksDirectionalEnergy {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : LinearMap.BilinForm ℝ V) (v : V) : ℝ := p v v

/-- Complex-bilinear extension of a real fiber form by scalar extension to the
complexified tangent fiber. -/
noncomputable def ksComplexBilinearExtension {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] V) :=
  LinearMap.BilinForm.baseChange ℂ p