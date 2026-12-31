-- fact_ks_pullback_props: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_pullback_props_67714040) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Filter
open scoped Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {U : Set M} {f : M → Z}

/-- The components of a field in the tangent frame of the extended chart at `a`. -/
noncomputable def ksVectorFieldInChart (a : M) (V : (x : M) → TangentSpace I x)
    (y : E) : E :=
  let e := extChartAt I a
  mfderiv I (modelWithCornersSelf ℝ E) e (e.symm y) (V (e.symm y))

/-- Local Lipschitz regularity in tangent chart coordinates. -/
def IsLocallyLipschitzKSVectorField (U : Set M) (V : (x : M) → TangentSpace I x) : Prop :=
  ∀ a : M,
    let s := (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U
    ∀ y ∈ s, ∃ t ∈ 𝓝[s] y, ∃ L : NNReal, LipschitzOnWith L (ksVectorFieldInChart I a V) t

theorem ksPullbackTensor_ae_symmetric_nonnegative (hf : HasLocallyFiniteKSEnergy I U f) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      (∀ v w, (ksPullbackTensor I hf).form x v w = (ksPullbackTensor I hf).form x w v) ∧
      (∀ v, 0 ≤ ksDirectionalEnergy ((ksPullbackTensor I hf).form x) v) := by sorry

/-- The evaluated tensor is locally in `L¹` for Lipschitz vector fields. -/
theorem ksPullbackTensor_integrableOn_compact (hf : HasLocallyFiniteKSEnergy I U f)
    (V W : (x : M) → TangentSpace I x)
    (hV : IsLocallyLipschitzKSVectorField I U V) (hW : IsLocallyLipschitzKSVectorField I U W)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun x => (ksPullbackTensor I hf).form x (V x) (W x)) K
      (riemannianVolume I M) := by sorry

/-- Joint continuity into `L¹` on each open set relatively compact in `U`.
Uniform control in the domain Riemannian metric on the closure is in particular
provided by Lipschitz-norm control in charts. The map `f` is held fixed. -/
theorem ksPullbackTensor_continuousOn_lipschitzFields (hf : HasLocallyFiniteKSEnergy I U f)
    (V W : (x : M) → TangentSpace I x)
    (hV : IsLocallyLipschitzKSVectorField I U V) (hW : IsLocallyLipschitzKSVectorField I U W)
    {K : Set M} (hK : IsOpen K) (hKc : IsCompact (closure K)) (hKU : closure K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ V' W' : (x : M) → TangentSpace I x,
        IsLocallyLipschitzKSVectorField I U V' → IsLocallyLipschitzKSVectorField I U W' →
        (∀ x ∈ closure K, ⟪V' x - V x, V' x - V x⟫_ℝ < δ ^ 2) →
        (∀ x ∈ closure K, ⟪W' x - W x, W' x - W x⟫_ℝ < δ ^ 2) →
        (∫ x in K, |(ksPullbackTensor I hf).form x (V' x) (W' x) -
          (ksPullbackTensor I hf).form x (V x) (W x)| ∂(riemannianVolume I M)) < ε := by sorry