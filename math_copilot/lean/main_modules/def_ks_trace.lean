-- def_ks_trace: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_trace_5d1fa937) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal Manifold

universe u v w z

/-- A Lipschitz domain in manifold coordinates: at every frontier point, the
set is locally the region above a Lipschitz graph in a linear splitting of
an extended chart. -/
def IsKSLipschitzDomain
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] (U : Set M) : Prop :=
  IsOpen U ∧ ∀ x ∈ frontier U,
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    let c := extChartAt I x
    ∃ (e : E ≃L[ℝ] (ℝ × F)) (g : F → ℝ) (K : NNReal) (W : Set (ℝ × F)),
      let a : E → ℝ × F := fun y => e (y - c x)
      LipschitzWith K g ∧ g 0 = 0 ∧ IsOpen W ∧ 0 ∈ W ∧ W ⊆ a '' c.target ∧
        (a '' (c '' (U ∩ c.source))) ∩ W = {p | g p.2 < p.1} ∩ W

/-- The boundary surface measure, up to Hausdorff normalization, on the
frontier subtype. On a Riemannian domain the ambient edistance is the
Riemannian edistance. -/
noncomputable def ksBoundaryMeasure
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (U : Set M) : Measure (frontier U) :=
  Measure.comap (Subtype.val : frontier U → M)
    (Measure.hausdorffMeasure ((Module.finrank ℝ E - 1 : ℕ) : ℝ))

/-- The Korevaar–Schoen trace of a global finite-energy, square-integrable
map, as a surface-almost-everywhere class on the frontier. -/
noncomputable def ksTrace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type w} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Z : Type z} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set M} {f : M → Z}
    (_hU : IsKSLipschitzDomain I U) (_hUc : IsCompact (closure U))
    (hf : HasLocallyFiniteKSEnergy I U f) (_hE : ksEnergy I hf U < ⊤)
    (_hL2 : ∃ q : Z, (∫⁻ x in U, edist (f x) q ^ 2 ∂(riemannianVolume I M)) < ⊤) :
    AEEqFun (frontier U) Z (ksBoundaryMeasure E U) := sorry