-- def_harmonic_npc: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_harmonic_npc_dba07206) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

/-- A continuous map is KS harmonic on `U` if it has locally finite KS energy there
and locally minimizes energy against compactly supported changes. -/
def IsKSHarmonicOn (U : Set M) (f : M → Z) : Prop :=
  Continuous f ∧ ∃ hf : HasLocallyFiniteKSEnergy I U f,
    ∀ x ∈ U, ∃ B : Set M,
      IsOpen B ∧ x ∈ B ∧ IsCompact (closure B) ∧ closure B ⊆ U ∧
      ∀ (w : M → Z) (hw : HasLocallyFiniteKSEnergy I U w),
        (∃ K : Set M, IsCompact K ∧ K ⊆ B ∧ Set.EqOn w f Kᶜ) →
          ksEnergy I hf B ≤ ksEnergy I hw B

 theorem IsKSHarmonicOn.continuous {U : Set M} {f : M → Z}
    (h : IsKSHarmonicOn I U f) : Continuous f :=
  h.1

 theorem IsKSHarmonicOn.hasLocallyFiniteKSEnergy {U : Set M} {f : M → Z}
    (h : IsKSHarmonicOn I U f) : HasLocallyFiniteKSEnergy I U f :=
  h.2.elim (fun hf _ => hf)