-- fact_ks_compact_existence: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_compact_existence_4501cec7) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold
attribute [local instance] IsometryEquiv.instMulAction

/-- Korevaar–Schoen existence for a compact Riemannian manifold without boundary,
as encoded by the self model `𝓘(ℝ, E)`. The universal cover `X` carries the lifted
metric, and the representation is written on its left deck group `G`. The
covering monodromy identifies the based fundamental group with the opposite
 deck group. Properness here means that every sublevel of the maximum displacement
by `Λ` is bounded, not merely that the action is properly discontinuous. -/
theorem exists_ksHarmonic_equivariant_of_compact
    {E M X Z G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, E)) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ, E)) x)]
    [EMetricSpace X] [ChartedSpace E X] [IsManifold (𝓘(ℝ, E)) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓘(ℝ, E)) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace (𝓘(ℝ, E)) x)]
    [IsRiemannianManifold (𝓘(ℝ, E)) X]
    [SimplyConnectedSpace X] [Group G] [MulAction G X]
    [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] [Nonempty Z]
    {p : X → M} (hp : IsQuotientCoveringMap p G)
    (hpMetric : IsLocalRiemannianIsometry (𝓘(ℝ, E)) (𝓘(ℝ, E)) p)
    (ρ : G →* (Z ≃ᵢ Z)) (Λ : Finset G) (hgen : Subgroup.closure (Λ : Set G) = ⊤)
    (hρ : IsProperNPCRepresentation ρ Λ hgen)
    (F : Set X) (hF : IsFundamentalDomain G F (riemannianVolume (𝓘(ℝ, E)) X)) :
    ∃ (u : MulActionHom (⇑ρ) X Z)
      (hu : HasLocallyFiniteKSEnergy (𝓘(ℝ, E)) Set.univ (u : X → Z)),
      ksEnergy (𝓘(ℝ, E)) hu F < ⊤ ∧
      (∀ (v : MulActionHom (⇑ρ) X Z)
        (hv : HasLocallyFiniteKSEnergy (𝓘(ℝ, E)) Set.univ (v : X → Z)),
          ksEnergy (𝓘(ℝ, E)) hu F ≤ ksEnergy (𝓘(ℝ, E)) hv F) ∧
      IsKSHarmonicOn (𝓘(ℝ, E)) Set.univ (u : X → Z) := by
  sorry