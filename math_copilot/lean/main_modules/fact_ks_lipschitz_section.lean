-- fact_ks_lipschitz_section: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_section_b23ded7b) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold Topology

/-- Korevaar–Schoen existence of a locally Lipschitz section, expressed as a
locally Lipschitz equivariant map on the universal cover with the lifted distance.
No bound on total energy is asserted. -/
theorem exists_locallyLipschitz_rhoEquivariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Type*} [MetricSpace R] [CompleteSpace R] [SecondCountableTopology R]
    [ChartedSpace E R] [IsManifold (𝓘(ℝ, E)) ⊤ R]
    [RiemannianBundle (fun x : R => TangentSpace (𝓘(ℝ, E)) x)]
    [IsContinuousRiemannianBundle E (fun x : R => TangentSpace (𝓘(ℝ, E)) x)]
    [IsRiemannianManifold (𝓘(ℝ, E)) R]
    {Rtilde : Type*} [MetricSpace Rtilde] [SimplyConnectedSpace Rtilde]
    {G : Type*} [Group G] [MulAction G Rtilde]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] [Nonempty Z]
    (x₀ : R) [Group.FG (FundamentalGroup R x₀)]
    (p : Rtilde → R) (hp : IsQuotientCoveringMap p G)
    (hpcover : IsCoveringMap p)
    (hlift : ∀ x : Rtilde, ∃ U : Set Rtilde, IsOpen U ∧ x ∈ U ∧
      Isometry (fun y : U => p y))
    (hdeck : ∀ g : G, Isometry (fun x : Rtilde => g • x))
    (ρ : G →* (Z ≃ᵢ Z)) :
    ∃ f : MulActionHom (⇑ρ) Rtilde Z,
      ∀ x : Rtilde, ∃ (U : Set Rtilde) (L : NNReal),
        IsOpen U ∧ x ∈ U ∧ LipschitzOnWith L f U := by
  sorry