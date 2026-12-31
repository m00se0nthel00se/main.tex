-- fact_ks_trace_gluing: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_trace_gluing_30dbb61a) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti Set Filter
open scoped ENNReal Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

theorem ksTrace_eq_continuousExtension
    {Ω : Set M} (hΩ : IsKSLipschitzDomain I Ω) (hΩc : IsCompact (closure Ω))
    (f F : M → Z) (hf : HasLocallyFiniteKSEnergy I Ω f)
    (hfin : ksEnergy I hf Ω < ⊤)
    (hL2 : ∃ q : Z, (∫⁻ x in Ω, edist (f x) q ^ 2 ∂(riemannianVolume I M)) < ⊤)
    (hF : ContinuousOn F (closure Ω)) (heq : EqOn f F Ω) :
    (ksTrace I hΩ hΩc hf hfin hL2 : frontier Ω → Z) =ᵐ[ksBoundaryMeasure E Ω]
      (fun x => F x.1) := by sorry

theorem ksEnergy_glue
    {Ω Ω₁ Ω₂ S : Set M} (hΩ : IsKSLipschitzDomain I Ω)
    (h₁ : IsKSLipschitzDomain I Ω₁) (h₂ : IsKSLipschitzDomain I Ω₂)
    (hΩc : IsCompact (closure Ω))
    (hc₁ : IsCompact (closure Ω₁)) (hc₂ : IsCompact (closure Ω₂))
    (hdisj : Disjoint Ω₁ Ω₂) (hS : S = Ω ∩ frontier Ω₁ ∩ frontier Ω₂)
    (hsplit : Ω = Ω₁ ∪ Ω₂ ∪ S) (f f₁ f₂ : M → Z)
    (heq₁ : EqOn f f₁ Ω₁) (heq₂ : EqOn f f₂ Ω₂)
    (hf₁ : HasLocallyFiniteKSEnergy I Ω₁ f₁) (hf₂ : HasLocallyFiniteKSEnergy I Ω₂ f₂)
    (hfin₁ : ksEnergy I hf₁ Ω₁ < ⊤) (hfin₂ : ksEnergy I hf₂ Ω₂ < ⊤)
    (hL2₁ : ∃ q : Z, (∫⁻ x in Ω₁, edist (f₁ x) q ^ 2 ∂(riemannianVolume I M)) < ⊤)
    (hL2₂ : ∃ q : Z, (∫⁻ x in Ω₂, edist (f₂ x) q ^ 2 ∂(riemannianVolume I M)) < ⊤)
    (htr : ∀ᵐ x : frontier Ω₁ ∂(ksBoundaryMeasure E Ω₁).restrict (Subtype.val ⁻¹' S),
      ∀ hx : x.val ∈ frontier Ω₂,
        (ksTrace I h₁ hc₁ hf₁ hfin₁ hL2₁) x = (ksTrace I h₂ hc₂ hf₂ hfin₂ hL2₂) ⟨x.val, hx⟩) :
    ∃ hf : HasLocallyFiniteKSEnergy I Ω f,
      ksEnergy I hf Ω < ⊤ ∧ ksEnergy I hf Ω = ksEnergy I hf₁ Ω₁ + ksEnergy I hf₂ Ω₂ ∧
      (∃ q : Z, (∫⁻ x in Ω, edist (f x) q ^ 2 ∂(riemannianVolume I M)) < ⊤) := by sorry

theorem ksTrace_locality
    {Ω Ω' Γ C : Set M} (hΩ : IsKSLipschitzDomain I Ω) (hΩ' : IsKSLipschitzDomain I Ω')
    (hΩc : IsCompact (closure Ω)) (hΩ'c : IsCompact (closure Ω'))
    (hΓ : Γ ⊆ frontier Ω ∩ frontier Ω')
    (hΓ₁ : ∃ U : Set M, IsOpen U ∧ Γ = U ∩ frontier Ω)
    (hΓ₂ : ∃ U : Set M, IsOpen U ∧ Γ = U ∩ frontier Ω')
    (hC : IsOpen C) (hCsub : C ⊆ Ω ∩ Ω') (hclos : Γ ⊆ closure C)
    (hcollar : ∀ x ∈ Γ, C ∪ Γ ∈ 𝓝[closure Ω] x ∧ C ∪ Γ ∈ 𝓝[closure Ω'] x)
    (f f' : M → Z) (hf : HasLocallyFiniteKSEnergy I Ω f)
    (hf' : HasLocallyFiniteKSEnergy I Ω' f')
    (hfin : ksEnergy I hf Ω < ⊤) (hfin' : ksEnergy I hf' Ω' < ⊤)
    (hL2 : ∃ q : Z, (∫⁻ x in Ω, edist (f x) q ^ 2 ∂(riemannianVolume I M)) < ⊤)
    (hL2' : ∃ q : Z, (∫⁻ x in Ω', edist (f' x) q ^ 2 ∂(riemannianVolume I M)) < ⊤)
    (heq : f =ᵐ[(riemannianVolume I M).restrict C] f') :
    ∀ᵐ x : frontier Ω ∂(ksBoundaryMeasure E Ω).restrict (Subtype.val ⁻¹' Γ),
      ∀ hx : x.val ∈ frontier Ω',
        (ksTrace I hΩ hΩc hf hfin hL2) x = (ksTrace I hΩ' hΩ'c hf' hfin' hL2') ⟨x.val, hx⟩ := by sorry