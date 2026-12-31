-- def_section_energy: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_section_energy_5f5076e0) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped ENNReal Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Mt : Type*} [EMetricSpace Mt] [ChartedSpace H Mt] [IsManifold I 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : Mt => TangentSpace I x)]
  [IsRiemannianManifold I Mt]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {G : Type*} [Group G] [MulAction G Mt]
  {M : Type*} {ρ : G →* (Z ≃ᵢ Z)} {f : Mt → Z}

/-- Energy of a section on the base, computed from its equivariant lift on a chosen
fundamental domain. The formula is defined for all sets; domain independence is
asserted for measurable regions. -/
noncomputable def sectionEnergy (p : Mt → M)
    (_heq : ∀ (g : G) (x : Mt), f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I Set.univ f) {F : Set Mt}
    (_hF : IsFundamentalDomain G F (riemannianVolume I Mt)) (V : Set M) : ℝ≥0∞ :=
  ksEnergy I hf (p ⁻¹' V ∩ F)

/-- The fixed-domain formula for the extended nonnegative section energy. -/
theorem sectionEnergy_apply (p : Mt → M)
    (heq : ∀ (g : G) (x : Mt), f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I Set.univ f) {F : Set Mt}
    (hF : IsFundamentalDomain G F (riemannianVolume I Mt)) (V : Set M) :
    (sectionEnergy I p heq hf hF V : ℝ≥0∞) = ksEnergy I hf (p ⁻¹' V ∩ F) := rfl

/-- Transport of the energy density along equalities of the region and of the map
(proof irrelevance of the Sobolev hypothesis). -/
theorem ksEnergyDensity_congr_region_map {U U' : Set Mt} {f₁ f₂ : Mt → Z} (hU : U = U')
    (hff : f₁ = f₂) (h₁ : HasLocallyFiniteKSEnergy I U f₁)
    (h₂ : HasLocallyFiniteKSEnergy I U' f₂) :
    ksEnergyDensity I h₁ = ksEnergyDensity I h₂ := by
  subst hU; subst hff; rfl

/-- Deck isometries are smooth diffeomorphisms preserving the Riemannian
inner product on each tangent space. The domain conformal identity with
factor one and target isometry invariance give the a.e. identity. -/
theorem ksEnergyDensity_ae_deck_invariant
    (heq : ∀ (g : G) (x : Mt), f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I Set.univ f)
    (hdeck : ∀ g : G, ∃ φ : Diffeomorph I I Mt Mt ⊤,
      (∀ x, φ x = g • x) ∧ ∀ (x : Mt) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w)
    (g : G) :
    (fun x => ksEnergyDensity I hf (g • x)) =ᵐ[riemannianVolume I Mt] ksEnergyDensity I hf := by
  obtain ⟨φ, hφ, hiso⟩ := hdeck g
  have hfφ : f ∘ ⇑φ = ⇑(ρ g) ∘ f := by
    funext x
    simp only [Function.comp_apply, hφ x, heq g x]
  obtain ⟨hcomp, hcomp_ae⟩ := ksPullbackTensor_comp_diffeomorph I I hf φ
  obtain ⟨hi, hi_ae⟩ := ksPullbackTensor_comp_target_isometry I hf (ρ g)
  have hU : (⇑φ ⁻¹' Set.univ : Set Mt) = Set.univ := Set.preimage_univ
  have hdens : ksEnergyDensity I hcomp = ksEnergyDensity I hi :=
    ksEnergyDensity_congr_region_map I hU hfφ hcomp hi
  have hμ : (riemannianVolume I Mt).restrict (⇑φ ⁻¹' Set.univ) = riemannianVolume I Mt := by
    rw [hU, Measure.restrict_univ]
  rw [hμ] at hcomp_ae
  rw [Measure.restrict_univ] at hi_ae
  filter_upwards [hcomp_ae, hi_ae] with x hx1 hx2
  have hx1' : ksEnergyDensity I hcomp x = ksEnergyDensity I hf (φ x) := by
    let isometry : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (φ x) :=
      LinearEquiv.isometryOfInner
        (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (hiso x)
    let basis := stdOrthonormalBasis ℝ (TangentSpace I x)
    simp only [ksEnergyDensity]
    rw [bilinFormTrace_eq_sum _ basis, bilinFormTrace_eq_sum _ (basis.map isometry)]
    exact Finset.sum_congr rfl fun index _ ↦ hx1 (basis index) (basis index)
  have hx3 : ksEnergyDensity I hi x = ksEnergyDensity I hf x := by
    simp only [ksEnergyDensity, hx2]
  show ksEnergyDensity I hf (g • x) = ksEnergyDensity I hf x
  calc ksEnergyDensity I hf (g • x) = ksEnergyDensity I hf (φ x) := by rw [hφ x]
    _ = ksEnergyDensity I hcomp x := hx1'.symm
    _ = ksEnergyDensity I hi x := by rw [hdens]
    _ = ksEnergyDensity I hf x := hx3

open scoped Pointwise

/-- Two fundamental domains give the same set integral of a function that is only
almost everywhere invariant under each group element (Mathlib's
`IsFundamentalDomain.setLIntegral_eq` asks for everywhere invariance). -/
theorem isFundamentalDomain_setLIntegral_eq_of_ae_smul_invariant
    {Γ : Type*} [Group Γ] {α : Type*} [MulAction Γ α] [MeasurableSpace α]
    {μ : Measure α} [Countable Γ] [MeasurableConstSMul Γ α] [SMulInvariantMeasure Γ α μ]
    {s t : Set α} (hs : IsFundamentalDomain Γ s μ) (ht : IsFundamentalDomain Γ t μ)
    (u : α → ℝ≥0∞) (hu : ∀ γ : Γ, (fun x => u (γ • x)) =ᵐ[μ] u) :
    ∫⁻ x in s, u x ∂μ = ∫⁻ x in t, u x ∂μ :=
  calc
    ∫⁻ x in s, u x ∂μ = ∑' γ : Γ, ∫⁻ x in s ∩ γ • t, u x ∂μ := ht.setLIntegral_eq_tsum _ _
    _ = ∑' γ : Γ, ∫⁻ x in γ • t ∩ s, u (γ⁻¹ • x) ∂μ := by
      refine tsum_congr fun γ => ?_
      rw [Set.inter_comm s (γ • t)]
      exact (lintegral_congr_ae (ae_restrict_of_ae (hu γ⁻¹))).symm
    _ = ∫⁻ x in t, u x ∂μ := (hs.setLIntegral_eq_tsum' _ _).symm

/-- Independence of the fundamental domain. Replace the density by zero on the
invariant null set of orbits on which it is not constant. The indicator of the
lifted region times this representative is pointwise invariant, so
`MeasureTheory.IsFundamentalDomain.setLIntegral_eq` applies. -/
theorem sectionEnergy_eq_of_fundamentalDomain [MeasurableSpace M]
    [Countable G] [MeasurableConstSMul G Mt]
    [SMulInvariantMeasure G Mt (riemannianVolume I Mt)]
    (p : Mt → M) (hp : Measurable p) (hpdeck : ∀ (g : G) (x : Mt), p (g • x) = p x)
    (heq : ∀ (g : G) (x : Mt), f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I Set.univ f)
    (hdeck : ∀ g : G, ∃ φ : Diffeomorph I I Mt Mt ⊤,
      (∀ x, φ x = g • x) ∧ ∀ (x : Mt) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w)
    {F F' : Set Mt} (hF : IsFundamentalDomain G F (riemannianVolume I Mt))
    (hF' : IsFundamentalDomain G F' (riemannianVolume I Mt))
    {V : Set M} (hV : MeasurableSet V) :
    sectionEnergy I p heq hf hF V = sectionEnergy I p heq hf hF' V := by
  have hpV : MeasurableSet (p ⁻¹' V) := hp hV
  let d : Mt → ℝ≥0∞ := (p ⁻¹' V).indicator fun x => ENNReal.ofReal (ksEnergyDensity I hf x)
  have hd : ∀ g : G, (fun x => d (g • x)) =ᵐ[riemannianVolume I Mt] d := by
    intro g
    filter_upwards [ksEnergyDensity_ae_deck_invariant I heq hf hdeck g] with x hx
    have hx' : ksEnergyDensity I hf (g • x) = ksEnergyDensity I hf x := hx
    have hmem : g • x ∈ p ⁻¹' V ↔ x ∈ p ⁻¹' V := by
      show p (g • x) ∈ V ↔ p x ∈ V
      rw [hpdeck g x]
    show d (g • x) = d x
    by_cases hxV : x ∈ p ⁻¹' V
    · simp only [d, Set.indicator]
      rw [if_pos (hmem.2 hxV), if_pos hxV, hx']
    · simp only [d, Set.indicator]
      rw [if_neg (fun h => hxV (hmem.1 h)), if_neg hxV]
  have h1 : ∀ S : Set Mt,
      ksEnergy I hf (p ⁻¹' V ∩ S) = ∫⁻ x in S, d x ∂(riemannianVolume I Mt) := by
    intro S
    simp only [ksEnergy, d]
    exact (setLIntegral_indicator hpV _).symm
  show ksEnergy I hf (p ⁻¹' V ∩ F) = ksEnergy I hf (p ⁻¹' V ∩ F')
  rw [h1 F, h1 F']
  exact isFundamentalDomain_setLIntegral_eq_of_ae_smul_invariant hF hF' d hd