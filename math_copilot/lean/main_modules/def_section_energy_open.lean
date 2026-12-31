-- def_section_energy_open: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_section_energy_open_1dadeeed) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Mt : Type*} [EMetricSpace Mt] [ChartedSpace H Mt] [IsManifold I 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : Mt => TangentSpace I x)]
  [IsRiemannianManifold I Mt]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {G : Type*} [Group G] [MulAction G Mt]
  {M : Type*} [TopologicalSpace M] {U : Set M} {ρ : G →* (Z ≃ᵢ Z)} {f : Mt → Z}

/-- Section energy over a region `V` of an open base set `U`, computed on the
chosen ambient fundamental domain of the principal covering. The ambient map
represents the lift on `p ⁻¹' U`: neither equivariance nor Sobolev regularity is
required outside that open lift. As for `sectionEnergy`, the formula is total
in the region argument; its intended input is a measurable `V ⊆ U`. -/
noncomputable def sectionEnergyOpen (p : Mt → M) (_hU : IsOpen U)
    (_heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f) {F : Set Mt}
    (_hF : IsFundamentalDomain G F (riemannianVolume I Mt)) (V : Set M) : ℝ≥0∞ :=
  ksEnergy I hf (p ⁻¹' V ∩ F)

theorem sectionEnergyOpen_eq_ksEnergy (p : Mt → M) (hU : IsOpen U)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f) {F : Set Mt}
    (hF : IsFundamentalDomain G F (riemannianVolume I Mt)) {V : Set M} (_hVU : V ⊆ U) :
    sectionEnergyOpen I p hU heq hf hF V = ksEnergy I hf (p ⁻¹' V ∩ F) := rfl

theorem sectionEnergyOpen_hasENNRealValue (p : Mt → M) (hU : IsOpen U)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f) {F : Set Mt}
    (hF : IsFundamentalDomain G F (riemannianVolume I Mt)) (V : Set M) :
    ∃ e : ℝ≥0∞, sectionEnergyOpen I p hU heq hf hF V = e := ⟨_, rfl⟩

theorem sectionEnergyOpen_univ (p : Mt → M)
    (heq : ∀ (g : G) (x : Mt), f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I Set.univ f) {F : Set Mt}
    (hF : IsFundamentalDomain G F (riemannianVolume I Mt)) (V : Set M) :
    sectionEnergyOpen I p isOpen_univ (fun g x _ => heq g x) hf hF V =
      sectionEnergy I p heq hf hF V := rfl

theorem sectionEnergyOpen_mono (p : Mt → M) (hU : IsOpen U)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f) {F : Set Mt}
    (hF : IsFundamentalDomain G F (riemannianVolume I Mt)) {V W : Set M}
    (hVW : V ⊆ W) (hWU : W ⊆ U) :
    sectionEnergyOpen I p hU heq hf hF V ≤ sectionEnergyOpen I p hU heq hf hF W := by
  exact lintegral_mono_set (fun _ hx => ⟨hVW hx.1, hx.2⟩)

theorem sectionEnergyOpen_iUnion [MeasurableSpace M]
    (p : Mt → M) (hp : Measurable p) (hU : IsOpen U)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f) {F : Set Mt}
    (hF : IsFundamentalDomain G F (riemannianVolume I Mt))
    (V : ℕ → Set M) (hV : ∀ n, MeasurableSet (V n))
    (hVU : ∀ n, V n ⊆ U) (hdisj : Pairwise fun i j => Disjoint (V i) (V j)) :
    sectionEnergyOpen I p hU heq hf hF (⋃ n, V n) =
      ∑' n, sectionEnergyOpen I p hU heq hf hF (V n) := by
  simp only [sectionEnergyOpen, ksEnergy, Set.preimage_iUnion, Set.iUnion_inter]
  refine lintegral_iUnion₀
    (fun index => ((hp (hV index)).nullMeasurableSet).inter hF.nullMeasurableSet) ?_ _
  intro left right hij
  exact ((hdisj hij).preimage p |>.mono Set.inter_subset_left Set.inter_subset_left).aedisjoint

/-- The local density is invariant a.e. on the invariant lift of the open set.
Use domain naturality with conformal factor one and target-isometry naturality.
The two resulting maps agree on the open lift, so `ksPullbackTensor_restrict_open`
identifies their tensors there, and taking the trace identifies their densities. -/
theorem ksEnergyDensity_ae_deck_invariant_open (p : Mt → M)
    (hp : IsQuotientCoveringMap p G)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f)
    (hdeck : ∀ g : G, ∃ φ : Diffeomorph I I Mt Mt ⊤,
      (∀ x, φ x = g • x) ∧ ∀ (x : Mt) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w)
    (g : G) :
    (fun x => ksEnergyDensity I hf (g • x)) =ᵐ[(riemannianVolume I Mt).restrict (p ⁻¹' U)]
      ksEnergyDensity I hf := by
  obtain ⟨deck, haction, hinner⟩ := hdeck g
  have hpre : deck ⁻¹' (p ⁻¹' U) = p ⁻¹' U := by
    ext point
    simp only [Set.mem_preimage, haction, hp.map_smul]
  have hcomposition := ksPullbackTensor_comp_diffeomorph I I hf deck
  rw [hpre] at hcomposition
  obtain ⟨hcomp, hcomp_tensor⟩ := hcomposition
  obtain ⟨hi, hi_tensor⟩ := ksPullbackTensor_comp_target_isometry I hf (ρ g)
  have hagree : Set.EqOn ((ρ g) ∘ f) (f ∘ deck) (p ⁻¹' U) := by
    intro point hpoint
    simpa only [Function.comp_apply, haction] using (heq g point hpoint).symm
  obtain ⟨hlocal, hlocal_tensor⟩ :=
    ksPullbackTensor_restrict_open I hi hf.1 Set.Subset.rfl hagree
  have hdensity : ksEnergyDensity I hcomp = ksEnergyDensity I hlocal := rfl
  filter_upwards [hcomp_tensor, hi_tensor, hlocal_tensor] with point hxcomp hxi hxlocal
  calc
    ksEnergyDensity I hf (g • point) = ksEnergyDensity I hcomp point := by
      rw [← haction point]
      let tangentIso : TangentSpace I point ≃ₗᵢ[ℝ] TangentSpace I (deck point) :=
        (deck.mfderivToContinuousLinearEquiv (by simp) point).toLinearEquiv.isometryOfInner
          (hinner point)
      let basis := stdOrthonormalBasis ℝ (TangentSpace I point)
      simp only [ksEnergyDensity]
      rw [bilinFormTrace_eq_sum _ (basis.map tangentIso), bilinFormTrace_eq_sum _ basis]
      refine Finset.sum_congr rfl fun index _ ↦ ?_
      exact (hxcomp (basis index) (basis index)).symm
    _ = ksEnergyDensity I hf point := by
      rw [hdensity]
      simp only [ksEnergyDensity, hxlocal, hxi]

/-- The zeroed representative of the density cut off to the lifted region.
It retains a value precisely on the orbits on which the cutoff is constant;
the complementary set is the saturation of the exceptional sets. -/
noncomputable def sectionEnergyOpenDensityRep (p : Mt → M)
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f) (V : Set M) : Mt → ℝ≥0∞ := by
  classical
  let e := (p ⁻¹' V).indicator (fun x => ENNReal.ofReal (ksEnergyDensity I hf x))
  exact {x | ∀ g : G, e (g • x) = e x}.indicator e

/-- The zeroed cutoff is pointwise invariant and agrees with the original cutoff
almost everywhere. -/
theorem sectionEnergyOpenDensityRep_spec [MeasurableSpace M] [BorelSpace M]
    [Countable G] [MeasurableConstSMul G Mt]
    [SMulInvariantMeasure G Mt (riemannianVolume I Mt)]
    (p : Mt → M) (hp : IsQuotientCoveringMap p G)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f)
    (hdeck : ∀ g : G, ∃ φ : Diffeomorph I I Mt Mt ⊤,
      (∀ x, φ x = g • x) ∧ ∀ (x : Mt) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w)
    {V : Set M} (hV : MeasurableSet V) (hVU : V ⊆ U) :
    (∀ (g : G) (x : Mt), sectionEnergyOpenDensityRep (G := G) I p hf V (g • x) =
      sectionEnergyOpenDensityRep (G := G) I p hf V x) ∧
    sectionEnergyOpenDensityRep (G := G) I p hf V =ᵐ[riemannianVolume I Mt]
      (p ⁻¹' V).indicator (fun x => ENNReal.ofReal (ksEnergyDensity I hf x)) := by
  classical
  let cutoff := (p ⁻¹' V).indicator (fun point => ENNReal.ofReal (ksEnergyDensity I hf point))
  let good : Set Mt := {point | ∀ deck : G, cutoff (deck • point) = cutoff point}
  change (∀ (deck : G) (point : Mt),
    good.indicator cutoff (deck • point) = good.indicator cutoff point) ∧
    good.indicator cutoff =ᵐ[riemannianVolume I Mt] cutoff
  constructor
  · have moveGood (deck : G) {point : Mt} (hx : point ∈ good) : deck • point ∈ good := by
      intro other
      rw [← mul_smul, hx (other * deck), hx deck]
    intro deck point
    by_cases hx : point ∈ good
    · rw [Set.indicator_of_mem (moveGood deck hx), Set.indicator_of_mem hx]
      exact hx deck
    · have hgx : deck • point ∉ good := fun hgood =>
        hx (by simpa only [inv_smul_smul] using moveGood deck⁻¹ hgood)
      rw [Set.indicator_of_notMem hgx, Set.indicator_of_notMem hx]
  · have hpV : MeasurableSet (p ⁻¹' V) := hp.toIsQuotientMap.continuous.measurable hV
    have hsub : p ⁻¹' V ⊆ p ⁻¹' U := Set.preimage_mono hVU
    have hcutoff (deck : G) :
        ∀ᵐ point ∂riemannianVolume I Mt, cutoff (deck • point) = cutoff point := by
      have hlocal := ksEnergyDensity_ae_deck_invariant_open I p hp heq hf hdeck deck
      have hd := (ae_restrict_iff' hpV).mp
        (ae_restrict_of_ae_restrict_of_subset hsub hlocal)
      filter_upwards [hd] with point hx
      have hmem : deck • point ∈ p ⁻¹' V ↔ point ∈ p ⁻¹' V := by
        simp only [Set.mem_preimage, hp.map_smul]
      by_cases hxV : point ∈ p ⁻¹' V
      · simp only [cutoff, Set.indicator_of_mem (hmem.mpr hxV), Set.indicator_of_mem hxV,
          hx hxV]
      · simp only [cutoff, Set.indicator_of_notMem (fun hmem' => hxV (hmem.mp hmem')),
          Set.indicator_of_notMem hxV]
    filter_upwards [ae_all_iff.mpr hcutoff] with point hx
    exact Set.indicator_of_mem (show point ∈ good from hx) _

/-- Fundamental domain independence follows by applying
`MeasureTheory.IsFundamentalDomain.setLIntegral_eq` to `sectionEnergyOpenDensityRep`. -/
theorem sectionEnergyOpen_eq_of_fundamentalDomain [MeasurableSpace M] [BorelSpace M]
    [Countable G] [MeasurableConstSMul G Mt]
    [SMulInvariantMeasure G Mt (riemannianVolume I Mt)]
    (p : Mt → M) (hp : IsQuotientCoveringMap p G) (hU : IsOpen U)
    (heq : ∀ (g : G) (x : Mt), x ∈ p ⁻¹' U → f (g • x) = ρ g (f x))
    (hf : HasLocallyFiniteKSEnergy I (p ⁻¹' U) f)
    (hdeck : ∀ g : G, ∃ φ : Diffeomorph I I Mt Mt ⊤,
      (∀ x, φ x = g • x) ∧ ∀ (x : Mt) (v w : TangentSpace I x),
        inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w)
    {F F' : Set Mt} (hF : IsFundamentalDomain G F (riemannianVolume I Mt))
    (hF' : IsFundamentalDomain G F' (riemannianVolume I Mt))
    {V : Set M} (hV : MeasurableSet V) (hVU : V ⊆ U) :
    sectionEnergyOpen I p hU heq hf hF V = sectionEnergyOpen I p hU heq hf hF' V := by
  have hpV : MeasurableSet (p ⁻¹' V) := hp.toIsQuotientMap.continuous.measurable hV
  obtain ⟨hInv, hAE⟩ := sectionEnergyOpenDensityRep_spec I p hp heq hf hdeck hV hVU
  simp only [sectionEnergyOpen, ksEnergy, ← setLIntegral_indicator hpV]
  exact (lintegral_congr_ae hAE.restrict).symm.trans
    ((hF.setLIntegral_eq hF' _ hInv).trans (lintegral_congr_ae hAE.restrict))