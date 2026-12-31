-- lemma_prose_9ae0464f73: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_9ae0464f73_4c9a3542) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Bundle Manifold TauCeti
open scoped Manifold

attribute [local instance] IsometryEquiv.instMulAction

/- Transfer of Korevaar–Schoen energies along conformal parametrizations.

The disk lift of a punctured coordinate disk is a conformal parametrization of an open piece of
the universal cover. Harmonicity is transported through it: an injective local isometry preserves
small balls and volumes, hence approximate energies, and two pulled-back conformal metrics on the
same surface are compared by conformal invariance of the energy. -/

section LgHelpers
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- An injective local diffeomorphism between Riemannian surfaces preserving inner products. -/
structure LgIsoEmb {N M : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)]
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] (ι : N → M) : Prop where
  inj : Function.Injective ι
  loc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ι
  inner : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
    inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x w) = inner ℝ v w

section LgVolume

variable {N M : Type*}
  [EMetricSpace N] [ChartedSpace ℂ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)]
  [EMetricSpace M] [ChartedSpace ℂ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  {ι : N → M}

theorem LgIsoEmb.enorm_mfderiv (h : LgIsoEmb ι) (x : N) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x v‖ₑ = ‖v‖ₑ := by
  have h1 : ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h.inner]
  rw [← ofReal_norm, ← ofReal_norm, h1]

theorem LgIsoEmb.pathELength_comp (h : LgIsoEmb ι) {γ : ℝ → N}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ (Icc 0 1)) :
    pathELength 𝓘(ℝ, ℂ) (ι ∘ γ) 0 1 = pathELength 𝓘(ℝ, ℂ) γ 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t ((h.loc (γ t)).mdifferentiableAt one_ne_zero) hd,
    ContinuousLinearMap.comp_apply, h.enorm_mfderiv]

theorem LgIsoEmb.isOpenEmbedding (h : LgIsoEmb ι) : Topology.IsOpenEmbedding ι :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h.loc.contMDiff.continuous h.inj
    h.loc.isOpenMap

theorem LgIsoEmb.isCompact_preimage (h : LgIsoEmb ι) {K : Set M} (hK : IsCompact K)
    (hKr : K ⊆ range ι) : IsCompact (ι ⁻¹' K) :=
  h.isOpenEmbedding.isInducing.isCompact_preimage' hK hKr

variable [IsManifold 𝓘(ℝ, ℂ) 1 N] [IsManifold 𝓘(ℝ, ℂ) 1 M]
  [IsContinuousRiemannianBundle ℂ (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem LgIsoEmb.map_volume (h : LgIsoEmb ι) :
    Measure.map ι (riemannianVolume 𝓘(ℝ, ℂ) N) =
      (riemannianVolume 𝓘(ℝ, ℂ) M).restrict (range ι) := by
  ext s hs
  have hm : Measurable ι := h.isOpenEmbedding.continuous.measurable
  rw [Measure.map_apply hm hs, Measure.restrict_apply hs, ← image_preimage_eq_inter_range,
    riemannianVolume_image_of_inner_mfderiv (hs.preimage hm) h.inj.injOn fun x _ => h.inner x]

theorem LgIsoEmb.restrict_image (h : LgIsoEmb ι) (A : Set N) :
    (riemannianVolume 𝓘(ℝ, ℂ) M).restrict (ι '' A) =
      Measure.map ι ((riemannianVolume 𝓘(ℝ, ℂ) N).restrict A) := by
  have hm : MeasurableEmbedding ι := h.isOpenEmbedding.measurableEmbedding
  rw [← Measure.restrict_restrict_of_subset (image_subset_range ι A), ← h.map_volume,
    hm.restrict_map, h.inj.preimage_image]

theorem LgIsoEmb.lintegral_image (h : LgIsoEmb ι) (A : Set N) (G : M → ℝ≥0∞) :
    ∫⁻ y in ι '' A, G y ∂riemannianVolume 𝓘(ℝ, ℂ) M =
      ∫⁻ x in A, G (ι x) ∂riemannianVolume 𝓘(ℝ, ℂ) N := by
  rw [h.restrict_image, h.isOpenEmbedding.measurableEmbedding.lintegral_map]

theorem LgIsoEmb.volume_image (h : LgIsoEmb ι) (A : Set N) :
    riemannianVolume 𝓘(ℝ, ℂ) M (ι '' A) = riemannianVolume 𝓘(ℝ, ℂ) N A := by
  have := h.lintegral_image A (fun _ => 1)
  simpa using this

theorem LgIsoEmb.withDensity_image (h : LgIsoEmb ι) (V : Set N) (a : M → ℝ≥0∞) :
    ((riemannianVolume 𝓘(ℝ, ℂ) M).restrict (ι '' V)).withDensity a =
      Measure.map ι (((riemannianVolume 𝓘(ℝ, ℂ) N).restrict V).withDensity (a ∘ ι)) := by
  have hme : MeasurableEmbedding ι := h.isOpenEmbedding.measurableEmbedding
  ext s hs
  rw [withDensity_apply _ hs, h.restrict_image, hme.restrict_map, hme.lintegral_map,
    hme.map_apply, withDensity_apply _ (hme.measurable hs)]
  rfl

variable {Z : Type*} [MetricSpace Z]

/-- The ball averages defining the approximate energies agree at small scales. -/
theorem LgIsoEmb.ball_average (h : LgIsoEmb ι) (w : M → Z) {V : Set N} {r : NNReal} {x : N}
    (hball : {y : M | riemannianEDist 𝓘(ℝ, ℂ) (ι x) y < (r : ℝ≥0∞)} =
        ι '' {y : N | riemannianEDist 𝓘(ℝ, ℂ) x y < (r : ℝ≥0∞)}) :
    (∫⁻ y in {y : M | riemannianEDist 𝓘(ℝ, ℂ) (ι x) y < (r : ℝ≥0∞)} ∩ ι '' V,
        (edist (w (ι x)) (w y)) ^ 2 ∂riemannianVolume 𝓘(ℝ, ℂ) M) /
      ((r : ℝ≥0∞) ^ 2 * riemannianVolume 𝓘(ℝ, ℂ) M
        ({y : M | riemannianEDist 𝓘(ℝ, ℂ) (ι x) y < (r : ℝ≥0∞)} ∩ ι '' V)) =
    (∫⁻ y in {y : N | riemannianEDist 𝓘(ℝ, ℂ) x y < (r : ℝ≥0∞)} ∩ V,
        (edist ((w ∘ ι) x) ((w ∘ ι) y)) ^ 2 ∂riemannianVolume 𝓘(ℝ, ℂ) N) /
      ((r : ℝ≥0∞) ^ 2 * riemannianVolume 𝓘(ℝ, ℂ) N
        ({y : N | riemannianEDist 𝓘(ℝ, ℂ) x y < (r : ℝ≥0∞)} ∩ V)) := by
  rw [hball, ← image_inter h.inj, h.lintegral_image, h.volume_image]
  rfl

end LgVolume

section LgDistance

variable {N M : Type*}
  [EMetricSpace N] [ChartedSpace ℂ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)]
  [EMetricSpace M] [ChartedSpace ℂ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  {ι : N → M}
  [IsRiemannianManifold 𝓘(ℝ, ℂ) N] [IsRiemannianManifold 𝓘(ℝ, ℂ) M]

theorem LgIsoEmb.edist_le (h : LgIsoEmb ι) (x y : N) : edist (ι x) (ι y) ≤ edist x y := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) x y,
    IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (ι x) (ι y)]
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ => ?_
  rw [← h.pathELength_comp hγ]
  exact riemannianEDist_le_pathELength (h.loc.contMDiff.comp_contMDiffOn hγ) (congrArg ι h0)
    (congrArg ι h1) zero_le_one

theorem LgIsoEmb.edist_eq (h : LgIsoEmb ι) {x y : N} {r : ℝ≥0∞}
    (hball : Metric.eball (ι x) r ⊆ range ι) (hy : edist (ι x) (ι y) < r) :
    edist x y = edist (ι x) (ι y) := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (h.edist_le x y)
  have hnear : riemannianEDist 𝓘(ℝ, ℂ) (ι x) (ι y) < min c r := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (ι x) (ι y)]
    exact lt_min hc hy
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hnear
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ range ι := by
    intro t ht
    apply hball
    rw [Metric.mem_eball, ← h0, edist_comm]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hlen (min_le_right _ _))
    exact (IsRiemannianManifold.edist_le_pathELength
      (hγ.mono (Icc_subset_Icc_right ht.2)) ht.1).trans (pathELength_mono le_rfl ht.2)
  have : Nonempty N := ⟨x⟩
  let η : ℝ → N := fun t => Function.invFun ι (γ t)
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, ι (η t) = γ t := fun t ht =>
    Function.invFun_eq (hmap t ht)
  have hηC : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 η (Icc 0 1) := by
    intro t ht
    obtain ⟨Ψ, hsrc, hΨ⟩ := h.loc (η t)
    have htgt : γ t ∈ Ψ.target := by
      rw [← hη t ht, hΨ hsrc]
      exact Ψ.toPartialEquiv.map_source hsrc
    have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun s => Ψ.toPartialEquiv.symm (γ s))
        (Icc 0 1) t :=
      ((Ψ.contMDiffOn_invFun).contMDiffAt (Ψ.open_target.mem_nhds htgt)).comp_contMDiffWithinAt t
        (hγ t ht)
    have hev : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ψ.target → η s = Ψ.toPartialEquiv.symm (γ s) := by
      intro s hs hst
      apply h.inj
      rw [hη s hs, hΨ (Ψ.toPartialEquiv.map_target hst)]
      exact (Ψ.toPartialEquiv.right_inv hst).symm
    refine hc.congr_of_eventuallyEq ?_ (hev t ht htgt)
    filter_upwards [(hγ.continuousOn t ht).preimage_mem_nhdsWithin (Ψ.open_target.mem_nhds htgt),
      self_mem_nhdsWithin] with s hs hs'
    exact hev s hs' hs
  have hη0 : η 0 = x := h.inj ((hη 0 (by simp)).trans h0)
  have hη1 : η 1 = y := h.inj ((hη 1 (by simp)).trans h1)
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) x y]
  refine (riemannianEDist_le_pathELength hηC hη0 hη1 zero_le_one).trans_lt ?_
  rw [← h.pathELength_comp hηC, pathELength_congr (γ := ι ∘ η) (γ' := γ) fun t ht => hη t ht]
  exact lt_of_lt_of_le hlen (min_le_left _ _)

theorem LgIsoEmb.exists_ball (h : LgIsoEmb ι) {K : Set N} (hK : IsCompact K) :
    ∃ δ : NNReal, 0 < δ ∧ ∀ x ∈ K, ∀ r : NNReal, r ≤ δ →
      {y : M | riemannianEDist 𝓘(ℝ, ℂ) (ι x) y < (r : ℝ≥0∞)} =
        ι '' {y : N | riemannianEDist 𝓘(ℝ, ℂ) x y < (r : ℝ≥0∞)} := by
  obtain ⟨δ, hδ, hsub⟩ := (hK.image h.isOpenEmbedding.continuous).exists_thickening_subset_open
    h.isOpenEmbedding.isOpen_range (image_subset_range ι K)
  refine ⟨⟨δ, hδ.le⟩, hδ, fun x hx r hr => ?_⟩
  have hball : Metric.eball (ι x) (r : ℝ≥0∞) ⊆ range ι := by
    intro y hy
    apply hsub
    rw [Metric.mem_thickening_iff_exists_edist_lt]
    refine ⟨ι x, mem_image_of_mem ι hx, lt_of_lt_of_le hy ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hr
  ext y
  simp only [mem_ofPred_eq, mem_image]
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (ι x) y]
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := hball (by rwa [Metric.mem_eball, edist_comm])
    refine ⟨z, ?_, rfl⟩
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) x z, h.edist_eq hball hy]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) x z] at hz
    exact (h.edist_le x z).trans_lt hz

end LgDistance

section LgDensity

variable {X : Type*} [EMetricSpace X] [ChartedSpace ℂ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) X] [IsManifold 𝓘(ℝ, ℂ) 1 X]
  [IsContinuousRiemannianBundle ℂ (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {U V : Set X} {f : X → Z}

theorem lgDensity_aemeasurable (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) :
    AEMeasurable (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hf x))
      ((riemannianVolume 𝓘(ℝ, ℂ) X).restrict U) := by
  have h1 := (ksSphereApproxEnergy_weakLimit 𝓘(ℝ, ℂ) hf).1
  have h2 := h1.const_mul (ksEuclideanUnitBallVolume (Module.finrank ℝ ℂ))⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc, ENNReal.inv_mul_cancel (uvShell_ballVolume_pos _).ne'
    (uvShell_ballVolume_ne_top _), one_mul]

theorem lgFinite_restrict (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hV : IsOpen V)
    (hc : IsCompact (closure V)) (hVU : closure V ⊆ U) (x₀ : X) :
    HasFiniteKSEnergy 𝓘(ℝ, ℂ) V f := by
  refine ⟨hf.restrict 𝓘(ℝ, ℂ) hV (subset_closure.trans hVU), ?_, f x₀, ?_⟩
  · have h1 := ksEnergy_lt_top_of_locallyFinite 𝓘(ℝ, ℂ) hf hV hc hVU
    refine lt_of_le_of_lt (le_of_eq ?_) h1
    unfold ksEnergy
    refine lintegral_congr_ae ?_
    filter_upwards [ksEnergyDensity_restrict 𝓘(ℝ, ℂ) hf hV (subset_closure.trans hVU)] with x hx
    rw [hx]
  · exact lt_of_le_of_lt (lintegral_mono_set subset_closure) ((hf.2.2 _ hc hVU).1 (f x₀))

end LgDensity

/-- Extension by zero of a compactly supported continuous function along an open embedding. -/
theorem lgContinuous_extend {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {j : A → B} (hj : Topology.IsOpenEmbedding j) {g : A → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) : Continuous (Function.extend j g 0) := by
  refine continuous_of_tsupport fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := hc.tsupport_extend_zero_subset hj.continuous hx
  rw [← hj.continuousAt_iff, Function.extend_comp hj.injective]
  exact hg.continuousAt

theorem lgIntegral_withDensity_congr {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {g : A → ℝ} {K : Set A} (hK : MeasurableSet K) (hg : ∀ x ∉ K, g x = 0) {a b : A → ℝ≥0∞}
    (hab : ∀ x ∈ K, a x = b x) :
    ∫ x, g x ∂(ν.withDensity a) = ∫ x, g x ∂(ν.withDensity b) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) hg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := ν.withDensity b) hg,
    restrict_withDensity hK, restrict_withDensity hK]
  congr 1
  exact withDensity_congr_ae ((ae_restrict_iff' hK).mpr (Eventually.of_forall hab))

section LgEnergy

variable {N M : Type*}
  [EMetricSpace N] [ChartedSpace ℂ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)]
  [EMetricSpace M] [ChartedSpace ℂ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  {ι : N → M}
  [IsRiemannianManifold 𝓘(ℝ, ℂ) N] [IsRiemannianManifold 𝓘(ℝ, ℂ) M]
  [IsManifold 𝓘(ℝ, ℂ) 1 N] [IsManifold 𝓘(ℝ, ℂ) 1 M]
  [IsContinuousRiemannianBundle ℂ (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z]

/-- An injective local isometry transports local finiteness of the energy. -/
theorem LgIsoEmb.hasLocallyFinite_iff (h : LgIsoEmb ι) (w : M → Z) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set N) (w ∘ ι) ↔
      HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range ι) w := by
  have hme : MeasurableEmbedding ι := h.isOpenEmbedding.measurableEmbedding
  have hmeas : AEStronglyMeasurable (w ∘ ι) ((riemannianVolume 𝓘(ℝ, ℂ) N).restrict univ) ↔
      AEStronglyMeasurable w ((riemannianVolume 𝓘(ℝ, ℂ) M).restrict (range ι)) := by
    rw [Measure.restrict_univ, ← h.map_volume, hme.aestronglyMeasurable_map_iff]
  unfold HasLocallyFiniteKSEnergy
  dsimp only
  rw [hmeas]
  constructor
  · rintro ⟨-, hm, hK⟩
    refine ⟨h.isOpenEmbedding.isOpen_range, hm, fun K hKc hKr => ?_⟩
    have hK'c := h.isCompact_preimage hKc hKr
    have hKeq : K = ι '' (ι ⁻¹' K) := by
      rw [image_preimage_eq_inter_range, inter_eq_left.mpr hKr]
    obtain ⟨hq, C, hC, δ, hδ, hb⟩ := hK _ hK'c (subset_univ _)
    obtain ⟨δ', hδ', hball⟩ := h.exists_ball hK'c
    refine ⟨fun q => ?_, C, hC, min δ δ', lt_min hδ hδ', fun r hr hrδ => ?_⟩
    · rw [hKeq, h.lintegral_image]
      exact hq q
    · rw [hKeq, h.lintegral_image]
      refine le_trans (le_of_eq ?_) (hb r hr (lt_of_lt_of_le hrδ (min_le_left _ _)))
      refine setLIntegral_congr_fun (hKc.isClosed.preimage
        h.isOpenEmbedding.continuous).measurableSet fun x hx => ?_
      have := h.ball_average w (V := univ) (hball x hx r (hrδ.le.trans (min_le_right _ _)))
      rw [image_univ] at this
      exact this
  · rintro ⟨-, hm, hK⟩
    refine ⟨isOpen_univ, hm, fun K hKc _ => ?_⟩
    obtain ⟨hq, C, hC, δ, hδ, hb⟩ := hK _ (hKc.image h.isOpenEmbedding.continuous)
      (image_subset_range _ _)
    obtain ⟨δ', hδ', hball⟩ := h.exists_ball hKc
    refine ⟨fun q => ?_, C, hC, min δ δ', lt_min hδ hδ', fun r hr hrδ => ?_⟩
    · have := hq q
      rwa [h.lintegral_image] at this
    · have hb' := hb r hr (lt_of_lt_of_le hrδ (min_le_left _ _))
      rw [h.lintegral_image] at hb'
      refine le_trans (le_of_eq ?_) hb'
      refine setLIntegral_congr_fun hKc.isClosed.measurableSet fun x hx => ?_
      have := h.ball_average w (V := univ) (hball x hx r (hrδ.le.trans (min_le_right _ _)))
      rw [image_univ] at this
      exact this.symm

variable [IsCATZeroSpace Z]

theorem LgIsoEmb.integral_density_eq (h : LgIsoEmb ι) {w : M → Z} {V : Set N}
    (h₁ : HasFiniteKSEnergy 𝓘(ℝ, ℂ) V (w ∘ ι))
    (h₂ : HasFiniteKSEnergy 𝓘(ℝ, ℂ) (ι '' V) w) {g : N → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    ∫ x, g x ∂(((riemannianVolume 𝓘(ℝ, ℂ) N).restrict V).withDensity
        (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₂.localEnergy (ι x)))) =
      ∫ x, g x ∂(((riemannianVolume 𝓘(ℝ, ℂ) N).restrict V).withDensity
        (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₁.localEnergy x))) := by
  have hj := h.isOpenEmbedding
  have hme : MeasurableEmbedding ι := hj.measurableEmbedding
  let φ : M → ℝ := Function.extend ι g 0
  have hφι : φ ∘ ι = g := Function.extend_comp h.inj g 0
  have hφ : Continuous φ := lgContinuous_extend hj hg hgc
  have hφc : HasCompactSupport φ := hgc.extend_zero hj.continuous
  have hφV : tsupport φ ⊆ ι '' V :=
    (hgc.tsupport_extend_zero_subset hj.continuous).trans (image_mono hgV)
  have hcv : ∀ a : M → ℝ≥0∞,
      ∫ x, φ x ∂(((riemannianVolume 𝓘(ℝ, ℂ) M).restrict (ι '' V)).withDensity a) =
        ∫ x, g x ∂(((riemannianVolume 𝓘(ℝ, ℂ) N).restrict V).withDensity (a ∘ ι)) := by
    intro a
    rw [h.withDensity_image, hme.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun x => congrFun hφι x)
  have hN := ksEnergyDensity_weakLimit 𝓘(ℝ, ℂ) h₁ g hg hgc hgV
  have hM := ksEnergyDensity_weakLimit 𝓘(ℝ, ℂ) h₂ φ hφ hφc hφV
  simp only [hcv] at hM
  refine tendsto_nhds_unique (hM.congr' ?_) hN
  obtain ⟨δ, hδ, hball⟩ := h.exists_ball (K := tsupport g) hgc
  have hev : ∀ᶠ r : NNReal in 𝓝[>] 0, r ≤ δ :=
    (nhdsWithin_le_nhds) (Iic_mem_nhds hδ)
  filter_upwards [hev] with r hr
  refine lgIntegral_withDensity_congr (K := tsupport g) (isClosed_tsupport g).measurableSet
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) fun x hx => ?_
  simp only [Function.comp_apply, ksApproxEnergyDensity]
  congr 1
  exact h.ball_average w (hball x hx r hr)

theorem LgIsoEmb.density_local (h : LgIsoEmb ι) [IsManifold 𝓘(ℝ, ℂ) ∞ N] {w : M → Z}
    (h₁ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set N) (w ∘ ι))
    (h₂ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range ι) w) (x₀ : N) :
    ∃ V : Set N, IsOpen V ∧ x₀ ∈ V ∧ ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) N, x ∈ V →
      ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₂ (ι x)) =
        ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₁ x) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace ℂ N
  have hj := h.isOpenEmbedding
  have hme : MeasurableEmbedding ι := hj.measurableEmbedding
  obtain ⟨V, hVo, hxV, hVc⟩ := exists_isOpen_mem_isCompact_closure x₀
  refine ⟨V, hVo, hxV, ?_⟩
  have hιVo : IsOpen (ι '' V) := hj.isOpenMap _ hVo
  have hcl : closure (ι '' V) ⊆ ι '' closure V :=
    closure_minimal (image_mono subset_closure) (hVc.image hj.continuous).isClosed
  have hιVc : IsCompact (closure (ι '' V)) :=
    (hVc.image hj.continuous).of_isClosed_subset isClosed_closure hcl
  have hf₁ := lgFinite_restrict h₁ hVo hVc (subset_univ _) x₀
  have hf₂ := lgFinite_restrict h₂ hιVo hιVc (hcl.trans (image_subset_range _ _)) (ι x₀)
  -- the two densities on the small set
  let a : N → ℝ≥0∞ := fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hf₂.localEnergy (ι x))
  let b : N → ℝ≥0∞ := fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hf₁.localEnergy x)
  have hb : AEMeasurable b ((riemannianVolume 𝓘(ℝ, ℂ) N).restrict V) :=
    lgDensity_aemeasurable hf₁.localEnergy
  have ha : AEMeasurable a ((riemannianVolume 𝓘(ℝ, ℂ) N).restrict V) := by
    have := lgDensity_aemeasurable hf₂.localEnergy
    rw [h.restrict_image, hme.aemeasurable_map_iff] at this
    exact this
  have hbf : ∫⁻ x in V, b x ∂riemannianVolume 𝓘(ℝ, ℂ) N ≠ ⊤ := hf₁.energy_lt_top.ne
  have haf : ∫⁻ x in V, a x ∂riemannianVolume 𝓘(ℝ, ℂ) N ≠ ⊤ := by
    have := hf₂.energy_lt_top.ne
    unfold ksEnergy at this
    rwa [h.lintegral_image] at this
  have hai := integrable_toReal_of_lintegral_ne_top ha haf
  have hbi := integrable_toReal_of_lintegral_ne_top hb hbf
  have hzero : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) N, x ∈ V → (a x).toReal - (b x).toReal = 0 := by
    refine hVo.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, ℂ)
      (IntegrableOn.locallyIntegrableOn (hai.sub hbi)) fun g hg hgc hgV => ?_
    have hgeq := h.integral_density_eq hf₁ hf₂ hg.continuous hgc hgV
    rw [integral_withDensity_eq_integral_toReal_smul₀ ha
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hb
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at hgeq
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
    · simp only [smul_eq_mul, mul_sub]
      rw [integral_sub, sub_eq_zero]
      · simpa only [smul_eq_mul, mul_comm] using hgeq
      · obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg.continuous
        exact hai.bdd_mul hg.continuous.aestronglyMeasurable (Eventually.of_forall hC)
      · obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg.continuous
        exact hbi.bdd_mul hg.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    · intro x hx
      have : g x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hgV hx')
      simp [this]
  have hr₁ := ksEnergyDensity_restrict 𝓘(ℝ, ℂ) h₁ hVo (subset_univ V)
  have hr₂ := ksEnergyDensity_restrict 𝓘(ℝ, ℂ) h₂ hιVo (image_subset_range ι V)
  rw [h.restrict_image, EventuallyEq, hme.ae_map_iff, ae_restrict_iff' hVo.measurableSet] at hr₂
  rw [EventuallyEq, ae_restrict_iff' hVo.measurableSet] at hr₁
  filter_upwards [hzero, hr₁, hr₂] with x hx0 hx1 hx2 hxV
  rw [← hx1 hxV, ← hx2 hxV]
  exact (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mp
    (sub_eq_zero.mp (hx0 hxV))

/-- Energies are preserved by injective local isometries. -/
theorem LgIsoEmb.energy_image (h : LgIsoEmb ι) [IsManifold 𝓘(ℝ, ℂ) ∞ N] {w : M → Z}
    (h₁ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set N) (w ∘ ι))
    (h₂ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range ι) w) (B : Set N) :
    ksEnergy 𝓘(ℝ, ℂ) h₂ (ι '' B) = ksEnergy 𝓘(ℝ, ℂ) h₁ B := by
  have hae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, ℂ) N,
      ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₂ (ι x)) =
        ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₁ x) := by
    refine measure_null_of_locally_null _ fun x _ => ?_
    obtain ⟨V, hVo, hxV, hV⟩ := h.density_local h₁ h₂ x
    refine ⟨{y | ¬ (ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₂ (ι y)) =
        ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) h₁ y))} ∩ V, ?_, ?_⟩
    · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV))
    · refine measure_mono_null ?_ hV
      rintro y ⟨hy, hyV⟩ hc
      exact hy (hc hyV)
  unfold ksEnergy
  rw [h.lintegral_image]
  exact lintegral_congr_ae (ae_restrict_of_ae hae)

end LgEnergy

/-- Pull back a continuous Riemannian metric along a local diffeomorphism. -/
theorem lgExists_pullbackMetric {N M : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) 1 N] [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    {j : N → M} (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 j) :
    ∃ g : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x),
      (letI := g; IsContinuousRiemannianBundle ℂ (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x)) ∧
      ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, ℂ) x), (letI := g; inner ℝ v w) =
        inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x w) := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let G := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, ℂ)) (n := 0) (F := ℂ) (V := fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)
  let P := G.pullback j (by simpa using hloc.contMDiff)
    (fun x => (hloc.isInvertible_mfderiv one_ne_zero x).injective)
  let g : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨P.toRiemannianMetric⟩
  refine ⟨g, ?_, fun x v w => ?_⟩
  · let _ := g
    exact ⟨P.inner, P.contMDiff.continuous, fun x v w => rfl⟩
  change P.inner x v w = _
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

section LgConformal

variable {N : Type*} [T : TopologicalSpace N] [T3Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℝ, ℂ) 1 N] [IsManifold 𝓘(ℝ, ℂ) ∞ N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  {M₁ : Type*} [EMetricSpace M₁] [ChartedSpace ℂ M₁]
  [RiemannianBundle (fun x : M₁ => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) M₁] [IsManifold 𝓘(ℝ, ℂ) 1 M₁]
  [IsContinuousRiemannianBundle ℂ (fun x : M₁ => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace M₁] [BorelSpace M₁] [SecondCountableTopology M₁]
  {M₂ : Type*} [EMetricSpace M₂] [ChartedSpace ℂ M₂]
  [RiemannianBundle (fun x : M₂ => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) M₂] [IsManifold 𝓘(ℝ, ℂ) 1 M₂]
  [IsContinuousRiemannianBundle ℂ (fun x : M₂ => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace M₂] [BorelSpace M₂] [SecondCountableTopology M₂]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

/-- Two conformally related local parametrizations of surfaces by the same surface
transfer finite-energy maps and their energies. -/
theorem lgConformal_pair {j₁ : N → M₁} {j₂ : N → M₂}
    (hinj₁ : Function.Injective j₁) (hloc₁ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 j₁)
    (hinj₂ : Function.Injective j₂) (hloc₂ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 j₂)
    {c : N → ℝ} (hc : ∀ x, 0 < c x)
    (hconf : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j₂ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j₂ x w) : ℝ) =
        c x * inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j₁ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j₁ x w))
    {w₁ : M₁ → Z} {w₂ : M₂ → Z} (hw : w₁ ∘ j₁ = w₂ ∘ j₂)
    (h₁ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range j₁) w₁) :
    ∃ h₂ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range j₂) w₂,
      ∀ B : Set N, ksEnergy 𝓘(ℝ, ℂ) h₁ (j₁ '' B) = ksEnergy 𝓘(ℝ, ℂ) h₂ (j₂ '' B) := by
  obtain ⟨g₁, hg₁, hi₁⟩ := lgExists_pullbackMetric hloc₁
  obtain ⟨g₂, hg₂, hi₂⟩ := lgExists_pullbackMetric hloc₂
  let d₁ : EMetricSpace N := letI := g₁; letI := hg₁; EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) N
  let d₂ : EMetricSpace N := letI := g₂; letI := hg₂; EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) N
  have ht₁ : T = d₁.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace := rfl
  have ht₂ : T = d₂.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace := rfl
  have hd₁ : letI := @EMetricSpace.replaceTopology N T d₁ ht₁; letI := g₁
      IsRiemannianManifold 𝓘(ℝ, ℂ) N := by
    let _ := @EMetricSpace.replaceTopology N T d₁ ht₁
    let _ := g₁
    exact ⟨fun x y => rfl⟩
  have hd₂ : letI := @EMetricSpace.replaceTopology N T d₂ ht₂; letI := g₂
      IsRiemannianManifold 𝓘(ℝ, ℂ) N := by
    let _ := @EMetricSpace.replaceTopology N T d₂ ht₂
    let _ := g₂
    exact ⟨fun x y => rfl⟩
  have hscale : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      (letI := g₂; inner ℝ v w : ℝ) = c x * (letI := g₁; inner ℝ v w) := by
    intro x v w
    rw [hi₁, hi₂, hconf]
  -- the first surface
  have hN₁ : letI := @EMetricSpace.replaceTopology N T d₁ ht₁
      letI := g₁; letI := hg₁; letI := hd₁
      ∃ h : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set N) (w₁ ∘ j₁),
        ∀ B : Set N, ksEnergy 𝓘(ℝ, ℂ) h₁ (j₁ '' B) = ksEnergy 𝓘(ℝ, ℂ) h B := by
    let _ := @EMetricSpace.replaceTopology N T d₁ ht₁
    let _ := g₁; let _ := hg₁; let _ := hd₁
    have hE : LgIsoEmb j₁ := ⟨hinj₁, hloc₁, fun x v w => (hi₁ x v w).symm⟩
    exact ⟨(hE.hasLocallyFinite_iff w₁).mpr h₁, fun B => hE.energy_image _ h₁ B⟩
  obtain ⟨hN₁, hE₁⟩ := hN₁
  obtain ⟨hN₂, hE₂⟩ := ksEnergy_eq_of_conformal_change 𝓘(ℝ, ℂ) Complex.finrank_real_complex
    g₁ g₂ hg₁ hg₂ d₁ d₂ ht₁ ht₂ hd₁ hd₂ c hc hscale hN₁
  -- the second surface
  let _ := @EMetricSpace.replaceTopology N T d₂ ht₂
  let _ := g₂; let _ := hg₂; let _ := hd₂
  have hE : LgIsoEmb j₂ := ⟨hinj₂, hloc₂, fun x v w => (hi₂ x v w).symm⟩
  have hN₂' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set N) (w₂ ∘ j₂) := hw ▸ hN₂
  refine ⟨(hE.hasLocallyFinite_iff w₂).mp hN₂', fun B => ?_⟩
  rw [hE.energy_image hN₂', hE₁, hE₂ B (subset_univ B)]
  congr 1

end LgConformal

section LgConformalBasics

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  {Φ : ℂ → M} {S : TopologicalSpace.Opens ℂ}

/-- The hypotheses on a conformal parametrization of an open piece of a surface. -/
structure LgConformalOn (Φ : ℂ → M) (S : TopologicalSpace.Opens ℂ) : Prop where
  inj : InjOn Φ S
  loc : ∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x
  conf : ∃ lam : ℂ → ℝ, ∀ x ∈ S, 0 < lam x ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
    (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x w) : ℝ) =
      lam x * inner ℝ v w

theorem LgConformalOn.injective (h : LgConformalOn Φ S) :
    Function.Injective (Φ ∘ (Subtype.val : S → ℂ)) :=
  fun x y hxy => Subtype.ext (h.inj x.2 y.2 hxy)

theorem LgConformalOn.isLocalDiffeomorph (h : LgConformalOn Φ S) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Φ ∘ (Subtype.val : S → ℂ)) :=
  fun x => (isLocalDiffeomorph_subtype_val x).comp (hg := h.loc x x.2)

theorem lgRange_comp_val {A : Type*} (Φ : ℂ → A) (S : TopologicalSpace.Opens ℂ) :
    range (Φ ∘ (Subtype.val : S → ℂ)) = Φ '' S := by
  rw [range_comp, Subtype.range_coe]

theorem lgImage_preimage_val {S : TopologicalSpace.Opens ℂ} {B : Set ℂ} (hB : B ⊆ S) :
    (Subtype.val : S → ℂ) '' ((Subtype.val : S → ℂ) ⁻¹' B) = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨⟨x, hB hx⟩, hx, rfl⟩

theorem LgConformalOn.isOpen_image (h : LgConformalOn Φ S) {B : Set ℂ} (hB : IsOpen B)
    (hBS : B ⊆ S) : IsOpen (Φ '' B) := by
  have h1 := h.isLocalDiffeomorph.isOpenMap _ (hB.preimage continuous_subtype_val)
  rwa [image_comp, lgImage_preimage_val hBS] at h1

theorem LgConformalOn.conf_mfderiv (h : LgConformalOn Φ S) :
    ∃ c : S → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : S) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ ∘ (Subtype.val : S → ℂ)) x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ ∘ (Subtype.val : S → ℂ)) x w) : ℝ) =
        c x * inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : S → ℂ) x v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : S → ℂ) x w) := by
  obtain ⟨lam, hlam⟩ := h.conf
  refine ⟨fun x => lam x, fun x => (hlam x x.2).1, fun x v w => ?_⟩
  have hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : S → ℂ) x :=
    ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := 1)) x).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp x ((h.loc x x.2).mdifferentiableAt one_ne_zero) hv]
  exact (hlam x x.2).2 _ _

end LgConformalBasics

section LgHarmonic

variable {M : Type*} [EMetricSpace M] [ChartedSpace ℂ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) M] [IsManifold 𝓘(ℝ, ℂ) 1 M]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

/-- Energies of maps agreeing on an open set agree on its subsets. -/
theorem lgEnergy_congr_open {U V : Set M} {f f' : M → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hV : IsOpen V) (hVU : V ⊆ U)
    (hf' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) V f') (heq : EqOn f f' V) {B : Set M} (hB : B ⊆ V) :
    ksEnergy 𝓘(ℝ, ℂ) hf' B = ksEnergy 𝓘(ℝ, ℂ) hf B := by
  obtain ⟨h, hae⟩ := ksPullbackTensor_restrict_open 𝓘(ℝ, ℂ) hf hV hVU heq
  unfold ksEnergy
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hB hae] with x hx
  unfold ksEnergyDensity
  rw [hx]

/-- Local finiteness only depends on the values on the open set. -/
theorem lgLocallyFinite_congr {U V : Set M} {f f' : M → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hV : IsOpen V) (hVU : V ⊆ U)
    (heq : EqOn f f' V) : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) V f' :=
  (ksPullbackTensor_restrict_open 𝓘(ℝ, ℂ) hf hV hVU heq).1

variable {Φ : ℂ → M} {S : TopologicalSpace.Opens ℂ}

/-- Transfer of finite energy maps from the parameter domain to the surface. -/
theorem LgConformalOn.push (h : LgConformalOn Φ S) {u : ℂ → Z} {g : M → Z}
    (hug : ∀ x ∈ S, u x = g (Φ x)) (hu : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (S : Set ℂ) u) :
    ∃ hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Φ '' S) g,
      ∀ B : Set ℂ, B ⊆ S → ksEnergy 𝓘(ℝ, ℂ) hu B = ksEnergy 𝓘(ℝ, ℂ) hg (Φ '' B) := by
  obtain ⟨c, hc, hconf⟩ := h.conf_mfderiv
  have hr : range (Subtype.val : S → ℂ) = S := Subtype.range_coe
  have hu' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range (Subtype.val : S → ℂ)) u := by
    rw [hr]; exact hu
  obtain ⟨h₂, hE⟩ := lgConformal_pair (Z := Z) (j₁ := (Subtype.val : S → ℂ))
    (j₂ := Φ ∘ (Subtype.val : S → ℂ)) Subtype.val_injective isLocalDiffeomorph_subtype_val
    h.injective h.isLocalDiffeomorph hc hconf (w₁ := u) (w₂ := g)
    (funext fun x => hug x x.2) hu'
  have hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Φ '' S) g := by
    rw [← lgRange_comp_val]; exact h₂
  refine ⟨hg, fun B hB => ?_⟩
  have hB' := hE ((Subtype.val : S → ℂ) ⁻¹' B)
  rw [image_comp, lgImage_preimage_val hB] at hB'
  have e1 : ksEnergy 𝓘(ℝ, ℂ) hu' B = ksEnergy 𝓘(ℝ, ℂ) hu B := by congr 1
  have e2 : ksEnergy 𝓘(ℝ, ℂ) h₂ (Φ '' B) = ksEnergy 𝓘(ℝ, ℂ) hg (Φ '' B) := by
    congr 1; exact lgRange_comp_val Φ S
  rw [← e1, hB', e2]

/-- Transfer of finite energy maps from the surface to the parameter domain. -/
theorem LgConformalOn.pull (h : LgConformalOn Φ S) {u : ℂ → Z} {g : M → Z}
    (hug : ∀ x ∈ S, u x = g (Φ x)) (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Φ '' S) g) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (S : Set ℂ) u := by
  obtain ⟨c, hc, hconf⟩ := h.conf_mfderiv
  have hr : range (Subtype.val : S → ℂ) = S := Subtype.range_coe
  have hg' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (range (Φ ∘ (Subtype.val : S → ℂ))) g := by
    rw [lgRange_comp_val]; exact hg
  obtain ⟨h₂, -⟩ := lgConformal_pair (Z := Z) (j₂ := (Subtype.val : S → ℂ))
    (j₁ := Φ ∘ (Subtype.val : S → ℂ)) h.injective h.isLocalDiffeomorph
    Subtype.val_injective isLocalDiffeomorph_subtype_val (c := fun x => (c x)⁻¹)
    (fun x => inv_pos.mpr (hc x)) (fun x v w => by
      rw [hconf, inv_mul_cancel_left₀ (hc x).ne']) (w₁ := g) (w₂ := u)
    (funext fun x => (hug x x.2).symm) hg'
  rw [hr] at h₂
  exact h₂

/-- Harmonic maps pull back to harmonic maps under conformal parametrizations of surfaces. -/
theorem LgConformalOn.harmonic (h : LgConformalOn Φ S) {f : M → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) univ f) {F : ℂ → Z} (hFc : Continuous F)
    (hF : ∀ x ∈ S, F x = f (Φ x)) : IsKSHarmonicOn 𝓘(ℝ, ℂ) (S : Set ℂ) F := by
  obtain ⟨hfc, hf₀, hmin⟩ := hf
  have hPo : IsOpen (Φ '' S) := h.isOpen_image S.isOpen subset_rfl
  have hfP : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Φ '' S) f :=
    lgLocallyFinite_congr hf₀ hPo (subset_univ _) (eqOn_refl f _)
  have hF₀ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (S : Set ℂ) F := h.pull hF hfP
  refine ⟨hFc, hF₀, fun x hx => ?_⟩
  obtain ⟨B₀, hB₀o, hxB₀, hB₀c, -, hB₀⟩ := hmin (Φ x) (mem_univ _)
  have hnhds : (S : Set ℂ) ∩ Φ ⁻¹' B₀ ∈ 𝓝 x :=
    inter_mem (S.isOpen.mem_nhds hx)
      ((h.loc x hx).contMDiffAt.continuousAt.preimage_mem_nhds (hB₀o.mem_nhds hxB₀))
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  have hcl : closure (Metric.ball x ε) ⊆ Metric.closedBall x ε := Metric.closure_ball_subset_closedBall
  have hBS : Metric.ball x ε ⊆ S := fun y hy => (hsub (Metric.ball_subset_closedBall hy)).1
  refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    (isCompact_closedBall x ε).of_isClosed_subset isClosed_closure hcl,
    hcl.trans fun y hy => (hsub hy).1, ?_⟩
  rintro w hw ⟨K, hKc, hKB, hKeq⟩
  -- transplant the competitor
  let w' : M → Z := Function.extend (Φ ∘ (Subtype.val : S → ℂ)) (fun p : S => w p) f
  have hw'Φ : ∀ p ∈ S, w p = w' (Φ p) := fun p hp =>
    (h.injective.extend_apply (fun p : S => w p) f ⟨p, hp⟩).symm
  have hΦKc : IsCompact (Φ '' K) := hKc.image_of_continuousOn fun y hy =>
    (h.loc y (hBS (hKB hy))).contMDiffAt.continuousAt.continuousWithinAt
  have hw'f : EqOn f w' (Φ '' K)ᶜ := by
    intro y hy
    by_cases hyS : ∃ p : S, (Φ ∘ (Subtype.val : S → ℂ)) p = y
    · obtain ⟨p, rfl⟩ := hyS
      have hpK : (p : ℂ) ∈ Kᶜ := fun hp => hy ⟨p, hp, rfl⟩
      change f (Φ p) = w' (Φ p)
      rw [← hw'Φ p p.2, hKeq hpK, hF p p.2]
    · exact (Function.extend_apply' _ _ _ hyS).symm
  have hKo : IsOpen (Φ '' K)ᶜ := hΦKc.isClosed.isOpen_compl
  obtain ⟨hw'P, hEw⟩ := h.push hw'Φ hw
  have hw'K : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Φ '' K)ᶜ w' :=
    lgLocallyFinite_congr hf₀ hKo (subset_univ _) hw'f
  have hw' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) univ w' := by
    refine hasLocallyFiniteKSEnergy_of_openCover 𝓘(ℝ, ℂ)
      (fun b : Bool => if b then Φ '' S else (Φ '' K)ᶜ) ?_ ?_ ?_
    · rintro (_ | _)
      · simpa using hKo
      · simpa using hPo
    · refine (eq_univ_of_forall fun y => ?_).symm
      by_cases hy : y ∈ Φ '' K
      · exact mem_iUnion.mpr ⟨true, by simpa using image_mono (hKB.trans hBS) hy⟩
      · exact mem_iUnion.mpr ⟨false, by simpa using hy⟩
    · rintro (_ | _)
      · simpa using hw'K
      · simpa using hw'P
  have hmain := hB₀ w' hw' ⟨Φ '' K, hΦKc, (image_mono hKB).trans (by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub (Metric.ball_subset_closedBall hy)).2), fun y hy => (hw'f hy).symm⟩
  -- split off the part where the competitor agrees with the map
  set A : Set M := Φ '' Metric.ball x ε with hA
  have hAo : IsOpen A := h.isOpen_image Metric.isOpen_ball hBS
  have hAB : A ⊆ B₀ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub (Metric.ball_subset_closedBall hy)).2
  have hAP : A ⊆ Φ '' S := image_mono hBS
  have hsplit : ∀ {g : M → Z} (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) univ g),
      ksEnergy 𝓘(ℝ, ℂ) hg B₀ = ksEnergy 𝓘(ℝ, ℂ) hg A + ksEnergy 𝓘(ℝ, ℂ) hg (B₀ \ A) := by
    intro g hg
    unfold ksEnergy
    rw [← lintegral_inter_add_sdiff _ B₀ hAo.measurableSet, inter_eq_right.mpr hAB]
  have hdiff : ksEnergy 𝓘(ℝ, ℂ) hw' (B₀ \ A) = ksEnergy 𝓘(ℝ, ℂ) hf₀ (B₀ \ A) := by
    have hBK : B₀ \ A ⊆ (Φ '' K)ᶜ := fun y hy hyK => hy.2 (image_mono hKB hyK)
    rw [← lgEnergy_congr_open hf₀ hKo (subset_univ _) hw'K hw'f hBK,
      ← lgEnergy_congr_open hw' hKo (subset_univ _) hw'K (eqOn_refl w' _) hBK]
  have hfin : ksEnergy 𝓘(ℝ, ℂ) hf₀ (B₀ \ A) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ksEnergy_lt_top_of_locallyFinite 𝓘(ℝ, ℂ) hf₀ hB₀o hB₀c
      (subset_univ _)).ne ?_
    unfold ksEnergy
    exact lintegral_mono_set sdiff_subset
  rw [hsplit hf₀, hsplit hw', hdiff] at hmain
  have hmain' : ksEnergy 𝓘(ℝ, ℂ) hf₀ A ≤ ksEnergy 𝓘(ℝ, ℂ) hw' A :=
    (ENNReal.add_le_add_iff_right hfin).mp hmain
  obtain ⟨hfP', hEF⟩ := h.push hF hF₀
  rw [hEF _ hBS, hEw _ hBS, lgEnergy_congr_open hf₀ hPo (subset_univ _) hfP' (eqOn_refl f _) hAP,
    lgEnergy_congr_open hw' hPo (subset_univ _) hw'P (eqOn_refl w' _) hAP]
  exact hmain'

end LgHarmonic

theorem lgLocalDiffeo_congr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [ChartedSpace E A] [ChartedSpace F B] {n : WithTop ℕ∞} {f g : A → B} {x : A}
    (hf : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f x) (hfg : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g x := by
  obtain ⟨Ψ, hx, hΨ⟩ := hf
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.mp hfg
  refine ⟨Ψ.restrOpen V hVo, ⟨hx, hxV⟩, fun y hy => ?_⟩
  rw [hV y hy.2, hΨ hy.1]
  rfl

theorem lgExpNeg_hasDerivAt (p : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-p)) p := by
  simpa using (hasDerivAt_neg p).cexp

theorem lgExpNeg_localDiffeo (p : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun z : ℂ => Complex.exp (-z)) p := by
  refine IsLocalDiffeomorphAt.restrictScalars ℝ (𝕜' := ℂ) ?_
  have hne : -Complex.exp (-p) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  refine isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) (n := 1) ?_ isOpen_univ (mem_univ p)
    (BoundarylessManifold.isInteriorPoint) le_rfl
    (e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne)) ?_
  · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
    fun_prop
  · rw [(lgExpNeg_hasDerivAt p).hasFDerivAt.hasMFDerivAt.mfderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    let z : ℂ := v
    change z * (-Complex.exp (-p)) = z • (-Complex.exp (-p))
    rfl

theorem lgExpNeg_mfderiv (p v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => Complex.exp (-z)) p v : ℂ) =
      -Complex.exp (-p) * v := by
  rw [((lgExpNeg_hasDerivAt p).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.mfderiv, mul_comm]
  rfl

theorem lgHalfCylinder_isOpen (R : ℝ) : IsOpen (diskHalfCylinder R) :=
  isOpen_lt continuous_const Complex.continuous_re

section LgDisk

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt]

/-- The logarithmic disk lift, extended to the plane by a constant. -/
noncomputable def lgDiskParam (U : PuncturedSurfaceCover A Mt) (j : Fin n) (p : ℂ) : Mt := by
  classical
  exact if hp : p ∈ diskHalfCylinder 1 then U.diskLift j ⟨p, hp⟩ else
    U.diskLift j curveDiskBaseLift

theorem lgDiskParam_apply (U : PuncturedSurfaceCover A Mt) (j : Fin n) {p : ℂ}
    (hp : p ∈ diskHalfCylinder 1) : lgDiskParam U j p = U.diskLift j ⟨p, hp⟩ :=
  dite_eq_left hp

theorem lgDiskParam_continuousOn (U : PuncturedSurfaceCover A Mt) (j : Fin n) :
    ContinuousOn (lgDiskParam U j) (diskHalfCylinder 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (U.diskLift j).continuous.congr fun x => ?_
  exact (lgDiskParam_apply U j x.2).symm

/-- The disk coordinate, read on the universal cover. -/
noncomputable def lgCoverCoordinate (U : PuncturedSurfaceCover A Mt) (j : Fin n) (y : Mt) : ℂ :=
  A.surface.coordinate j (U.projection y : M)

theorem lgDiskParam_projection (U : PuncturedSurfaceCover A Mt) (j : Fin n) {p : ℂ}
    (hp : p ∈ diskHalfCylinder 1) :
    (U.projection (lgDiskParam U j p) : M) ∈ (A.surface.coordinate j).source ∧
      lgCoverCoordinate U j (lgDiskParam U j p) = Complex.exp (-p) := by
  have h1 : (U.projection (lgDiskParam U j p) : M) =
      (A.surface.coordinate j).symm (curveDiskCoordinate ⟨p, hp⟩ : ℂ) := by
    rw [lgDiskParam_apply U j hp, U.diskLift_projects]
    rfl
  have ht : ((curveDiskCoordinate ⟨p, hp⟩ : _) : ℂ) ∈ (A.surface.coordinate j).target := by
    rw [A.surface.target_eq j]
    exact (curveDiskCoordinate ⟨p, hp⟩).2.1
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (A.surface.coordinate j).map_target ht
  · unfold lgCoverCoordinate
    rw [h1, (A.surface.coordinate j).right_inv ht]
    rfl

theorem lgDiskParam_mem_disk (U : PuncturedSurfaceCover A Mt) (j : Fin n) {p : ℂ}
    (hp : p ∈ diskHalfCylinder 1) :
    (U.projection (lgDiskParam U j p) : M) ∈ A.surface.disk j 1 := by
  refine ⟨(lgDiskParam_projection U j hp).1, ?_⟩
  have h := (A.surface.coordinate j).map_source (lgDiskParam_projection U j hp).1
  rw [A.surface.target_eq j] at h
  exact h

theorem lgCoverCoordinate_localDiffeo (U : PuncturedSurfaceCover A Mt) (j : Fin n) {y : Mt}
    (hy : (U.projection y : M) ∈ (A.surface.coordinate j).source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (lgCoverCoordinate U j) y := by
  refine IsLocalDiffeomorphAt.restrictScalars ℝ (𝕜' := ℂ) ?_
  have : IsManifold 𝓘(ℂ, ℂ) 1 M := IsManifold.of_le (n := ⊤) le_top
  let Ψ : PartialDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) M ℂ 1 :=
    { toPartialEquiv := (A.surface.coordinate j).toPartialEquiv
      open_source := (A.surface.coordinate j).open_source
      open_target := (A.surface.coordinate j).open_target
      contMDiffOn_toFun := (A.surface.holomorphic j).contMDiffOn (A.surface.coordinate j).open_source
      contMDiffOn_invFun :=
        (A.surface.inverse_holomorphic j).contMDiffOn (A.surface.coordinate j).open_target }
  have h1 : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (A.surface.coordinate j)
      (U.projection y : M) := ⟨Ψ, hy, fun _ _ => rfl⟩
  exact ((U.projection_localBiholomorph y).of_le le_top).comp (hg := h1)

theorem lgDiskParam_localDiffeo (U : PuncturedSurfaceCover A Mt) (j : Fin n) {p : ℂ}
    (hp : p ∈ diskHalfCylinder 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (lgDiskParam U j) p := by
  have hnhds : diskHalfCylinder 1 ∈ 𝓝 p := (lgHalfCylinder_isOpen 1).mem_nhds hp
  refine IsLocalDiffeomorphAt.of_comp_left (f := lgCoverCoordinate U j)
    (lgLocalDiffeo_congr (lgExpNeg_localDiffeo p) ?_)
    (lgCoverCoordinate_localDiffeo U j (lgDiskParam_projection U j hp).1)
    ((lgDiskParam_continuousOn U j).continuousAt hnhds)
  filter_upwards [hnhds] with z hz
  exact (lgDiskParam_projection U j hz).2

variable [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]

theorem lgDiskParam_conformal (U : PuncturedSurfaceCover A Mt) (j : Fin n)
    (hconf : ∀ x : Mt, (U.projection x : M) ∈ A.surface.disk j 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓘(ℝ, ℂ)) x,
        ‖(mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => A.surface.coordinate j (U.projection y : M)) x v : ℂ)‖ ^ 2 =
          c * inner ℝ v v) {p : ℂ} (hp : p ∈ diskHalfCylinder 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) p,
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p w) : ℝ) = lam * inner ℝ v w := by
  obtain ⟨c, hc, hcv⟩ := hconf _ (lgDiskParam_mem_disk U j hp)
  have hnhds : diskHalfCylinder 1 ∈ 𝓝 p := (lgHalfCylinder_isOpen 1).mem_nhds hp
  have hq := (lgCoverCoordinate_localDiffeo U j
    (lgDiskParam_projection U j hp).1).mdifferentiableAt one_ne_zero
  have hP := (lgDiskParam_localDiffeo U j hp).mdifferentiableAt one_ne_zero
  have hcomp : ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgCoverCoordinate U j) (lgDiskParam U j p)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v) : ℂ) = -Complex.exp (-p) * v := by
    intro v
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgCoverCoordinate U j ∘ lgDiskParam U j) p =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => Complex.exp (-z)) p := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [hnhds] with z hz
      exact (lgDiskParam_projection U j hz).2
    rw [mfderiv_comp p hq hP] at h1
    have h2 := congrArg (fun L => (L v : ℂ)) h1
    exact h2.trans (lgExpNeg_mfderiv p v)
  have hsq : ∀ v : TangentSpace 𝓘(ℝ, ℂ) p,
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v) : ℝ) =
        (‖Complex.exp (-p)‖ ^ 2 / c) * inner ℝ v v := by
    intro v
    let z : ℂ := v
    have h1 := hcv (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v)
    rw [norm_tangentSpace_vectorSpace] at h1
    have h2 := hcomp z
    have h3 : (inner ℝ v v : ℝ) = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq (F := ℂ) z
    rw [h3]
    have h4 : ‖(-Complex.exp (-p) * z : ℂ)‖ ^ 2 = ‖Complex.exp (-p)‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_neg, mul_pow]
    have h5 : ‖Complex.exp (-p)‖ ^ 2 * ‖z‖ ^ 2 = c *
        inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v) := by
      rw [← h4, ← h2]
      exact h1
    rw [div_mul_eq_mul_div, h5, mul_div_cancel_left₀ _ hc.ne']
  refine ⟨‖Complex.exp (-p)‖ ^ 2 / c,
    div_pos (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) 2) hc, fun v w => ?_⟩
  have h1 := hsq (v + w)
  rw [map_add, inner_add_add_self, inner_add_add_self] at h1
  have h2 := hsq v
  have h3 := hsq w
  have h4 := real_inner_comm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p v)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) p w)
  have h5 := real_inner_comm v w
  rw [h4, h5, h2, h3] at h1
  linarith

end LgDisk

/-- The radial retraction of the plane onto a closed disk. -/
noncomputable def lgRetract (c : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  c + ((ε / max ε ‖z - c‖ : ℝ) : ℂ) * (z - c)

theorem lgRetract_continuous (c : ℂ) {ε : ℝ} (hε : 0 < ε) : Continuous (lgRetract c ε) := by
  unfold lgRetract
  have h : ∀ z : ℂ, max ε ‖z - c‖ ≠ 0 := fun z => (lt_max_of_lt_left hε).ne'
  exact continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_const.div (by fun_prop) h)).mul (by fun_prop))

theorem lgRetract_mem (c : ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    lgRetract c ε z ∈ Metric.closedBall c ε := by
  have h : 0 < max ε ‖z - c‖ := lt_max_of_lt_left hε
  rw [Metric.mem_closedBall, dist_eq_norm, lgRetract, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le

theorem lgRetract_eq (c : ℂ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ Metric.closedBall c ε) :
    lgRetract c ε z = z := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [lgRetract, max_eq_left hz, div_self hε.ne']
  simp

section LgDiskHarmonic

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
  {U : PuncturedSurfaceCover A Mt}

theorem lgRestrictDisk_ambient (f : PuncturedSurfaceSection U) (j : Fin n) {p : ℂ}
    (hp : p ∈ diskHalfCylinder 1) :
    (f.restrictDisk j).ambient p = f.toFun (lgDiskParam U j p) := by
  rw [diskProto_ambient_eq _ hp, lgDiskParam_apply U j hp]
  rfl

theorem lgRestrictDisk_interiorHarmonic (f : PuncturedSurfaceSection U) (j : Fin n)
    (hconf : ∀ x : Mt, (U.projection x : M) ∈ A.surface.disk j 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓘(ℝ, ℂ)) x,
        ‖(mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => A.surface.coordinate j (U.projection y : M)) x v : ℂ)‖ ^ 2 =
          c * inner ℝ v v)
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) univ f.toFun) : (f.restrictDisk j).IsInteriorHarmonic := by
  intro p hp
  obtain ⟨t, ht, hinj⟩ := (lgDiskParam_localDiffeo U j hp).exists_mem_nhds_injOn
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((lgHalfCylinder_isOpen 1).mem_nhds hp) ht)
  let S : TopologicalSpace.Opens ℂ := ⟨Metric.ball p ε, Metric.isOpen_ball⟩
  have hSH : ∀ x ∈ S, x ∈ diskHalfCylinder 1 := fun x hx =>
    (hsub (Metric.ball_subset_closedBall hx)).1
  have hlam : ∀ x : ℂ, x ∈ S → ∃ lam : ℝ, 0 < lam ∧ ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (lgDiskParam U j) x w) : ℝ) = lam * inner ℝ v w :=
    fun x hx => lgDiskParam_conformal U j hconf (hSH x hx)
  choose! lam hlam using hlam
  have hS : LgConformalOn (lgDiskParam U j) S :=
    ⟨hinj.mono fun x hx => (hsub (Metric.ball_subset_closedBall hx)).2,
      fun x hx => lgDiskParam_localDiffeo U j (hSH x hx), lam, hlam⟩
  refine ⟨Metric.ball p ε, fun z => f.toFun (lgDiskParam U j (lgRetract p ε z)),
    Metric.isOpen_ball, Metric.mem_ball_self hε, hSH, ?_, ?_⟩
  · intro z hz
    dsimp only
    rw [lgRetract_eq p hε (Metric.ball_subset_closedBall hz), lgRestrictDisk_ambient f j (hSH z hz)]
  · refine hS.harmonic hf ?_ fun z hz => ?_
    · exact hf.1.comp ((lgDiskParam_continuousOn U j).comp_continuous (lgRetract_continuous p hε)
        fun z => (hsub (lgRetract_mem p hε z)).1)
    · rw [lgRetract_eq p hε (Metric.ball_subset_closedBall hz)]

end LgDiskHarmonic

section LgTranslate

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {I : Z ≃ᵢ Z}

theorem lgLocallyFinite_of_interiorHarmonic (u : DiskSection 1 I) (hu : u.IsInteriorHarmonic) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) u.ambient := by
  choose V F hVo hpV hVH hFe hFh using hu
  refine hasLocallyFiniteKSEnergy_of_openCover 𝓘(ℝ, ℂ)
    (fun p : diskHalfCylinder 1 => V p.1 p.2) (fun p => hVo p.1 p.2) ?_ fun p => ?_
  · refine subset_antisymm (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpV p hp⟩) ?_
    exact iUnion_subset fun p => hVH p.1 p.2
  · exact lgLocallyFinite_congr (hFh p.1 p.2).2.1 (hVo p.1 p.2) subset_rfl (hFe p.1 p.2)

theorem lgTranslate_hasMFDerivAt (s p : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + s) p (ContinuousLinearMap.id ℝ ℂ) :=
  ((hasFDerivAt_id p).add_const s).hasMFDerivAt

theorem lgTranslate_conformal (s : ℂ) (S : TopologicalSpace.Opens ℂ) :
    LgConformalOn (fun z : ℂ => z + s) S := by
  refine ⟨fun x _ y _ hxy => add_right_cancel hxy, fun x _ => ?_, fun _ => 1, fun x _ =>
    ⟨one_pos, fun v w => ?_⟩⟩
  · refine isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) (n := 1) ?_ isOpen_univ (mem_univ x)
      (BoundarylessManifold.isInteriorPoint) le_rfl (e := ContinuousLinearEquiv.refl ℝ ℂ) ?_
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · rw [(lgTranslate_hasMFDerivAt s x).mfderiv]
      rfl
  · rw [(lgTranslate_hasMFDerivAt s x).mfderiv, one_mul]
    rfl

theorem lgHasLogarithmicEnergyGrowth_of_sublogarithmic (hI : Metric.IsSemisimple I)
    (u : DiskSection 1 I) (hu : u.IsInteriorHarmonic) (hg : u.HasSublogarithmicGrowth) :
    u.HasLogarithmicEnergyGrowth := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨W, hW, hWeq, C, -, hE, -, -⟩ := u.dirichlet_converse_smaller hI hu hg hr hr1
  have hloc := lgLocallyFinite_of_interiorHarmonic u hu
  let s : ℂ := ((diskLogRadius (1 / 2) : ℝ) : ℂ)
  have hsre : s.re = diskLogRadius (1 / 2) := Complex.ofReal_re _
  have hsim : s.im = 0 := Complex.ofReal_im _
  have hs0 : 0 < diskLogRadius (1 / 2) := by
    unfold diskLogRadius
    exact Real.log_pos (by norm_num)
  have h10 : diskLogRadius 1 = 0 := diskProto_log_one
  let S : TopologicalSpace.Opens ℂ := ⟨diskHalfCylinder 1, lgHalfCylinder_isOpen 1⟩
  have hS := lgTranslate_conformal s S
  have hug : ∀ x ∈ S, W x = u.ambient (x + s) := by
    intro x hx
    have hx0 : 0 < x.re := by
      have h : diskLogRadius 1 < x.re := hx
      rwa [h10] at h
    have hxs : x + s ∈ diskHalfCylinder (1 / 2) := by
      change diskLogRadius (1 / 2) < (x + s).re
      rw [Complex.add_re, hsre]
      linarith
    have hxs1 : x + s ∈ diskHalfCylinder 1 := by
      change diskLogRadius 1 < (x + s).re
      rw [Complex.add_re, hsre, h10]
      linarith
    have h1 := hWeq ⟨x + s, hxs⟩
    have h2 : (⟨(x + s).re - diskLogRadius (1 / 2), (x + s).im⟩ : ℂ) = x := by
      apply Complex.ext
      · simp only [Complex.add_re, hsre]; ring
      · simp only [Complex.add_im, hsim]; ring
    dsimp only at h1
    rw [h2] at h1
    rw [h1, diskProto_ambient_eq u hxs1]
    rfl
  obtain ⟨hgS, hEg⟩ := hS.push hug hW
  have hSo : IsOpen ((fun z : ℂ => z + s) '' S) := hS.isOpen_image S.isOpen subset_rfl
  have hSsub : (fun z : ℂ => z + s) '' S ⊆ diskHalfCylinder 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have h : diskLogRadius 1 < x.re := hx
    change diskLogRadius 1 < (x + s).re
    rw [Complex.add_re, hsre]
    linarith
  rw [DiskSection.hasLogarithmicEnergyGrowth_iff]
  refine ⟨hloc, C, fun r r₀ hr0 hrr₀ hr₀ => ?_⟩
  have hr₀0 : 0 < r₀ := hr0.trans hrr₀
  have hest := hE (2 * r) (2 * r₀) (by linarith) (by linarith) (by linarith)
  have hlog : ∀ t : ℝ, 0 < t → diskLogRadius t = diskLogRadius (2 * t) + diskLogRadius (1 / 2) := by
    intro t ht
    unfold diskLogRadius
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    field_simp
  have himg : (fun z : ℂ => z + s) '' diskAnnulusRect (2 * r) (2 * r₀) = diskAnnulusRect r r₀ := by
    ext z
    constructor
    · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change _ < (x + s).re
        rw [Complex.add_re, hsre, hlog r₀ hr₀0]
        linarith
      · change (x + s).re < _
        rw [Complex.add_re, hsre, hlog r hr0]
        linarith
      · change (x + s).im ∈ _
        rw [Complex.add_im, hsim, add_zero]
        exact h3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hlog r₀ hr₀0] at h1
      rw [hlog r hr0] at h2
      refine ⟨z - s, ⟨⟨?_, ?_⟩, ?_⟩, sub_add_cancel z s⟩
      · rw [Complex.sub_re, hsre]
        linarith
      · rw [Complex.sub_re, hsre]
        linarith
      · rw [Complex.sub_im, hsim, sub_zero]
        exact h3
  have hBS : diskAnnulusRect (2 * r) (2 * r₀) ⊆ S := by
    rintro x ⟨⟨h1, -⟩, -⟩
    change diskLogRadius 1 < x.re
    refine lt_of_le_of_lt ?_ h1
    rw [h10]
    exact Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hEeq : ksEnergy 𝓘(ℝ, ℂ) hW (diskAnnulusRect (2 * r) (2 * r₀)) =
      ksEnergy 𝓘(ℝ, ℂ) hloc (diskAnnulusRect r r₀) := by
    rw [hEg _ hBS, lgEnergy_congr_open hloc hSo hSsub hgS (eqOn_refl _ _) (image_mono hBS), himg]
  dsimp only at hest
  rw [hEeq, mul_div_mul_left _ _ (two_ne_zero)] at hest
  exact hest

end LgTranslate

end LgHelpers

/-- For harmonic sections, logarithmic annular energy growth is equivalent to
sub-logarithmic growth at all the punctures. -/
theorem PuncturedSurfaceSection.hasLogarithmicEnergyGrowth_iff_hasSublogarithmicGrowth
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {A : PuncturedSurfaceRepresentation M Z n}
    {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
    [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
    [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
    [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
    [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
    {U : PuncturedSurfaceCover A Mt} (f : PuncturedSurfaceSection U)
    (hconf : ∀ (j : Fin n) (x : Mt), (U.projection x : M) ∈ A.surface.disk j 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓘(ℝ, ℂ)) x,
        ‖(mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => A.surface.coordinate j (U.projection y : M)) x v : ℂ)‖ ^ 2 =
          c * inner ℝ v v)
    (hf : IsHarmonicSection (𝓘(ℝ, ℂ))
      (⟨f.toFun, f.equivariant⟩ : FlatBundleSection A.rho Mt)) :
    f.HasLogarithmicEnergyGrowth ↔ f.HasSublogarithmicGrowth := by
  have hint : ∀ j, (f.restrictDisk j).IsInteriorHarmonic := fun j =>
    lgRestrictDisk_interiorHarmonic f j (hconf j) hf
  exact ⟨fun h j => DiskSection.hasSublogarithmicGrowth_of_harmonic_of_hasLogarithmicEnergyGrowth
      (A.semisimple j) (f.restrictDisk j) (hint j) (h j),
    fun h j => lgHasLogarithmicEnergyGrowth_of_sublogarithmic (A.semisimple j)
      (f.restrictDisk j) (hint j) (h j)⟩