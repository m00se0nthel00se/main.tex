-- theorem_disk_dirichlet: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_disk_dirichlet_fb0b4e7f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set Filter Manifold TauCeti
open scoped Manifold ENNReal

/-- Squared upper metric derivative along the ray at angle `θ`, computed using
its log-coordinate lift. This is pointwise, unlike the KS tensor representative. -/
noncomputable def diskRadialUpperSpeedSq {Z : Type*} [MetricSpace Z]
    (U : ℂ → Z) (r θ : ℝ) : ℝ :=
  (limsup (fun s : ℝ => dist (U ⟨diskLogRadius s, θ⟩) (U ⟨diskLogRadius r, θ⟩) / |s - r|)
    (nhdsWithin r (Ioo 0 1 \ {r}))) ^ 2

/-- Interior harmonicity of a disk section, with no regularity required at the
outer circle. The ambient representatives need only agree on interior neighborhoods. -/
def DiskSection.IsInteriorHarmonic {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (u : DiskSection 1 I) : Prop :=
  ∀ p ∈ diskHalfCylinder 1, ∃ (V : Set ℂ) (F : ℂ → Z),
    IsOpen V ∧ p ∈ V ∧ V ⊆ diskHalfCylinder 1 ∧
      EqOn F u.ambient V ∧ IsKSHarmonicOn 𝓘(ℝ, ℂ) V F

open MeasureTheory in
theorem diskDirichlet_ksEnergy_split {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {D : Set ℂ} {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) D F) {left split right : ℝ}
    (hleft : left ≤ split) (hright : split ≤ right) :
    ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect left right) =
      ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect left split) +
        ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect split right) := by
  have hnull : (volume : Measure ℂ) {p | p.re = split} = 0 := by
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv
      ({split} ×ˢ (univ : Set ℝ))
    have hzero : (volume.prod volume) ({split} ×ˢ (univ : Set ℝ)) = 0 := by simp
    simpa only [preimage_ofPred_eq, Complex.measurableEquivRealProd_apply, preimage,
      mem_prod, mem_singleton_iff, mem_univ, and_true] using h.trans hzero
  have hae : diskCylinderRect left right =ᵐ[volume]
      diskCylinderRect left split ∪ diskCylinderRect split right := by
    have hne : ∀ᵐ p : ℂ ∂volume, p.re ≠ split := ae_iff.mpr (by simpa only [not_ne_iff] using hnull)
    filter_upwards [hne] with p hp
    change (p.re ∈ Ioo left right ∧ p.im ∈ Ioo 0 (2 * Real.pi)) ↔
      ((p.re ∈ Ioo left split ∧ p.im ∈ Ioo 0 (2 * Real.pi)) ∨
        (p.re ∈ Ioo split right ∧ p.im ∈ Ioo 0 (2 * Real.pi)))
    simp only [mem_Ioo]
    constructor
    · intro ⟨⟨hl, hr⟩, him⟩
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact Or.inl ⟨⟨hl, hlt⟩, him⟩
      · exact Or.inr ⟨⟨hgt, hr⟩, him⟩
    · rintro (⟨⟨hl, hr⟩, him⟩ | ⟨⟨hl, hr⟩, him⟩)
      · exact ⟨⟨hl, hr.trans_le hright⟩, him⟩
      · exact ⟨⟨hleft.trans_lt hl, hr⟩, him⟩
  have hdisj : Disjoint (diskCylinderRect left split) (diskCylinderRect split right) :=
    disjoint_left.mpr fun _ hp hq ↦ (not_lt_of_ge hp.1.2.le) hq.1.1
  simp only [ksEnergy, diskProto_volume]
  rw [Measure.restrict_congr_set hae,
    Measure.restrict_union hdisj (diskCylinderRect_isOpen _ _).measurableSet,
    lintegral_add_measure]

theorem diskDirichlet_annularBounds {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (u : DiskSection 1 I) {F : ℂ → Z}
    (hF : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hEq : EqOn F u.ambient (diskHalfCylinder 1))
    {C : ℝ} (hC : 0 ≤ C)
    (hOuter : diskHasOuterLogarithmicEnergyBound (hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) I C)
    (r r₀ : ℝ) (hr : 0 < r) (hr₀ : r < r₀) (hr₁ : r₀ ≤ 1) :
    let E := ksEnergy 𝓘(ℝ, ℂ) (hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskAnnulusRect r r₀)
    ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ E ∧
      E ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C) := by
  let E := ksEnergy 𝓘(ℝ, ℂ) (hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
  have hlog (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) : diskLogRadius 1 ≤ diskLogRadius s :=
    Real.log_le_log (by norm_num) (one_div_le_one_div_of_le hs hs₁)
  have hlower {s R : ℝ} (hs : 0 < s) (hsR : s < R) (hR : R ≤ 1)
      (hfin : E (diskAnnulusRect s R) < ⊤) :
      ENNReal.ofReal (circleEnergy I * Real.log (R / s)) ≤ E (diskAnnulusRect s R) := by
    have hopen : IsOpen (diskAnnulusLift s R) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hsub : diskAnnulusLift s R ⊆ diskHalfCylinder 1 := fun p hp ↦
      (hlog R (hs.trans hsR) hR).trans_lt hp.1
    let restricted : DiskSection R I :=
      ⟨fun point ↦ u.toFun ⟨point.val, (hlog R (hs.trans hsR) hR).trans_lt point.2⟩,
        fun point ↦ u.equivariant ⟨point.val, (hlog R (hs.trans hsR) hR).trans_lt point.2⟩⟩
    have hagree : EqOn F restricted.ambient (diskAnnulusLift s R) := by
      intro point hp
      rw [hEq (hsub hp), diskProto_ambient_eq u (hsub hp),
        diskProto_ambient_eq restricted hp.1]
    have hLocLip : ∀ p ∈ diskAnnulusLift s R, ∃ (W : Set ℂ) (L : NNReal),
        IsOpen W ∧ p ∈ W ∧ W ⊆ diskAnnulusLift s R ∧ LipschitzOnWith L restricted.ambient W := by
      intro p hp
      obtain ⟨W, L, hW, hpW, hWV, hL⟩ :=
        (diskExhaustion_harmonicRestrict hF hopen hsub).locallyLipschitzOn 𝓘(ℝ, ℂ) p hp
      refine ⟨W, L, hW, hpW, hWV, fun point hpoint other hother ↦ ?_⟩
      rw [← hagree (hWV hpoint), ← hagree (hWV hother)]
      exact hL hpoint hother
    let hf := hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) hopen hLocLip
    have he := diskProto_energy_congr (hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) hf hopen hsub
      hF.1.continuousOn hagree (diskAnnulusRect_subset_lift s R)
    change E (diskAnnulusRect s R) = _ at he
    have hfin' : restricted.energy hf s R (diskAnnulusRect_subset_lift s R)
        (diskAnnulusRect_subset_halfCylinder s R) < ⊤ := by
      unfold DiskSection.energy
      rwa [← he]
    have hl := DiskSection.circleEnergy_mul_log_le_energy hI hs hsR restricted hf hfin'
    unfold DiskSection.energy at hl
    rwa [← he] at hl
  have hfin (s R : ℝ) (hs : 0 < s) (hsR : s < R) (hR : R ≤ 1) :
      E (diskAnnulusRect s R) < ⊤ := by
    have hle : E (diskAnnulusRect s R) ≤ E (diskAnnulusRect s 1) := by
      apply MeasureTheory.lintegral_mono_set
      exact fun p hp ↦ ⟨⟨(hlog R (hs.trans hsR) hR).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
    exact (hle.trans (hOuter s hs (hsR.le.trans hR))).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlower hr hr₀ hr₁ (hfin r r₀ hr hr₀ hr₁), ?_⟩
  rcases eq_or_lt_of_le hr₁ with rfl | hstrict
  · exact hOuter r hr hr₀.le
  have hsplit := diskDirichlet_ksEnergy_split (hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
    (hlog r₀ (hr.trans hr₀) hr₁) (diskExhaustion_logRadius_lt hr hr₀).le
  change E (diskAnnulusRect r 1) = E (diskAnnulusRect r₀ 1) + E (diskAnnulusRect r r₀) at hsplit
  have hsum := add_le_add_left (hlower (hr.trans hr₀) hstrict le_rfl
    (hfin r₀ 1 (hr.trans hr₀) hstrict le_rfl)) (E (diskAnnulusRect r r₀))
  rw [← hsplit] at hsum
  have hle := hsum.trans (hOuter r hr (hr₀.le.trans hr₁))
  have hnonneg : 0 ≤ circleEnergy I * Real.log (1 / r₀) :=
    mul_nonneg (circleEnergy_nonneg_and_zero_iff I hI).1
      (Real.log_nonneg (by rwa [le_div_iff₀ (hr.trans hr₀), one_mul]))
  have hcalc : Real.log (1 / r) = Real.log (1 / r₀) + Real.log (r₀ / r) := by
    rw [Real.log_div one_ne_zero hr.ne', Real.log_div one_ne_zero (hr.trans hr₀).ne',
      Real.log_div (hr.trans hr₀).ne' hr.ne']; ring
  have habs : circleEnergy I * Real.log (1 / r) + C =
      circleEnergy I * Real.log (1 / r₀) + (circleEnergy I * Real.log (r₀ / r) + C) := by
    rw [hcalc]; ring
  rw [habs, ENNReal.ofReal_add hnonneg
      (add_nonneg (mul_nonneg (circleEnergy_nonneg_and_zero_iff I hI).1
        (Real.log_nonneg (by rw [le_div_iff₀ hr, one_mul]; exact hr₀.le))) hC)] at hle
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle

open MeasureTheory in
open scoped Topology in
theorem diskDirichlet_lineEnergyRepresentative {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {D : Set ℂ} {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) D F)
    (linear : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ}
    (hB : IsOpen B) (hJ : IsOpen J) (hJo : OrdConnected J)
    (hrect : linear '' (B ×ˢ J) ⊆ D) :
    ∃ G : ℂ → Z, G =ᵐ[(volume : Measure ℂ).restrict D] F ∧
      (ContinuousOn F D → G = F) ∧ ∀ᵐ base ∂(volume : Measure ℝ).restrict B,
      ∀ start finish : ℝ, start < finish → Icc start finish ⊆ J →
      ENNReal.ofReal ((dist (G (linear (base, start))) (G (linear (base, finish)))) ^ 2 /
        (finish - start)) ≤
        ∫⁻ t in Ioo start finish, ENNReal.ofReal
          ((ksPullbackTensor 𝓘(ℝ, ℂ) hF).form (linear (base, t)) (linear (0, 1)) (linear (0, 1))) := by
  obtain ⟨G, hae, heq, hlines⟩ := ks_absolutelyContinuous_coordinateLines 𝓘(ℝ, ℂ) hF
    (0 : ℂ) linear B J hB hJ hJo (by
      simpa [extChartAt_model_space_eq_id] using hrect)
  refine ⟨G, by simpa only [diskProto_volume] using hae, heq, ?_⟩
  filter_upwards [hlines] with base hbase
  intro start finish hsf hsub
  let curve : ℝ → Z := fun t ↦ G (linear (base, t))
  obtain ⟨control, hcontrol, hAC⟩ := hbase.1 start finish hsf.le hsub
  have hdist := tcmAux_ofReal_dist_le_lintegral curve hsf control hcontrol hAC
  refine (tcmAux_ofReal_sq_div_le_lintegral_sq hsf dist_nonneg hdist).trans_eq ?_
  rw [restrict_Ioo_eq_restrict_Icc]
  apply lintegral_congr_ae
  have hderiv := ae_mono (Measure.restrict_mono hsub le_rfl) hbase.2
  filter_upwards [hderiv, ae_restrict_mem measurableSet_Icc] with t ht htmem
  let l := nhdsWithin t (Icc start finish \ {t})
  have : l.NeBot := tcmAux_nhdsWithin_Icc_diff_neBot hsf htmem
  have hshift : Tendsto (fun s : ℝ ↦ s - t) l (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ s - t) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.continuousAt (x := t)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Icc start finish \ {t}))
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := Icc start finish \ {t})] with s hs
      simpa [sub_eq_zero] using hs.2
  let velocity : TangentSpace 𝓘(ℝ, ℂ) (linear (base, t)) :=
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id (linear (base, t))) (linear (0, 1))
  have hvelocity : velocity = (show TangentSpace 𝓘(ℝ, ℂ) (linear (base, t)) from
      linear (0, 1)) := by
    unfold velocity
    rw [mfderiv_id]
    rfl
  change Tendsto (fun step : ℝ ↦ dist (curve (t + step)) (curve t) / |step|) _
    (𝓝 (Real.sqrt ((ksPullbackTensor 𝓘(ℝ, ℂ) hF).form (linear (base, t)) velocity velocity))) at ht
  rw [hvelocity] at ht
  have hlim := ENNReal.tendsto_ofReal (ht.comp hshift)
  have hevent : (fun s ↦ ENNReal.ofReal (dist (curve (t + (s - t))) (curve t) / |s - t|))
      =ᶠ[l] (fun s ↦ edist (curve s) (curve t) / edist s t) := by
    filter_upwards [self_mem_nhdsWithin (a := t) (s := Icc start finish \ {t})] with s hs
    have hsne : s ≠ t := hs.2
    simp only [edist_dist, Real.dist_eq, ENNReal.ofReal_div_of_pos (abs_pos.mpr (sub_ne_zero.mpr hsne))]
    rw [show t + (s - t) = s by ring]
  rw [(hlim.congr' hevent).limsup_eq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  by_cases hnonneg : 0 ≤ (ksPullbackTensor 𝓘(ℝ, ℂ) hF).form
      (linear (base, t)) (linear (0, 1)) (linear (0, 1))
  · rw [Real.sq_sqrt hnonneg]
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnonneg),
      ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hnonneg)]

open MeasureTheory in
theorem diskDirichlet_lineEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {D : Set ℂ} {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) D F) (hcont : ContinuousOn F D)
    (linear : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ}
    (hB : IsOpen B) (hJ : IsOpen J) (hJo : OrdConnected J)
    (hrect : linear '' (B ×ˢ J) ⊆ D) :
    ∀ᵐ base ∂(volume : Measure ℝ).restrict B,
      ∀ start finish : ℝ, start < finish → Icc start finish ⊆ J →
      ENNReal.ofReal ((dist (F (linear (base, start))) (F (linear (base, finish)))) ^ 2 /
        (finish - start)) ≤
        ∫⁻ t in Ioo start finish, ENNReal.ofReal
          ((ksPullbackTensor 𝓘(ℝ, ℂ) hF).form (linear (base, t)) (linear (0, 1)) (linear (0, 1))) := by
  obtain ⟨G, _, hagree, hlines⟩ := diskDirichlet_lineEnergyRepresentative hF linear hB hJ hJo hrect
  rwa [hagree hcont] at hlines

open MeasureTheory in
theorem diskDirichlet_rectMeasure (left right : ℝ) :
    MeasurePreserving Complex.measurableEquivRealProd
      (volume.restrict (diskCylinderRect left right))
      ((volume.restrict (Ioo left right)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) := by
  have h := Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo :
      MeasurableSet (Ioo left right ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h

open MeasureTheory in
theorem diskDirichlet_rectIntegral (left right : ℝ) (density : ℂ → ℝ≥0∞)
    (hmeas : AEMeasurable density (volume.restrict (diskCylinderRect left right))) :
    (∫⁻ p in diskCylinderRect left right, density p) =
      ∫⁻ time in Ioo left right, ∫⁻ θ in Ioo 0 (2 * Real.pi), density ⟨time, θ⟩ := by
  let equiv := Complex.measurableEquivRealProd.symm
  have hp := (diskDirichlet_rectMeasure left right).symm
  rw [← hp.lintegral_comp_emb equiv.measurableEmbedding density]
  exact lintegral_prod (density ∘ equiv)
    ((hp.aemeasurable_comp_iff equiv.measurableEmbedding).mpr hmeas)

noncomputable def diskDirichlet_diagonal {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (direction p : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((ksPullbackTensor 𝓘(ℝ, ℂ) hF).form p direction direction)

theorem diskDirichlet_coordinateEquiv (p : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm p = ⟨p.1, p.2⟩ := by
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im]

open MeasureTheory in
theorem diskDirichlet_angularLines {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hcont : ContinuousOn F (diskHalfCylinder 1)) :
    ∀ᵐ time ∂(volume : Measure ℝ).restrict (Ioi 0),
      ∀ start finish : ℝ, start < finish →
        ENNReal.ofReal (dist (F ⟨time, start⟩) (F ⟨time, finish⟩) ^ 2 / (finish - start)) ≤
          ∫⁻ t in Ioo start finish, diskDirichlet_diagonal hF Complex.I ⟨time, t⟩ := by
  have hrect : Complex.equivRealProdCLM.symm '' (Ioi (0 : ℝ) ×ˢ univ) ⊆ diskHalfCylinder 1 := by
    rintro _ ⟨⟨time, θ⟩, hpair, rfl⟩
    have htime : 0 < time := hpair.1
    simpa only [diskDirichlet_coordinateEquiv, diskHalfCylinder, mem_ofPred_eq, diskProto_log_one]
      using htime
  have hlines := diskDirichlet_lineEnergy hF hcont Complex.equivRealProdCLM.symm
    isOpen_Ioi isOpen_univ ordConnected_univ hrect
  filter_upwards [hlines] with time htime
  intro start finish hsf
  have hdir : Complex.equivRealProdCLM.symm (0, 1) = Complex.I := by
    rw [diskDirichlet_coordinateEquiv]
    exact Complex.ext rfl rfl
  convert htime start finish hsf (subset_univ _) using 1
  · simp only [diskDirichlet_coordinateEquiv, Prod.fst, Prod.snd]
  · apply lintegral_congr
    intro angle
    unfold diskDirichlet_diagonal
    rw [hdir, diskDirichlet_coordinateEquiv]

open MeasureTheory in
theorem diskDirichlet_radialLines {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hcont : ContinuousOn F (diskHalfCylinder 1)) :
    ∀ᵐ θ ∂(volume : Measure ℝ), ∀ start finish : ℝ, 0 < start → start < finish →
        ENNReal.ofReal (dist (F ⟨start, θ⟩) (F ⟨finish, θ⟩) ^ 2 / (finish - start)) ≤
          ∫⁻ t in Ioo start finish, diskDirichlet_diagonal hF 1 ⟨t, θ⟩ := by
  let swapped := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm
  have hswap (p : ℝ × ℝ) : swapped p = ⟨p.2, p.1⟩ := diskDirichlet_coordinateEquiv p.swap
  have hrect : swapped '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ diskHalfCylinder 1 := by
    rintro _ ⟨⟨θ, time⟩, hpair, rfl⟩
    have htime : 0 < time := hpair.2
    simpa only [hswap, diskHalfCylinder, mem_ofPred_eq, diskProto_log_one] using htime
  have hlines := diskDirichlet_lineEnergy hF hcont swapped
    isOpen_univ isOpen_Ioi ordConnected_Ioi hrect
  rw [Measure.restrict_univ] at hlines
  filter_upwards [hlines] with θ hθ
  intro start finish hstart hsf
  have hdir : swapped (0, 1) = (1 : ℂ) := by
    rw [hswap]
    exact Complex.ext rfl rfl
  convert hθ start finish hsf (fun _ hp ↦ hstart.trans_le hp.1) using 1
  · simp only [hswap, Prod.fst, Prod.snd]
  · apply lintegral_congr
    intro time
    unfold diskDirichlet_diagonal
    rw [hdir, hswap]

open MeasureTheory in
theorem diskDirichlet_diagonalMeasurable {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    {left right : ℝ} (hleft : 0 < left) (direction : ℂ) :
    AEMeasurable (diskDirichlet_diagonal hF direction)
      (volume.restrict (diskCylinderRect left right)) := by
  have hsub : closure (diskCylinderRect left right) ⊆ diskHalfCylinder 1 := by
    intro p hp
    have h := diskCylinderRect_closure_subset left right hp
    change diskLogRadius 1 < p.re
    rw [diskProto_log_one]
    exact hleft.trans_le h.1.1
  have hmeas := diskProto_diagMeasurable hF direction (diskCylinderRect_isCompact_closure _ _) hsub
  rw [diskProto_volume] at hmeas
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    (hmeas.mono_measure (Measure.restrict_mono subset_closure le_rfl))

open MeasureTheory in
theorem diskDirichlet_rectEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    {left right : ℝ} (hleft : 0 < left) :
    ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect left right) =
      (∫⁻ p in diskCylinderRect left right, diskDirichlet_diagonal hF Complex.I p) +
      (∫⁻ p in diskCylinderRect left right, diskDirichlet_diagonal hF 1 p) := by
  have hsub : diskCylinderRect left right ⊆ diskHalfCylinder 1 := by
    intro p hp
    change diskLogRadius 1 < p.re
    rw [diskProto_log_one]
    exact hleft.trans hp.1.1
  have hnonneg := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, ℂ) hF
  rw [diskProto_volume] at hnonneg
  have hnonneg := ae_mono (Measure.restrict_mono hsub le_rfl) hnonneg
  rw [ksEnergy, diskProto_volume, ← lintegral_add_left' (diskDirichlet_diagonalMeasurable hF hleft _)]
  apply lintegral_congr_ae
  filter_upwards [hnonneg] with p hp
  rw [diskProto_density, add_comm]
  exact ENNReal.ofReal_add (hp.2 Complex.I) (hp.2 (1 : ℂ))

theorem diskDirichlet_twistInterior {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z}
    (u : DiskSection 1 I) {p : ℂ} (hp : 0 < p.re) :
    u.ambient (p + ⟨0, 2 * Real.pi⟩) = I (u.ambient p) := by
  have hp' : p ∈ diskHalfCylinder 1 := by
    simpa only [diskHalfCylinder, mem_ofPred_eq, diskProto_log_one] using hp
  have hshift : p + ⟨0, 2 * Real.pi⟩ ∈ diskHalfCylinder 1 :=
    (diskAngularShift 1 ⟨p, hp'⟩).2
  rw [diskProto_ambient_eq u hp', diskProto_ambient_eq u hshift]
  exact u.equivariant ⟨p, hp'⟩

open MeasureTheory in
theorem diskDirichlet_stripBudget {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (u : DiskSection 1 I)
    (hE : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) u.ambient)
    (hcont : ContinuousOn u.ambient (diskHalfCylinder 1))
    {left right C : ℝ} (hleft : 0 < left) (hlr : left < right) (hC : 0 ≤ C)
    (hbound : ksEnergy 𝓘(ℝ, ℂ) hE (diskCylinderRect left right) ≤
      ENNReal.ofReal (circleEnergy I * (right - left) + C)) :
    (∫⁻ θ in Ioo 0 (2 * Real.pi), ∫⁻ time in Ioo left right,
        diskDirichlet_diagonal hE 1 ⟨time, θ⟩) ≤ ENNReal.ofReal C ∧
    (∫⁻ time in Ioo left right, ∫⁻ θ in Ioo 0 (2 * Real.pi),
        diskDirichlet_diagonal hE Complex.I ⟨time, θ⟩) ≤
          ENNReal.ofReal (circleEnergy I * (right - left) + C) := by
  have hP : 0 < 2 * Real.pi := by positivity
  have hcircle : 0 ≤ circleEnergy I := by unfold circleEnergy; positivity
  have hangle := diskDirichlet_angularLines hE hcont
  have hsel : Ioo left right ⊆ Ioi (0 : ℝ) := fun _ hp ↦ hleft.trans hp.1
  have ha := ae_mono (Measure.restrict_mono hsel le_rfl) hangle
  have hlow : ENNReal.ofReal (circleEnergy I * (right - left)) ≤
      ∫⁻ p in diskCylinderRect left right, diskDirichlet_diagonal hE Complex.I p := by
    rw [diskDirichlet_rectIntegral left right _ (diskDirichlet_diagonalMeasurable hE hleft _),
      ENNReal.ofReal_mul hcircle, ← Real.volume_Ioo, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with time htime ht
    have htpos : 0 < time := hsel ht
    have htwist := diskDirichlet_twistInterior u (p := ⟨time, 0⟩) htpos
    change u.ambient ((⟨time, 0⟩ : ℂ) + ⟨0, 2 * Real.pi⟩) = _ at htwist
    rw [show ((⟨time, 0⟩ : ℂ) + ⟨0, 2 * Real.pi⟩) = ⟨time, 2 * Real.pi⟩ by
      apply Complex.ext <;> simp] at htwist
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (htime 0 (2 * Real.pi) hP)
    rw [htwist, circleEnergy, sub_zero]
    gcongr
    · exact Metric.translationLength_nonneg _
    · exact Metric.translationLength_le_dist _ _
  have hsplit := diskDirichlet_rectEnergy hE (right := right) hleft
  have hrad : (∫⁻ p in diskCylinderRect left right, diskDirichlet_diagonal hE 1 p) ≤
      ENNReal.ofReal C := by
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    calc
      _ ≤ (∫⁻ p in diskCylinderRect left right, diskDirichlet_diagonal hE Complex.I p) +
          (∫⁻ p in diskCylinderRect left right, diskDirichlet_diagonal hE 1 p) := by
        gcongr
      _ = _ := hsplit.symm
      _ ≤ _ := hbound
      _ = _ := ENNReal.ofReal_add (mul_nonneg hcircle (sub_nonneg.mpr hlr.le)) hC
  have hEqRad := diskDirichlet_rectIntegral left right _ (diskDirichlet_diagonalMeasurable hE hleft 1)
  have hequiv := (diskDirichlet_rectMeasure left right).symm
  have hmeas := (hequiv.aemeasurable_comp_iff
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
      (diskDirichlet_diagonalMeasurable hE (right := right) hleft 1)
  rw [lintegral_lintegral_swap (f := fun time θ ↦ diskDirichlet_diagonal hE 1 ⟨time, θ⟩)
    hmeas] at hEqRad
  refine ⟨hEqRad ▸ hrad, ?_⟩
  rw [← diskDirichlet_rectIntegral left right _ (diskDirichlet_diagonalMeasurable hE hleft _)]
  exact (le_self_add.trans_eq hsplit.symm).trans hbound

theorem diskSection_dirichlet_unique {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (k : DiskSection 1 I) (K : ℂ → Z) (hk : k.IsLocallyLipschitzExtension K)
    (u v : DiskSection 1 I) (U V : ℂ → Z)
    (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U)
    (hv : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) V)
    (hU : u.IsClosedLift U) (hV : v.IsClosedLift V)
    (huK : EqOn U K {p : ℂ | p.re = diskLogRadius 1})
    (hvK : EqOn V K {p : ℂ | p.re = diskLogRadius 1})
    (hug : u.HasSublogarithmicGrowth) (hvg : v.HasSublogarithmicGrowth) : u = v := by
  obtain ⟨base, hug⟩ := hug
  obtain ⟨other, hvg⟩ := hvg
  have hvg := (v.isSublogarithmicAt_iff other base).mp hvg
  have hbound (ε : ℝ) (hε : 0 < ε) : ∃ bound : ℝ, ∀ time ≥ bound,
      ∀ θ ∈ Ico 0 (2 * Real.pi), dist (U ⟨time, θ⟩) (V ⟨time, θ⟩) ≤ ε * time := by
    have h₁ := Asymptotics.IsLittleO.bound hug (show 0 < ε / 2 by positivity)
    have h₂ := Asymptotics.IsLittleO.bound hvg (show 0 < ε / 2 by positivity)
    obtain ⟨bound, hbound⟩ := eventually_atTop.mp
      (eventually_comap.mp (eventually_inf_principal.mp (h₁.and h₂)))
    refine ⟨max bound 1, fun time ht θ hθ ↦ ?_⟩
    have ht₁ : 1 ≤ time := le_trans (le_max_right _ _) ht
    let point : diskHalfCylinder 1 := ⟨⟨time, θ⟩, by
      change diskLogRadius 1 < time
      rw [diskProto_log_one]
      linarith⟩
    obtain ⟨hleft, hright⟩ := hbound time (le_trans (le_max_left _ _) ht) point rfl hθ
    have hpoint : 0 ≤ point.val.re := by change 0 ≤ time; linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg hpoint] at hleft hright
    change dist (u.toFun point) base ≤ _ at hleft
    change dist (v.toFun point) base ≤ _ at hright
    rw [← hU.1 point] at hleft
    rw [← hV.1 point] at hright
    calc
      _ ≤ dist (U ⟨time, θ⟩) base + dist (V ⟨time, θ⟩) base := dist_triangle_right _ _ _
      _ ≤ ε / 2 * time + ε / 2 * time := add_le_add hleft hright
      _ = ε * time := by ring
  have hUeq : ∀ p : ℂ, 0 ≤ p.re → U (p + ⟨0, 2 * Real.pi⟩) = I (U p) := by
    simpa only [diskProto_log_one] using hU.2
  have hVeq : ∀ p : ℂ, 0 ≤ p.re → V (p + ⟨0, 2 * Real.pi⟩) = I (V p) := by
    simpa only [diskProto_log_one] using hV.2
  have hperiod : 0 < 2 * Real.pi := by positivity
  have hequal (point : diskHalfCylinder 1) : U point = V point := by
    apply dist_eq_zero.mp
    have hpoint : 0 < point.val.re := by
      simpa only [diskHalfCylinder, mem_ofPred_eq, diskProto_log_one] using point.2
    refine (le_of_forall_pos_le_add fun ε hε ↦ ?_).antisymm dist_nonneg
    obtain ⟨bound, hbound⟩ := hbound (ε / point.val.re) (div_pos hε hpoint)
    let time := max bound (point.val.re + 1)
    have hpt : point.val.re ≤ time := le_trans (by linarith) (le_max_right _ _)
    have htime : 0 < time := hpoint.trans_le hpt
    have hopen : IsOpen {p : ℂ | p.re ∈ Ioo 0 time} :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hsub : {p : ℂ | p.re ∈ Ioo 0 time} ⊆ diskHalfCylinder 1 := by
      intro p hp
      simpa only [diskHalfCylinder, mem_ofPred_eq, diskProto_log_one] using hp.1
    have htop (p : ℂ) (hp : p.re = time) :
        dist (U p) (V p) ≤ (ε / point.val.re) * time := by
      let θ := toIcoMod hperiod 0 p.im
      have hθ : θ ∈ Ico 0 (2 * Real.pi) := toIcoMod_mem_Ico' hperiod _
      have hper := diskExhaustion_gapPeriodic hUeq hVeq time htime.le
      have heq : (⟨time, p.im⟩ : ℂ) = p := Complex.ext hp.symm rfl
      have hgap := hper.sub_zsmul_eq (x := p.im) (toIcoDiv hperiod 0 p.im)
      change dist (U ⟨time, θ⟩) (V ⟨time, θ⟩) = dist (U ⟨time, p.im⟩) (V ⟨time, p.im⟩) at hgap
      rw [heq] at hgap
      exact hgap ▸ hbound time (le_max_left _ _) θ hθ
    have hle := diskExhaustion_compareMaps htime
      (diskExhaustion_harmonicRestrict hu hopen hsub)
      (diskExhaustion_harmonicRestrict hv hopen hsub)
      (fun p hp ↦ hUeq p hp.1) (fun p hp ↦ hVeq p hp.1)
      (fun p hp ↦ (huK (by simpa only [mem_ofPred_eq, diskProto_log_one] using hp)).trans
        (hvK (by simpa only [mem_ofPred_eq, diskProto_log_one] using hp)).symm)
      htop (point := point.val) ⟨hpoint.le, hpt⟩
    have hcalc : (ε / point.val.re * time) / time * point.val.re = ε := by
      field_simp
    simpa only [hcalc, zero_add] using hle
  cases u with
  | mk ufun uequiv =>
    cases v with
    | mk vfun vequiv =>
      congr
      funext point
      exact (hU.1 point).symm.trans ((hequal point).trans (hV.1 point))

open MeasureTheory in
theorem diskDirichlet_existsSlice {left right cap : ℝ} {density : ℝ → ℝ≥0∞}
    {Good : ℝ → Prop} (hlr : left < right) (hcap : 0 < cap)
    (hgood : ∀ᵐ angle ∂(volume : Measure ℝ).restrict (Ioo left right), Good angle)
    (hbound : (∫⁻ angle in Ioo left right, density angle) ≤ ENNReal.ofReal cap) :
    ∃ angle ∈ Ioo left right, Good angle ∧
      density angle ≤ ENNReal.ofReal (2 * cap / (right - left)) := by
  by_contra! absent
  have hdiff : 0 < right - left := sub_pos.mpr hlr
  have hlower : (∫⁻ _ in Ioo left right, ENNReal.ofReal (2 * cap / (right - left))) ≤
      ∫⁻ angle in Ioo left right, density angle := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood] with angle ha hag
    exact (absent angle ha hag).le
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_mul
    (by positivity), div_mul_cancel₀ _ hdiff.ne'] at hlower
  have hle := (ENNReal.ofReal_le_ofReal_iff hcap.le).mp (hlower.trans hbound)
  linarith

open MeasureTheory in
theorem diskDirichlet_shiftedComparison {gap : ℂ → ℝ} {left right bound : ℝ}
    (hlr : left < right) (hsub : SubharmonicOn gap {p : ℂ | p.re ∈ Ioo left right})
    (hcont : ContinuousOn gap {p : ℂ | p.re ∈ Icc left right})
    (hperiod : ∀ time ∈ Icc left right, Function.Periodic (fun angle ↦ gap ⟨time, angle⟩)
      (2 * Real.pi))
    (hbound : ∀ time ∈ ({left, right} : Set ℝ), ∀ angle, gap ⟨time, angle⟩ ≤ bound)
    (point : ℂ) (hpoint : point.re ∈ Icc left right) : gap point ≤ bound := by
  let shift : ℂ := ⟨left, 0⟩
  let shiftEquiv : ℂ ≃ᵐ ℂ := ((Homeomorph.addRight shift).toMeasurableEquiv)
  have hre (p : ℂ) : (p + shift).re = p.re + left := rfl
  have him (p : ℂ) : (p + shift).im = p.im := by simp [shift]
  have hmaps : MapsTo (fun p : ℂ ↦ p + shift) {p | p.re ∈ Icc 0 (right - left)}
      {p | p.re ∈ Icc left right} := by
    intro p hp
    change p.re ∈ Icc 0 (right - left) at hp
    change (p + shift).re ∈ Icc left right
    rw [hre]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hct := hcont.comp (continuous_id.add continuous_const).continuousOn hmaps
  have hpres : MeasurePreserving shiftEquiv (volume : Measure ℂ) volume :=
    measurePreserving_add_right volume shift
  let shifted : ℂ → ℝ := fun p ↦ gap (p + shift)
  have hopen : IsOpen {p : ℂ | p.re ∈ Ioo 0 (right - left)} :=
    isOpen_Ioo.preimage Complex.continuous_re
  have hs : SubharmonicOn shifted {p : ℂ | p.re ∈ Ioo 0 (right - left)} := by
    refine ⟨hct.mono (fun _ hp ↦ Ioo_subset_Icc_self hp), ?_⟩
    intro p hp
    change p.re ∈ Ioo 0 (right - left) at hp
    have hp' : p + shift ∈ {q : ℂ | q.re ∈ Ioo left right} := by
      change (p + shift).re ∈ Ioo left right
      rw [hre]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    refine (hsub.frequently_le_setAverage (p + shift) hp').mono fun radius hradius ↦ ?_
    have hball : shiftEquiv ⁻¹' Metric.ball (p + shift) radius = Metric.ball p radius := by
      ext q
      change dist (q + shift) (p + shift) < radius ↔ dist q p < radius
      rw [dist_add_right]
    have hrestrict := hpres.restrict_preimage (measurableSet_ball (x := p + shift) (ε := radius))
    have hint := hrestrict.integral_comp shiftEquiv.measurableEmbedding gap
    have hvol := hpres.measure_preimage
      (measurableSet_ball (x := p + shift) (ε := radius)).nullMeasurableSet
    rw [hball] at hint hvol
    have hav : (⨍ q in Metric.ball p radius, shifted q) =
        ⨍ q in Metric.ball (p + shift) radius, gap q := by
      simp only [setAverage_eq, Measure.real, hvol, shifted]
      rw [← hint]
      rfl
    change shifted p ≤ ⨍ q in Metric.ball p radius, shifted q
    rw [hav]
    exact hradius
  let test : ℂ → ℝ := fun p ↦ shifted p - bound
  have htest : SubharmonicOn test {p : ℂ | p.re ∈ Ioo 0 (right - left)} :=
    hs.sub_harmonicOnNhd (InnerProductSpace.harmonicOnNhd_const bound) hopen
  have hcomplex (p : ℂ) : p + shift = ⟨p.re + left, p.im⟩ := Complex.ext (hre p) (him p)
  have hpoint' : (point - shift).re ∈ Icc 0 (right - left) := by
    simp only [Complex.sub_re, shift]
    exact ⟨by linarith [hpoint.1], by linarith [hpoint.2]⟩
  have hcompare := diskExhaustion_stripComparison (sub_pos.mpr hlr) (by positivity :
    0 < 2 * Real.pi) htest (hct.sub continuousOn_const) (bound := 0)
    (fun time ht angle ↦ by
      change test ⟨time, angle + 2 * Real.pi⟩ = test ⟨time, angle⟩
      simp only [test, shifted, hcomplex]
      exact congrArg (fun value : ℝ ↦ value - bound)
        (hperiod (time + left) ⟨by linarith [ht.1], by linarith [ht.2]⟩ angle))
    (fun p hp ↦ by
      change gap (p + shift) - bound ≤ 0
      rw [hcomplex, hp, zero_add, sub_nonpos]
      exact hbound left (by simp) p.im)
    (fun p hp ↦ by
      change gap (p + shift) - bound ≤ 0
      rw [hcomplex, hp, sub_add_cancel, sub_nonpos]
      exact hbound right (by simp) p.im) hpoint'
  simpa only [test, shifted, sub_add_cancel, zero_div, zero_mul, sub_nonpos] using hcompare

open MeasureTheory in
set_option maxHeartbeats 1500000 in
theorem DiskSection.hasSublogarithmicGrowth_of_harmonic_of_hasLogarithmicEnergyGrowth
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I) (u : DiskSection 1 I)
    (hu : u.IsInteriorHarmonic) (hE : u.HasLogarithmicEnergyGrowth) :
    u.HasSublogarithmicGrowth := by
  obtain ⟨hlocal, initial, henergy⟩ := hE
  let half : Set ℂ := diskHalfCylinder 1
  have hhalf : half = {p : ℂ | 0 < p.re} := by
    simp only [half, diskHalfCylinder, diskProto_log_one]
  have hP : 0 < 2 * Real.pi := by positivity
  obtain ⟨base, hbase⟩ := hI
  obtain ⟨γ, hγ, htwist, hdist⟩ := diskProto_angular hbase
  let refMap : ℂ → Z := fun p ↦ circleReparametrize γ p.im
  let gap : ℂ → ℝ := fun p ↦ dist (u.ambient p) (refMap p)
  have hharm : IsKSHarmonicOn 𝓘(ℝ, ℂ) (univ : Set ℂ) refMap :=
    diskExhaustion_geodesicHarmonic (div_nonneg (Metric.translationLength_nonneg I) hP.le) hdist
  have hsub : SubharmonicOn gap half := by
    apply subharmonicOn_of_locally_subharmonicOn
    intro p hp
    obtain ⟨W, F, hW, hpW, hsubW, hagree, hF⟩ := hu p hp
    refine ⟨W, hW, hpW, ?_⟩
    rw [inter_eq_right.mpr hsubW]
    have hG := diskExhaustion_harmonicRestrict hharm hW (subset_univ W)
    have hfg := (IsKSHarmonicOn.subharmonic_dist_euclidean
      (Ω := ⟨W, hW⟩) hF hG).1
    exact hfg.congr hW fun q hq ↦ congrArg (fun value ↦ dist value (refMap q)) (hagree hq).symm
  have hcont : ContinuousOn u.ambient half := by
    apply continuousOn_of_locally_continuousOn
    intro p hp
    obtain ⟨W, F, hW, hpW, hsubW, hagree, hF⟩ := hu p hp
    exact ⟨W, hW, hpW, (hF.1.continuousOn.congr hagree.symm).mono inter_subset_right⟩
  have hperiod (time : ℝ) (ht : 0 < time) :
      Function.Periodic (fun angle ↦ gap ⟨time, angle⟩) (2 * Real.pi) := by
    intro angle
    have h := diskDirichlet_twistInterior u (p := ⟨time, angle⟩) ht
    rw [show ((⟨time, angle⟩ : ℂ) + ⟨0, 2 * Real.pi⟩) = ⟨time, angle + 2 * Real.pi⟩ by
      apply Complex.ext <;> simp] at h
    change dist (u.ambient ⟨time, angle + 2 * Real.pi⟩)
      (circleReparametrize γ (angle + 2 * Real.pi)) = _
    rw [h, htwist, I.dist_eq]
  let C := max 1 initial
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hcircle : 0 ≤ circleEnergy I := by unfold circleEnergy; positivity
  have hbudget (left right : ℝ) (hle : 1 ≤ left) (hlr : left < right) := by
    apply diskDirichlet_stripBudget u hlocal hcont (zero_lt_one.trans_le hle) hlr hC.le
    have hsmall : Real.exp (-left) ≤ 1 / 2 := by
      have heq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [heq, Real.exp_le_exp]
      linarith [diskExhaustion_logTwo_lt]
    have hb := (henergy (Real.exp (-right)) (Real.exp (-left)) (Real.exp_pos _)
      (Real.exp_lt_exp.mpr (by linarith)) hsmall).2
    unfold DiskSection.energy diskAnnulusRect at hb
    rw [diskExhaustion_logExp, diskExhaustion_logExp, ← Real.exp_sub, Real.log_exp] at hb
    exact hb.trans (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [le_max_right 1 initial]))
  have hrad := diskDirichlet_radialLines hlocal hcont
  have hang := diskDirichlet_angularLines hlocal hcont
  have hbaseCont : ContinuousOn (fun angle : ℝ ↦ dist (u.ambient ⟨1, angle⟩) base)
      (Icc 0 (2 * Real.pi)) := by
    have hline : Continuous (fun angle : ℝ ↦ (⟨1, angle⟩ : ℂ)) := by
      have heq : (fun angle : ℝ ↦ (⟨1, angle⟩ : ℂ)) = fun angle ↦
          Complex.equivRealProdCLM.symm (1, angle) := by
        funext angle
        exact (diskDirichlet_coordinateEquiv (1, angle)).symm
      rw [heq]
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hlineMap : MapsTo (fun angle : ℝ ↦ (⟨1, angle⟩ : ℂ)) (Icc 0 (2 * Real.pi)) half :=
      fun _ _ ↦ by rw [hhalf]; exact (zero_lt_one : (0 : ℝ) < 1)
    exact continuous_dist.comp_continuousOn
      ((hcont.comp hline.continuousOn hlineMap).prodMk continuousOn_const)
  obtain ⟨baseAngle, -, hbaseBound⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
    ⟨0, ⟨le_rfl, hP.le⟩⟩ hbaseCont
  let bottomBound := dist (u.ambient ⟨1, baseAngle⟩) base
  let angCost := 2 * (circleEnergy I + C)
  let radCost := 2 * C / (2 * Real.pi)
  have hradCost : 0 ≤ radCost := by positivity
  have hangCost : 0 ≤ angCost := by positivity
  have hangleBound (left : ℝ) (hle : 1 ≤ left) : ∃ time ∈ Ioo left (left + 1),
      ∀ start finish : ℝ, 0 ≤ start → start < finish → finish ≤ 2 * Real.pi →
        dist (u.ambient ⟨time, start⟩) (u.ambient ⟨time, finish⟩) ≤
          Real.sqrt ((2 * Real.pi) * angCost) := by
    have hlt : left < left + 1 := by linarith
    have hincl : Ioo left (left + 1) ⊆ Ioi (0 : ℝ) := fun _ hp ↦
      (zero_lt_one.trans_le hle).trans hp.1
    have hae := ae_mono (Measure.restrict_mono hincl le_rfl) hang
    have hb := (hbudget left (left + 1) hle hlt).2
    rw [add_sub_cancel_left, mul_one] at hb
    obtain ⟨time, ht, hline, hleE⟩ := diskDirichlet_existsSlice hlt
      (add_pos_of_nonneg_of_pos hcircle hC) hae hb
    rw [add_sub_cancel_left, div_one] at hleE
    refine ⟨time, ht, fun start finish hs hsf hf ↦ ?_⟩
    have hi : Ioo start finish ⊆ Ioo 0 (2 * Real.pi) := Ioo_subset_Ioo hs hf
    have hval := (hline start finish hsf).trans ((lintegral_mono_set hi).trans hleE)
    have hval := (ENNReal.ofReal_le_ofReal_iff hangCost).mp hval
    have hsq := (div_le_iff₀ (sub_pos.mpr hsf)).mp hval
    apply (Real.le_sqrt dist_nonneg (by positivity)).mpr
    exact hsq.trans (by nlinarith [mul_nonneg hangCost (show 0 ≤ 2 * Real.pi - (finish - start) by linarith)])
  let modelSpeed := Metric.translationLength I / (2 * Real.pi)
  have hmodelSpeed : 0 ≤ modelSpeed := div_nonneg (Metric.translationLength_nonneg I) hP.le
  have hmodel (angle : ℝ) (ha : angle ∈ Icc 0 (2 * Real.pi)) :
      dist (circleReparametrize γ angle) base ≤ modelSpeed * (2 * Real.pi) := by
    have hzero : circleReparametrize γ 0 = base := by
      unfold circleReparametrize
      rw [zero_div]
      exact hγ.source
    rw [← hzero, hdist, sub_zero, abs_of_nonneg ha.1]
    exact mul_le_mul_of_nonneg_left ha.2 hmodelSpeed
  let fixed := bottomBound + Real.sqrt ((2 * Real.pi) * angCost) + modelSpeed * (2 * Real.pi)
  have hlarge (time : ℝ) (htime : 3 ≤ time) (angle : ℝ) (ha : angle ∈ Ico 0 (2 * Real.pi)) :
      dist (u.ambient ⟨time, angle⟩) base ≤
        fixed + Real.sqrt ((time + 1) * radCost) + modelSpeed * (2 * Real.pi) := by
    have h1 : (1 : ℝ) < time + 2 := by linarith
    have hradAE := ae_mono (Measure.restrict_le_self (s := Ioo 0 (2 * Real.pi))) hrad
    obtain ⟨ray, hray, hrline, hrenergy⟩ := diskDirichlet_existsSlice hP hC hradAE
      (hbudget 1 (time + 2) le_rfl h1).1
    rw [sub_zero] at hrenergy
    have hrayBound (τ : ℝ) (hτ : 1 < τ) (hτ' : τ ≤ time + 2) :
        dist (u.ambient ⟨τ, ray⟩) base ≤ bottomBound + Real.sqrt ((time + 1) * radCost) := by
      have hval := (hrline 1 τ zero_lt_one hτ).trans
        ((lintegral_mono_set (Ioo_subset_Ioo le_rfl hτ')).trans hrenergy)
      have hval := (ENNReal.ofReal_le_ofReal_iff hradCost).mp hval
      have hsq := (div_le_iff₀ (sub_pos.mpr hτ)).mp hval
      have hs : dist (u.ambient ⟨1, ray⟩) (u.ambient ⟨τ, ray⟩) ≤
          Real.sqrt ((time + 1) * radCost) := by
        apply (Real.le_sqrt dist_nonneg (by positivity)).mpr
        exact hsq.trans (by nlinarith [mul_nonneg hradCost (show 0 ≤ time + 1 - (τ - 1) by linarith)])
      have hb : dist (u.ambient ⟨1, ray⟩) base ≤ bottomBound :=
        hbaseBound (Ioo_subset_Icc_self hray)
      have hs' : dist (u.ambient ⟨τ, ray⟩) (u.ambient ⟨1, ray⟩) ≤
          Real.sqrt ((time + 1) * radCost) := by rwa [dist_comm]
      calc
        _ ≤ dist (u.ambient ⟨τ, ray⟩) (u.ambient ⟨1, ray⟩) +
            dist (u.ambient ⟨1, ray⟩) base := dist_triangle _ _ _
        _ ≤ Real.sqrt ((time + 1) * radCost) + bottomBound := add_le_add hs' hb
        _ = _ := add_comm _ _
    obtain ⟨left, hleft, hleftBound⟩ := hangleBound (time - 2) (by linarith)
    obtain ⟨right, hright, hrightBound⟩ := hangleBound (time + 1) (by linarith)
    have hlt : left < time := by linarith [hleft.2]
    have htr : time < right := by linarith [hright.1]
    have hl : 0 < left := by linarith [hleft.1]
    have hgap (τ : ℝ) (hτ : 1 < τ) (hτ' : τ ≤ time + 2)
        (hangular : ∀ start finish : ℝ, 0 ≤ start → start < finish → finish ≤ 2 * Real.pi →
          dist (u.ambient ⟨τ, start⟩) (u.ambient ⟨τ, finish⟩) ≤
          Real.sqrt ((2 * Real.pi) * angCost)) (φ : ℝ) :
        gap ⟨τ, φ⟩ ≤ fixed + Real.sqrt ((time + 1) * radCost) := by
      let sector := toIcoMod hP 0 φ
      have hsector : sector ∈ Ico 0 (2 * Real.pi) := toIcoMod_mem_Ico' hP φ
      have hper := (hperiod τ (by linarith)).sub_zsmul_eq (x := φ) (toIcoDiv hP 0 φ)
      change gap ⟨τ, sector⟩ = gap ⟨τ, φ⟩ at hper
      rw [← hper]
      have ha1 : dist (u.ambient ⟨τ, sector⟩) (u.ambient ⟨τ, ray⟩) ≤
          Real.sqrt ((2 * Real.pi) * angCost) := by
        rcases lt_trichotomy sector ray with hsr | rfl | hrs
        · exact hangular sector ray hsector.1 hsr hray.2.le
        · simp only [dist_self, Real.sqrt_nonneg]
        · rw [dist_comm]
          exact hangular ray sector hray.1.le hrs hsector.2.le
      have ha2 := hrayBound τ hτ hτ'
      have ha3 := hmodel sector (Ico_subset_Icc_self hsector)
      change dist (u.ambient ⟨τ, sector⟩) (circleReparametrize γ sector) ≤ _
      calc
        _ ≤ dist (u.ambient ⟨τ, sector⟩) base +
            dist (circleReparametrize γ sector) base := dist_triangle_right _ _ _
        _ ≤ (dist (u.ambient ⟨τ, sector⟩) (u.ambient ⟨τ, ray⟩) +
            dist (u.ambient ⟨τ, ray⟩) base) + dist (circleReparametrize γ sector) base :=
          add_le_add (dist_triangle _ _ _) le_rfl
        _ ≤ _ := by dsimp [fixed]; linarith
    have hbox : {p : ℂ | p.re ∈ Icc left right} ⊆ half := fun p hp ↦ by
      rw [hhalf]
      exact hl.trans_le hp.1
    have hleft1 : 1 < left := (show 1 ≤ time - 2 by linarith).trans_lt hleft.1
    have hleft2 : left ≤ time + 2 := hlt.le.trans (by linarith)
    have hright1 : 1 < right := (show 1 ≤ time + 1 by linarith).trans_lt hright.1
    have hright2 : right ≤ time + 2 := hright.2.le.trans_eq (by ring)
    have hmax := diskDirichlet_shiftedComparison (hlt.trans htr)
      (hsub.mono (fun p hp ↦ hbox (Ioo_subset_Icc_self hp))) (hsub.continuousOn.mono hbox)
      (fun τ hτ ↦ hperiod τ (hl.trans_le hτ.1))
      (fun τ hτ ↦ by
        rcases (show τ = left ∨ τ = right by simpa only [mem_insert_iff, mem_singleton_iff] using hτ)
          with heq | heq
        · subst τ
          exact hgap left hleft1 hleft2 hleftBound
        · subst τ
          exact hgap right hright1 hright2 hrightBound)
      ⟨time, angle⟩ (show time ∈ Icc left right from ⟨hlt.le, htr.le⟩)
    exact (dist_triangle _ (refMap ⟨time, angle⟩) _).trans
      (add_le_add hmax (hmodel angle (Ico_subset_Icc_self ha)))
  refine ⟨base, Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_⟩
  let threshold := max 3 (max (2 * (fixed + modelSpeed * (2 * Real.pi)) / ε) (8 * radCost / ε ^ 2))
  have he : ∀ᶠ p : diskHalfCylinder 1 in
      comap (fun p : diskHalfCylinder 1 ↦ p.val.re) atTop ⊓ 𝓟 (diskSector 1),
      threshold ≤ p.val.re ∧ p ∈ diskSector 1 := by
    apply eventually_inf_principal.mpr
    apply eventually_comap.mpr
    filter_upwards [eventually_ge_atTop threshold] with realTime hrealTime p hp hsector
    exact ⟨hp ▸ hrealTime, hsector⟩
  filter_upwards [he] with point hp
  let time := point.val.re
  have htime : 3 ≤ time := (le_max_left _ _).trans hp.1
  have htime0 : 0 ≤ time := by linarith
  have hg := hlarge time htime point.val.im hp.2
  have hpoint : (⟨time, point.val.im⟩ : ℂ) = point.val := Complex.ext rfl rfl
  rw [hpoint, diskProto_ambient_eq u point.2] at hg
  change ‖dist (u.toFun point) base‖ ≤ ε * ‖time‖
  simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg htime0]
  have hf : 2 * (fixed + modelSpeed * (2 * Real.pi)) / ε ≤ time :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hp.1)
  have hr : 8 * radCost / ε ^ 2 ≤ time :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hp.1)
  have hf' := (div_le_iff₀ hε).mp hf
  have hr' := (div_le_iff₀ (sq_pos_of_pos hε)).mp hr
  have hroot : Real.sqrt ((time + 1) * radCost) ≤ ε * time / 2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hstep := mul_le_mul_of_nonneg_left hr' htime0
    have hstep' := mul_nonneg hradCost (show 0 ≤ time - 1 by linarith)
    nlinarith [hstep, hstep']
  linarith

theorem diskDirichlet_exhaustionData {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (k : DiskSection 1 I) (K : ℂ → Z) (hk : k.IsLocallyLipschitzExtension K)
    (solve : ∀ (v : DiskSection 1 I) (V : ℂ → Z), v.IsLocallyLipschitzExtension V →
      ∀ r ∈ Ioo (0 : ℝ) (1 / 2), ∃ F : ℂ → Z,
      IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) F ∧
      (∀ p : ℂ, p.re ∈ Icc (diskLogRadius 1) (diskLogRadius r) →
        F (p + ⟨0, 2 * Real.pi⟩) = I (F p)) ∧ EqOn F V (frontier (diskAnnulusLift r 1))) :
    ∃ (u : DiskSection 1 I) (U : ℂ → Z)
        (hU : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U) (C : ℝ),
      u.IsClosedLift U ∧ EqOn U K {p : ℂ | p.re = diskLogRadius 1} ∧
      u.HasSublogarithmicGrowth ∧ 0 < C ∧
      diskHasOuterLogarithmicEnergyBound (hU.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) I C := by
  classical
  obtain ⟨v, V, hvE, C₀, hv, hvk, hvRadial, hvCircle, hvBound⟩ :=
    exists_diskSection_prototype hI k K hk
  let annular := solve v V hv
  let family (r : ℝ) : ℂ → Z := if hr : r ∈ Ioo (0 : ℝ) (1 / 2) then
    (annular r hr).choose else V
  have hfamily (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
      IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) (family r) ∧
      (∀ p : ℂ, p.re ∈ Icc (diskLogRadius 1) (diskLogRadius r) →
        family r (p + ⟨0, 2 * Real.pi⟩) = I (family r p)) ∧
      EqOn (family r) V (frontier (diskAnnulusLift r 1)) := by
    simpa only [family, dif_pos hr] using (annular r hr).choose_spec
  obtain ⟨u, U, hU, hagree, hUK, -, extra, hUE⟩ := diskSection_harmonic_exhaustion hI k v K V
    hk hv hvE hvk hvRadial hvCircle ⟨C₀, hvBound⟩ family hfamily
  have hclosed : u.IsClosedLift U := by
    refine ⟨fun point ↦ (hagree point.2).trans (diskProto_ambient_eq u point.2), ?_⟩
    intro point hpoint
    rcases hpoint.eq_or_lt with heq | hlt
    · have hb : point ∈ {p : ℂ | p.re = diskLogRadius 1} := heq.symm
      have hbs : point + ⟨0, 2 * Real.pi⟩ ∈ {p : ℂ | p.re = diskLogRadius 1} := by
        simpa only [mem_setOf_eq, Complex.add_re, add_zero] using hb
      rw [hUK hb, hUK hbs]
      exact hk.2.1 point hpoint
    · have hi : point ∈ diskHalfCylinder 1 := hlt
      have his : point + ⟨0, 2 * Real.pi⟩ ∈ diskHalfCylinder 1 :=
        (diskAngularShift 1 ⟨point, hi⟩).2
      rw [hagree hi, hagree his]
      exact diskDirichlet_twistInterior u (by simpa only [diskProto_log_one] using hlt)
  let C := max 0 C₀ + (extra : ℝ) + 1
  have hC : 0 < C := by
    exact add_pos_of_nonneg_of_pos (add_nonneg (le_max_left _ _) extra.coe_nonneg) zero_lt_one
  let hloc := hU.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
  have houter : diskHasOuterLogarithmicEnergyBound hloc I C := by
    intro r hr hr₁
    rcases hr₁.eq_or_lt with rfl | hlt
    · have hempty : diskAnnulusRect 1 1 = ∅ := by
        ext point
        simp [diskAnnulusRect, diskCylinderRect]
      simp [hempty, ksEnergy]
    have hcircle : 0 ≤ circleEnergy I := (circleEnergy_nonneg_and_zero_iff I hI).1
    have hlog : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rwa [le_div_iff₀ hr, one_mul])
    calc
      _ ≤ v.energy hvE r 1 (diskAnnulusRect_subset_halfCylinder r 1)
          (diskAnnulusRect_subset_halfCylinder r 1) + (extra : ℝ≥0∞) := hUE r ⟨hr, hlt⟩
      _ ≤ ENNReal.ofReal (circleEnergy I * Real.log (1 / r) + max 0 C₀) + (extra : ℝ≥0∞) :=
        add_le_add ((hvBound r 1 hr hlt le_rfl).2.trans
          (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_right _ _)))) le_rfl
      _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) extra.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
  have hopen : IsOpen (diskHalfCylinder 1) := isOpen_lt continuous_const Complex.continuous_re
  have hinterior : u.IsInteriorHarmonic := fun point hp ↦
    ⟨diskHalfCylinder 1, U, hopen, hp, Subset.rfl, hagree, hU⟩
  have hlocal : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) u.ambient := by
    apply hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) hopen
    intro point hp
    obtain ⟨W, L, hW, hpW, hsub, hLip⟩ := hU.locallyLipschitzOn 𝓘(ℝ, ℂ) point hp
    refine ⟨W, L, hW, hpW, hsub, fun a ha b hb ↦ ?_⟩
    rw [← hagree (hsub ha), ← hagree (hsub hb)]
    exact hLip ha hb
  have hEgrowth : u.HasLogarithmicEnergyGrowth := by
    refine ⟨hlocal, C, fun r R hr hrR hR ↦ ?_⟩
    have hR₁ : R ≤ 1 := hR.trans (by norm_num)
    have hsub : diskAnnulusRect r R ⊆ diskHalfCylinder 1 := fun _ hp ↦
      (Real.log_le_log (by norm_num) (one_div_le_one_div_of_le (hr.trans hrR) hR₁)).trans_lt hp.1.1
    have heq := diskProto_energy_congr hloc hlocal hopen Subset.rfl hU.1.continuousOn hagree hsub
    dsimp only [DiskSection.energy]
    rw [← heq]
    exact diskDirichlet_annularBounds hI u hU hagree hC.le houter r R hr hrR hR₁
  exact ⟨u, U, hU, C, hclosed, hUK,
    u.hasSublogarithmicGrowth_of_harmonic_of_hasLogarithmicEnergyGrowth hI hinterior hEgrowth,
    hC, houter⟩

theorem diskDirichlet_existsMonodromy {Z : Type*} [MetricSpace Z] (I : Z ≃ᵢ Z) :
    ∃ ρ : PuncturedDiscFundamentalGroup →* (Z ≃ᵢ Z), puncturedDiscMonodromy ρ = I := by
  let hr : (0 : ℝ) < 1 / 2 := by norm_num
  let hS : Metric.sphere (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.sphere_subset_ball (by norm_num)
  let hV : StarConvex ℝ (0 : ℂ) (Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).starConvex (Metric.mem_ball_self one_pos)
  let W : PuncturedDiscFundamentalGroup ≃* Multiplicative ℤ :=
    hV.fundamentalGroupMulEquivInt hr hS ((sphereCircleHomeomorph 0 hr).symm 1)
  have hmeridian : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedDiscCircle)) =
      Multiplicative.ofAdd 1 := hV.fundamentalGroupMulEquivInt_sphereLoop hr hS
  let powers : Multiplicative ℤ →* (Z ≃ᵢ Z) :=
    { toFun := fun exponent ↦ I ^ exponent.toAdd
      map_one' := zpow_zero I
      map_mul' := fun a b ↦ zpow_add I a.toAdd b.toAdd }
  refine ⟨powers.comp W.toMonoidHom, ?_⟩
  change powers (W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedDiscCircle))) = I
  rw [hmeridian]
  exact zpow_one I

open MeasureTheory in
theorem diskDirichlet_rayIncrement {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hcont : ContinuousOn F (diskHalfCylinder 1))
    {start finish left right L : ℝ} (hstart : 0 < start) (hsf : start < finish)
    (hL : 0 ≤ L)
    (hbound : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo left right),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo start finish),
        diskDirichlet_diagonal hF 1 ⟨t, θ⟩ ≤ ENNReal.ofReal (L ^ 2)) :
    ∀ θ ∈ Ioo left right, dist (F ⟨start, θ⟩) (F ⟨finish, θ⟩) ≤ L * (finish - start) := by
  have hline (time : ℝ) (ht : 0 < time) :
      ContinuousOn (fun angle : ℝ ↦ F ⟨time, angle⟩) (Ioo left right) := by
    have hmap : Continuous (fun angle : ℝ ↦ (⟨time, angle⟩ : ℂ)) := by
      have heq : (fun angle : ℝ ↦ (⟨time, angle⟩ : ℂ)) = fun angle ↦
          Complex.equivRealProdCLM.symm (time, angle) := by
        funext angle
        exact (diskDirichlet_coordinateEquiv (time, angle)).symm
      rw [heq]
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact hcont.comp hmap.continuousOn (fun _ _ ↦ by
      change diskLogRadius 1 < time
      simpa only [diskProto_log_one] using ht)
  apply ContinuousOn.le_of_ae_le (μ := volume) isOpen_Ioo
    (continuous_dist.comp_continuousOn ((hline start hstart).prodMk
      (hline finish (hstart.trans hsf)))) continuousOn_const
  have hrays := ae_mono (Measure.restrict_le_self (s := Ioo left right))
    (diskDirichlet_radialLines hF hcont)
  filter_upwards [hrays, hbound] with θ hray hctrl
  have hle := (hray start finish hstart hsf).trans (lintegral_mono_ae hctrl)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sq_nonneg L)] at hle
  have hs := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hsq := (div_le_iff₀ (sub_pos.mpr hsf)).mp hs
  apply Real.le_sqrt_of_sq_le at hsq
  rwa [show L ^ 2 * (finish - start) * (finish - start) = (L * (finish - start)) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hL (sub_nonneg.mpr hsf.le))] at hsq

open scoped Topology in
theorem diskDirichlet_radialSpeed_le {Z : Type*} [MetricSpace Z] {F : ℂ → Z}
    {r θ L : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hL : 0 ≤ L)
    (hctrl : ∀ᶠ s in nhdsWithin r (Ioo 0 1 \ {r}),
      dist (F ⟨diskLogRadius s, θ⟩) (F ⟨diskLogRadius r, θ⟩) ≤
        L * |diskLogRadius s - diskLogRadius r|) :
    diskRadialUpperSpeedSq F r θ ≤ (L / r) ^ 2 := by
  let l := nhdsWithin r (Ioo 0 1 \ {r})
  have hsub : Icc (r / 2) ((r + 1) / 2) ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hp ↦ ⟨(half_pos hr).trans_le hp.1, hp.2.trans_lt (by linarith)⟩
  haveI : l.NeBot := (tcmAux_nhdsWithin_Icc_diff_neBot (by linarith : r / 2 < (r + 1) / 2)
    (show r ∈ Icc (r / 2) ((r + 1) / 2) from ⟨by linarith, by linarith⟩)).mono
      (nhdsWithin_mono r (diff_subset_diff_left hsub))
  have hder : HasDerivAt diskLogRadius (-r⁻¹) r := by
    have heq : diskLogRadius = fun x : ℝ ↦ -Real.log x := by
      funext x
      simp only [diskLogRadius, one_div, Real.log_inv]
    rw [heq]
    exact (Real.hasDerivAt_log hr.ne').neg
  let speed (s : ℝ) := dist (F ⟨diskLogRadius s, θ⟩) (F ⟨diskLogRadius r, θ⟩) / |s - r|
  let majorant (s : ℝ) := L * (|diskLogRadius s - diskLogRadius r| / |s - r|)
  have hmajor : Tendsto majorant l (𝓝 (L / r)) := by
    have hfilter : l ≤ 𝓝[≠] r := nhdsWithin_mono r fun _ hs ↦ hs.2
    have h := (hder.tendsto_slope.mono_left hfilter).abs.const_mul L
    simpa only [majorant, slope_def_field, abs_div, abs_neg, div_eq_mul_inv, abs_mul, abs_inv,
      abs_of_nonneg (inv_nonneg.mpr hr.le)] using h
  have hle : ∀ᶠ s in l, speed s ≤ majorant s := by
    filter_upwards [hctrl] with s hs
    simpa only [speed, majorant, mul_div_assoc] using div_le_div_of_nonneg_right hs (abs_nonneg _)
  have hn : ∀ s, 0 ≤ speed s := fun _ ↦ div_nonneg dist_nonneg (abs_nonneg _)
  have hl := limsup_le_limsup hle (isCoboundedUnder_le_of_le l hn) hmajor.isBoundedUnder_le
  rw [hmajor.limsup_eq] at hl
  obtain ⟨bound, hb⟩ := hmajor.isBoundedUnder_le
  change ∀ᶠ s in l, majorant s ≤ bound at hb
  have hs : 0 ≤ limsup speed l := le_limsup_of_le
    ⟨bound, (hle.and hb).mono fun _ ⟨h, h'⟩ ↦ h.trans h'⟩
    (fun bound hb ↦ by
      obtain ⟨point, hp⟩ := hb.exists
      exact (hn point).trans hp)
  exact pow_le_pow_left₀ hs hl 2

open MeasureTheory in
open scoped Topology in
theorem diskDirichlet_ae_logPolar {radius start finish : ℝ} {Property : ℂ → Prop}
    (hradius : Real.exp (-start) ≤ radius)
    (hprop : ∀ᵐ z ∂(volume : Measure ℂ).restrict (Metric.ball 0 radius \ {0}), Property z) :
    ∀ᵐ angle ∂(volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi),
      ∀ᵐ time ∂(volume : Measure ℝ).restrict (Ioo start finish),
        Property (ksLogPolarPoint time angle) := by
  let D := Metric.ball (0 : ℂ) radius \ {0}
  let bad := ({z : ℂ | ¬ Property z} ∩ D) ∩ Complex.slitPlane
  let rotateLog : ℂ → ℂ := fun z ↦ -Complex.I * Complex.log z
  let coordinates := Complex.measurableEquivRealProd ∘ rotateLog
  have hnull : volume bad = 0 := by
    have hn := ae_iff.mp hprop
    rw [Measure.restrict_apply' (measurableSet_ball.diff (measurableSet_singleton _))] at hn
    exact measure_mono_null inter_subset_left hn
  have hnullRotate : volume (rotateLog '' bad) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _ hnull
    intro z hz
    exact ((Complex.differentiableAt_log hz.2).const_mul (-Complex.I)).restrictScalars ℝ |>.differentiableWithinAt
  have hnullImage : volume (coordinates '' bad) = 0 := by
    change volume ((fun z : ℂ ↦ Complex.measurableEquivRealProd (rotateLog z)) '' bad) = 0
    rw [← image_image (f := rotateLog) (g := ⇑Complex.measurableEquivRealProd),
      Complex.measurableEquivRealProd.image_eq_preimage_symm]
    exact Complex.volume_preserving_equiv_real_prod.symm.preimage_null hnullRotate
  apply Measure.ae_ae_of_ae_prod (p := fun pair ↦ Property (ksLogPolarPoint pair.2 pair.1))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ae_iff,
    Measure.restrict_apply' (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine measure_mono_null ?_ hnullImage
  rintro ⟨angle, time⟩ ⟨hbad, hbox⟩
  let p : ℂ := ⟨-time, angle⟩
  have hpolar : ksLogPolarPoint time angle = Complex.exp p := by
    unfold ksLogPolarPoint
    congr 1
    apply Complex.ext <;> simp [p, Complex.mul_re, Complex.mul_im]
  have hp : p ∈ Complex.expOpenPartialHomeomorph.source := hbox.1
  have hslit : Complex.exp p ∈ Complex.slitPlane := Complex.expOpenPartialHomeomorph.map_source hp
  have hball : Complex.exp p ∈ Metric.ball (0 : ℂ) radius := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr (neg_lt_neg hbox.2.1)).trans_le hradius
  refine ⟨Complex.exp p, ⟨⟨?_, ⟨hball, Complex.exp_ne_zero p⟩⟩, hslit⟩, ?_⟩
  · exact hpolar ▸ hbad
  · change ((-Complex.I * Complex.log (Complex.exp p)).re,
        (-Complex.I * Complex.log (Complex.exp p)).im) = (angle, time)
    rw [Complex.log_exp hbox.1.1 hbox.1.2.le]
    simp [p, Complex.mul_re, Complex.mul_im]

theorem diskDirichlet_polarScaled {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    {time angle : ℝ} (ha : angle ∈ Ioo (-Real.pi) Real.pi) :
    let z := ksLogPolarPoint time angle
    (-Real.log ‖z‖) * ‖z‖ ^ 2 * diskRadialDirectionalEnergy hF z =
      time * (ksPullbackTensor 𝓘(ℝ, ℂ) hF).form ⟨time, angle⟩ (1 : ℂ) (1 : ℂ) := by
  let p : ℂ := ⟨-time, angle⟩
  have hp : ksLogPolarPoint time angle = Complex.exp p := by
    unfold ksLogPolarPoint
    congr 1
    apply Complex.ext <;> simp [p, Complex.mul_re, Complex.mul_im]
  have harg : Complex.arg (Complex.exp p) = angle := by
    rw [← Complex.log_im, Complex.log_exp ha.1 ha.2.le]
  dsimp only
  rw [hp, diskRadialDirectionalEnergy, Complex.norm_exp, Real.log_exp, neg_neg, harg]
  change time * (Real.exp (-time)) ^ 2 *
    ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, ℂ) hF).form ⟨time, angle⟩)
      (((-1 / Real.exp (-time) : ℝ) : ℂ)) = _
  have hscalar : ((-1 / Real.exp (-time) : ℝ) : ℂ) = (-1 / Real.exp (-time)) • (1 : ℂ) := by
    rw [Complex.real_smul, mul_one]
  rw [hscalar]
  let form : LinearMap.BilinForm ℝ ℂ := (ksPullbackTensor 𝓘(ℝ, ℂ) hF).form ⟨time, angle⟩
  have hform (scale : ℝ) : form (scale • (1 : ℂ)) (scale • (1 : ℂ)) =
      scale * (scale * form 1 1) := by
    rw [map_smul form scale (1 : ℂ), LinearMap.smul_apply,
      map_smul (form (1 : ℂ)) scale (1 : ℂ)]
    rfl
  change time * Real.exp (-time) ^ 2 *
    form ((-1 / Real.exp (-time)) • (1 : ℂ)) ((-1 / Real.exp (-time)) • (1 : ℂ)) = _
  rw [hform]
  dsimp only [form]
  field_simp [Real.exp_ne_zero]
  <;> first | rfl | ring

open MeasureTheory in
theorem diskDirichlet_radialIncrement {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} {u : DiskSection 1 I} {F : ℂ → Z}
    (hclosed : u.IsClosedLift F)
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hcont : Continuous F) {radius cap start finish : ℝ}
    (hcap : 0 ≤ cap) (hstart : 0 < start) (hsf : start < finish)
    (hradius : Real.exp (-start) ≤ radius)
    (hbound : ∀ᵐ z ∂(volume : Measure ℂ).restrict (Metric.ball 0 radius \ {0}),
      (-Real.log ‖z‖) * ‖z‖ ^ 2 * diskRadialDirectionalEnergy hF z ≤ cap) :
    ∀ angle, dist (F ⟨start, angle⟩) (F ⟨finish, angle⟩) ≤
      Real.sqrt (cap / start) * (finish - start) := by
  have hp : 0 < (2 * Real.pi : ℝ) := by positivity
  have hlocal := diskDirichlet_ae_logPolar (finish := finish) hradius hbound
  have hdiag : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo start finish),
        diskDirichlet_diagonal hF 1 ⟨t, θ⟩ ≤ ENNReal.ofReal ((Real.sqrt (cap / start)) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hlocal] with θ hθ hθbound
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hθbound] with t ht htbound
    rw [diskDirichlet_polarScaled hF (time := t) hθ] at htbound
    rw [diskDirichlet_diagonal, Real.sq_sqrt (div_nonneg hcap hstart.le)]
    apply ENNReal.ofReal_le_ofReal
    exact ((le_div_iff₀ (hstart.trans ht.1)).mpr (by simpa [mul_comm] using htbound)).trans
      (div_le_div_of_nonneg_left hcap hstart ht.1.le)
  have hinc := diskDirichlet_rayIncrement hF hcont.continuousOn hstart hsf
    (Real.sqrt_nonneg _) hdiag
  let gap : ℝ → ℝ := fun angle ↦ dist (F ⟨start, angle⟩) (F ⟨finish, angle⟩)
  have hgap : Continuous gap :=
    (hcont.comp (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const (y := start)).prodMk continuous_id))).dist
      (hcont.comp (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const (y := finish)).prodMk continuous_id))) |>.congr (fun angle ↦ by
        simp only [Function.comp_apply, diskDirichlet_coordinateEquiv, id_eq, gap])
  have hgapPeriod : Function.Periodic gap (2 * Real.pi) := by
    intro angle
    have htwist (time : ℝ) (htime : 0 ≤ time) :
        F ⟨time, angle + 2 * Real.pi⟩ = I (F ⟨time, angle⟩) := by
      have h := hclosed.2 ⟨time, angle⟩ (by simpa only [diskProto_log_one] using htime)
      convert h using 2
      exact Complex.ext (by simp) rfl
    dsimp only [gap]
    rw [htwist _ hstart.le, htwist _ (hstart.trans hsf).le, I.dist_eq]
  intro angle
  let θ := toIcoMod hp (-Real.pi) angle
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    apply Ico_subset_Icc_self
    convert toIcoMod_mem_Ico hp (-Real.pi) angle using 1 <;> ring_nf
  have hclosedBound : ∀ x ∈ Icc (-Real.pi) Real.pi,
      gap x ≤ Real.sqrt (cap / start) * (finish - start) := by
    rw [← closure_Ioo (show -Real.pi ≠ Real.pi by linarith [Real.pi_pos])]
    exact fun _ hx ↦ le_on_closure hinc hgap.continuousOn continuousOn_const hx
  change gap angle ≤ _
  have heq : gap θ = gap angle := hgapPeriod.sub_zsmul_eq (x := angle)
    (toIcoDiv hp (-Real.pi) angle)
  rw [← heq]
  exact hclosedBound θ hθ

open scoped Topology in
theorem diskDirichlet_logRadius_continuous {r : ℝ} (hr : 0 < r) :
    ContinuousAt diskLogRadius r := by
  have heq : diskLogRadius = fun x : ℝ ↦ -Real.log x := by
    funext x
    simp only [diskLogRadius, one_div, Real.log_inv]
  rw [heq]
  exact (Real.continuousAt_log hr.ne').neg

open MeasureTheory in
open scoped Topology in
theorem diskDirichlet_scaledSpeedOfAE {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} {u : DiskSection 1 I} {F : ℂ → Z}
    (hclosed : u.IsClosedLift F)
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hcont : Continuous F) {radius cap r : ℝ}
    (hcap : 0 ≤ cap) (hr : 0 < r) (hr₁ : r < 1) (hradius : r < radius)
    (hbound : ∀ᵐ z ∂(volume : Measure ℂ).restrict (Metric.ball 0 radius \ {0}),
      (-Real.log ‖z‖) * ‖z‖ ^ 2 * diskRadialDirectionalEnergy hF z ≤ cap) :
    ∀ θ, (-Real.log r) * r ^ 2 * diskRadialUpperSpeedSq F r θ ≤ 2 * cap := by
  let time := diskLogRadius r
  have htimeEq : time = -Real.log r := by simp only [time, diskLogRadius, one_div, Real.log_inv]
  have htime : 0 < time := htimeEq ▸ neg_pos.mpr (Real.log_neg hr hr₁)
  let L := Real.sqrt (2 * cap / time)
  intro θ
  have hnear : ∀ᶠ s in nhdsWithin r (Ioo 0 1 \ {r}),
      s ∈ Ioo 0 radius ∧ time / 2 < diskLogRadius s := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (Ioo_mem_nhds hr hradius)) ?_
    exact ((diskDirichlet_logRadius_continuous hr).tendsto.mono_left nhdsWithin_le_nhds)
      (Ioi_mem_nhds (show time / 2 < time by linarith))
  have hcompare {start finish : ℝ} (hstart : time / 2 ≤ start) (hsf : start < finish)
      (hR : Real.exp (-start) ≤ radius) :
      dist (F ⟨start, θ⟩) (F ⟨finish, θ⟩) ≤ L * (finish - start) := by
    have hstart' : 0 < start := (half_pos htime).trans_le hstart
    apply (diskDirichlet_radialIncrement hclosed hF hcont hcap hstart' hsf hR hbound θ).trans
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hsf.le)
    apply Real.sqrt_le_sqrt
    calc
      cap / start ≤ cap / (time / 2) := div_le_div_of_nonneg_left hcap (half_pos htime) hstart
      _ = 2 * cap / time := by ring
  have hctrl : ∀ᶠ s in nhdsWithin r (Ioo 0 1 \ {r}),
      dist (F ⟨diskLogRadius s, θ⟩) (F ⟨diskLogRadius r, θ⟩) ≤
        L * |diskLogRadius s - diskLogRadius r| := by
    filter_upwards [hnear] with s hs
    rcases lt_trichotomy (diskLogRadius s) time with hlt | heq | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact hcompare hs.2.le hlt ((diskExhaustion_expLog s hs.1.1).trans_le hs.1.2.le)
    · change dist (F ⟨diskLogRadius s, θ⟩) (F ⟨time, θ⟩) ≤ L * |diskLogRadius s - time|
      simp [heq]
    · rw [abs_of_nonneg (sub_nonneg.mpr hgt.le), dist_comm]
      exact hcompare (by linarith) hgt ((diskExhaustion_expLog r hr).trans_le hradius.le)
  have h := diskDirichlet_radialSpeed_le hr hr₁ (Real.sqrt_nonneg _) hctrl
  rw [← htimeEq]
  calc
    time * r ^ 2 * diskRadialUpperSpeedSq F r θ ≤ time * r ^ 2 * (L / r) ^ 2 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * cap := by
      rw [div_pow, show time * r ^ 2 * (L ^ 2 / r ^ 2) = time * L ^ 2 by
        field_simp [hr.ne']]
      dsimp only [L]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [htime.ne']

open scoped Topology in
theorem diskDirichlet_bandSpeed {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} {u : DiskSection 1 I} {F : ℂ → Z}
    (hclosed : u.IsClosedLift F) (hF : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ r ∈ Ico (1 / 4 : ℝ) (1 / 2), ∀ angle,
      (-Real.log r) * r ^ 2 * diskRadialUpperSpeedSq F r angle ≤ cap := by
  let low := diskLogRadius (1 / 2) / 2
  let high := diskLogRadius (1 / 4) + 1
  let box : Set ℂ := {p | p.re ∈ Icc low high ∧ p.im ∈ Icc 0 (2 * Real.pi)}
  have hlow : 0 < low := by dsimp [low, diskLogRadius]; exact half_pos (Real.log_pos (by norm_num))
  have hsub : box ⊆ diskHalfCylinder 1 := fun p hp ↦ by
    change diskLogRadius 1 < p.re
    rw [diskProto_log_one]
    exact hlow.trans_le hp.1.1
  have hloc : LocallyLipschitzOn box F := by
    intro p hp
    obtain ⟨W, L, hW, hpW, _, hLip⟩ := hF.locallyLipschitzOn 𝓘(ℝ, ℂ) p (hsub hp)
    exact ⟨L, box ∩ W, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hW.mem_nhds hpW)),
      hLip.mono inter_subset_right⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact
    (diskExhaustion_compactBox low high 0 (2 * Real.pi))
  have hP : 0 < (2 * Real.pi : ℝ) := by positivity
  have hhigh : 0 ≤ high := add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one
  refine ⟨high * (L : ℝ) ^ 2, by positivity, ?_⟩
  intro r hr angle
  have hrpos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hr.1
  have hr₁ : r < 1 := hr.2.trans (by norm_num)
  have hmid : diskLogRadius (1 / 2) < diskLogRadius r := diskExhaustion_logRadius_lt hrpos hr.2
  have hhi : diskLogRadius r < high := by
    rcases hr.1.eq_or_lt with heq | hlt
    · rw [← heq]
      dsimp [high]
      linarith
    · have h := diskExhaustion_logRadius_lt (by norm_num : (0 : ℝ) < 1 / 4) hlt
      dsimp [high]
      linarith
  have hlo : low < diskLogRadius r := by dsimp [low] at hlow ⊢; linarith
  have htime : 0 ≤ diskLogRadius r := hlow.le.trans hlo.le
  let θ := toIcoMod hP 0 angle
  have hθ : θ ∈ Icc 0 (2 * Real.pi) := Ico_subset_Icc_self (toIcoMod_mem_Ico' hP angle)
  have hnear : ∀ᶠ s in nhdsWithin r (Ioo 0 1 \ {r}), diskLogRadius s ∈ Ioo low high :=
    ((diskDirichlet_logRadius_continuous hrpos).tendsto.mono_left nhdsWithin_le_nhds)
      (Ioo_mem_nhds hlo hhi)
  have hctrl : ∀ᶠ s in nhdsWithin r (Ioo 0 1 \ {r}),
      dist (F ⟨diskLogRadius s, angle⟩) (F ⟨diskLogRadius r, angle⟩) ≤
        (L : ℝ) * |diskLogRadius s - diskLogRadius r| := by
    filter_upwards [hnear] with s hs
    let gap : ℝ → ℝ := fun x ↦ dist (F ⟨diskLogRadius s, x⟩) (F ⟨diskLogRadius r, x⟩)
    have htwist (time : ℝ) (htime : 0 ≤ time) (x : ℝ) :
        F ⟨time, x + 2 * Real.pi⟩ = I (F ⟨time, x⟩) := by
      have h := hclosed.2 ⟨time, x⟩ (by simpa only [diskProto_log_one] using htime)
      convert h using 2
      exact Complex.ext (by simp) rfl
    have hper : Function.Periodic gap (2 * Real.pi) := by
      intro x
      dsimp only [gap]
      rw [htwist _ (hlow.le.trans hs.1.le), htwist _ htime, I.dist_eq]
    have heq : gap θ = gap angle := hper.sub_zsmul_eq (x := angle) (toIcoDiv hP 0 angle)
    have hdist : dist (⟨diskLogRadius s, θ⟩ : ℂ) ⟨diskLogRadius r, θ⟩ =
        |diskLogRadius s - diskLogRadius r| := by
      rw [dist_eq_norm, show (⟨diskLogRadius s, θ⟩ : ℂ) - ⟨diskLogRadius r, θ⟩ =
        ((diskLogRadius s - diskLogRadius r : ℝ) : ℂ) by apply Complex.ext <;> simp]
      rw [Complex.norm_real, Real.norm_eq_abs]
    change gap angle ≤ _
    rw [← heq, ← hdist]
    exact hLip.dist_le_mul _ ⟨Ioo_subset_Icc_self hs, hθ⟩
      _ ⟨⟨hlo.le, hhi.le⟩, hθ⟩
  have hspeed := diskDirichlet_radialSpeed_le hrpos hr₁ L.coe_nonneg hctrl
  rw [show -Real.log r = diskLogRadius r by simp only [diskLogRadius, one_div, Real.log_inv]]
  calc
    diskLogRadius r * r ^ 2 * diskRadialUpperSpeedSq F r angle ≤
        diskLogRadius r * r ^ 2 * ((L : ℝ) / r) ^ 2 :=
      mul_le_mul_of_nonneg_left hspeed (mul_nonneg htime (sq_nonneg r))
    _ = diskLogRadius r * (L : ℝ) ^ 2 := by rw [div_pow]; field_simp [hrpos.ne']
    _ ≤ high * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hhi.le (sq_nonneg _)

open MeasureTheory in
theorem diskDirichlet_radialEstimates {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I) {u : DiskSection 1 I} {F : ℂ → Z}
    (hclosed : u.IsClosedLift F) (hF : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F) {C₀ : ℝ}
    (hE : diskHasOuterLogarithmicEnergyBound (hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) I C₀) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ θ : ℝ,
      diskRadialUpperSpeedSq F r θ ≤ C / (r ^ 2 * (-Real.log r))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ θ : ℝ, (-Real.log r) * r ^ 2 * diskRadialUpperSpeedSq F r θ < ε := by
  obtain ⟨ρ, hρ⟩ := diskDirichlet_existsMonodromy I
  subst I
  let hloc := hF.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
  have hcont := hF.continuous 𝓘(ℝ, ℂ)
  constructor
  · obtain ⟨C, hC⟩ := DiskSection.radial_energy_estimate C₀
    obtain ⟨band, hband, hbandBound⟩ := diskDirichlet_bandSpeed hclosed hF
    have hscaled : ∀ᵐ z ∂(volume : Measure ℂ).restrict (Metric.ball 0 (1 / 4) \ {0}),
        (-Real.log ‖z‖) * ‖z‖ ^ 2 * diskRadialDirectionalEnergy hloc z ≤ max 0 C := by
      filter_upwards [hC ρ hI u F hclosed hF hE,
        ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton (0 : ℂ)))] with z hz hd
      have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hd.2
      have hnlt : ‖z‖ < (1 / 4 : ℝ) := by simpa [Metric.mem_ball] using hd.1
      have hlog := neg_pos.mpr (Real.log_neg hnpos (hnlt.trans (by norm_num)))
      have hmul := (le_div_iff₀ (mul_pos (sq_pos_of_pos hnpos) hlog)).mp hz
      rw [mul_comm (-Real.log ‖z‖) _, mul_comm (_ * _) _]
      exact hmul.trans (le_max_right _ _)
    refine ⟨max band (2 * max 0 C), hband.trans (le_max_left _ _), ?_⟩
    intro r hr hr₂ θ
    have hr₁ : r < 1 := hr₂.trans (by norm_num)
    have hlog := neg_pos.mpr (Real.log_neg hr hr₁)
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hr) hlog)).mpr
    rw [mul_comm (diskRadialUpperSpeedSq _ _ _) _, mul_comm (r ^ 2) _]
    by_cases hr₄ : r < 1 / 4
    · exact (diskDirichlet_scaledSpeedOfAE hclosed hloc hcont
        (le_max_left _ _) hr hr₁ hr₄ hscaled θ).trans (le_max_right _ _)
    · exact (hbandBound r ⟨le_of_not_gt hr₄, hr₂⟩ θ).trans (le_max_left _ _)
  · intro ε hε
    obtain ⟨radius, hrad, hbound⟩ := DiskSection.radial_energy_vanishes ρ hI u F hclosed hF
      C₀ hE (ε / 4) (by positivity)
    refine ⟨min radius 1, lt_min hrad zero_lt_one, ?_⟩
    intro r hr hsmall θ
    have he := diskDirichlet_scaledSpeedOfAE hclosed hloc hcont (by positivity : 0 ≤ ε / 4)
      hr (hsmall.trans_le (min_le_right _ _)) (hsmall.trans_le (min_le_left _ _)) hbound θ
    linarith

theorem diskDirichlet_of_finiteAnnuli {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (k : DiskSection 1 I) (K : ℂ → Z) (hk : k.IsLocallyLipschitzExtension K)
    (solve : ∀ (v : DiskSection 1 I) (V : ℂ → Z), v.IsLocallyLipschitzExtension V →
      ∀ r ∈ Ioo (0 : ℝ) (1 / 2), ∃ F : ℂ → Z,
      IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) F ∧
      (∀ p : ℂ, p.re ∈ Icc (diskLogRadius 1) (diskLogRadius r) →
        F (p + ⟨0, 2 * Real.pi⟩) = I (F p)) ∧ EqOn F V (frontier (diskAnnulusLift r 1))) :
    ∃ (u : DiskSection 1 I) (U : ℂ → Z)
      (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U),
      u.IsClosedLift U ∧ EqOn U K {p : ℂ | p.re = diskLogRadius 1} ∧
      u.HasSublogarithmicGrowth ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ r r₀ : ℝ, 0 < r → r < r₀ → r₀ ≤ 1 →
          let E := ksEnergy 𝓘(ℝ, ℂ) (hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
            (diskAnnulusRect r r₀)
          ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ E ∧
            E ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C)) ∧
        (∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ θ : ℝ,
          diskRadialUpperSpeedSq U r θ ≤ C / (r ^ 2 * (-Real.log r))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
          ∀ θ : ℝ, (-Real.log r) * r ^ 2 * diskRadialUpperSpeedSq U r θ < ε) := by
  obtain ⟨u, U, hu, C, hclosed, hUK, hg, hC, hE⟩ := diskDirichlet_exhaustionData hI k K hk solve
  obtain ⟨⟨Crad, _, hrad⟩, hvanish⟩ := diskDirichlet_radialEstimates hI hclosed hu hE
  have hagree : EqOn U u.ambient (diskHalfCylinder 1) := fun p hp ↦
    (hclosed.1 ⟨p, hp⟩).trans (diskProto_ambient_eq u hp).symm
  refine ⟨u, U, hu, hclosed, hUK, hg, max C Crad, hC.trans_le (le_max_left _ _), ?_, ?_, hvanish⟩
  · intro r r₀ hr hrr₀ hr₀
    obtain ⟨hlow, hhigh⟩ := diskDirichlet_annularBounds hI u hu hagree hC.le hE r r₀ hr hrr₀ hr₀
    exact ⟨hlow, hhigh.trans (ENNReal.ofReal_le_ofReal (add_le_add_right (le_max_left _ _) _))⟩
  · intro r hr hr₂ θ
    exact (hrad r hr hr₂ θ).trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (sq_nonneg r) (neg_nonneg.mpr (Real.log_neg hr (hr₂.trans (by norm_num))).le)))

open Set Filter MeasureTheory Manifold TauCeti
open scoped ENNReal

theorem diskDirichlet_solve_finiteAnnulus {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (v : DiskSection 1 I) (V : ℂ → Z)
    (hv : v.IsLocallyLipschitzExtension V) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ F : ℂ → Z, IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) F ∧
      (∀ p : ℂ, p.re ∈ Icc (diskLogRadius 1) (diskLogRadius r) →
        F (p + ⟨0, 2 * Real.pi⟩) = I (F p)) ∧ EqOn F V (frontier (diskAnnulusLift r 1)) := by
  have hr₁ : r < 1 := by linarith [hr.2]
  have ht : 0 < diskLogRadius r := by
    simpa only [diskProto_log_one] using diskExhaustion_logRadius_lt hr.1 hr₁
  obtain ⟨boundary, hlocal, hagree⟩ := diskExhaustion_clippedExtension hv
  have hdeck : ∀ p ∈ diskClosedAnnulusStrip r,
      boundary (p + ⟨0, 2 * Real.pi⟩) = I (boundary p) := by
    intro point hp
    have hshift : 0 ≤ (point + (⟨0, 2 * Real.pi⟩ : ℂ)).re := by
      simpa only [Complex.add_re, add_zero] using hp.1
    rw [hagree hshift, hagree hp.1]
    exact hv.2.1 point (by simpa only [mem_ofPred_eq, diskProto_log_one] using hp.1)
  obtain ⟨lift, _, hperiod, _, hboundary, hh, _⟩ :=
    exists_equivariant_annulus_dirichlet I hr.1 hr₁ boundary hlocal.locallyLipschitzOn hdeck
  refine ⟨lift, hh, fun point hp ↦ hperiod point ?_, ?_⟩
  · rw [diskProto_log_one] at hp
    exact hp
  have hstrip : diskAnnulusLift r 1 = {point : ℂ | point.re ∈ Ioo 0 (diskLogRadius r)} := by
    simp only [diskAnnulusLift, diskHalfCylinder, diskProto_log_one, mem_setOf_eq, mem_Ioo]
  rw [hstrip, diskExhaustion_stripFrontier ht]
  intro point hp
  change point.re = 0 ∨ point.re = diskLogRadius r at hp
  rcases hp with hleft | hright
  · have he : (⟨0, point.im⟩ : ℂ) = point := Complex.ext hleft.symm rfl
    exact (he ▸ (hboundary point.im).1).trans (hagree hleft.ge)
  · have he : (⟨diskLogRadius r, point.im⟩ : ℂ) = point := Complex.ext hright.symm rfl
    exact (he ▸ (hboundary point.im).2).trans (hagree (ht.le.trans hright.ge))

/-- The punctured-disk Dirichlet problem with a semisimple meridian isometry.
The harmonic ambient lift is continuous, including on the lifted outer circle. -/
theorem diskSection_dirichlet {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (k : DiskSection 1 I) (K : ℂ → Z) (hk : k.IsLocallyLipschitzExtension K) :
    ∃ (u : DiskSection 1 I) (U : ℂ → Z)
      (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U),
      u.IsClosedLift U ∧ EqOn U K {p : ℂ | p.re = diskLogRadius 1} ∧
      u.HasSublogarithmicGrowth ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ r r₀ : ℝ, 0 < r → r < r₀ → r₀ ≤ 1 →
          let E := ksEnergy 𝓘(ℝ, ℂ) (hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
            (diskAnnulusRect r r₀)
          ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ E ∧
            E ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C)) ∧
        (∀ r : ℝ, 0 < r → r < 1 / 2 → ∀ θ : ℝ,
          diskRadialUpperSpeedSq U r θ ≤ C / (r ^ 2 * (-Real.log r))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
          ∀ θ : ℝ, (-Real.log r) * r ^ 2 * diskRadialUpperSpeedSq U r θ < ε) := by
  exact diskDirichlet_of_finiteAnnuli hI k K hk diskDirichlet_solve_finiteAnnulus