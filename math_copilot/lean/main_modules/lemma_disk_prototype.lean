-- lemma_disk_prototype: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_prototype_b8ff21a0) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set Filter Manifold TauCeti
open scoped Manifold ENNReal

/-- A lift of a locally Lipschitz section on the closed punctured unit disk,
extending the given open-disk lift. Values outside the closed half-plane are immaterial. -/
def DiskSection.IsLocallyLipschitzExtension {Z : Type*} [MetricSpace Z]
    {I : Z ≃ᵢ Z} (f : DiskSection 1 I) (F : ℂ → Z) : Prop :=
  let S : Set ℂ := {p | diskLogRadius 1 ≤ p.re}
  EqOn F f.ambient (diskHalfCylinder 1) ∧
    (∀ p ∈ S, F (p + ⟨0, 2 * Real.pi⟩) = I (F p)) ∧
    (∀ p ∈ S, ∃ U ∈ nhds p, ∃ K : NNReal, LipschitzOnWith K F (S ∩ U))

open MeasureTheory Bundle
open scoped Topology NNReal InnerProductSpace

theorem diskProto_log_one : diskLogRadius 1 = 0 := by
  simp [diskLogRadius]

theorem diskProto_angular {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    {deck : Z ≃ᵢ Z} {base : Z} (hbase : base ∈ Metric.minSet deck) :
    ∃ γ : ℝ → Z, IsGeodesicSegment γ base (deck base) ∧
      (∀ θ, circleReparametrize γ (θ + 2 * Real.pi) = deck (circleReparametrize γ θ)) ∧
      ∀ θ φ, dist (circleReparametrize γ θ) (circleReparametrize γ φ) =
        (Metric.translationLength deck / (2 * Real.pi)) * |θ - φ| := by
  have hlength := Metric.mem_minSet_iff.mp hbase
  rcases (Metric.translationLength_nonneg deck).eq_or_lt with hzero | hpos
  · have hfix : deck base = base := (dist_eq_zero.mp (hlength.trans hzero.symm)).symm
    refine ⟨fun _ => base, ?_, ?_, ?_⟩
    · rw [hfix]; exact isGeodesicSegment_const base
    · intro θ; exact hfix.symm
    · intros; simp [circleReparametrize, ← hzero]
  · obtain ⟨axis, haxis, haxis₀⟩ := Metric.exists_isAxis_of_mem_minSet hpos hbase
    let length := Metric.translationLength deck
    have haxis₁ : axis length = deck base := by simpa [length, haxis₀] using (haxis.2 0).symm
    refine ⟨fun t => axis (t * length), ?_, ?_, ?_⟩
    · simpa [AffineMap.lineMap_apply_ring', haxis₀, haxis₁] using
        haxis.1.isGeodesicSegment_comp_lineMap 0 length
    · intro θ
      change axis (((θ + 2 * Real.pi) / (2 * Real.pi)) * length) =
        deck (axis (θ / (2 * Real.pi) * length))
      rw [haxis.2]
      congr 1
      rw [add_div, div_self (by positivity : (2 * Real.pi) ≠ 0), add_mul, one_mul]
    · intro θ φ
      change dist (axis (θ / (2 * Real.pi) * length)) (axis (φ / (2 * Real.pi) * length)) = _
      rw [haxis.1 _ _, ← sub_mul, ← sub_div, abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hpos]
      ring

theorem diskProto_locallyLipschitz_interpolation {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    [IsCATZeroSpace Z] {start finish : X → Z} {time : X → ℝ}
    (hstart : LocallyLipschitz start) (hfinish : LocallyLipschitz finish)
    {speed : ℝ≥0} (htime : LipschitzWith speed time) (hrange : ∀ x, time x ∈ Icc 0 1) :
    LocallyLipschitz (fun x => catZeroGeodesic (start x) (finish x) (time x)) := by
  intro center
  obtain ⟨L, U, hU, hL⟩ := hstart center
  obtain ⟨M, W, hW, hM⟩ := hfinish center
  let radius : ℝ≥0 := (dist (start center) (finish center)).toNNReal + L + M
  refine ⟨L + M + speed * radius, (U ∩ W) ∩ Metric.ball center 1,
    inter_mem (inter_mem hU hW) (Metric.ball_mem_nhds _ zero_lt_one), ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro point hp other ho
  have hbound : dist (start other) (finish other) ≤ (radius : ℝ) := by
    have hh := Metric.mem_ball.mp ho.2
    have hs := (hL.dist_le_mul other ho.1.1 center (mem_of_mem_nhds hU)).trans
      (mul_le_of_le_one_right L.coe_nonneg hh.le)
    have hf := (hM.dist_le_mul other ho.1.2 center (mem_of_mem_nhds hW)).trans
      (mul_le_of_le_one_right M.coe_nonneg hh.le)
    have htri := dist_triangle4 (start other) (start center) (finish center) (finish other)
    rw [dist_comm (finish center) (finish other)] at htri
    simp only [radius, NNReal.coe_add, Real.coe_toNNReal _ dist_nonneg]
    linarith
  have hfirst := (isGeodesicSegment_catZeroGeodesic (start point) (finish point)).dist_le_add
    (isGeodesicSegment_catZeroGeodesic (start other) (finish other)) (hrange point)
  have hsecond := (isGeodesicSegment_catZeroGeodesic (start other) (finish other)).dist_eq
    _ (hrange point) _ (hrange other)
  have hs := hL.dist_le_mul point hp.1.1 other ho.1.1
  have hf := hM.dist_le_mul point hp.1.2 other ho.1.2
  have ht := htime.dist_le_mul point other
  rw [Real.dist_eq] at ht
  calc
    _ ≤ _ + _ := dist_triangle _ (catZeroGeodesic (start other) (finish other) (time point)) _
    _ ≤ dist (start point) (start other) + dist (finish point) (finish other) +
        ((speed : ℝ) * dist point other) * radius := by
      rw [hsecond]
      gcongr
      · refine hfirst.trans ?_
        exact add_le_add (mul_le_of_le_one_left dist_nonneg (by linarith [(hrange point).1]))
          (mul_le_of_le_one_left dist_nonneg (hrange point).2)
    _ ≤ _ := by push_cast; nlinarith only [hs, hf]

theorem diskProto_makeLift {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    {deck : Z ≃ᵢ Z} (hdeck : Metric.IsSemisimple deck)
    {k : DiskSection 1 deck} {boundary : ℂ → Z} (hk : k.IsLocallyLipschitzExtension boundary) :
    ∃ (V : ℂ → Z) (base : Z) (γ : ℝ → Z), LocallyLipschitz V ∧
      EqOn V boundary {p : ℂ | p.re = diskLogRadius 1} ∧
      (∀ p : ℂ, V (p + ⟨0, 2 * Real.pi⟩) = deck (V p)) ∧
      base ∈ Metric.minSet deck ∧ IsGeodesicSegment γ base (deck base) ∧
      (∀ p : ℂ, Real.log 2 ≤ p.re → V p = circleReparametrize γ p.im) ∧
      ∀ θ φ, dist (circleReparametrize γ θ) (circleReparametrize γ φ) =
        (Metric.translationLength deck / (2 * Real.pi)) * |θ - φ| := by
  obtain ⟨base, hbase⟩ := hdeck
  obtain ⟨γ, hγ, hshift, hdist⟩ := diskProto_angular hbase
  let flatten : ℂ → ℂ := fun p => ⟨0, p.im⟩
  let start := boundary ∘ flatten
  let finish := circleReparametrize γ ∘ Complex.im
  have hflat : LipschitzWith 1 flatten := LipschitzWith.of_dist_le_mul fun p q => by
    have hsub : flatten p - flatten q = (p.im - q.im) • Complex.I := by
      apply Complex.ext <;> simp [flatten, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hsub, norm_smul, Complex.norm_I, mul_one]
    exact Complex.abs_im_le_norm (p - q)
  have hstart : LocallyLipschitz start := by
    intro p
    obtain ⟨U, hU, L, hL⟩ := hk.2.2 (flatten p) (by simp [flatten, diskProto_log_one])
    refine ⟨L * 1, flatten ⁻¹' U, hflat.continuous.continuousAt.preimage_mem_nhds hU,
      hL.comp hflat.lipschitzOnWith ?_⟩
    intro q hq
    exact ⟨by simp [flatten, diskProto_log_one], hq⟩
  have hspeed : 0 ≤ Metric.translationLength deck / (2 * Real.pi) :=
    div_nonneg (Metric.translationLength_nonneg _) (by positivity)
  have hfinish : LocallyLipschitz finish := by
    apply LipschitzWith.locallyLipschitz (K := (Metric.translationLength deck / (2 * Real.pi)).toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [show dist (finish p) (finish q) = _ from hdist p.im q.im, Real.coe_toNNReal _ hspeed]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Complex.abs_im_le_norm (p - q)) hspeed
  let reTime : ℂ → ℝ := fun p => p.re / Real.log 2
  let time : ℂ → ℝ := fun p => max 0 (min (reTime p) 1)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htime₀ : LipschitzWith (Real.log 2)⁻¹.toNNReal reTime := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlog.le), Real.dist_eq, show reTime p - reTime q =
      (p.re - q.re) / Real.log 2 from (sub_div _ _ _).symm, abs_div, abs_of_pos hlog,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Complex.abs_re_le_norm (p - q))
      (inv_nonneg.mpr hlog.le)
  have htime : LipschitzWith (Real.log 2)⁻¹.toNNReal time := (htime₀.min_const 1).const_max 0
  have htrange (p : ℂ) : time p ∈ Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let V := fun p => catZeroGeodesic (start p) (finish p) (time p)
  refine ⟨V, base, γ, diskProto_locallyLipschitz_interpolation hstart hfinish htime htrange,
    ?_, ?_, hbase, hγ, ?_, hdist⟩
  · intro p hp
    have hzero : p.re = 0 := hp.trans diskProto_log_one
    have hflatp : flatten p = p := Complex.ext hzero.symm rfl
    simp [V, time, reTime, hzero, start, hflatp]
  · intro p
    have hstartShift : start (p + ⟨0, 2 * Real.pi⟩) = deck (start p) := by
      have heq : flatten (p + ⟨0, 2 * Real.pi⟩) = flatten p + ⟨0, 2 * Real.pi⟩ := by
        apply Complex.ext <;> simp [flatten]
      exact congrArg boundary heq |>.trans (hk.2.1 (flatten p) (by simp [flatten, diskProto_log_one]))
    have hfinishShift : finish (p + ⟨0, 2 * Real.pi⟩) = deck (finish p) := hshift p.im
    have htimeShift : time (p + ⟨0, 2 * Real.pi⟩) = time p := by simp [time, reTime]
    dsimp only [V]
    rw [hstartShift, hfinishShift, htimeShift]
    exact (Metric.catZeroGeodesic_isometryEquiv deck _ _ _).symm
  · intro p hp
    have hle : 1 ≤ reTime p := (le_div_iff₀ hlog).mpr (by simpa using hp)
    simp [V, time, min_eq_right hle, finish]

theorem diskProto_ambient_eq {Z : Type*} [MetricSpace Z] {R : ℝ} {deck : Z ≃ᵢ Z}
    (v : DiskSection R deck) {p : ℂ} (hp : p ∈ diskHalfCylinder R) :
    v.ambient p = v.toFun ⟨p, hp⟩ := by
  simp [DiskSection.ambient, hp]

theorem diskProto_localEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {U : Set ℂ} {f V : ℂ → Z} (hU : IsOpen U) (hV : LocallyLipschitz V) (heq : EqOn f V U) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f := by
  refine hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) hU fun p hp => ?_
  obtain ⟨L, W, hW, hLip⟩ := hV p
  obtain ⟨D, hDW, hD, hpD⟩ := mem_nhds_iff.mp hW
  refine ⟨U ∩ D, L, hU.inter hD, ⟨hp, hpD⟩, inter_subset_left, ?_⟩
  intro x hx y hy
  rw [heq hx.1, heq hy.1]
  exact hLip (hDW hx.2) (hDW hy.2)

theorem diskProto_finEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set ℂ} {f V : ℂ → Z} (hcomp : IsCompact (closure U))
    (hV : LocallyLipschitz V) (heq : EqOn f V U)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) : ksEnergy 𝓘(ℝ, ℂ) hf U < ⊤ := by
  obtain ⟨L, hLip⟩ := hV.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
  have hvol : riemannianVolume 𝓘(ℝ, ℂ) ℂ U < ⊤ :=
    (measure_mono subset_closure).trans_lt hcomp.measure_lt_top
  have hLf : LipschitzOnWith L f U := by
    intro x hx y hy
    rw [heq hx, heq hy]
    exact hLip (subset_closure hx) (subset_closure hy)
  refine (ksEnergy_le_of_lipschitzOnWith 𝓘(ℝ, ℂ) hf hLf).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) hvol
  · exact ENNReal.natCast_lt_top _
  · exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem diskProto_volume : riemannianVolume 𝓘(ℝ, ℂ) ℂ = volume := by
  let density := chartVolumeDensity (I := 𝓘(ℝ, ℂ)) (0 : ℂ) 0
  have hconstant (p : ℂ) : chartVolumeDensity (I := 𝓘(ℝ, ℂ)) (0 : ℂ) p = density := by
    unfold density
    simp only [chartVolumeDensity_def]
    congr 2
    ext i j
    simp [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
    rfl
  have hpos : 0 < density := chartVolumeDensity_pos (0 : ℂ) (by simp [TangentBundle.trivializationAt_baseSet])
  have hhaar := map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, ℂ))
    (0 : ℂ) (ContinuousLinearEquiv.refl ℝ ℂ) (by
      intro v w
      rw [TangentBundle.symmL_model_space]
      rfl)
  change Measure.map id (Module.finBasis ℝ ℂ).addHaar = density⁻¹.toNNReal • volume at hhaar
  rw [Measure.map_id] at hhaar
  ext S hS
  rw [← setLIntegral_one, setLIntegral_riemannianVolume_of_subset (α := (0 : ℂ)) (by simp) hS,
    extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_coe, image_id, mul_one, hconstant, hhaar, setLIntegral_const]
  change ENNReal.ofReal density * (↑density⁻¹.toNNReal * volume S) = volume S
  have hinv : ((density⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal density⁻¹ := rfl
  rw [← mul_assoc, hinv, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_mul]

theorem diskProto_rectVolume (lo hi : ℝ) :
    riemannianVolume 𝓘(ℝ, ℂ) ℂ (diskCylinderRect lo hi) =
      ENNReal.ofReal (hi - lo) * ENNReal.ofReal (2 * Real.pi) := by
  rw [diskProto_volume]
  change volume (Complex.measurableEquivRealProd ⁻¹' (Ioo lo hi ×ˢ Ioo 0 (2 * Real.pi))) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero]

theorem diskProto_density {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (p : ℂ) :
    ksEnergyDensity 𝓘(ℝ, ℂ) hf p =
      (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p (1 : ℂ) (1 : ℂ) +
        (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p Complex.I Complex.I := by
  let model : ℂ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
    { (tangentSpaceCastModel 𝓘(ℝ, ℂ) p).symm.toLinearEquiv with
      norm_map' := fun x => by rw [norm_tangentSpace_vectorSpace]; rfl }
  let frame := Complex.orthonormalBasisOneI.map model
  let form := (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p
  calc
    ksEnergyDensity 𝓘(ℝ, ℂ) hf p = ∑ index, form (frame index) (frame index) :=
      TauCeti.bilinFormTrace_eq_sum form frame
    _ = form (model 1) (model 1) + form (model Complex.I) (model Complex.I) := by
      rw [Fin.sum_univ_two]
      simp only [frame, OrthonormalBasis.map_apply, Complex.coe_orthonormalBasisOneI,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    _ = _ := rfl

theorem diskProto_constField (U : Set ℂ) (direction : ℂ) :
    IsLocallyLipschitzKSVectorField 𝓘(ℝ, ℂ) U (fun _ => direction) := by
  intro p
  dsimp only
  intro q _
  refine ⟨univ, Filter.univ_mem, 0, ?_⟩
  have hfield : ksVectorFieldInChart 𝓘(ℝ, ℂ) p (fun _ => direction) = fun _ => direction := by
    funext x
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x direction = direction
    rw [mfderiv_id]
    rfl
  rw [hfield]
  exact (LipschitzWith.const direction : LipschitzWith 0 (fun _ : ℂ => direction)).lipschitzOnWith

theorem diskProto_directionalLimit {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (direction : ℂ) {S : Set ℂ} (hS : IsCompact S) (hSU : S ⊆ U) :
    Tendsto (fun t : ℝ => ∫⁻ p in S,
      ENNReal.ofReal |dist (f (p + t • direction)) (f p) ^ 2 / t ^ 2 -
        (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction|
      ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ) (𝓝[>] 0) (𝓝 0) := by
  have h := (ksPullbackTensor 𝓘(ℝ, ℂ) hf).directional_limit 0 direction S hS
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
    interior_univ, preimage_univ, inter_univ] at h
  have hh := h hSU
  change Tendsto (fun t : ℝ => ∫⁻ p in S,
      ENNReal.ofReal |dist (f (p + t • direction)) (f p) ^ 2 / t ^ 2 -
        (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id p direction)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id p direction)| ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ)
    (𝓝[>] 0) (𝓝 0) at hh
  simp only [mfderiv_id] at hh
  exact hh

theorem diskProto_ae_compacts {W : Set ℂ} (hW : IsOpen W) (property : ℂ → Prop)
    (hlocal : ∀ S : Set ℂ, IsCompact S → S ⊆ W →
      ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict S, property p) :
    ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict W, property p := by
  let _ : LocallyCompactSpace W := hW.locallyCompactSpace
  obtain ⟨S, hS, hcover⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace W)
  rw [← hcover, ae_restrict_iUnion_iff]
  exact fun index => hlocal _ (hS index) (hcover ▸ subset_iUnion S index)

theorem diskProto_smallTranslation {W S : Set ℂ} (hW : IsOpen W) (hS : IsCompact S)
    (hSW : S ⊆ W) (direction : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, MapsTo (fun p => p + t • direction) S W := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply hS.eventually_forall_of_forall_eventually
  intro p hp
  have hcontinuous : Continuous (fun pair : ℝ × ℂ => pair.2 + pair.1 • direction) := by fun_prop
  exact hcontinuous.continuousAt.eventually_mem (hW.mem_nhds (by simpa using hSW hp))

theorem diskProto_diagMeasurable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U S : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (direction : ℂ) (hS : IsCompact S) (hSU : S ⊆ U) :
    AEMeasurable (fun p => (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction)
      ((riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict S) :=
  (ksPullbackTensor_integrableOn_compact 𝓘(ℝ, ℂ) hf _ _ (diskProto_constField U direction)
    (diskProto_constField U direction) hS hSU).aestronglyMeasurable.aemeasurable

theorem diskProto_diagUnique {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U W : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hW : IsOpen W) (hWU : W ⊆ U) (hcont : ContinuousOn f W)
    (direction : ℂ) (value : ℂ → ℝ)
    (hvalue : ∀ S : Set ℂ, IsCompact S → S ⊆ W →
      AEMeasurable value ((riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict S))
    (hlimit : ∀ S : Set ℂ, IsCompact S → S ⊆ W →
      Tendsto (fun t : ℝ => ∫⁻ p in S,
        ENNReal.ofReal |dist (f (p + t • direction)) (f p) ^ 2 / t ^ 2 - value p|
        ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ) (𝓝[>] 0) (𝓝 0)) :
    (fun p => (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction) =ᵐ[
      (riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict W] value := by
  apply diskProto_ae_compacts hW
  intro S hS hSW
  let μ := (riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict S
  let component := fun p => (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction
  let error := fun p => ENNReal.ofReal |component p - value p|
  have hm := diskProto_diagMeasurable hf direction hS (hSW.trans hWU)
  have hv := hvalue S hS hSW
  have he : AEMeasurable error μ := (hm.sub hv).abs.ennreal_ofReal
  have hezero : ∫⁻ p, error p ∂μ = 0 := by
    have hsum := (diskProto_directionalLimit hf direction hS (hSW.trans hWU)).add (hlimit S hS hSW)
    rw [zero_add] at hsum
    refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hsum ?_)
    filter_upwards [diskProto_smallTranslation hW hS hSW direction] with t ht
    let slope : ℂ → ℝ := fun p => dist (f (p + t • direction)) (f p) ^ 2 / t ^ 2
    have hshift : ContinuousOn (fun p => f (p + t • direction)) S :=
      hcont.comp (by fun_prop) ht
    have hslope : ContinuousOn slope S :=
      ((continuous_dist.comp_continuousOn (hshift.prodMk (hcont.mono hSW))).pow 2).div_const _
    have hleft : AEMeasurable (fun p => ENNReal.ofReal |slope p - component p|) μ :=
      ((hslope.aemeasurable hS.measurableSet).sub hm).abs.ennreal_ofReal
    change (∫⁻ p, error p ∂μ) ≤ (∫⁻ p, ENNReal.ofReal |slope p - component p| ∂μ) +
      ∫⁻ p, ENNReal.ofReal |slope p - value p| ∂μ
    rw [← lintegral_add_left' hleft]
    apply lintegral_mono
    intro p
    change ENNReal.ofReal |component p - value p| ≤
      ENNReal.ofReal |slope p - component p| + ENNReal.ofReal |slope p - value p|
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [abs_sub_comm (component p) (slope p)] using
      abs_sub_le (component p) (slope p) (value p)
  filter_upwards [(lintegral_eq_zero_iff' he).mp hezero] with p hp
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (abs_nonneg _)))

theorem diskProto_energy_congr {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U W B : Set ℂ} {f g : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) W g) (hW : IsOpen W) (hWU : W ⊆ U)
    (hfcont : ContinuousOn f W) (heq : EqOn f g W) (hBW : B ⊆ W) :
    ksEnergy 𝓘(ℝ, ℂ) hf B = ksEnergy 𝓘(ℝ, ℂ) hg B := by
  have hdiag (direction : ℂ) := diskProto_diagUnique hf hW hWU hfcont direction
    (fun p => (ksPullbackTensor 𝓘(ℝ, ℂ) hg).form p direction direction)
    (fun _ hS hSW => diskProto_diagMeasurable hg direction hS hSW) (by
      intro S hS hSW
      refine (diskProto_directionalLimit hg direction hS hSW).congr' ?_
      filter_upwards [diskProto_smallTranslation hW hS hSW direction] with t ht
      apply setLIntegral_congr_fun hS.measurableSet
      intro p hp
      have htp : p + t • direction ∈ W := ht hp
      dsimp only
      rw [heq htp, heq (hSW hp)])
  unfold ksEnergy
  apply lintegral_congr_ae
  apply Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono hBW le_rfl))
  filter_upwards [hdiag 1, hdiag Complex.I] with p hre him
  simp only [diskProto_density, hre, him]

theorem diskProto_deepDensity {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f)
    {curve : ℝ → Z} {speed : ℝ}
    (hdeep : ∀ p : ℂ, Real.log 2 < p.re → f p = curve p.im)
    (hcont : ContinuousOn f (diskHalfCylinder 1))
    (hdist : ∀ s t, dist (curve s) (curve t) = speed * |s - t|) :
    ksEnergyDensity 𝓘(ℝ, ℂ) hf =ᵐ[(riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict
      {p : ℂ | Real.log 2 < p.re}] fun _ => speed ^ 2 := by
  let deep : Set ℂ := {p | Real.log 2 < p.re}
  have hsub : deep ⊆ diskHalfCylinder 1 := by
    intro p hp
    change diskLogRadius 1 < p.re
    rw [diskProto_log_one]
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hp
  have hdiag (direction : ℂ) (hd : 0 ≤ direction.re) :=
    diskProto_diagUnique hf (W := deep) (isOpen_lt continuous_const Complex.continuous_re)
      hsub (hcont.mono hsub) direction (fun _ => (speed * |direction.im|) ^ 2)
      (fun _ _ _ => aemeasurable_const) (by
        intro S hS hSdeep
        refine tendsto_const_nhds.congr' ?_
        have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
        filter_upwards [ht] with t ht
        rw [← lintegral_zero]
        apply setLIntegral_congr_fun hS.measurableSet
        intro p hp
        have hreal : (p + t • direction).re = p.re + t * direction.re := by
          simp [Complex.real_smul, Complex.mul_re]
        have himag : (p + t • direction).im = p.im + t * direction.im := by
          simp [Complex.real_smul, Complex.mul_im]
        have hpdeep : Real.log 2 < p.re := hSdeep hp
        have hshift : Real.log 2 < (p + t • direction).re := by
          rw [hreal]; exact hpdeep.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le hd))
        have hquot : dist (f (p + t • direction)) (f p) ^ 2 / t ^ 2 =
            (speed * |direction.im|) ^ 2 := by
          rw [hdeep _ hshift, hdeep _ hpdeep, hdist, himag, add_sub_cancel_left, abs_mul,
            abs_of_pos ht]
          field_simp [ht.ne']
        dsimp only
        rw [hquot, sub_self, abs_zero, ENNReal.ofReal_zero])
  filter_upwards [hdiag 1 (by simp), hdiag Complex.I (by simp)] with p hre him
  simp [diskProto_density, hre, him]

theorem diskProto_energy_restrict {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U W : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hW : IsOpen W) (hWU : W ⊆ U) :
    ksEnergy 𝓘(ℝ, ℂ) (hf.restrict 𝓘(ℝ, ℂ) hW hWU) W = ksEnergy 𝓘(ℝ, ℂ) hf W := by
  unfold ksEnergy
  apply lintegral_congr_ae
  filter_upwards [ksEnergyDensity_restrict 𝓘(ℝ, ℂ) hf hW hWU] with p hp
  rw [hp]

/-- The punctured-disk prototype with the prescribed outer boundary values.
The lift uses the positive meridian isometry `I`, so `circleEnergy I` is `E_ρ`.
At logarithmic times at least `log 2` the prototype is radially constant. -/
theorem exists_diskSection_prototype {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (k : DiskSection 1 I) (K : ℂ → Z) (hk : k.IsLocallyLipschitzExtension K) :
    ∃ (v : DiskSection 1 I) (V : ℂ → Z)
      (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) v.ambient) (C : ℝ),
      v.IsLocallyLipschitzExtension V ∧
      EqOn V K {p : ℂ | p.re = diskLogRadius 1} ∧
      (∀ p q : diskHalfCylinder 1, Real.log 2 ≤ p.val.re → Real.log 2 ≤ q.val.re →
        p.val.im = q.val.im → v.toFun p = v.toFun q) ∧
      (∃ (P : Z) (γ : ℝ → Z), P ∈ Metric.minSet I ∧
        IsGeodesicSegment γ P (I P) ∧
        ∀ p : diskHalfCylinder 1, Real.log 2 ≤ p.val.re →
          p.val.im ∈ Icc 0 (2 * Real.pi) → v.toFun p = circleReparametrize γ p.val.im) ∧
      ∀ (r r₀ : ℝ) (hr : 0 < r) (hrr₀ : r < r₀) (hr₀ : r₀ ≤ 1),
        let hsub : diskAnnulusRect r r₀ ⊆ diskHalfCylinder 1 := by
          intro x hx
          have h₀ : 0 < r₀ := lt_trans hr hrr₀
          have hlog : diskLogRadius 1 ≤ diskLogRadius r₀ :=
            Real.log_le_log (by norm_num) (one_div_le_one_div_of_le h₀ hr₀)
          exact hlog.trans_lt (diskAnnulusRect_subset_halfCylinder r r₀ hx)
        let E := v.energy hv r r₀ hsub hsub
        ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ E ∧
          E ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C) := by
  obtain ⟨V, base, γ, hV, hboundary, hshift, hbase, hγ, hdeep, hdist⟩ := diskProto_makeLift hI hk
  let v : DiskSection 1 I := ⟨fun p => V p, fun p => hshift p.val⟩
  have hvEq : EqOn v.ambient V (diskHalfCylinder 1) := fun _ hp => diskProto_ambient_eq v hp
  have hopen : IsOpen (diskHalfCylinder 1) := isOpen_lt continuous_const Complex.continuous_re
  have hv := diskProto_localEnergy hopen hV hvEq
  have hcont : ContinuousOn v.ambient (diskHalfCylinder 1) :=
    hV.continuous.continuousOn.congr hvEq
  let deep : Set ℂ := {p | Real.log 2 < p.re}
  let speed := Metric.translationLength I / (2 * Real.pi)
  have hthreshold : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdeepEq : ∀ p : ℂ, Real.log 2 < p.re → v.ambient p = circleReparametrize γ p.im := by
    intro p hp
    have hp' : p ∈ diskHalfCylinder 1 := by
      change diskLogRadius 1 < p.re
      rw [diskProto_log_one]
      exact hthreshold.trans hp
    exact (hvEq hp').trans (hdeep p hp.le)
  have hdensity := diskProto_deepDensity hv hdeepEq hcont hdist
  let outer := diskCylinderRect 0 (Real.log 2 + 1)
  have houterSub : outer ⊆ diskHalfCylinder 1 := by
    intro p hp
    change diskLogRadius 1 < p.re
    rw [diskProto_log_one]
    exact hp.1.1
  have houterOpen : IsOpen outer := diskCylinderRect_isOpen _ _
  have houterFin : ksEnergy 𝓘(ℝ, ℂ) hv outer < ⊤ := by
    rw [← diskProto_energy_restrict hv houterOpen houterSub]
    exact diskProto_finEnergy (diskCylinderRect_isCompact_closure _ _) hV (hvEq.mono houterSub) _
  let C := (ksEnergy 𝓘(ℝ, ℂ) hv outer).toReal
  have hC : ENNReal.ofReal C = ksEnergy 𝓘(ℝ, ℂ) hv outer :=
    ENNReal.ofReal_toReal houterFin.ne
  refine ⟨v, V, hv, C, ⟨fun _ hp => (hvEq hp).symm, fun p _ => hshift p, ?_⟩,
    hboundary, ?_, ⟨base, γ, hbase, hγ, ?_⟩, ?_⟩
  · intro p _
    obtain ⟨L, U, hU, hL⟩ := hV p
    exact ⟨U, hU, L, hL.mono inter_subset_right⟩
  · intro p q hp hq heq
    change V p.val = V q.val
    rw [hdeep _ hp, hdeep _ hq, heq]
  · intro p hp _
    exact hdeep p.val hp
  intro r r₀ hr hrr₀ hr₀
  dsimp only
  let rect := diskAnnulusRect r r₀
  change ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) ≤ ksEnergy 𝓘(ℝ, ℂ) hv rect ∧
    ksEnergy 𝓘(ℝ, ℂ) hv rect ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C)
  have hr₀pos := hr.trans hrr₀
  have ha : diskLogRadius 1 ≤ diskLogRadius r₀ :=
    Real.log_le_log (by norm_num) (one_div_le_one_div_of_le hr₀pos hr₀)
  have hwidth : diskLogRadius r - diskLogRadius r₀ = Real.log (r₀ / r) := by
    simp only [diskLogRadius, one_div, Real.log_inv, Real.log_div hr₀pos.ne' hr.ne']
    ring
  have hwidth₀ : 0 ≤ Real.log (r₀ / r) :=
    Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hrr₀.le))
  have hcoeff₀ : 0 ≤ circleEnergy I * Real.log (r₀ / r) :=
    mul_nonneg (circleEnergy_nonneg_and_zero_iff I hI).1 hwidth₀
  have hcover : rect ⊆ (rect ∩ deep) ∪ outer := by
    intro p hp
    by_cases ht : Real.log 2 < p.re
    · exact Or.inl ⟨hp, ht⟩
    · exact Or.inr ⟨⟨(diskProto_log_one ▸ ha).trans_lt hp.1.1, by linarith⟩, hp.2⟩
  have hinner : ksEnergy 𝓘(ℝ, ℂ) hv (rect ∩ deep) ≤
      ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r)) := by
    unfold ksEnergy
    have hd := hdensity.filter_mono (ae_mono
      (Measure.restrict_mono (show rect ∩ deep ⊆ deep from inter_subset_right) le_rfl))
    have hd' : (fun p => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hv p)) =ᵐ[
        (riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict (rect ∩ deep)]
        fun _ => ENNReal.ofReal (speed ^ 2) := hd.fun_comp ENNReal.ofReal
    rw [lintegral_congr_ae hd', setLIntegral_const]
    calc
      _ ≤ ENNReal.ofReal (speed ^ 2) * riemannianVolume 𝓘(ℝ, ℂ) ℂ rect := by
        gcongr
        exact inter_subset_left
      _ = _ := by
        change _ * riemannianVolume 𝓘(ℝ, ℂ) ℂ (diskCylinderRect (diskLogRadius r₀) (diskLogRadius r)) = _
        rw [diskProto_rectVolume, hwidth, ← ENNReal.ofReal_mul hwidth₀,
          ← ENNReal.ofReal_mul (sq_nonneg speed)]
        congr 1
        unfold speed circleEnergy
        field_simp [show 2 * Real.pi ≠ 0 by positivity]
  have hupper : ksEnergy 𝓘(ℝ, ℂ) hv rect ≤ ENNReal.ofReal (circleEnergy I * Real.log (r₀ / r) + C) := by
    rw [ENNReal.ofReal_add hcoeff₀ ENNReal.toReal_nonneg, hC]
    exact (lintegral_mono_set hcover).trans
      ((lintegral_union_le _ _ _).trans (add_le_add hinner le_rfl))
  refine ⟨?_, hupper⟩
  let vr : DiskSection r₀ I := ⟨fun p => V p, fun p => hshift p.val⟩
  let lift := diskAnnulusLift r r₀
  have hliftOpen : IsOpen lift :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hliftSub : lift ⊆ diskHalfCylinder 1 := fun _ hp => ha.trans_lt hp.1
  have hvrEq : EqOn vr.ambient V lift := fun _ hp => diskProto_ambient_eq vr hp.1
  have hvr := diskProto_localEnergy hliftOpen hV hvrEq
  have hEnergy := diskProto_energy_congr hv hvr hliftOpen hliftSub (hcont.mono hliftSub)
    (fun p hp => (hvEq (hliftSub hp)).trans (hvrEq hp).symm) (diskAnnulusRect_subset_lift r r₀)
  have hfin : ksEnergy 𝓘(ℝ, ℂ) hvr rect < ⊤ := by
    rw [← hEnergy]
    exact hupper.trans_lt ENNReal.ofReal_lt_top
  rw [hEnergy]
  exact vr.circleEnergy_mul_log_le_energy hI hr hrr₀ hvr hfin