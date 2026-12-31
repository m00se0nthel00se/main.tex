-- lemma_prose_e81e27b157: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_e81e27b157_20b3c592) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open MeasureTheory Filter

open scoped ENNReal


lemma tcmAux_stieltjes_apply {h : ℝ → ℝ} (hh : Monotone h) (hc : Continuous h) (x : ℝ) :
    hh.stieltjesFunction x = h x := by
  rw [Monotone.stieltjesFunction_eq]
  exact rightLim_eq_of_tendsto ((hc.tendsto x).mono_left nhdsWithin_le_nhds)

lemma tcmAux_lintegral_ofReal_deriv_le {h : ℝ → ℝ} (hh : Monotone h) (hc : Continuous h) (a b : ℝ) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (hh.stieltjesFunction.measure.rnDeriv volume x).toReal
      ≤ ENNReal.ofReal (h b - h a) := by
  calc ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (hh.stieltjesFunction.measure.rnDeriv volume x).toReal
      ≤ ∫⁻ x in Set.Ioc a b, hh.stieltjesFunction.measure.rnDeriv volume x :=
        lintegral_mono fun x => ENNReal.ofReal_toReal_le
    _ = volume.withDensity (hh.stieltjesFunction.measure.rnDeriv volume) (Set.Ioc a b) :=
        (withDensity_apply _ measurableSet_Ioc).symm
    _ ≤ hh.stieltjesFunction.measure (Set.Ioc a b) := Measure.withDensity_rnDeriv_le _ _ _
    _ = ENNReal.ofReal (h b - h a) := by
        rw [StieltjesFunction.measure_Ioc, tcmAux_stieltjes_apply hh hc, tcmAux_stieltjes_apply hh hc]

lemma tcmAux_primitive_mono {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) (a : ℝ) :
    Monotone fun u => ∫ x in a..u, w x := fun s t hst => by
  simp only
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left hw.intervalIntegrable
    hw.intervalIntegrable]
  exact intervalIntegral.integral_nonneg hst fun x _ => hw0 x

lemma tcmAux_stieltjes_measure_primitive {w : ℝ → ℝ} (hw : Integrable w) (_hwm : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (a : ℝ)
    (hmono : Monotone fun u => ∫ x in a..u, w x) :
    hmono.stieltjesFunction.measure = volume.withDensity (fun x => ENNReal.ofReal (w x)) := by
  have hcont : Continuous fun u => ∫ x in a..u, w x :=
    intervalIntegral.continuous_primitive (fun _ _ => hw.intervalIntegrable) a
  refine Measure.ext_of_Ioc _ _ fun s t hst => ?_
  rw [StieltjesFunction.measure_Ioc, tcmAux_stieltjes_apply hmono hcont, tcmAux_stieltjes_apply hmono hcont,
    withDensity_apply _ measurableSet_Ioc,
    intervalIntegral.integral_interval_sub_left hw.intervalIntegrable hw.intervalIntegrable,
    intervalIntegral.integral_of_le hst.le,
    ofReal_integral_eq_lintegral_ofReal hw.integrableOn (Eventually.of_forall hw0)]

lemma tcmAux_nhdsWithin_Icc_diff_neBot {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    (nhdsWithin t (Set.Icc a b \ {t})).NeBot := by
  rcases ht.2.lt_or_eq with htb | htb
  · refine neBot_of_le (f := nhdsWithin t (Set.Ioi t)) (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsGT htb] with s hs
    exact ⟨⟨ht.1.trans hs.1.le, hs.2.le⟩, hs.1.ne'⟩
  · subst htb
    refine neBot_of_le (f := nhdsWithin t (Set.Iio t)) (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsLT hab] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, hs.2.ne⟩

lemma tcmAux_ofReal_abs_deriv_le_limsup {X : Type*} [MetricSpace X] (f : ℝ → X) {a b : ℝ} (hab : a < b)
    {ψ : ℝ → ℝ} (hψ : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |ψ s - ψ t| ≤ dist (f s) (f t))
    {t : ℝ} (ht : t ∈ Set.Icc a b) {d : ℝ} (hd : HasDerivAt ψ d t) :
    ENNReal.ofReal |d| ≤ limsup (fun s => edist (f s) (f t) / edist s t) (nhdsWithin t (Set.Icc a b \ {t})) := by
  have := tcmAux_nhdsWithin_Icc_diff_neBot hab ht
  have h1 : Tendsto (fun s => ENNReal.ofReal |slope ψ t s|) (nhdsWithin t (Set.Icc a b \ {t}))
      (nhds (ENNReal.ofReal |d|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp
      ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun s hs => hs.2)))
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 fun h => hs.2 h)
  rw [slope_def_field, abs_div, edist_dist, edist_dist, Real.dist_eq,
    ← ENNReal.ofReal_div_of_pos hst]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hψ s hs.1 t ht) (abs_nonneg _))

lemma tcmAux_ofReal_sq_div_le_lintegral_sq {v : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b) {D : ℝ} (hD : 0 ≤ D)
    (h : ENNReal.ofReal D ≤ ∫⁻ t in Set.Icc a b, v t) :
    ENNReal.ofReal (D ^ 2 / (b - a)) ≤ ∫⁻ t in Set.Icc a b, (v t) ^ 2 := by
  rcases hD.lt_or_eq with hD | hD
  swap
  · subst hD; simp
  set E := ∫⁻ t in Set.Icc a b, (v t) ^ 2 with hE
  rcases eq_or_ne E ⊤ with hEtop | hEtop
  · rw [hEtop]; exact le_top
  set c : ℝ := D / (b - a) with hc
  have hba : 0 < b - a := sub_pos.2 hab
  have hcpos : 0 < c := div_pos hD hba
  have hpt : ∀ t, ENNReal.ofReal (2 * c) * v t ≤ (v t) ^ 2 + ENNReal.ofReal (c ^ 2) := by
    intro t
    rcases eq_or_ne (v t) ⊤ with hv | hv
    · rw [hv, ENNReal.top_pow two_ne_zero]; exact le_top
    · rw [← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((v t).toReal - c)])
  have h1 : ENNReal.ofReal (2 * c) * ENNReal.ofReal D ≤ E + ENNReal.ofReal (c ^ 2 * (b - a)) := by
    calc ENNReal.ofReal (2 * c) * ENNReal.ofReal D
        ≤ ENNReal.ofReal (2 * c) * ∫⁻ t in Set.Icc a b, v t := by gcongr
      _ = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (2 * c) * v t :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t in Set.Icc a b, ((v t) ^ 2 + ENNReal.ofReal (c ^ 2)) := lintegral_mono hpt
      _ = E + ENNReal.ofReal (c ^ 2) * volume (Set.Icc a b) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ = E + ENNReal.ofReal (c ^ 2 * (b - a)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hEtop,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [← ENNReal.ofReal_toReal hEtop]
  apply ENNReal.ofReal_le_ofReal
  have h3 : c ^ 2 * (b - a) = D ^ 2 / (b - a) := by rw [hc]; field_simp
  have h2 : 2 * c * D = 2 * (D ^ 2 / (b - a)) := by rw [hc]; ring
  linarith


theorem tcmAux_ofReal_dist_le_lintegral {X : Type*} [MetricSpace X] (f : ℝ → X) {a b : ℝ} (hab : a < b)
    (m : ℝ → ℝ) (hm : IntegrableOn m (Set.Icc a b))
    (hf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t → dist (f s) (f t) ≤ ∫ u in Set.Icc s t, m u) :
    ENNReal.ofReal (dist (f a) (f b)) ≤
      ∫⁻ t in Set.Icc a b, limsup (fun s => edist (f s) (f t) / edist s t) (nhdsWithin t (Set.Icc a b \ {t})) := by
  -- measurable modification of `m`
  set m₁ : ℝ → ℝ := hm.1.mk m with hm₁
  have hm₁meas : Measurable m₁ := hm.1.stronglyMeasurable_mk.measurable
  have hm₁ae : m =ᵐ[volume.restrict (Set.Icc a b)] m₁ := hm.1.ae_eq_mk
  have hm₁int : IntegrableOn m₁ (Set.Icc a b) := hm.congr hm₁ae
  set w : ℝ → ℝ := (Set.Icc a b).indicator fun x => ‖m₁ x‖ with hw_def
  have hw0 : ∀ x, 0 ≤ w x := fun x => Set.indicator_nonneg (fun y _ => norm_nonneg _) x
  have hwm : Measurable w := hm₁meas.norm.indicator measurableSet_Icc
  have hwint : Integrable w :=
    IntegrableOn.integrable_indicator (hm₁int.norm) measurableSet_Icc
  -- the basic bound
  have hbound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      dist (f s) (f t) ≤ ∫ u in Set.Icc s t, w u := by
    intro s hs t ht hst
    refine (hf s hs t ht hst).trans ?_
    have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
    calc ∫ u in Set.Icc s t, m u = ∫ u in Set.Icc s t, m₁ u :=
          integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hm₁ae)
      _ ≤ ∫ u in Set.Icc s t, ‖m₁ u‖ := (le_abs_self _).trans (norm_integral_le_integral_norm _)
      _ = ∫ u in Set.Icc s t, w u := by
          rw [hw_def, setIntegral_indicator measurableSet_Icc, Set.inter_eq_left.2 hsub]
  -- the primitive
  set L : ℝ → ℝ := fun u => ∫ x in a..u, w x with hL_def
  have hLmono : Monotone L := tcmAux_primitive_mono hwint hw0 a
  have hLcont : Continuous L :=
    intervalIntegral.continuous_primitive (fun _ _ => hwint.intervalIntegrable) a
  have hLsub : ∀ s t, s ≤ t → L t - L s = ∫ u in Set.Icc s t, w u := by
    intro s t hst
    simp only [hL_def]
    rw [intervalIntegral.integral_interval_sub_left hwint.intervalIntegrable
      hwint.intervalIntegrable, intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]
  have hLleft : ∀ u, u ≤ a → L u = L a := by
    intro u hu
    simp only [hL_def, intervalIntegral.integral_same]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
    intro x hx
    exact Set.indicator_of_notMem (fun (h : x ∈ Set.Icc a b) => (not_le.2 hx.2) h.1) _
  have hLright : ∀ u, b ≤ u → L u = L b := by
    intro u hu
    simp only [hL_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals hwint.intervalIntegrable
      hwint.intervalIntegrable (b := b), intervalIntegral.integral_of_le hu,
      setIntegral_eq_zero_of_forall_eq_zero, add_zero]
    intro x hx
    exact Set.indicator_of_notMem (fun (h : x ∈ Set.Icc a b) => (not_le.2 hx.1) h.2) _
  -- the projection onto the interval
  set p : ℝ → ℝ := fun u => (Set.projIcc a b hab.le u : ℝ) with hp_def
  have hp_mem : ∀ u, p u ∈ Set.Icc a b := fun u => (Set.projIcc a b hab.le u).2
  have hp_mono : Monotone p := fun s t hst => Set.monotone_projIcc hab.le hst
  have hp_id : ∀ u ∈ Set.Icc a b, p u = u := fun u hu => by
    simp [hp_def, Set.projIcc_of_mem hab.le hu]
  have hLp : ∀ u, L (p u) = L u := by
    intro u
    rcases le_total u a with hua | hau
    · rw [hLleft u hua]; simp [hp_def, Set.projIcc_of_le_left hab.le hua]
    rcases le_total b u with hbu | hub
    · rw [hLright u hbu]; simp [hp_def, Set.projIcc_of_right_le hab.le hbu]
    · rw [hp_id u ⟨hau, hub⟩]
  -- the distance function
  set ψ : ℝ → ℝ := fun u => dist (f a) (f (p u)) with hψ_def
  have hψa : ψ a = 0 := by simp [hψ_def, hp_id a (Set.left_mem_Icc.2 hab.le)]
  have hψb : ψ b = dist (f a) (f b) := by simp [hψ_def, hp_id b (Set.right_mem_Icc.2 hab.le)]
  have hψL : ∀ s t, s ≤ t → |ψ t - ψ s| ≤ L t - L s := by
    intro s t hst
    calc |ψ t - ψ s| ≤ dist (f (p t)) (f (p s)) := by
          simp only [hψ_def]
          rw [dist_comm (f a) (f (p t)), dist_comm (f a) (f (p s))]
          exact abs_dist_sub_le _ _ _
      _ = dist (f (p s)) (f (p t)) := dist_comm _ _
      _ ≤ ∫ u in Set.Icc (p s) (p t), w u := hbound _ (hp_mem s) _ (hp_mem t) (hp_mono hst)
      _ = L (p t) - L (p s) := (hLsub _ _ (hp_mono hst)).symm
      _ = L t - L s := by rw [hLp, hLp]
  have hψ_dist : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |ψ s - ψ t| ≤ dist (f s) (f t) := by
    intro s hs t ht
    simp only [hψ_def]
    rw [hp_id s hs, hp_id t ht, dist_comm (f a) (f s), dist_comm (f a) (f t)]
    exact abs_dist_sub_le _ _ _
  have hψL' : ∀ s t, |ψ t - ψ s| ≤ |L t - L s| := by
    intro s t
    rcases le_total s t with hst | hts
    · exact (hψL s t hst).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (L t)]; exact (hψL t s hts).trans (le_abs_self _)
  have hψ_cont : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun v => dist_nonneg) (fun v => ?_)
      (tendsto_iff_dist_tendsto_zero.1 (hLcont.tendsto u))
    rw [Real.dist_eq, Real.dist_eq]; exact hψL' u v
  -- the two monotone functions
  set h : ℝ → ℝ := fun u => ψ u + L u with hh_def
  set k : ℝ → ℝ := fun u => L u - ψ u with hk_def
  have hh_mono : Monotone h := fun s t hst => by
    simp only [hh_def]; linarith [(abs_le.1 (hψL s t hst)).1]
  have hk_mono : Monotone k := fun s t hst => by
    simp only [hk_def]; linarith [(abs_le.1 (hψL s t hst)).2]
  have hh_cont : Continuous h := hψ_cont.add hLcont
  have hk_cont : Continuous k := hLcont.sub hψ_cont
  -- derivatives
  set h' : ℝ → ℝ := fun x => (hh_mono.stieltjesFunction.measure.rnDeriv volume x).toReal
    with hh'_def
  set k' : ℝ → ℝ := fun x => (hk_mono.stieltjesFunction.measure.rnDeriv volume x).toReal
    with hk'_def
  set L' : ℝ → ℝ := fun x => (hLmono.stieltjesFunction.measure.rnDeriv volume x).toReal
    with hL'_def
  have hh'_nn : ∀ x, 0 ≤ h' x := fun x => ENNReal.toReal_nonneg
  have hk'_nn : ∀ x, 0 ≤ k' x := fun x => ENNReal.toReal_nonneg
  have hh'_meas : Measurable fun x => ENNReal.ofReal (h' x) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal
  have hk'_meas : Measurable fun x => ENNReal.ofReal (k' x) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal
  have hL'_ae : L' =ᵐ[volume] w := by
    have := Measure.rnDeriv_withDensity volume (f := fun x => ENNReal.ofReal (w x))
      hwm.ennreal_ofReal
    rw [← tcmAux_stieltjes_measure_primitive hwint hwm hw0 a hLmono] at this
    filter_upwards [this] with x hx
    have hx' : hLmono.stieltjesFunction.measure.rnDeriv volume x = ENNReal.ofReal (w x) := hx
    simp only [hL'_def, hx', ENNReal.toReal_ofReal (hw0 x)]
  have hh_deriv : ∀ᵐ x, HasDerivAt h (h' x) x := hh_mono.ae_hasDerivAt
  have hk_deriv : ∀ᵐ x, HasDerivAt k (k' x) x := hk_mono.ae_hasDerivAt
  have hL_deriv : ∀ᵐ x, HasDerivAt L (L' x) x := hLmono.ae_hasDerivAt
  have hh_int : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (h' x) ≤ ENNReal.ofReal (h b - h a) :=
    tcmAux_lintegral_ofReal_deriv_le hh_mono hh_cont a b
  have hk_int : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (k' x) ≤ ENNReal.ofReal (k b - k a) :=
    tcmAux_lintegral_ofReal_deriv_le hk_mono hk_cont a b
  have hL_int : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (L' x) = ENNReal.ofReal (L b - L a) := by
    rw [hLsub a b hab.le, integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hwint.integrableOn (Eventually.of_forall hw0)]
    exact lintegral_congr_ae (ae_restrict_of_ae (hL'_ae.mono fun x hx => by beta_reduce; rw [hx]))
  have hsum : ∀ᵐ x, h' x + k' x = 2 * L' x := by
    filter_upwards [hh_deriv, hk_deriv, hL_deriv] with x hx hkx hLx
    have h1 : HasDerivAt (fun u => h u + k u) (h' x + k' x) x := hx.add hkx
    have h2 : HasDerivAt (fun u => h u + k u) (2 * L' x) x := by
      have : (fun u => h u + k u) = fun u => 2 * L u := by
        funext u; simp only [hh_def, hk_def]; ring
      rw [this]; exact hLx.const_mul 2
    exact h1.unique h2
  have hΔ : h b - h a + (k b - k a) = 2 * (L b - L a) := by simp only [hh_def, hk_def]; ring
  have hhk_nn : 0 ≤ h b - h a := sub_nonneg.2 (hh_mono hab.le)
  have hkk_nn : 0 ≤ k b - k a := sub_nonneg.2 (hk_mono hab.le)
  have htot : (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (h' x)) + ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (k' x)
      = ENNReal.ofReal (h b - h a) + ENNReal.ofReal (k b - k a) := by
    rw [← lintegral_add_left hh'_meas, ← ENNReal.ofReal_add hhk_nn hkk_nn, hΔ,
      ENNReal.ofReal_mul zero_le_two, ← hL_int, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_ae (hsum.mono fun x hx => ?_))
    beta_reduce
    rw [← ENNReal.ofReal_add (hh'_nn x) (hk'_nn x), hx, ENNReal.ofReal_mul zero_le_two]
  have hh_eq : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (h' x) = ENNReal.ofReal (h b - h a) := by
    refine le_antisymm hh_int ?_
    have : ENNReal.ofReal (h b - h a) + ENNReal.ofReal (k b - k a) ≤
        (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (h' x)) + ENNReal.ofReal (k b - k a) :=
      calc ENNReal.ofReal (h b - h a) + ENNReal.ofReal (k b - k a)
          = (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (h' x)) + ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (k' x) :=
            htot.symm
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
  -- pointwise bound through the metric derivative
  have hv : ∀ᵐ x, x ∈ Set.Icc a b → ENNReal.ofReal (h' x) ≤ ENNReal.ofReal (k' x) +
      2 * limsup (fun s => edist (f s) (f x) / edist s x) (nhdsWithin x (Set.Icc a b \ {x})) := by
    filter_upwards [hh_deriv, hL_deriv, hsum] with x hx hLx hs hxI
    have hψd : HasDerivAt ψ (h' x - L' x) x := by
      have : ψ = fun u => h u - L u := by funext u; simp only [hh_def]; ring
      rw [this]; exact hx.sub hLx
    have hlim := tcmAux_ofReal_abs_deriv_le_limsup f hab hψ_dist hxI hψd
    calc ENNReal.ofReal (h' x) = ENNReal.ofReal (k' x + 2 * (h' x - L' x)) := by
          congr 1; linarith
      _ ≤ ENNReal.ofReal (k' x + 2 * |h' x - L' x|) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (h' x - L' x)])
      _ = ENNReal.ofReal (k' x) + 2 * ENNReal.ofReal |h' x - L' x| := by
          rw [ENNReal.ofReal_add (hk'_nn x) (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hmain : ENNReal.ofReal (h b - h a) ≤ ENNReal.ofReal (k b - k a) +
      2 * ∫⁻ x in Set.Icc a b, limsup (fun s => edist (f s) (f x) / edist s x) (nhdsWithin x (Set.Icc a b \ {x})) := by
    calc ENNReal.ofReal (h b - h a) = ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (h' x) := hh_eq.symm
      _ ≤ ∫⁻ x in Set.Ioc a b, (ENNReal.ofReal (k' x) +
            2 * limsup (fun s => edist (f s) (f x) / edist s x) (nhdsWithin x (Set.Icc a b \ {x}))) := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hv] with x hx hxI using hx (Set.Ioc_subset_Icc_self hxI)
      _ = (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (k' x)) + 2 * ∫⁻ x in Set.Ioc a b,
            limsup (fun s => edist (f s) (f x) / edist s x) (nhdsWithin x (Set.Icc a b \ {x})) := by
          rw [lintegral_add_left hk'_meas, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
      _ ≤ _ := add_le_add hk_int
          (mul_le_mul_of_nonneg_left (lintegral_mono_set Set.Ioc_subset_Icc_self) zero_le)
  have hhb : h b - h a = (k b - k a) + 2 * dist (f a) (f b) := by
    simp only [hh_def, hk_def]; rw [hψa, hψb]; ring
  rw [hhb, ENNReal.ofReal_add hkk_nn (by positivity),
    ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] at hmain
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤)).1 hmain


/-- An absolutely continuous section, in a flat trivialization over the cut circle.
The integrable control is the metric-space formulation of absolute continuity. -/
def IsACTwistedCircleMap {X : Type*} [MetricSpace X] (g : X ≃ᵢ X)
    (f : ℝ → X) : Prop :=
  f (2 * Real.pi) = g (f 0) ∧
    ∃ m : ℝ → ℝ, IntegrableOn m (Set.Icc 0 (2 * Real.pi)) ∧
      ∀ s ∈ Set.Icc 0 (2 * Real.pi), ∀ t ∈ Set.Icc 0 (2 * Real.pi),
        s ≤ t → dist (f s) (f t) ≤ ∫ u in Set.Icc s t, m u

/-- The integral of the squared metric speed on the cut circle. For an absolutely
continuous curve the punctured difference quotient has a limit almost everywhere. -/
noncomputable def twistedCircleMapEnergy {X : Type*} [MetricSpace X] (f : ℝ → X) : ENNReal :=
  ∫⁻ t in Set.Icc 0 (2 * Real.pi),
    (Filter.limsup (fun s => edist (f s) (f t) / edist s t)
      (nhdsWithin t (Set.Icc 0 (2 * Real.pi) \ {t}))) ^ 2

/-- The constant-speed circle parametrization of a unit-interval geodesic. -/
noncomputable def circleReparametrize {X : Type*} (γ : ℝ → X) (θ : ℝ) : X :=
  γ (θ / (2 * Real.pi))

/-- Every absolutely continuous section has energy at least the circle energy. -/
theorem circleEnergy_le_twistedCircleMapEnergy {X : Type*} [MetricSpace X]
    (g : X ≃ᵢ X) {f : ℝ → X} (hf : IsACTwistedCircleMap g f) :
    ENNReal.ofReal (circleEnergy g) ≤ twistedCircleMapEnergy f := by
  obtain ⟨hf0, m, hm, hfm⟩ := hf
  have hπ : (0:ℝ) < 2 * Real.pi := by positivity
  have hD := tcmAux_ofReal_dist_le_lintegral f hπ m hm hfm
  have hτ : Metric.translationLength g ≤ dist (f 0) (f (2 * Real.pi)) := by
    rw [hf0]; exact Metric.translationLength_le_dist g (f 0)
  have hτ0 := Metric.translationLength_nonneg g
  unfold twistedCircleMapEnergy
  calc ENNReal.ofReal (circleEnergy g)
      ≤ ENNReal.ofReal (dist (f 0) (f (2 * Real.pi)) ^ 2 / (2 * Real.pi - 0)) := by
        apply ENNReal.ofReal_le_ofReal
        show Metric.translationLength g ^ 2 / (2 * Real.pi) ≤ _
        rw [sub_zero]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ0 hτ 2) hπ.le
    _ ≤ _ := tcmAux_ofReal_sq_div_le_lintegral_sq hπ dist_nonneg hD

/-- The lower bound is attained by the constant-speed segment joining a point
of the minset to its image under the holonomy. -/
theorem circleEnergy_attained_by_geodesic {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] (g : X ≃ᵢ X)
    (hg : Metric.IsSemisimple g) :
    ∃ (P : X) (γ : ℝ → X), P ∈ Metric.minSet g ∧
      TauCeti.IsGeodesicSegment γ P (g P) ∧
      IsACTwistedCircleMap g (circleReparametrize γ) ∧
      twistedCircleMapEnergy (circleReparametrize γ) = ENNReal.ofReal (circleEnergy g) := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment P (g P)
  have hπ : (0:ℝ) < 2 * Real.pi := by positivity
  have hdτ : dist P (g P) = Metric.translationLength g := hP
  have hmem : ∀ s ∈ Set.Icc (0:ℝ) (2 * Real.pi), s / (2 * Real.pi) ∈ Set.Icc (0:ℝ) 1 :=
    fun s hs => ⟨div_nonneg hs.1 hπ.le, (div_le_one hπ).2 hs.2⟩
  refine ⟨P, γ, hP, hγ, ⟨?_, fun _ => dist P (g P) / (2 * Real.pi), ?_, ?_⟩, ?_⟩
  · simp only [circleReparametrize]
    rw [div_self hπ.ne', zero_div, hγ.target, hγ.source]
  · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · intro s hs t ht hst
    simp only [circleReparametrize]
    rw [hγ.dist_eq _ (hmem s hs) _ (hmem t ht), MeasureTheory.setIntegral_const,
      Real.volume_real_Icc, smul_eq_mul, max_eq_left (sub_nonneg.2 hst), ← sub_div, abs_div,
      abs_of_pos hπ, abs_of_nonpos (sub_nonpos.2 hst)]
    apply le_of_eq
    ring
  · unfold twistedCircleMapEnergy
    have hpt : ∀ t ∈ Set.Icc (0:ℝ) (2 * Real.pi),
        Filter.limsup (fun s => edist (circleReparametrize γ s) (circleReparametrize γ t) / edist s t)
          (nhdsWithin t (Set.Icc 0 (2 * Real.pi) \ {t})) =
        ENNReal.ofReal (dist P (g P) / (2 * Real.pi)) := by
      intro t ht
      have := tcmAux_nhdsWithin_Icc_diff_neBot hπ ht
      rw [← Filter.limsup_const (f := nhdsWithin t (Set.Icc 0 (2 * Real.pi) \ {t}))
        (ENNReal.ofReal (dist P (g P) / (2 * Real.pi)))]
      apply Filter.limsup_congr
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 fun h => hs.2 h)
      simp only [circleReparametrize]
      rw [edist_dist, edist_dist, hγ.dist_eq _ (hmem s hs.1) _ (hmem t ht), Real.dist_eq,
        ← ENNReal.ofReal_div_of_pos hst, ← sub_div, abs_div, abs_of_pos hπ]
      congr 1
      field_simp
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hpt t ht]),
      MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), hdτ]
    congr 1
    show _ = Metric.translationLength g ^ 2 / (2 * Real.pi)
    field_simp