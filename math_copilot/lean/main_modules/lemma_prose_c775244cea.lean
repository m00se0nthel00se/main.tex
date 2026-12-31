-- lemma_prose_c775244cea: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_c775244cea_1949ca86) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal

attribute [local instance] IsometryEquiv.instMulAction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X G Z : Type*} [TopologicalSpace X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {ρ : G →* (Z ≃ᵢ Z)} {k : FlatBundleSection ρ X}

/-- A relatively compact coordinate disk on the smooth part of a divisor component,
with a unitary normal frame and a lift of the larger punctured disk product. -/
structure PrototypeTubeDiskPatch (T : C.NormalTubes B) (π : X → M) where
  component : Fin B.numComponents
  frameCenter : B.component component
  chart : OpenPartialHomeomorph (B.component component) ℂ
  chart_mem : letI := T.componentCharts component
    chart ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ⊤ (B.component component)
  center : ℂ
  radius : ℝ
  outerRadius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < outerRadius
  chart_domain : Metric.ball center outerRadius ⊆ chart.target
  trivializing : letI := T.ambientCharts; letI := T.componentCharts component
    ∀ p ∈ Metric.ball center outerRadius,
    chart.symm p ∈ (T.tube component).base frameCenter ∧
    chart.symm p ∈ B.smoothComponent component
  liftPoint : NormalTubeCylinder → X
  lift_continuous : ContinuousOn liftPoint (normalTubeCylinderDomain (Metric.ball center outerRadius))
  lift_projection : letI := T.ambientCharts; letI := T.componentCharts component
    ∀ q ∈ normalTubeCylinderDomain (Metric.ball center outerRadius),
      C.inclusion (π (liftPoint q)) = (T.tube component).cylinderParametrization frameCenter chart q
  meridian : G
  lift_shift : ∀ p ∈ Metric.ball center outerRadius, ∀ t > 0, ∀ θ : ℝ,
    liftPoint (normalTubeCylinderPoint p t (θ + 2 * Real.pi)) =
      meridian • liftPoint (normalTubeCylinderPoint p t θ)

variable {T : C.NormalTubes B} {π : X → M}

/-- The coordinate disk of integration. -/
def PrototypeTubeDiskPatch.disk (P : PrototypeTubeDiskPatch (G := G) T π) : Set ℂ :=
  Metric.ball P.center P.radius

/-- Pull back the prototype to the logarithmic cover of the disk product, with
monodromy given by the lifted positive meridian. -/
noncomputable def PrototypeTubeDiskPatch.cylinderSection
    (P : PrototypeTubeDiskPatch (G := G) T π) (V : PrototypeSectionData (π := π) T k) :
    NormalTubeCylinderSection P.disk Z where
  lift q := prototypeSection T k V (P.liftPoint q)
  monodromy := ρ P.meridian
  twist p hp t ht θ := by
    have hp' : p ∈ Metric.ball P.center P.outerRadius :=
      Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hp) P.radius_lt)
    rw [P.lift_shift p hp' t ht θ, prototypeSection_equivariant V]

-- Harmonic maps under target isometries and translations

/-- Translation of the plane as a diffeomorphism. -/
def pbnShift (c : ℂ) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ⊤ where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem pbnShift_apply (c w : ℂ) : pbnShift c w = w + c := rfl

theorem pbnShift_mfderiv (c w v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pbnShift c) w v = v := by
  have h : (⇑(pbnShift c) : ℂ → ℂ) = fun w => w + c := rfl
  rw [h, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- Energy is invariant under target isometries and translations of the domain. -/
theorem pbn_energy_transform {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]
    {U U' : Set ℂ} {f : ℂ → Y} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (i : Y ≃ᵢ Y) (c : ℂ)
    (hU' : U' = (fun w : ℂ => w + c) ⁻¹' U) :
    ∃ h : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U' (fun w => i (f (w + c))),
      ∀ B B' : Set ℂ, B' = (fun w : ℂ => w + c) ⁻¹' B → B ⊆ U →
        ksEnergy 𝓘(ℝ, ℂ) h B' = ksEnergy 𝓘(ℝ, ℂ) hf B := by
  subst hU'
  obtain ⟨hi, hie⟩ := ksPullbackTensor_comp_target_isometry 𝓘(ℝ, ℂ) hf i
  obtain ⟨hcomp, hce⟩ := ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) hi (pbnShift c)
  refine ⟨hcomp, ?_⟩
  rintro B B' rfl hBU
  have hmp : MeasurePreserving (fun w : ℂ => w + c) volume volume :=
    measurePreserving_add_right volume c
  have hemb : MeasurableEmbedding (fun w : ℂ => w + c) := measurableEmbedding_addRight c
  have hpre : (⇑(pbnShift c) ⁻¹' U) = (fun w : ℂ => w + c) ⁻¹' U := rfl
  rw [diskProto_volume] at hie hce
  have hie' : ∀ᵐ w ∂(volume : Measure ℂ).restrict ((fun w : ℂ => w + c) ⁻¹' U),
      (ksPullbackTensor 𝓘(ℝ, ℂ) hi).form (w + c) = (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form (w + c) :=
    (hmp.restrict_preimage_emb hemb U).quasiMeasurePreserving.ae hie
  unfold ksEnergy
  rw [diskProto_volume]
  have hsub : (fun w : ℂ => w + c) ⁻¹' B ⊆ (fun w : ℂ => w + c) ⁻¹' U := preimage_mono hBU
  have key : ∀ᵐ w ∂(volume : Measure ℂ).restrict ((fun w : ℂ => w + c) ⁻¹' B),
      ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hcomp w) =
        ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hf (w + c)) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hie'
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hce
    filter_upwards [h1, h2] with w hw1 hw2
    rw [diskProto_density, diskProto_density]
    have e1 := hw2 (1 : ℂ) (1 : ℂ)
    have e2 := hw2 Complex.I Complex.I
    rw [pbnShift_mfderiv] at e1 e2
    rw [pbnShift_apply, hw1] at e1 e2
    rw [e1, e2]
  exact (lintegral_congr_ae key).trans (hmp.setLIntegral_comp_preimage_emb hemb
    (fun w => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hf w)) B)

theorem pbn_harmonic_transform {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]
    {U U' : Set ℂ} {f : ℂ → Y} (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (i : Y ≃ᵢ Y) (c : ℂ)
    (hU' : U' = (fun w : ℂ => w + c) ⁻¹' U) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) U' (fun w => i (f (w + c))) := by
  obtain ⟨hc, hE, hmin⟩ := hf
  obtain ⟨h, hh⟩ := pbn_energy_transform hE i c hU'
  refine ⟨i.continuous.comp (hc.comp (continuous_id.add continuous_const)), h, fun x hx => ?_⟩
  have hx' : x + c ∈ U := by rw [hU'] at hx; exact hx
  obtain ⟨B, hBo, hxB, hBc, hBU, hB⟩ := hmin (x + c) hx'
  let τ : ℂ ≃ₜ ℂ := Homeomorph.addRight c
  have hτ : (⇑τ : ℂ → ℂ) = fun w => w + c := rfl
  have hcl : closure ((fun w : ℂ => w + c) ⁻¹' B) = (fun w : ℂ => w + c) ⁻¹' closure B := by
    rw [← hτ, τ.preimage_closure]
  refine ⟨(fun w : ℂ => w + c) ⁻¹' B, hBo.preimage (continuous_id.add continuous_const), hxB,
    ?_, ?_, ?_⟩
  · rw [hcl, ← hτ]; exact τ.isCompact_preimage.mpr hBc
  · rw [hcl, hU']; exact preimage_mono hBU
  · rintro w hw ⟨K, hK, hKB, hEq⟩
    obtain ⟨h', hh'⟩ := pbn_energy_transform (U' := U) hw i.symm (-c) (by
      rw [hU']; ext z; simp)
    have hBU0 : B ⊆ U := subset_closure.trans hBU
    rw [hh B _ rfl hBU0]
    have hle := hB _ h' ⟨(fun w : ℂ => w + -c) ⁻¹' K, ?_, ?_, ?_⟩
    · refine hle.trans (le_of_eq ?_)
      refine hh' _ _ ?_ ?_
      · ext z; simp
      · rw [hU']; exact preimage_mono hBU0
    · have : (fun w : ℂ => w + -c) = ⇑(Homeomorph.addRight (-c)) := rfl
      rw [this]; exact (Homeomorph.addRight (-c)).isCompact_preimage.mpr hK
    · intro z hz
      have := hKB hz
      simpa using this
    · intro z hz
      have hz' : z + -c ∈ Kᶜ := hz
      have := hEq hz'
      simp only at this ⊢
      rw [this]
      simp

-- The maximum principle for equivariant harmonic maps with sublogarithmic growth

/-- Sublogarithmic growth of a map of the half cylinder on one angular period. -/
def pbnSubLog {Y : Type*} [MetricSpace Y] (U : ℂ → Y) : Prop :=
  ∃ P : Y, ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ w : ℂ, t₀ ≤ w.re → w.im ∈ Ico 0 (2 * Real.pi) →
    dist (U w) P ≤ ε * w.re

theorem pbn_mem_half {w : ℂ} : w ∈ diskHalfCylinder 1 ↔ 0 < w.re := by
  simp only [diskHalfCylinder, mem_ofPred_eq, diskProto_log_one]

theorem pbn_half_eq : diskHalfCylinder 1 = {w : ℂ | 0 < w.re} := by
  ext w; exact pbn_mem_half

theorem pbn_half_open : IsOpen (diskHalfCylinder 1) := by
  rw [pbn_half_eq]; exact isOpen_lt continuous_const Complex.continuous_re

theorem pbnSubLog_of_section {Y : Type*} [MetricSpace Y] {g : Y ≃ᵢ Y} {u : DiskSection 1 g}
    {U : ℂ → Y} (hU : ∀ p : diskHalfCylinder 1, U p.1 = u.toFun p)
    (h : u.HasSublogarithmicGrowth) : pbnSubLog U := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun ε hε => ?_⟩
  have h1 := (Asymptotics.isLittleO_iff.mp hP) hε
  rw [Filter.eventually_inf_principal, Filter.eventually_comap] at h1
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp h1
  refine ⟨max t₀ 1, fun w hw hwi => ?_⟩
  have hw1 : 1 ≤ w.re := (le_max_right _ _).trans hw
  have hwm : w ∈ diskHalfCylinder 1 := pbn_mem_half.mpr (by linarith)
  have h2 := ht₀ w.re ((le_max_left _ _).trans hw) ⟨w, hwm⟩ rfl hwi
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)] at h2
  rw [hU ⟨w, hwm⟩]
  exact h2

/-- Shift of the angle by an integral number of turns. -/
theorem pbn_shift_int {Y : Type*} [MetricSpace Y] {g : Y ≃ᵢ Y} {U : ℂ → Y}
    (hU : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = g (U w)) (n : ℤ) (w : ℂ)
    (hw : 0 ≤ w.re) : U (w + ⟨0, 2 * Real.pi * n⟩) = (g ^ n) (U w) := by
  have h := ft_shift (fun θ : ℝ => U ⟨w.re, θ⟩) g (2 * Real.pi) (fun θ => by
    have := hU ⟨w.re, θ⟩ hw
    rw [← this]
    congr 1
    apply Complex.ext <;> simp) n w.im
  have e1 : (w + ⟨0, 2 * Real.pi * n⟩ : ℂ) = ⟨w.re, w.im + 2 * Real.pi * n⟩ := by
    apply Complex.ext <;> simp
  rw [e1]
  exact h

theorem pbn_exists_turn (θ : ℝ) : ∃ n : ℤ, θ + 2 * Real.pi * n ∈ Ico 0 (2 * Real.pi) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
  refine ⟨n, ?_⟩
  simpa [mul_comm] using hn

theorem pbn_maxPrinciple {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]
    {g : Y ≃ᵢ Y} {U V : ℂ → Y}
    (hU : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U)
    (hV : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) V)
    (hUg : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = g (U w))
    (hVg : ∀ w : ℂ, 0 ≤ w.re → V (w + ⟨0, 2 * Real.pi⟩) = g (V w))
    (hUs : pbnSubLog U) (hVs : pbnSubLog V) {D : ℝ}
    (hD : ∀ w : ℂ, w.re = 0 → dist (U w) (V w) ≤ D) {w : ℂ} (hw : 0 ≤ w.re) :
    dist (U w) (V w) ≤ D := by
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0 rfl)
  have hper : ∀ (n : ℤ) (z : ℂ), 0 ≤ z.re →
      dist (U (z + ⟨0, 2 * Real.pi * n⟩)) (V (z + ⟨0, 2 * Real.pi * n⟩)) = dist (U z) (V z) := by
    intro n z hz
    rw [pbn_shift_int hUg n z hz, pbn_shift_int hVg n z hz, (g ^ n).dist_eq]
  have hsub : SubharmonicOn (fun z => dist (U z) (V z)) (diskHalfCylinder 1) :=
    (IsKSHarmonicOn.subharmonic_dist_euclidean
      (Ω := (⟨diskHalfCylinder 1, pbn_half_open⟩ : TopologicalSpace.Opens ℂ)) hU hV).1
  have hcont : Continuous (fun z => dist (U z) (V z)) := hU.1.dist hV.1
  -- the comparison with a small multiple of the logarithmic height
  have main : ∀ ε : ℝ, 0 < ε → dist (U w) (V w) ≤ D + ε * w.re := by
    intro ε hε
    obtain ⟨P, hP⟩ := hUs
    obtain ⟨Q, hQ⟩ := hVs
    obtain ⟨a, ha⟩ := hP (ε / 4) (by positivity)
    obtain ⟨b, hb⟩ := hQ (ε / 4) (by positivity)
    let R : ℝ := max (max a b) (max (w.re + 1) (2 * dist P Q / ε + 1))
    have hRa : a ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hRb : b ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hRw : w.re + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hRd : 2 * dist P Q / ε + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hR0 : 0 < R := by linarith
    have hdPQ : dist P Q ≤ ε / 2 * R := by
      have h1 : 2 * dist P Q / ε ≤ R := by linarith
      rw [div_le_iff₀ hε] at h1
      linarith
    let gap : ℂ → ℝ := fun z => dist (U z) (V z) - ε * z.re
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => ε * z.re) (diskHalfCylinder 1) := by
      have h0 : ∀ z : ℂ, InnerProductSpace.HarmonicAt (fun z : ℂ => ε * z.re) z := by
        intro z
        have h1 : AnalyticAt ℂ (fun z : ℂ => (ε : ℂ) * z) z := by fun_prop
        have h2 := h1.harmonicAt_re
        refine (InnerProductSpace.harmonicAt_congr_nhds
          (Filter.Eventually.of_forall fun y => ?_)).mp h2
        simp
      exact fun z _ => h0 z
    have hgsub : SubharmonicOn gap (diskHalfCylinder 1) :=
      hsub.sub_harmonicOnNhd hharm pbn_half_open
    have hgcont : Continuous gap := hcont.sub (continuous_const.mul Complex.continuous_re)
    have hle := diskDirichlet_shiftedComparison (gap := gap) (left := 0) (right := R) (bound := D)
      hR0 (hgsub.mono fun z hz => pbn_mem_half.mpr hz.1) hgcont.continuousOn ?_ ?_ w
      ⟨hw, by linarith⟩
    · simp only [gap] at hle
      linarith
    · intro time ht θ
      have h := hper 1 ⟨time, θ⟩ ht.1
      have e1 : (⟨time, θ⟩ + ⟨0, 2 * Real.pi * ((1 : ℤ) : ℝ)⟩ : ℂ) = ⟨time, θ + 2 * Real.pi⟩ := by
        apply Complex.ext <;> simp
      rw [e1] at h
      simp only [gap]
      rw [h]
    · intro time ht θ
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · simp only [gap]
        have := hD ⟨0, θ⟩ rfl
        simpa using this
      · obtain ⟨n, hn⟩ := pbn_exists_turn θ
        have h := hper n ⟨R, θ⟩ hR0.le
        have e1 : (⟨R, θ⟩ + ⟨0, 2 * Real.pi * (n : ℝ)⟩ : ℂ) = ⟨R, θ + 2 * Real.pi * n⟩ := by
          apply Complex.ext <;> simp
        rw [e1] at h
        have h1 := ha ⟨R, θ + 2 * Real.pi * n⟩ hRa hn
        have h2 := hb ⟨R, θ + 2 * Real.pi * n⟩ hRb hn
        have h3 := dist_triangle4 (U ⟨R, θ + 2 * Real.pi * n⟩) P Q (V ⟨R, θ + 2 * Real.pi * n⟩)
        rw [dist_comm Q] at h3
        simp only [gap]
        rw [← h]
        simp only at h1 h2
        linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (w.re + 1) := by positivity
  refine (main _ hε').trans ?_
  have : ε / (w.re + 1) * w.re ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

-- Energy of flat maps, comparison with a flat reference, and convexity

theorem pbn_rect_half {a b : ℝ} (ha : 0 ≤ a) : diskCylinderRect a b ⊆ diskHalfCylinder 1 :=
  fun _ hw => pbn_mem_half.mpr (lt_of_le_of_lt ha hw.1.1)

theorem pbn_closure_rect_half {a b : ℝ} (ha : 0 < a) :
    closure (diskCylinderRect a b) ⊆ diskHalfCylinder 1 := by
  intro w hw
  have h := diskCylinderRect_closure_subset a b hw
  exact pbn_mem_half.mpr (lt_of_lt_of_le ha h.1.1)

theorem pbn_logTwo_lt_one : Real.log 2 < 1 := diskExhaustion_logTwo_lt

section KS
variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]

theorem pbn_flat_harmonic {curve : ℝ → Y} {σ : ℝ} (hσ : 0 ≤ σ)
    (hdist : ∀ s t : ℝ, dist (curve s) (curve t) = σ * |s - t|) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (fun w : ℂ => curve w.im) :=
  diskExhaustion_harmonicRestrict (diskExhaustion_geodesicHarmonic hσ hdist) pbn_half_open
    (subset_univ _)

theorem pbn_flat_energy {curve : ℝ → Y} {σ : ℝ}
    (hdist : ∀ s t : ℝ, dist (curve s) (curve t) = σ * |s - t|)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (fun w : ℂ => curve w.im))
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ksEnergy 𝓘(ℝ, ℂ) hf (diskCylinderRect a b) =
      ENNReal.ofReal (σ ^ 2 * (2 * Real.pi) * (b - a)) := by
  have hcurve : Continuous curve := by
    have h : LipschitzWith (Real.toNNReal |σ|) curve := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [hdist, Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    exact h.continuous
  have h1 := diskProto_deepDensity hf (curve := curve) (speed := σ) (fun p _ => rfl)
    (hcurve.comp Complex.continuous_im).continuousOn hdist
  have hsub : diskCylinderRect a b ⊆ {p : ℂ | Real.log 2 < p.re} := fun w hw =>
    lt_of_lt_of_le pbn_logTwo_lt_one (ha.trans hw.1.1.le)
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub h1
  unfold ksEnergy
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (σ ^ 2)) (by
    filter_upwards [h2] with w hw
    rw [hw]), setLIntegral_const, diskProto_rectVolume,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem pbn_finiteEnergy {f : ℂ → Y}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f) {a b : ℝ} (ha : 0 < a) :
    ∃ h : HasFiniteKSEnergy 𝓘(ℝ, ℂ) (diskCylinderRect a b) f,
      ksEnergy 𝓘(ℝ, ℂ) h.localEnergy (diskCylinderRect a b) =
        ksEnergy 𝓘(ℝ, ℂ) hf (diskCylinderRect a b) := by
  have hsub := pbn_rect_half (b := b) ha.le
  have hcl := pbn_closure_rect_half (b := b) ha
  have hopen := diskCylinderRect_isOpen a b
  have hcpt := diskCylinderRect_isCompact_closure a b
  have hE : ksEnergy 𝓘(ℝ, ℂ) (hf.restrict 𝓘(ℝ, ℂ) hopen hsub) (diskCylinderRect a b) =
      ksEnergy 𝓘(ℝ, ℂ) hf (diskCylinderRect a b) := diskProto_energy_restrict hf hopen hsub
  refine ⟨⟨hf.restrict 𝓘(ℝ, ℂ) hopen hsub, ?_, ?_⟩, hE⟩
  · rw [hE]
    exact ksEnergy_lt_top_of_locallyFinite 𝓘(ℝ, ℂ) hf hopen hcpt hcl
  · refine ⟨f 0, lt_of_le_of_lt ?_ ((hf.2.2 _ hcpt hcl).1 (f 0))⟩
    exact lintegral_mono_set subset_closure

/-- Convexity of the energy along geodesic interpolation with a constant parameter. -/
theorem pbn_energy_interpolate {f₀ f₁ F : ℂ → Y}
    (h₀ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f₀)
    (h₁ : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f₁)
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hFc : ContinuousOn F (diskHalfCylinder 1))
    {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a)
    (heq : ∀ w ∈ diskCylinderRect a b, F w = catZeroGeodesic (f₀ w) (f₁ w) s) {c : ℝ≥0∞}
    (hc₀ : ksEnergy 𝓘(ℝ, ℂ) h₀ (diskCylinderRect a b) ≤ c)
    (hc₁ : ksEnergy 𝓘(ℝ, ℂ) h₁ (diskCylinderRect a b) ≤ c) :
    ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect a b) ≤ c := by
  rcases le_or_gt b a with hab | hab
  · have : diskCylinderRect a b = ∅ := by
      ext w
      simp only [diskCylinderRect, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hw
      exact absurd (hw.1.trans hw.2) (not_lt.mpr hab)
    rw [this]
    simp [ksEnergy]
  obtain ⟨g₀, e₀⟩ := pbn_finiteEnergy h₀ (b := b) ha
  obtain ⟨g₁, e₁⟩ := pbn_finiteEnergy h₁ (b := b) ha
  obtain ⟨hi, A, -, hA⟩ := ksEnergy_geodesic_convexity 𝓘(ℝ, ℂ)
    (diskCylinderRect_isKSLipschitzDomain hab) (diskCylinderRect_isCompact_closure a b) g₀ g₁
    (γ := fun w => catZeroGeodesic (f₀ w) (f₁ w))
    (fun w _ => isGeodesicSegment_catZeroGeodesic (f₀ w) (f₁ w)) hs
  have hE : ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect a b) =
      ksEnergy 𝓘(ℝ, ℂ) hi.localEnergy (diskCylinderRect a b) :=
    diskExhaustion_energyLocal hF hi.localEnergy (diskCylinderRect_isOpen a b)
      (pbn_rect_half ha.le) subset_rfl subset_rfl (hFc.mono (pbn_rect_half ha.le))
      (fun w hw => heq w hw)
  rw [hE]
  refine (le_self_add.trans hA).trans ?_
  rw [e₀, e₁]
  calc ENNReal.ofReal (1 - s) * ksEnergy 𝓘(ℝ, ℂ) h₀ (diskCylinderRect a b) +
        ENNReal.ofReal s * ksEnergy 𝓘(ℝ, ℂ) h₁ (diskCylinderRect a b)
      ≤ ENNReal.ofReal (1 - s) * c + ENNReal.ofReal s * c := by gcongr
    _ = c := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hs.2]) hs.1]
      simp

/-- Upper bound for the energy of a harmonic map at bounded distance from a flat map. -/
theorem pbn_energy_upper {g : Y ≃ᵢ Y} {U : ℂ → Y}
    (hU : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U)
    (hUg : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = g (U w))
    {curve : ℝ → Y} {σ : ℝ} (hσ : 0 ≤ σ)
    (hdist : ∀ s t : ℝ, dist (curve s) (curve t) = σ * |s - t|)
    (hcg : ∀ θ : ℝ, curve (θ + 2 * Real.pi) = g (curve θ))
    {D : ℝ} (hD : ∀ w : ℂ, 0 ≤ w.re → dist (U w) (curve w.im) ≤ D) {a b : ℝ} (ha : 3 ≤ a)
    (hab : a < b) :
    ksEnergy 𝓘(ℝ, ℂ) (hU.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskCylinderRect a b) ≤
      ENNReal.ofReal (σ ^ 2 * (2 * Real.pi) * (b - a) +
        (4 * (σ ^ 2 * (2 * Real.pi)) + 8 * (4 * D ^ 2 * (8 * Real.pi)))) := by
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0 le_rfl)
  have hΓ := pbn_flat_harmonic hσ hdist
  have hU' : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} U := pbn_half_eq ▸ hU
  have hΓ' : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} (fun w : ℂ => curve w.im) :=
    pbn_half_eq ▸ hΓ
  -- cutoffs
  let up : ℝ → ℝ := fun t => diskExhaustion_clamp (t - (a - 3 / 2))
  let down : ℝ → ℝ := fun t => diskExhaustion_clamp ((b + 3 / 2) - t)
  have hupL : LipschitzWith 1 up := by
    have h : LipschitzWith 1 (fun t : ℝ => t - (a - 3 / 2)) :=
      LipschitzWith.of_dist_le_mul fun s t => by simp [Real.dist_eq]
    have h2 := diskExhaustion_clampLip.comp h
    rw [one_mul] at h2
    exact h2
  have hdownL : LipschitzWith 1 down := diskExhaustion_rampDownLip (b + 3 / 2)
  have hψL := diskExhaustion_lipschitzMul hupL hdownL (fun t => diskExhaustion_clampRange _)
    (fun t => diskExhaustion_clampRange _)
  have hψr : ∀ t, up t * down t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h1 := diskExhaustion_clampRange (t - (a - 3 / 2))
    have h2 := diskExhaustion_clampRange ((b + 3 / 2) - t)
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  let ψ := diskExhaustion_bounded (fun t => up t * down t) hψL.continuous hψr
  let mk : ℝ → ℝ := fun t => diskExhaustion_clamp (2 * (a - t)) + diskExhaustion_clamp (4 * (t - b))
  have hmkc : Continuous mk :=
    (diskExhaustion_clampLip.continuous.comp (by fun_prop)).add
      (diskExhaustion_clampLip.continuous.comp (by fun_prop))
  have hmkr : ∀ t, mk t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h1 := diskExhaustion_clampRange (2 * (a - t))
    have h2 := diskExhaustion_clampRange (4 * (t - b))
    refine ⟨add_nonneg h1.1 h2.1, ?_⟩
    rcases le_total t a with h | h
    · have : diskExhaustion_clamp (4 * (t - b)) = 0 := diskExhaustion_clampZero (by linarith)
      simp only [mk]; linarith [h1.2]
    · have : diskExhaustion_clamp (2 * (a - t)) = 0 := diskExhaustion_clampZero (by linarith)
      simp only [mk]; linarith [h2.2]
  let mask := diskExhaustion_bounded mk hmkc hmkr
  have hψe : ∀ t, ψ t = up t * down t := fun t => diskExhaustion_boundedEval _ _ _ t
  have hme : ∀ t, mask t = mk t := fun t => diskExhaustion_boundedEval _ _ _ t
  have hψ1 : ∀ t, a - 1 / 2 ≤ t → t ≤ b + 1 / 2 → ψ t = 1 := fun t h1 h2 => by
    rw [hψe]
    simp only [up, down]
    rw [diskExhaustion_clampOne (by linarith), diskExhaustion_clampOne (by linarith), one_mul]
  have hm1 : ∀ t, (t ≤ a - 1 / 2 ∨ b + 1 / 4 ≤ t) → mask t = 1 := fun t ht => by
    rw [hme]
    simp only [mk]
    rcases ht with ht | ht
    · rw [diskExhaustion_clampOne (by linarith), diskExhaustion_clampZero (by linarith), add_zero]
    · rw [diskExhaustion_clampZero (by linarith), diskExhaustion_clampOne (by linarith), zero_add]
  have hm0 : ∀ t, a ≤ t → t ≤ b → mask t = 0 := fun t h1 h2 => by
    rw [hme]
    simp only [mk]
    rw [diskExhaustion_clampZero (by linarith), diskExhaustion_clampZero (by linarith), add_zero]
  have hψr' : ∀ t, ψ t ∈ Icc (0 : ℝ) 1 := fun t => by rw [hψe]; exact hψr t
  have hmr' : ∀ t, mask t ∈ Icc (0 : ℝ) 1 := fun t => by rw [hme]; exact hmkr t
  have hψLip : LipschitzWith (1 + 1) ψ := by
    have : (ψ : ℝ → ℝ) = fun t => up t * down t := funext hψe
    rw [this]; exact hψL
  have hSupp : tsupport ψ ⊆ Ioo (a - 2) (b + 2) := by
    have h1 : tsupport ψ ⊆ Icc (a - 3 / 2) (b + 3 / 2) := by
      refine closure_minimal (fun t ht => ?_) isClosed_Icc
      by_contra hcon
      apply ht
      rw [hψe]
      simp only [up, down]
      rw [mem_Icc, not_and_or, not_le, not_le] at hcon
      rcases hcon with h | h
      · rw [diskExhaustion_clampZero (by linarith), zero_mul]
      · rw [diskExhaustion_clampZero (t := b + 3 / 2 - t) (by linarith), mul_zero]
    exact h1.trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let L : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.const ℝ 2
  have hdiff : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ t ∈ Ioo (a - 2) (b + 2),
      |ψ (t + step) - ψ t| ≤ step * L t * mask t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with step hstep t _
    have hL : L t = 2 := rfl
    by_cases h : t ≤ a - 1 / 2 ∨ b + 1 / 4 ≤ t
    · rw [hm1 t h, hL]
      have h1 := hψLip.dist_le_mul (t + step) t
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep.1] at h1
      have h2 : (((1 + 1 : NNReal)) : ℝ) = 2 := by push_cast; norm_num
      rw [h2] at h1
      linarith
    · push Not at h
      rw [hψ1 t (by linarith [h.1]) (by linarith [h.2]),
        hψ1 (t + step) (by linarith [h.1, hstep.1]) (by linarith [h.2, hstep.2]), sub_self,
        abs_zero]
      exact mul_nonneg (mul_nonneg hstep.1.le (by rw [hL]; norm_num)) (hmr' t).1
  have ha0 : 0 < a - 2 := by linarith
  have hcut := diskExhaustion_periodicCutoff (deck := g) Real.two_pi_pos ha0 hU'
    (hΓ'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) hΓ'.1 (fun p hp => hUg p hp.le) (fun p _ => by
      have := hcg p.im
      simpa using this) ψ mask L hψr' hmr' (fun t => by
        change (0 : ℝ) ≤ 2; norm_num) hSupp hψLip hdiff
  have hbox : diskExhaustion_box (a - 2) (b + 2) 0 (2 * Real.pi) =
      diskCylinderRect (a - 2) (b + 2) := rfl
  rw [hbox] at hcut
  simp only at hcut
  -- the weights as bounded functions on the plane
  have hαc : Continuous fun p : ℂ => ψ p.re ^ 2 - ψ p.re ^ 2 / 2 * mask p.re := by
    have h1 : Continuous fun p : ℂ => ψ p.re := ψ.continuous.comp Complex.continuous_re
    have h2 : Continuous fun p : ℂ => mask p.re := mask.continuous.comp Complex.continuous_re
    fun_prop
  have hβc : Continuous fun p : ℂ => ψ p.re ^ 2 := by
    have h1 : Continuous fun p : ℂ => ψ p.re := ψ.continuous.comp Complex.continuous_re
    fun_prop
  have hsq : ∀ t, ψ t ^ 2 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sq_nonneg _, pow_le_one₀ (hψr' t).1 (hψr' t).2⟩
  have hαr : ∀ p : ℂ, ψ p.re ^ 2 - ψ p.re ^ 2 / 2 * mask p.re ∈ Icc (0 : ℝ) 1 := fun p => by
    have h1 := hsq p.re
    have h2 := hmr' p.re
    have h3 : 0 ≤ ψ p.re ^ 2 / 2 * mask p.re := mul_nonneg (by linarith [h1.1]) h2.1
    have h4 : ψ p.re ^ 2 / 2 * mask p.re ≤ ψ p.re ^ 2 / 2 * 1 :=
      mul_le_mul_of_nonneg_left h2.2 (by linarith [h1.1])
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hβr : ∀ p : ℂ, ψ p.re ^ 2 ∈ Icc (0 : ℝ) 1 := fun p => hsq p.re
  have hWo := diskCylinderRect_isOpen (a - 2) (b + 2)
  have hWc := diskCylinderRect_isCompact_closure (a - 2) (b + 2)
  have hWs : diskCylinderRect (a - 2) (b + 2) ⊆ {p : ℂ | 0 < p.re} :=
    pbn_half_eq ▸ pbn_rect_half (b := b + 2) ha0.le
  have hWcl : closure (diskCylinderRect (a - 2) (b + 2)) ⊆ {p : ℂ | 0 < p.re} :=
    pbn_half_eq ▸ pbn_closure_rect_half (b := b + 2) ha0
  have hcost : 8 * (∫ p in diskCylinderRect (a - 2) (b + 2),
      L p.re ^ 2 * mask p.re * dist (U p) (curve p.im) ^ 2 ∂volume) ≤
        8 * (4 * D ^ 2 * (8 * Real.pi)) := by
    have hS : diskCylinderRect (a - 2) a ∪ diskCylinderRect b (b + 2) ⊆
        diskCylinderRect (a - 2) (b + 2) := by
      rintro w (hw | hw)
      · exact ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩
      · exact ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
    have hz : ∀ p ∈ diskCylinderRect (a - 2) (b + 2) \
        (diskCylinderRect (a - 2) a ∪ diskCylinderRect b (b + 2)),
        L p.re ^ 2 * mask p.re * dist (U p) (curve p.im) ^ 2 = 0 := by
      rintro p ⟨hp, hn⟩
      have h1 : a ≤ p.re := by
        by_contra h
        exact hn (Or.inl ⟨⟨hp.1.1, not_le.mp h⟩, hp.2⟩)
      have h2 : p.re ≤ b := by
        by_contra h
        exact hn (Or.inr ⟨⟨not_le.mp h, hp.1.2⟩, hp.2⟩)
      rw [hm0 _ h1 h2]; ring
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hWo.measurableSet hS hz]
    have hfin : volume (diskCylinderRect (a - 2) a ∪ diskCylinderRect b (b + 2)) < ⊤ :=
      lt_of_le_of_lt (measure_mono (hS.trans subset_closure)) hWc.measure_lt_top
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := diskCylinderRect (a - 2) a ∪ diskCylinderRect b (b + 2))
      (f := fun p : ℂ => L p.re ^ 2 * mask p.re * dist (U p) (curve p.im) ^ 2)
      (C := 4 * D ^ 2) hfin (fun p hp => by
        have h1 := hmr' p.re
        have h2 := hD p (hWs (hS hp)).le
        have h3 : dist (U p) (curve p.im) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
        have hL : L p.re = 2 := rfl
        rw [hL, Real.norm_of_nonneg (by have := h1.1; positivity)]
        have h4 : 0 ≤ dist (U p) (curve p.im) ^ 2 := by positivity
        nlinarith [mul_le_mul h1.2 h3 h4 zero_le_one])
    have hv : volume.real (diskCylinderRect (a - 2) a ∪ diskCylinderRect b (b + 2)) ≤
        8 * Real.pi := by
      refine (measureReal_union_le _ _).trans ?_
      rw [diskExhaustion_realRectVolume (by linarith), diskExhaustion_realRectVolume (by linarith)]
      linarith
    have h5 : ∫ p in diskCylinderRect (a - 2) a ∪ diskCylinderRect b (b + 2),
        L p.re ^ 2 * mask p.re * dist (U p) (curve p.im) ^ 2 ∂volume ≤ 4 * D ^ 2 * (8 * Real.pi) :=
      (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    linarith
  have hfinal := diskExhaustion_energyLe_of_weights (A := diskCylinderRect a b)
    (hU'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (hΓ'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) hWo hWs
    (diskCylinderRect_isOpen a b).measurableSet
    (fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩)
    (diskExhaustion_bounded _ hαc hαr) (diskExhaustion_bounded _ hβc hβr)
    (fun p _ => by rw [diskExhaustion_boundedEval]; exact (hαr p).1)
    (fun p hp => by
      rw [diskExhaustion_boundedEval, hψ1 _ (by linarith [hp.1.1]) (by linarith [hp.1.2]),
        hm0 _ hp.1.1.le hp.1.2.le]
      norm_num)
    (fun p _ => by rw [diskExhaustion_boundedEval]; exact (hβr p).2)
    (diskExhaustion_sampledIntegral (hU'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
      diskExhaustion_convexHalf hWo hWc hWcl).1
    (diskExhaustion_sampledIntegral (hΓ'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
      diskExhaustion_convexHalf hWo hWc hWcl).1
    (cost := 8 * (4 * D ^ 2 * (8 * Real.pi))) (by positivity) (by
      simp only [diskExhaustion_boundedEval]
      linarith)
  have e1 : ksEnergy 𝓘(ℝ, ℂ) (hU.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskCylinderRect a b) =
      ksEnergy 𝓘(ℝ, ℂ) (hU'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskCylinderRect a b) :=
    diskExhaustion_energyLocal _ _ pbn_half_open subset_rfl (pbn_half_eq ▸ subset_rfl)
      (pbn_rect_half (by linarith)) hU.1.continuousOn (fun _ _ => rfl)
  have e2 : ksEnergy 𝓘(ℝ, ℂ) (hΓ'.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
        (diskCylinderRect (a - 2) (b + 2)) =
      ksEnergy 𝓘(ℝ, ℂ) (hΓ.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
        (diskCylinderRect (a - 2) (b + 2)) :=
    diskExhaustion_energyLocal _ _ pbn_half_open (pbn_half_eq ▸ subset_rfl) subset_rfl
      (pbn_rect_half (by linarith)) hΓ.1.continuousOn (fun _ _ => rfl)
  rw [e1]
  refine hfinal.trans ?_
  rw [e2, pbn_flat_energy hdist _ (by linarith) (by linarith), ← ENNReal.ofReal_add
    (by
      have : 0 ≤ b + 2 - (a - 2) := by linarith
      positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end KS

-- Integrated excess of a slice, and directional bounds

theorem pbn_toENNReal_sub (x : ℝ≥0∞) {J : ℝ} (hJ : 0 ≤ J) :
    ((x : EReal) - (J : EReal)).toENNReal = x - ENNReal.ofReal J := by
  have h : (J : EReal) = ((ENNReal.ofReal J : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hJ]
  rw [h, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe,
    EReal.toENNReal_coe]

theorem pbn_circleEnergy_nonneg {Y : Type*} [MetricSpace Y] (g : Y ≃ᵢ Y) : 0 ≤ circleEnergy g := by
  unfold circleEnergy
  have := Real.pi_pos
  positivity

/-- The integrated positive part of the excess is controlled by the energy on long rectangles. -/
theorem pbn_slice_excess {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]
    {g : Y ≃ᵢ Y} (S : DiskSection 1 g)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) S.ambient)
    (hc : ContinuousOn S.ambient (diskHalfCylinder 1)) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hb : ∀ b : ℝ, a < b → ksEnergy 𝓘(ℝ, ℂ) hs (diskCylinderRect a b) ≤
      ENNReal.ofReal (circleEnergy g * (b - a) + C)) :
    (∫⁻ t in Ioi a, (normalTubeDiskEnergyExcess S t).toENNReal) ≤ ENNReal.ofReal C := by
  have hJ0 : 0 ≤ circleEnergy g := pbn_circleEnergy_nonneg g
  let K : ℝ → ℝ≥0∞ := fun t => ∫⁻ θ in Ioo 0 (2 * Real.pi),
    (diskDirichlet_diagonal hs Complex.I ⟨t, θ⟩ + diskDirichlet_diagonal hs 1 ⟨t, θ⟩)
  have hle : ∀ t, (normalTubeDiskEnergyExcess S t).toENNReal ≤
      K t - ENNReal.ofReal (circleEnergy g) := by
    intro t
    unfold normalTubeDiskEnergyExcess
    rw [dite_eq_left hs, pbn_toENNReal_sub _ hJ0]
    refine tsub_le_tsub_right ?_ _
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    refine lintegral_mono fun θ => ?_
    simp only [normalTubeSlicePerpEnergy, ksDirectionalEnergy, diskDirichlet_diagonal]
    rw [add_comm]
    exact ENNReal.ofReal_add_le
  have hJK : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      ENNReal.ofReal (circleEnergy g) ≤ K t := by
    filter_upwards [diskDirichlet_angularLines hs hc, ae_restrict_mem measurableSet_Ioi]
      with t ht htpos
    have h1 := ht 0 (2 * Real.pi) Real.two_pi_pos
    refine le_trans ?_ (h1.trans (lintegral_mono fun θ => le_self_add))
    rw [sub_zero]
    apply ENNReal.ofReal_le_ofReal
    have h2 := diskDirichlet_twistInterior S (p := ⟨t, 0⟩) htpos
    have h3 : (⟨t, 0⟩ + ⟨0, 2 * Real.pi⟩ : ℂ) = ⟨t, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp
    rw [h3] at h2
    rw [h2]
    unfold circleEnergy
    have h4 := ft_tl_le g (S.ambient ⟨t, 0⟩)
    have h5 := Metric.translationLength_nonneg g
    have h6 := Real.two_pi_pos
    gcongr
  have hKE : ∀ b, ∫⁻ t in Ioo a b, K t = ksEnergy 𝓘(ℝ, ℂ) hs (diskCylinderRect a b) := by
    intro b
    have m1 := diskDirichlet_diagonalMeasurable hs (right := b) ha Complex.I
    have m2 := diskDirichlet_diagonalMeasurable hs (right := b) ha 1
    rw [diskDirichlet_rectEnergy hs ha, ← lintegral_add_left' m1]
    exact (diskDirichlet_rectIntegral a b
      (fun p => diskDirichlet_diagonal hs Complex.I p + diskDirichlet_diagonal hs 1 p)
      (m1.add m2)).symm
  have hstep : ∀ b, a < b →
      ∫⁻ t in Ioo a b, (normalTubeDiskEnergyExcess S t).toENNReal ≤ ENNReal.ofReal C := by
    intro b hab
    have hJK' : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
        ENNReal.ofReal (circleEnergy g) ≤ K t :=
      ae_restrict_of_ae_restrict_of_subset (fun t ht => ha.trans ht.1) hJK
    have hconst : ∫⁻ _ in Ioo a b, ENNReal.ofReal (circleEnergy g) =
        ENNReal.ofReal (circleEnergy g * (b - a)) := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hJ0]
    calc ∫⁻ t in Ioo a b, (normalTubeDiskEnergyExcess S t).toENNReal
        ≤ ∫⁻ t in Ioo a b, (K t - ENNReal.ofReal (circleEnergy g)) := lintegral_mono fun t => hle t
      _ = (∫⁻ t in Ioo a b, K t) - ∫⁻ _ in Ioo a b, ENNReal.ofReal (circleEnergy g) :=
          lintegral_sub' aemeasurable_const (by rw [hconst]; exact ENNReal.ofReal_ne_top) hJK'
      _ ≤ ENNReal.ofReal (circleEnergy g * (b - a) + C) -
            ENNReal.ofReal (circleEnergy g * (b - a)) := by
          rw [hconst, hKE]
          exact tsub_le_tsub_right (hb b hab) _
      _ ≤ ENNReal.ofReal C := by
          rw [tsub_le_iff_right, ← ENNReal.ofReal_add hC (mul_nonneg hJ0 (by linarith))]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hun : Ioi a = ⋃ n : ℕ, Ioo a (a + n + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    refine ⟨fun h => ?_, fun ⟨n, h, _⟩ => h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
    exact ⟨n, h, by linarith⟩
  rw [hun, setLIntegral_iUnion_of_directed]
  · exact iSup_le fun n => hstep _ (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  · refine directed_of_isDirected_le fun m n hmn => Ioo_subset_Ioo_right ?_
    have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    linarith

/-- Constant fields on a model space are locally Lipschitz. -/
theorem pbn_constField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set F) (e : F) :
    IsLocallyLipschitzKSVectorField 𝓘(ℝ, F) U (fun _ => e) := by
  intro a
  simp only
  intro y _
  refine ⟨univ, Filter.univ_mem, 0, ?_⟩
  have h : ksVectorFieldInChart 𝓘(ℝ, F) a (fun _ => e) = fun _ => e := by
    funext z
    unfold ksVectorFieldInChart
    exact congrArg (fun L : F →L[ℝ] F => L e) (mfderiv_id (I := 𝓘(ℝ, F)) (x := z))
  rw [h]
  exact LipschitzWith.lipschitzOnWith (LipschitzWith.const e)

open Bundle in
/-- A pointwise bound for increments in a direction bounds the directional energy. -/
theorem pbn_directional_bound {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F => TangentSpace 𝓘(ℝ, F) x)]
    [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]
    {U : Set F} {f : F → Y} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, F) U f) (e : F) {L : ℝ}
    {W : Set F} (hW : IsOpen W) (hWU : W ⊆ U)
    (h : ∀ x ∈ W, ∃ N ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ N, ∀ t ∈ Ioo 0 δ,
      dist (f (y + t • e)) (f y) ≤ L * t) :
    ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, F) F).restrict W,
      ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, F) hf).form x) e ≤ L ^ 2 := by
  let μ := riemannianVolume 𝓘(ℝ, F) F
  rw [ae_restrict_iff' hW.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxW : x ∈ W := by
    by_contra hcon
    exact hx fun h => absurd h hcon
  obtain ⟨N, hN, δ, hδ, hNδ⟩ := h x hxW
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem hN (hW.mem_nhds hxW))
  have hK : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
  have hKU : Metric.closedBall x r ⊆ U := fun y hy => hWU (hball hy).2
  have hlim := (ksPullbackTensor 𝓘(ℝ, F) hf).directional_limit x e _ hK (by
    simpa [extChartAt_model_space_eq_id] using hKU)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id]
    at hlim
  have hid : ∀ y : F, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun x : F => x) y) e = e := fun y =>
    congrArg (fun L : F →L[ℝ] F => L e) (mfderiv_id (I := 𝓘(ℝ, F)) (x := y))
  have hzero : ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal
      (ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, F) hf).form y) e - L ^ 2) ∂μ = 0 := by
    refine le_antisymm ?_ zero_le
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    refine setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall
      fun y hy => ENNReal.ofReal_le_ofReal ?_)
    have h1 := hNδ y (hball hy).1 t ht
    have h2 : dist (f (y + t • e)) (f y) ^ 2 / t ^ 2 ≤ L ^ 2 := by
      rw [← div_pow]
      have h3 : dist (f (y + t • e)) (f y) / t ≤ L := by
        rw [div_le_iff₀ ht.1]; exact h1
      exact pow_le_pow_left₀ (div_nonneg dist_nonneg ht.1.le) h3 2
    have h4 : ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, F) hf).form y) e - L ^ 2 ≤
        -(dist (f (y + t • e)) (f y) ^ 2 / t ^ 2 -
          (ksPullbackTensor 𝓘(ℝ, F) hf).form y e e) := by
      unfold ksDirectionalEnergy
      linarith
    refine h4.trans ((neg_le_abs _).trans (le_of_eq ?_))
    erw [hid y]
  have hint := ksPullbackTensor_integrableOn_compact 𝓘(ℝ, F) hf (fun _ => e) (fun _ => e)
    (pbn_constField U e) (pbn_constField U e) hK hKU
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal
      (ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, F) hf).form y) e - L ^ 2))
      (μ.restrict (Metric.closedBall x r)) :=
    ((hint.aestronglyMeasurable.aemeasurable).sub_const (L ^ 2)).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff' hmeas).mp hzero
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_closedBall] at hae
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x hr), ?_⟩
  refine measure_mono_null ?_ (ae_iff.mp hae)
  rintro y ⟨hy, hyK⟩ hcon
  refine hy fun _ => ?_
  have := hcon hyK
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
  linarith

/-- Energy on a rectangle of a map with a uniform local Lipschitz constant. -/
theorem pbn_energy_lipschitz {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsCATZeroSpace Y]
    {F : ℂ → Y} (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F) {a b Λ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ w ∈ diskCylinderRect a b, ∃ N ∈ 𝓝 w, ∀ y ∈ N, ∀ z ∈ N,
      dist (F y) (F z) ≤ Λ * dist y z) :
    ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect a b) ≤
      ENNReal.ofReal (2 * Λ ^ 2 * (2 * Real.pi) * (b - a)) := by
  have key : ∀ e : ℂ, ‖e‖ = 1 → ∀ᵐ w ∂(riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict (diskCylinderRect a b),
      ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, ℂ) hF).form w) e ≤ Λ ^ 2 := by
    intro e he
    refine pbn_directional_bound hF e (diskCylinderRect_isOpen a b) (pbn_rect_half ha) ?_
    intro w hw
    obtain ⟨N, hN, hNL⟩ := h w hw
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨Metric.ball w (r / 2), Metric.ball_mem_nhds _ (by positivity), r / 2, by positivity,
      fun y hy t ht => ?_⟩
    have hd : dist (y + t • e) y = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg ht.1.le]
    have hy' : y ∈ N := hball (Metric.ball_subset_ball (by linarith) hy)
    have hz' : y + t • e ∈ N := hball (by
      rw [Metric.mem_ball] at hy ⊢
      have := dist_triangle (y + t • e) y w
      rw [hd] at this
      linarith [ht.2])
    have := hNL _ hz' _ hy'
    rwa [hd] at this
  unfold ksEnergy
  calc ∫⁻ x in diskCylinderRect a b, ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hF x)
        ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ
      ≤ ∫⁻ _ in diskCylinderRect a b, ENNReal.ofReal (2 * Λ ^ 2) ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ := by
        refine lintegral_mono_ae ?_
        filter_upwards [key 1 (by simp), key Complex.I (by simp)] with w h1 h2
        apply ENNReal.ofReal_le_ofReal
        rw [diskProto_density]
        exact (add_le_add h1 h2).trans (by linarith)
    _ = _ := by
        rw [setLIntegral_const, diskProto_rectVolume, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

-- Transfer of null sets to product coordinates

/-- The packing of the cylinder coordinates as a linear equivalence. -/
def pbnPack : (ℂ × ℝ × ℝ) ≃ₗ[ℝ] NormalTubeCylinder where
  toFun q := normalTubeCylinderPoint q.1 q.2.1 q.2.2
  map_add' p q := by
    ext i
    fin_cases i <;> simp [normalTubeCylinderPoint]
  map_smul' c q := by
    ext i
    fin_cases i <;> simp [normalTubeCylinderPoint]
  invFun q := (⟨q 0, q 1⟩, q 2, q 3)
  left_inv q := by simp [normalTubeCylinderPoint]
  right_inv q := by
    ext i
    fin_cases i <;> simp [normalTubeCylinderPoint]

theorem pbn_pack_ae {W : Set NormalTubeCylinder} (hW : MeasurableSet W)
    {Q : NormalTubeCylinder → Prop}
    (h : ∀ᵐ q ∂(riemannianVolume 𝓘(ℝ, NormalTubeCylinder) NormalTubeCylinder).restrict W, Q q) :
    ∀ᵐ q ∂(normalTubeBaseArea.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))),
      normalTubeCylinderPoint q.1 q.2.1 q.2.2 ∈ W →
        Q (normalTubeCylinderPoint q.1 q.2.1 q.2.2) := by
  rw [ae_restrict_iff' hW] at h
  have h1 : ∀ᵐ q ∂(volume : Measure NormalTubeCylinder), q ∈ W → Q q :=
    smoothDensity_cylinder_volume_ac.ae_le h
  let Φ : (ℂ × ℝ × ℝ) ≃L[ℝ] NormalTubeCylinder := pbnPack.toContinuousLinearEquiv
  have hq : QuasiMeasurePreserving (⇑Φ)
      ((volume : Measure ℂ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) volume := by
    refine ⟨Φ.continuous.measurable.aemeasurable, ?_⟩
    have := Φ.isAddHaarMeasure_map
      ((volume : Measure ℂ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact hq.ae h1

-- Angles, deck shifts and growth on the logarithmic cover

/-- Multiplication by a unit is a rotation in logarithmic coordinates. -/
theorem pbn_unit_angle {u : ℂ} (hu : ‖u‖ = 1) : ∃ α : ℝ, ∀ w : ℂ,
    u * ksLogPolarPoint w.re w.im = ksLogPolarPoint (w + ⟨0, α⟩).re (w + ⟨0, α⟩).im := by
  refine ⟨Complex.arg u, fun w => ?_⟩
  have h : u = Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu] at this
    simpa using this.symm
  unfold ksLogPolarPoint
  conv_lhs => rw [h]
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.add_im, add_zero]
  push_cast
  ring

theorem pbn_shift_assoc (w : ℂ) (α : ℝ) :
    w + ⟨0, 2 * Real.pi⟩ + ⟨0, α⟩ = w + ⟨0, α⟩ + ⟨0, 2 * Real.pi⟩ := by
  apply Complex.ext
  · simp
  · simp only [Complex.add_im]; ring

/-- Growth on bounded angular ranges, from growth on one period and equivariance. -/
theorem pbnSubLog_range {Y : Type*} [MetricSpace Y] {g : Y ≃ᵢ Y} {U : ℂ → Y}
    (hUg : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = g (U w)) (hU : pbnSubLog U) :
    ∃ P : Y, ∀ c ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ w : ℂ, t₀ ≤ w.re → |w.im| ≤ c →
      dist (U w) P ≤ ε * w.re := by
  obtain ⟨P, hP⟩ := hU
  refine ⟨P, fun c ε hε => ?_⟩
  obtain ⟨t₀, ht₀⟩ := hP (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / (2 * Real.pi) + 1)
  let D : ℝ := ∑ n ∈ Finset.Icc (-(N : ℤ)) N, dist P ((g ^ n) P)
  have hD : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, dist P ((g ^ n) P) ≤ D := fun n hn =>
    Finset.single_le_sum (f := fun n : ℤ => dist P ((g ^ n) P)) (fun _ _ => dist_nonneg) hn
  refine ⟨max (max t₀ 0) (2 * D / ε), fun w hw hwc => ?_⟩
  have hw0 : 0 ≤ w.re := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hwt : t₀ ≤ w.re := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hwD : D ≤ ε / 2 * w.re := by
    have h1 : 2 * D / ε ≤ w.re := (le_max_right _ _).trans hw
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨n, hn⟩ := pbn_exists_turn w.im
  have hpi := Real.two_pi_pos
  have hnN : n ∈ Finset.Icc (-(N : ℤ)) N := by
    have h1 : |w.im| ≤ |c| := hwc.trans (le_abs_self c)
    have h2 := abs_le.mp h1
    have h4 : |c| / (2 * Real.pi) * (2 * Real.pi) = |c| := div_mul_cancel₀ _ hpi.ne'
    have h5 : |c| < (N - 1 : ℝ) * (2 * Real.pi) := by
      rw [← h4]
      exact mul_lt_mul_of_pos_right (by linarith) hpi
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N : ℝ)) ≤ n := by
        by_contra hcon
        push Not at hcon
        have h6 : (n : ℝ) * (2 * Real.pi) < -(N : ℝ) * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hcon hpi
        nlinarith [hn.1]
      exact_mod_cast this
    · have : (n : ℝ) ≤ N := by
        by_contra hcon
        push Not at hcon
        have h6 : (N : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hcon hpi
        nlinarith [hn.2]
      exact_mod_cast this
  have h1 := pbn_shift_int hUg n w hw0
  have h2 := ht₀ (w + ⟨0, 2 * Real.pi * n⟩) (by simpa using hwt) (by simpa using hn)
  rw [h1] at h2
  have h3 : dist (U w) P = dist ((g ^ n) (U w)) ((g ^ n) P) := ((g ^ n).dist_eq _ _).symm
  have h4 := dist_triangle ((g ^ n) (U w)) P ((g ^ n) P)
  have h5 := hD n hnN
  have h6 : (w + ⟨0, 2 * Real.pi * n⟩ : ℂ).re = w.re := by simp
  rw [h6] at h2
  rw [h3]
  linarith

theorem pbnSubLog_transform {Y : Type*} [MetricSpace Y] {g : Y ≃ᵢ Y} {U : ℂ → Y}
    (hUg : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = g (U w)) (hU : pbnSubLog U)
    (i : Y ≃ᵢ Y) (α : ℝ) : pbnSubLog (fun w => i (U (w + ⟨0, α⟩))) := by
  obtain ⟨P, hP⟩ := pbnSubLog_range hUg hU
  refine ⟨i P, fun ε hε => ?_⟩
  obtain ⟨t₀, ht₀⟩ := hP (2 * Real.pi + |α|) ε hε
  refine ⟨t₀, fun w hw hwi => ?_⟩
  simp only
  rw [i.dist_eq]
  have h := ht₀ (w + ⟨0, α⟩) (by simpa using hw) (by
    simp only [Complex.add_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hwi.1]
    linarith [hwi.2])
  simpa using h

/-- A flat map has sublogarithmic growth. -/
theorem pbnSubLog_flat {Y : Type*} [MetricSpace Y] {curve : ℝ → Y} {σ : ℝ} (hσ : 0 ≤ σ)
    (hdist : ∀ s t : ℝ, dist (curve s) (curve t) = σ * |s - t|) :
    pbnSubLog (fun w : ℂ => curve w.im) := by
  refine ⟨curve 0, fun ε hε => ⟨σ * (2 * Real.pi) / ε, fun w hw hwi => ?_⟩⟩
  rw [hdist, sub_zero, abs_of_nonneg hwi.1]
  rw [div_le_iff₀ hε] at hw
  have := mul_le_mul_of_nonneg_left hwi.2.le hσ
  linarith

theorem pbn_lift_shift_int {Γ W : Type*} [Group Γ] [MulAction Γ W] {m : Γ} {ℓ : ℂ → W}
    (hm : ∀ w : ℂ, 0 ≤ w.re → ℓ (w + ⟨0, 2 * Real.pi⟩) = m • ℓ w) (n : ℤ) {w : ℂ}
    (hw : 0 ≤ w.re) : ℓ (w + ⟨0, 2 * Real.pi * n⟩) = m ^ n • ℓ w := by
  have h := protoAux_zpow m (fun n : ℤ => ℓ (w + ⟨0, 2 * Real.pi * n⟩)) (fun n => by
    have := hm (w + ⟨0, 2 * Real.pi * n⟩) (by simpa using hw)
    rw [← this]
    congr 1
    apply Complex.ext
    · simp
    · simp only [Complex.add_im]; push_cast; ring) n
  simp only [Int.cast_zero, mul_zero] at h
  rw [h]
  congr 2
  apply Complex.ext <;> simp

/-- The disk model of any normal chart over the same foot point is the harmonic map with the
corresponding boundary values, written in the given lift of the normal fiber. -/
theorem pbn_model_eq (hπ : IsQuotientCoveringMap π G) {j : Fin B.numComponents}
    {a y₀ : B.component j} (hy₀ : y₀ ∈ protoBase T j a) {ℓ : ℂ → X}
    (hℓ : ContinuousOn ℓ {w : ℂ | 0 ≤ w.re})
    (hproj : ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (ℓ w)) = protoExt T j a (y₀, ksLogPolarPoint w.re w.im))
    {m : G} (hm : ∀ w : ℂ, 0 ≤ w.re → ℓ (w + ⟨0, 2 * Real.pi⟩) = m • ℓ w)
    {U : ℂ → Z} (hU : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U)
    (hUg : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = ρ m (U w))
    (hUk : ∀ w : ℂ, w.re = 0 → U w = k (ℓ w)) (hUs : pbnSubLog U)
    (Q : PrototypeNormalChart (π := π) T k) (q : Q.base) (hQj : Q.component = j)
    (hq : ((q : B.component Q.component) : C.analyticSpace) = y₀)
    {g₀ : G} {w₀ : diskHalfCylinder 1} {w : ℂ} (hw : 0 < w.re)
    (h : ℓ w = g₀ • Q.liftPoint q w₀.1) :
    ρ g₀ ((Q.diskModel q).toFun w₀) = U w := by
  subst hQj
  have hq' : (q : B.component Q.component) = y₀ := Subtype.ext hq
  subst hq'
  have hQp : ∀ w : ℂ, 0 ≤ w.re → (q.1 ∈ protoBase T Q.component Q.center) ∧
      C.inclusion (π (Q.liftPoint q w)) =
        protoExt T Q.component Q.center (q.1, ksLogPolarPoint w.re w.im) := fun w hw =>
    Q.projection_eq q w (by rw [diskProto_log_one]; exact hw)
  have hQs : ∀ w : ℂ, 0 ≤ w.re → Q.liftPoint q (w + ⟨0, 2 * Real.pi⟩) =
      Q.meridian • Q.liftPoint q w := fun w hw => Q.shift q w (by rw [diskProto_log_one]; exact hw)
  have hnorm : ∀ w : ℂ, 0 ≤ w.re → ‖ksLogPolarPoint w.re w.im‖ ≤ 1 := fun w hw => by
    rw [protoAux_logPolar_norm]; exact Real.exp_le_one_iff.mpr (by linarith)
  -- the harmonic extension defining the model
  obtain ⟨V, hV, hVc, hVK, hVs, -⟩ := Classical.choose_spec
    (diskSection_dirichlet Q.semisimple (Q.traceSection q) _ (Q.traceExtension q))
  have hVm : ∀ p : diskHalfCylinder 1, V p.1 = (Q.diskModel q).toFun p := hVc.1
  have hVg : ∀ w : ℂ, 0 ≤ w.re → V (w + ⟨0, 2 * Real.pi⟩) = ρ Q.meridian (V w) := fun w hw =>
    hVc.2 w (by rw [diskProto_log_one]; exact hw)
  have hVs' : pbnSubLog V := pbnSubLog_of_section hVm hVs
  -- the rotation between the two frames
  obtain ⟨u, hu, hchg⟩ := protoExt_change (T := T) (hQp 0 le_rfl).1 hy₀
  obtain ⟨α, hα⟩ := pbn_unit_angle hu
  have hre : ∀ w : ℂ, (w + ⟨0, α⟩ : ℂ).re = w.re := fun w => by simp
  have hinj : Function.Injective C.inclusion := protoIncl_embedding.injective
  let c : ℂ → ℂ := fun w => ⟨max w.re 0, w.im⟩
  have hc : Continuous c := by
    have : c = fun w : ℂ => Complex.equivRealProdCLM.symm (max w.re 0, w.im) := by
      funext w; rw [diskDirichlet_coordinateEquiv]
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.max continuous_const).prodMk Complex.continuous_im)
  have hc0 : ∀ w, 0 ≤ (c w).re := fun w => le_max_right _ _
  have hcid : ∀ w : ℂ, 0 ≤ w.re → c w = w := fun w hw => by
    apply Complex.ext
    · exact max_eq_left hw
    · rfl
  have hc1 : Continuous (fun w : ℂ => (c w + ⟨0, α⟩ : ℂ)) := by
    exact hc.add (continuous_const (y := (⟨0, α⟩ : ℂ)))
  obtain ⟨g₁, hg₁⟩ := protoAux_lift_deck hπ (F := fun w => ℓ (c w + ⟨0, α⟩))
    (F' := fun w => Q.liftPoint q (c w))
    (hℓ.comp_continuous hc1 fun w => by
      change 0 ≤ (c w + ⟨0, α⟩ : ℂ).re
      rw [hre]; exact hc0 w)
    ((Q.continuous_lift).comp_continuous (f := fun w : ℂ => ((q, c w) : Q.base × ℂ))
      (continuous_const.prodMk hc) fun w => by
        change diskLogRadius 1 ≤ (c w).re
        rw [diskProto_log_one]; exact hc0 w)
    (fun w => by
      apply hinj
      rw [(hQp (c w) (hc0 w)).2, hproj _ (by rw [hre]; exact hc0 w), hchg _ (hnorm _ (hc0 w)),
        hα])
  have hlift : ∀ w : ℂ, 0 ≤ w.re → Q.liftPoint q w = g₁ • ℓ (w + ⟨0, α⟩) := fun w hw => by
    have := hg₁ w
    simp only [hcid w hw] at this
    exact this
  have hmer : Q.meridian * g₁ = g₁ * m := by
    have h1 := hQs 0 le_rfl
    rw [hlift 0 le_rfl, hlift _ (by simp), pbn_shift_assoc, hm _ (by simp), smul_smul,
      smul_smul] at h1
    exact (protoAux_smul_cancel hπ h1).symm
  -- the comparison map
  have hW := pbn_harmonic_transform (U' := diskHalfCylinder 1) hU (ρ g₁) ⟨0, α⟩ (by
    ext w; rw [mem_preimage, pbn_mem_half, pbn_mem_half, hre])
  have hWg : ∀ w : ℂ, 0 ≤ w.re → ρ g₁ (U (w + ⟨0, 2 * Real.pi⟩ + ⟨0, α⟩)) =
      ρ Q.meridian (ρ g₁ (U (w + ⟨0, α⟩))) := fun w hw => by
    rw [pbn_shift_assoc, hUg _ (by rw [hre]; exact hw)]
    have h2 : ρ (g₁ * m) (U (w + ⟨0, α⟩)) = ρ (Q.meridian * g₁) (U (w + ⟨0, α⟩)) := by rw [hmer]
    rw [map_mul, map_mul] at h2
    exact h2
  have hVW : ∀ w : ℂ, 0 ≤ w.re → V w = ρ g₁ (U (w + ⟨0, α⟩)) := fun w hw => by
    have h1 := pbn_maxPrinciple hV hW hVg hWg hVs' (pbnSubLog_transform hUg hUs (ρ g₁) α)
      (D := 0) (fun z hz => by
        have h3 : V z = k (Q.liftPoint q z) := hVK (by
          change z.re = diskLogRadius 1
          rw [diskProto_log_one, hz])
        have h4 : k (g₁ • ℓ (z + ⟨0, α⟩)) = ρ g₁ (k (ℓ (z + ⟨0, α⟩))) := k.map_smul' g₁ _
        rw [h3, hlift z hz.ge, h4, hUk _ (by rw [hre, hz]), dist_self]) hw
    exact dist_le_zero.mp h1
  -- comparison at the given point
  have hw₀ : 0 < w₀.1.re := pbn_mem_half.mp w₀.2
  have h5 : ℓ w = (g₀ * g₁) • ℓ (w₀.1 + ⟨0, α⟩) := by
    rw [h, hlift _ hw₀.le, smul_smul]
  have h6 : protoExt T Q.component a (q.1, ksLogPolarPoint w.re w.im) =
      protoExt T Q.component a (q.1, ksLogPolarPoint (w₀.1 + ⟨0, α⟩).re (w₀.1 + ⟨0, α⟩).im) := by
    rw [← hproj w hw.le, ← hproj _ (by rw [hre]; exact hw₀.le), h5, hπ.map_smul]
  have h7 := (protoExt T Q.component a).injOn (protoExt_source hy₀ (hnorm w hw.le))
    (protoExt_source hy₀ (hnorm _ (by rw [hre]; exact hw₀.le))) h6
  obtain ⟨n, hn⟩ := protoAux_logPolar_eq (Prod.ext_iff.mp h7).2.symm
  have hn' : (w₀.1 + ⟨0, α⟩ : ℂ) = w + ⟨0, 2 * Real.pi * n⟩ := by
    rw [hn]; apply Complex.ext <;> simp
  have h8 : g₀ * g₁ * m ^ n = 1 := by
    refine protoAux_smul_cancel hπ (x := ℓ w) ?_
    rw [one_smul, mul_smul, ← pbn_lift_shift_int hm n hw.le, ← hn', ← h5]
  rw [← hVm w₀, hVW _ hw₀.le, hn', pbn_shift_int hUg n w hw.le]
  have h9 : ρ (g₀ * g₁ * m ^ n) (U w) = U w := by rw [h8, map_one]; rfl
  rw [map_mul, map_mul, map_zpow] at h9
  exact h9

-- The lift over the closed normal disks

theorem pbn_patch_base (P : PrototypeTubeDiskPatch (G := G) T π) {p : ℂ}
    (hp : p ∈ Metric.ball P.center P.outerRadius) :
    P.chart.symm p ∈ protoBase T P.component P.frameCenter ∧
      ((P.chart.symm p : B.component P.component) : C.analyticSpace) ∉ B.crossings := by
  refine ⟨(P.trivializing p hp).1, ?_⟩
  have h : P.chart.symm p ∈ B.smoothComponent P.component := (P.trivializing p hp).2
  rintro ⟨i, i', hii, hi, hi'⟩
  have h' : ∀ l : Fin B.numComponents, l ≠ P.component →
      ((P.chart.symm p : B.component P.component) : C.analyticSpace) ∉ B.component l := by
    intro l hl hmem
    apply h
    exact mem_iUnion.mpr ⟨⟨l, hl⟩, hmem⟩
  by_cases hc : i = P.component
  · exact h' i' (fun e => hii (hc.trans e.symm)) hi'
  · exact h' i hc hi

theorem pbn_logPolar_norm_le {w : ℂ} (hw : 0 ≤ w.re) : ‖ksLogPolarPoint w.re w.im‖ ≤ 1 := by
  rw [protoAux_logPolar_norm]; exact Real.exp_le_one_iff.mpr (by linarith)

theorem pbn_logPolar_norm_lt {w : ℂ} (hw : 0 < w.re) : ‖ksLogPolarPoint w.re w.im‖ < 1 := by
  rw [protoAux_logPolar_norm]
  have := Real.exp_lt_exp.mpr (show -w.re < 0 by linarith)
  rwa [Real.exp_zero] at this

theorem pbn_patch_proj (P : PrototypeTubeDiskPatch (G := G) T π) {p : ℂ}
    (hp : p ∈ Metric.ball P.center P.outerRadius) {w : ℂ} (hw : 0 < w.re) :
    C.inclusion (π (P.liftPoint (normalTubeCylinderPoint p w.re w.im))) =
      protoExt T P.component P.frameCenter (P.chart.symm p, ksLogPolarPoint w.re w.im) := by
  have h := P.lift_projection (normalTubeCylinderPoint p w.re w.im) (by
    refine ⟨?_, ?_⟩
    · simpa [normalTubeCylinderPoint] using hp
    · simpa [normalTubeCylinderPoint] using hw)
  rw [h]
  have e : normalTubeCylinderProjection (normalTubeCylinderPoint p w.re w.im) =
      (p, ksLogPolarPoint w.re w.im) := by
    simp [normalTubeCylinderProjection, normalTubeCylinderPoint, ksLogPolarPoint]
  unfold UnitaryNormalTube.cylinderParametrization
  rw [e]
  letI := T.ambientCharts
  letI := T.componentCharts P.component
  exact (protoTube_agrees (T.tube P.component) (pbn_patch_base P hp).1
    (pbn_logPolar_norm_lt hw)).symm

/-- The point of the ambient space with the given base and normal coordinates. -/
def pbnPoint (P : PrototypeTubeDiskPatch (G := G) T π) (q : ℂ × ℂ) : C.analyticSpace :=
  protoExt T P.component P.frameCenter (P.chart.symm q.1, ksLogPolarPoint q.2.re q.2.im)

theorem pbnPoint_range (P : PrototypeTubeDiskPatch (G := G) T π) {q : ℂ × ℂ}
    (hp : q.1 ∈ Metric.ball P.center P.outerRadius) (hw : 0 ≤ q.2.re) :
    pbnPoint P q ∈ range C.inclusion :=
  protoGeo_fiber (pbn_patch_base P hp).1 (pbn_patch_base P hp).2 (protoAux_logPolar_ne _ _)
    (pbn_logPolar_norm_le hw)

/-- Smoothness of the product coordinates, including across the unit circle. -/
theorem pbnPoint_smooth (P : PrototypeTubeDiskPatch (G := G) T π) {q : ℂ × ℂ}
    (hp : q.1 ∈ Metric.ball P.center P.outerRadius) (hw : 0 ≤ q.2.re) :
    letI := T.ambientCharts
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (⊤ : ℕ∞) (pbnPoint P) q := by
  letI := T.ambientCharts
  letI := T.componentCharts P.component
  letI := T.componentComplex P.component
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ P.chart.symm P.chart.target :=
    contMDiffOn_symm_of_mem_maximalAtlas P.chart_mem
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) P.chart.symm q.1 :=
    ((h1.restrictScalars ℝ).contMDiffAt
      (P.chart.open_target.mem_nhds (P.chart_domain hp))).of_le le_top
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun q : ℂ × ℂ => P.chart.symm q.1) q :=
    h2.comp q contDiff_fst.contMDiff.contMDiffAt
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun q : ℂ × ℂ => ksLogPolarPoint q.2.re q.2.im) q :=
    (protoAux_logPolar_contDiff.comp contDiff_snd).contMDiff.contMDiffAt
  have h5 := h3.prodMk h4
  have h6 := ((T.tube P.component).extended_smooth P.frameCenter).contMDiffAt
    ((((T.tube P.component).extendedChart P.frameCenter).open_source).mem_nhds
      (protoExt_source (T := T) (pbn_patch_base P hp).1 (pbn_logPolar_norm_le hw)))
  exact h6.comp q h5

theorem pbn_patch_lift (hπ : IsQuotientCoveringMap π G)
    (P : PrototypeTubeDiskPatch (G := G) T π) :
    ∃ L : ℂ → ℂ → X,
      (∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 < w.re →
        L p w = P.liftPoint (normalTubeCylinderPoint p w.re w.im)) ∧
      ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
        (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}) ∧
      (∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
        C.inclusion (π (L p w)) = pbnPoint P (p, w)) ∧
      ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
        L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w := by
  have hinj : Function.Injective C.inclusion := protoIncl_embedding.injective
  have hR : 0 < P.outerRadius := P.radius_pos.trans P.radius_lt
  obtain ⟨g, hg, hgs⟩ := protoIncl_inv_smooth T
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall P.center P.outerRadius
  have hec : Continuous e := OpenPartialHomeomorph.continuous_univBall _ _
  have het : e.target = Metric.ball P.center P.outerRadius :=
    OpenPartialHomeomorph.univBall_target _ hR
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hem : ∀ x, e x ∈ Metric.ball P.center P.outerRadius := fun x => by
    rw [← het]; exact e.map_source (by rw [hes]; trivial)
  have hmk : ∀ {A : Type} [TopologicalSpace A] {a b : A → ℝ}, Continuous a → Continuous b →
      Continuous fun x => (⟨a x, b x⟩ : ℂ) := fun {A} _ {a b} ha hb => by
    have : (fun x => (⟨a x, b x⟩ : ℂ)) = fun x => Complex.equivRealProdCLM.symm (a x, b x) := by
      funext x; rw [diskDirichlet_coordinateEquiv]
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  let c : ℂ → ℂ := fun w => ⟨max w.re 0, w.im⟩
  have hc : Continuous c := hmk (Complex.continuous_re.max continuous_const) Complex.continuous_im
  have hc0 : ∀ w, 0 ≤ (c w).re := fun w => le_max_right _ _
  have hcid : ∀ w : ℂ, 0 ≤ w.re → c w = w := fun w hw => by
    apply Complex.ext
    · exact max_eq_left hw
    · rfl
  -- the map downstairs
  let Φ : ℂ × ℂ → M := fun q => g (pbnPoint P (e q.1, c q.2))
  have hΦi : ∀ q, C.inclusion (Φ q) = pbnPoint P (e q.1, c q.2) := fun q => by
    obtain ⟨m, hm⟩ := pbnPoint_range P (q := (e q.1, c q.2)) (hem q.1) (hc0 q.2)
    simp only [Φ]
    rw [← hm, hg]
  have hΦ : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro q
    have h1 : ContinuousAt (fun q : ℂ × ℂ => ((e q.1, c q.2) : ℂ × ℂ)) q :=
      ((hec.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousAt
    letI := T.ambientCharts
    have h2 : ContinuousAt (pbnPoint P) (e q.1, c q.2) :=
      (pbnPoint_smooth P (q := (e q.1, c q.2)) (hem q.1) (hc0 q.2)).continuousAt
    have h3 : ContinuousAt g (pbnPoint P (e q.1, c q.2)) :=
      (hgs _ (pbnPoint_range P (q := (e q.1, c q.2)) (hem q.1) (hc0 q.2))).continuousAt
    exact ContinuousAt.comp (f := fun q : ℂ × ℂ => pbnPoint P (e q.1, c q.2)) h3
      (ContinuousAt.comp (f := fun q : ℂ × ℂ => ((e q.1, c q.2) : ℂ × ℂ)) h2 h1)
  obtain ⟨F, hF, hFπ⟩ := protoAux_lift_exists hπ Φ hΦ
  have hFi : ∀ x w, C.inclusion (π (F (x, w))) = pbnPoint P (e x, c w) := fun x w => by
    rw [hFπ]; exact hΦi (x, w)
  -- comparison with the given lift on the open part
  have hexp : Continuous fun w : ℂ => (⟨Real.exp w.re, w.im⟩ : ℂ) :=
    hmk (Real.continuous_exp.comp Complex.continuous_re) Complex.continuous_im
  have hcyl : Continuous fun q : ℂ × ℂ =>
      normalTubeCylinderPoint (e q.1) (Real.exp q.2.re) q.2.im := by
    have h1 : Continuous (pbnPack : (ℂ × ℝ × ℝ) → NormalTubeCylinder) :=
      pbnPack.toLinearMap.continuous_of_finiteDimensional
    exact h1.comp ((hec.comp continuous_fst).prodMk
      ((Real.continuous_exp.comp (Complex.continuous_re.comp continuous_snd)).prodMk
        (Complex.continuous_im.comp continuous_snd)))
  obtain ⟨g₀, hg₀⟩ := protoAux_lift_deck hπ
    (F := fun q : ℂ × ℂ => F (q.1, ⟨Real.exp q.2.re, q.2.im⟩))
    (F' := fun q : ℂ × ℂ => P.liftPoint (normalTubeCylinderPoint (e q.1) (Real.exp q.2.re) q.2.im))
    (hF.comp (continuous_fst.prodMk (hexp.comp continuous_snd)))
    (P.lift_continuous.comp_continuous hcyl fun q => by
      refine ⟨?_, ?_⟩
      · simpa [normalTubeCylinderPoint] using hem q.1
      · simpa [normalTubeCylinderPoint] using Real.exp_pos q.2.re)
    (fun q => by
      apply hinj
      have h1 := pbn_patch_proj P (hem q.1) (w := ⟨Real.exp q.2.re, q.2.im⟩) (Real.exp_pos _)
      rw [hFi, hcid (⟨Real.exp q.2.re, q.2.im⟩ : ℂ) (Real.exp_pos _).le]
      exact h1)
  let L : ℂ → ℂ → X := fun p w => g₀ • F (e.symm p, w)
  have hsymm : ∀ p ∈ Metric.ball P.center P.outerRadius, e (e.symm p) = p := fun p hp =>
    e.right_inv (by rw [het]; exact hp)
  have hL1 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 < w.re →
      L p w = P.liftPoint (normalTubeCylinderPoint p w.re w.im) := by
    intro p hp w hw
    have h := hg₀ (e.symm p, ⟨Real.log w.re, w.im⟩)
    simp only [Real.exp_log hw, hsymm p hp] at h
    exact h.symm
  have hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w) := by
    intro p hp w hw
    simp only [L]
    rw [hπ.map_smul, hFi, hsymm p hp, hcid w hw]
  refine ⟨L, hL1, ?_, hL3, ?_⟩
  · have := hπ.toContinuousConstSMul
    refine (continuous_const_smul g₀).comp_continuousOn (hF.comp_continuousOn ?_)
    refine ContinuousOn.prodMk ?_ continuousOn_snd
    refine e.continuousOn_symm.comp continuousOn_fst fun q hq => ?_
    rw [het]; exact hq.1
  · -- the deck transformation of a full turn
    have hadd : Continuous fun q : ℂ × ℂ => q.2 + (⟨0, 2 * Real.pi⟩ : ℂ) :=
      continuous_snd.add (continuous_const (y := (⟨0, 2 * Real.pi⟩ : ℂ)))
    obtain ⟨m, hm⟩ := protoAux_lift_deck hπ (F := F)
      (F' := fun q : ℂ × ℂ => F (q.1, q.2 + ⟨0, 2 * Real.pi⟩)) hF
      (hF.comp (continuous_fst.prodMk hadd)) (fun q => by
        apply hinj
        rw [hFi]
        have h1 := hFi q.1 q.2
        rw [show ((q.1, q.2) : ℂ × ℂ) = q from rfl] at h1
        rw [h1]
        unfold pbnPoint
        have h2 := protoAux_logPolar_add_one (c q.2).re (c q.2).im
        have h3 : (c (q.2 + ⟨0, 2 * Real.pi⟩)) = ⟨(c q.2).re, (c q.2).im + 2 * Real.pi⟩ := by
          apply Complex.ext <;> simp [c]
        rw [h3]
        simp only
        rw [h2])
    have hL4 : ∀ p w, L p (w + ⟨0, 2 * Real.pi⟩) = (g₀ * m * g₀⁻¹) • L p w := fun p w => by
      simp only [L]
      rw [hm (e.symm p, w), smul_smul, smul_smul]
      congr 1
      group
    have hcen : P.center ∈ Metric.ball P.center P.outerRadius := Metric.mem_ball_self hR
    have h5 : g₀ * m * g₀⁻¹ = P.meridian := by
      refine protoAux_smul_cancel hπ (x := L P.center 1) ?_
      rw [← hL4, hL1 _ hcen _ (by simp), hL1 _ hcen _ (by simp)]
      have h6 := P.lift_shift P.center hcen 1 one_pos 0
      simpa using h6
    intro p _ w _
    rw [hL4, h5]

/-- The holonomy of the patch is semisimple. -/
theorem pbn_patch_semisimple (hss : PrototypePeripheralSemisimple T π ρ)
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w) :
    Metric.IsSemisimple (ρ P.meridian) := by
  have hR : 0 < P.outerRadius := P.radius_pos.trans P.radius_lt
  have hcen : P.center ∈ Metric.ball P.center P.outerRadius := Metric.mem_ball_self hR
  refine hss P.component P.frameCenter (P.chart.symm P.center) (pbn_patch_base P hcen).1 1 one_pos
    le_rfl 0 (fun t => L P.center ⟨0, 2 * Real.pi * t⟩) P.meridian ?_ ?_ ?_
  · refine (hL2.comp_continuous (f := fun t : ℝ => (P.center, (⟨0, 2 * Real.pi * t⟩ : ℂ))) ?_
      fun t => ⟨hcen, le_refl (0 : ℝ)⟩).continuousOn
    refine continuous_const.prodMk ?_
    have : (fun t : ℝ => (⟨0, 2 * Real.pi * t⟩ : ℂ)) =
        fun t : ℝ => Complex.equivRealProdCLM.symm (0, 2 * Real.pi * t) := by
      funext x; rw [diskDirichlet_coordinateEquiv]
    rw [this]
    fun_prop
  · intro t _
    rw [hL3 _ hcen _ le_rfl, diskProto_log_one, zero_add]
    rfl
  · have := hL4 _ hcen ⟨0, 2 * Real.pi * 0⟩ le_rfl
    rw [← this]
    congr 1
    apply Complex.ext <;> simp

-- Lipschitz control along the closed normal disks

theorem pbn_lift_lipschitz (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    {f : X → Z} (hf : PrototypeLocallyLipschitz E π f) {p₀ w₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) (hw₀ : 0 ≤ w₀.re) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ q q' : ℂ × ℂ, dist q (p₀, w₀) < ε →
      dist q' (p₀, w₀) < ε → q.1 ∈ Metric.ball P.center P.outerRadius → 0 ≤ q.2.re →
      q'.1 ∈ Metric.ball P.center P.outerRadius → 0 ≤ q'.2.re →
      dist (f (L q.1 q.2)) (f (L q'.1 q'.2)) ≤ K * dist q q' := by
  obtain ⟨g, hg, hgs⟩ := protoIncl_inv_smooth T
  obtain ⟨U, hU, Lf, -, hfL⟩ := hf (L p₀ w₀)
  have hback : ∀ q : ℂ × ℂ, q.1 ∈ Metric.ball P.center P.outerRadius → 0 ≤ q.2.re →
      g (pbnPoint P q) = π (L q.1 q.2) := fun q h1 h2 => by
    have := hL3 q.1 h1 q.2 h2
    rw [show ((q.1, q.2) : ℂ × ℂ) = q from rfl] at this
    rw [← this, hg]
  have hman := protoReal_manifold E M
  have hH : ContDiffAt ℝ 1 (fun q : ℂ × ℂ => chartAt E (π (L p₀ w₀)) (g (pbnPoint P q)))
      (p₀, w₀) := by
    letI := T.ambientCharts
    have h1 := pbnPoint_smooth P (q := (p₀, w₀)) hp₀ hw₀
    have h2 := hgs _ (pbnPoint_range P (q := (p₀, w₀)) hp₀ hw₀)
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (chartAt E (π (L p₀ w₀)))
        (g (pbnPoint P (p₀, w₀))) := by
      rw [hback (p₀, w₀) hp₀ hw₀]
      exact contMDiffOn_chart.contMDiffAt
        ((chartAt E (π (L p₀ w₀))).open_source.mem_nhds (mem_chart_source E _))
    have h4 := (h3.comp (p₀, w₀) (h2.comp (p₀, w₀) h1)).contDiffAt
    exact h4.of_le (by exact_mod_cast le_top)
  obtain ⟨K₁, t, ht, hLip⟩ := hH.exists_lipschitzOnWith
  have hcont := hL2 (p₀, w₀) ⟨hp₀, hw₀⟩
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hcont hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht hV)
  refine ⟨ε, hε, Lf * K₁, by positivity, fun q q' hq hq' h1 h2 h3 h4 => ?_⟩
  have m1 := hball (Metric.mem_ball.mpr hq)
  have m2 := hball (Metric.mem_ball.mpr hq')
  have h5 := hfL _ (hVU ⟨m1.2, h1, h2⟩) _ (hVU ⟨m2.2, h3, h4⟩)
  rw [← hback q h1 h2, ← hback q' h3 h4] at h5
  have h6 := hLip.dist_le_mul q m1.1 q' m2.1
  calc dist (f (L q.1 q.2)) (f (L q'.1 q'.2)) ≤ Lf * (K₁ * dist q q') :=
        h5.trans (mul_le_mul_of_nonneg_left h6 Lf.2)
    _ = Lf * K₁ * dist q q' := by ring

theorem pbn_lift_uniform (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    {f : X → Z} (hf : PrototypeLocallyLipschitz E π f) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) {S' : Set ℂ} (hS : IsCompact S')
    (hS0 : ∀ w ∈ S', 0 ≤ w.re) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ w ∈ S', ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ y y' : ℂ,
        dist y w < ε → dist y' w < ε → 0 ≤ y.re → 0 ≤ y'.re →
        dist (f (L p y)) (f (L p' y')) ≤ K * max (dist p p') (dist y y') := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p₀ hp₀
  refine hS.induction_on (p := fun A => ∃ r : ℝ, 0 < r ∧
      Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ w ∈ A, ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ y y' : ℂ,
        dist y w < ε → dist y' w < ε → 0 ≤ y.re → 0 ≤ y'.re →
        dist (f (L p y)) (f (L p' y')) ≤ K * max (dist p p') (dist y y')) ?_ ?_ ?_ ?_
  · exact ⟨r₀, hr₀, hball₀, 0, le_rfl, fun w hw => absurd hw (notMem_empty w)⟩
  · rintro A A' hAA ⟨r, hr, hb, K, hK, h⟩
    exact ⟨r, hr, hb, K, hK, fun w hw => h w (hAA hw)⟩
  · rintro A A' ⟨r, hr, hb, K, hK, h⟩ ⟨r', hr', hb', K', hK', h'⟩
    refine ⟨min r r', lt_min hr hr', (Metric.ball_subset_ball (min_le_left _ _)).trans hb,
      max K K', le_max_of_le_left hK, ?_⟩
    rintro w (hw | hw)
    · obtain ⟨ε, hε, h1⟩ := h w hw
      refine ⟨ε, hε, fun p hp p' hp' y y' hy hy' h2 h3 => ?_⟩
      refine (h1 p (Metric.ball_subset_ball (min_le_left _ _) hp) p'
        (Metric.ball_subset_ball (min_le_left _ _) hp') y y' hy hy' h2 h3).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left dist_nonneg)
    · obtain ⟨ε, hε, h1⟩ := h' w hw
      refine ⟨ε, hε, fun p hp p' hp' y y' hy hy' h2 h3 => ?_⟩
      refine (h1 p (Metric.ball_subset_ball (min_le_right _ _) hp) p'
        (Metric.ball_subset_ball (min_le_right _ _) hp') y y' hy hy' h2 h3).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_of_le_left dist_nonneg)
  · intro w₀ hw₀
    obtain ⟨ε, hε, K, hK, h⟩ := pbn_lift_lipschitz P hL2 hL3 hf hp₀ (hS0 w₀ hw₀)
    refine ⟨Metric.ball w₀ (ε / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _
      (by positivity)), min r₀ ε, lt_min hr₀ hε,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀, K, hK, fun w hw => ?_⟩
    refine ⟨ε / 2, by positivity, fun p hp p' hp' y y' hy hy' h2 h3 => ?_⟩
    have hq : ∀ (p y : ℂ), p ∈ Metric.ball p₀ (min r₀ ε) → dist y w < ε / 2 →
        dist ((p, y) : ℂ × ℂ) (p₀, w₀) < ε := fun p y hp hy => by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_lt_of_le hp (min_le_right _ _), ?_⟩
      have := dist_triangle y w w₀
      have := Metric.mem_ball.mp hw
      simp only
      linarith
    have := h (p, y) (p', y') (hq p y hp hy) (hq p' y' hp' hy')
      (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hp)) h2
      (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hp')) h3
    rwa [Prod.dist_eq] at this

-- The harmonic extensions over the normal disks

/-- The harmonic extension data over the normal disk at a base point. -/
structure PbnExt (g : Z ≃ᵢ Z) (K U : ℂ → Z) : Prop where
  harm : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U
  equi : ∀ w : ℂ, 0 ≤ w.re → U (w + ⟨0, 2 * Real.pi⟩) = g (U w)
  bdry : ∀ w : ℂ, w.re = 0 → U w = K w
  grow : pbnSubLog U

theorem pbn_family (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (P : PrototypeTubeDiskPatch (G := G) T π) (hs : Metric.IsSemisimple (ρ P.meridian))
    {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w) :
    ∃ U : ℂ → ℂ → Z, ∀ p ∈ Metric.ball P.center P.outerRadius,
      PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p) := by
  have main : ∀ p : ℂ, ∃ U : ℂ → Z, p ∈ Metric.ball P.center P.outerRadius →
      PbnExt (ρ P.meridian) (fun w => k (L p w)) U := by
    intro p
    by_cases hp : p ∈ Metric.ball P.center P.outerRadius
    swap
    · exact ⟨fun _ => k (L p 0), fun h => absurd h hp⟩
    have hkeq : ∀ w : ℂ, 0 ≤ w.re → k (L p (w + ⟨0, 2 * Real.pi⟩)) =
        ρ P.meridian (k (L p w)) := fun w hw => by
      rw [hL4 p hp w hw]; exact k.map_smul' P.meridian _
    let u₀ : DiskSection 1 (ρ P.meridian) :=
      ⟨fun w => k (L p w.1), fun w => hkeq w.1 (pbn_mem_half.mp w.2).le⟩
    have hext : u₀.IsLocallyLipschitzExtension (fun w => k (L p w)) := by
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rw [diskProto_ambient_eq u₀ hw]
      · refine hkeq w ?_
        have : diskLogRadius 1 ≤ w.re := hw
        rwa [diskProto_log_one] at this
      · have hw' : 0 ≤ w.re := by
          have : diskLogRadius 1 ≤ w.re := hw
          rwa [diskProto_log_one] at this
        have hset : {p : ℂ | diskLogRadius 1 ≤ p.re} = {w : ℂ | 0 ≤ w.re} := by
          rw [diskProto_log_one]
        simp only [hset]
        refine protoNormal_lipschitz hk (T := T) (pbn_patch_base P hp).1 (l := L p)
          ?_ (fun w hw => hL3 p hp w hw) hw'
        exact hL2.comp (f := fun w : ℂ => ((p, w) : ℂ × ℂ))
          (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hp, hw⟩
    obtain ⟨u, U, hU, hUc, hUK, hUs, -⟩ := diskSection_dirichlet hs u₀ _ hext
    refine ⟨U, fun _ => ⟨hU, fun w hw => ?_, fun w hw => ?_, pbnSubLog_of_section hUc.1 hUs⟩⟩
    · exact hUc.2 w (by rw [diskProto_log_one]; exact hw)
    · exact hUK (by change w.re = diskLogRadius 1; rw [diskProto_log_one]; exact hw)
  choose U hU using main
  exact ⟨U, hU⟩

theorem pbn_mk_continuous {A : Type*} [TopologicalSpace A] {a b : A → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => (⟨a x, b x⟩ : ℂ) := by
  have : (fun x => (⟨a x, b x⟩ : ℂ)) = fun x => Complex.equivRealProdCLM.symm (a x, b x) := by
    funext x; rw [diskDirichlet_coordinateEquiv]
  rw [this]
  exact Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)

/-- The vertical segments of the closed half cylinder over one period are compact. -/
theorem pbn_box_compact (a b : ℝ) :
    IsCompact {w : ℂ | w.re ∈ Icc a b ∧ w.im ∈ Icc 0 (2 * Real.pi)} :=
  diskExhaustion_compactBox a b 0 (2 * Real.pi)

/-- Two equivariant continuous maps have bounded distance on the unit circle. -/
theorem pbn_circle_bound {Y : Type*} [MetricSpace Y] {g : Y ≃ᵢ Y} {f f' : ℂ → Y}
    (hf : Continuous f) (hf' : Continuous f')
    (hfg : ∀ w : ℂ, 0 ≤ w.re → f (w + ⟨0, 2 * Real.pi⟩) = g (f w))
    (hfg' : ∀ w : ℂ, 0 ≤ w.re → f' (w + ⟨0, 2 * Real.pi⟩) = g (f' w)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, w.re = 0 → dist (f w) (f' w) ≤ D := by
  obtain ⟨D, hD⟩ := (pbn_box_compact 0 0).exists_bound_of_continuousOn
    (f := fun w => dist (f w) (f' w)) (hf.dist hf').continuousOn
  refine ⟨max D 0, le_max_right _ _, fun w hw => ?_⟩
  obtain ⟨n, hn⟩ := pbn_exists_turn w.im
  have h1 := hD (w + ⟨0, 2 * Real.pi * n⟩) ⟨by simp [hw], by simpa using ⟨hn.1, hn.2.le⟩⟩
  rw [pbn_shift_int hfg n w hw.ge, pbn_shift_int hfg' n w hw.ge, (g ^ n).dist_eq,
    Real.norm_of_nonneg dist_nonneg] at h1
  exact h1.trans (le_max_left _ _)

theorem pbn_family_lipschitz (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {U : ℂ → ℂ → Z} (hU : ∀ p ∈ Metric.ball P.center P.outerRadius,
      PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p)) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re →
        dist (U p w) (U p' w) ≤ K * dist p p' := by
  obtain ⟨r, hr, hb, K, hK, h⟩ := pbn_lift_uniform P hL2 hL3 hk hp₀ (pbn_box_compact 0 0)
    (fun w hw => hw.1.1)
  refine ⟨r, hr, hb, K, hK, fun p hp p' hp' w hw => ?_⟩
  have h1 := hU p (hb hp)
  have h2 := hU p' (hb hp')
  refine pbn_maxPrinciple h1.harm h2.harm h1.equi h2.equi h1.grow h2.grow (fun z hz => ?_) hw
  rw [h1.bdry z hz, h2.bdry z hz]
  obtain ⟨n, hn⟩ := pbn_exists_turn z.im
  have hz' : z + ⟨0, 2 * Real.pi * n⟩ ∈
      {w : ℂ | w.re ∈ Icc (0 : ℝ) 0 ∧ w.im ∈ Icc 0 (2 * Real.pi)} :=
    ⟨by simp [hz], by simpa using ⟨hn.1, hn.2.le⟩⟩
  obtain ⟨ε, hε, h3⟩ := h _ hz'
  have h4 := h3 p hp p' hp' _ _ (by rwa [dist_self]) (by rwa [dist_self]) hz'.1.1 hz'.1.1
  have hsm : ∀ q ∈ Metric.ball P.center P.outerRadius,
      k (L q (z + ⟨0, 2 * Real.pi * n⟩)) = ρ (P.meridian ^ n) (k (L q z)) := fun q hq => by
    rw [pbn_lift_shift_int (hL4 q hq) n hz.ge]; exact k.map_smul' _ _
  rw [hsm p (hb hp), hsm p' (hb hp'), IsometryEquiv.dist_eq, dist_self,
    max_eq_left dist_nonneg] at h4
  exact h4

-- Values of the prototype section on the normal disks

theorem pbn_chart_match {j : Fin B.numComponents} {a y₀ : B.component j}
    (hy₀ : y₀ ∈ protoBase T j a) {z : ℂ} (hz : ‖z‖ ≤ 1) (Q : PrototypeNormalChart (π := π) T k)
    (q : Q.base) (hQj : Q.component = j) {w₀ : ℂ} (hw₀ : 0 ≤ w₀.re)
    (h : C.inclusion (π (Q.liftPoint q w₀)) = protoExt T j a (y₀, z)) :
    ((q : B.component Q.component) : C.analyticSpace) = y₀ := by
  subst hQj
  have h1 : (q.1 ∈ protoBase T Q.component Q.center) ∧ C.inclusion (π (Q.liftPoint q w₀)) =
      protoExt T Q.component Q.center (q.1, ksLogPolarPoint w₀.re w₀.im) :=
    Q.projection_eq q w₀ (by rw [diskProto_log_one]; exact hw₀)
  have h2 := protoExt_base_inj h1.1 hy₀ (pbn_logPolar_norm_le hw₀) hz (h1.2.symm.trans h)
  rw [h2]

theorem pbn_radii (V : PrototypeSectionData (π := π) T k) :
    V.innerRadius < 1 / 4 ∧ V.modelRadius ≤ 1 / 4 := by
  have h1 := V.inner_small
  have h2 := V.model_small
  have h3 : normalTubeCutoffRadius = 1 / 4 := rfl
  rw [h3] at h2
  exact ⟨by linarith, h2⟩

/-- In the inner tubes the prototype is the joined model section. -/
theorem pbn_inner_joined (V : PrototypeSectionData (π := π) T k) {x : X}
    (hx : π x ∈ T.openTubeUnion V.innerRadius) : prototypeSection T k V x = V.joined x := by
  have h1 := V.collar_formula x
  rw [V.cutoff_one _ hx, catZeroGeodesic_one] at h1
  exact h1

theorem pbn_source_component (P : PrototypeTubeDiskPatch (G := G) T π) {b : B.crossings}
    {p w : ℂ} (hp : p ∈ Metric.ball P.center P.outerRadius) (hw : 0 ≤ w.re)
    (h : pbnPoint P (p, w) ∈ (protoCross T b).source) : b.1 ∈ B.component P.component := by
  by_contra hcon
  have h1 := T.crossing_tube_disjoint b P.component hcon
  refine disjoint_left.mp h1 ?_ h
  refine mem_iUnion.mpr
    ⟨P.frameCenter, ⟨(P.chart.symm p, ksLogPolarPoint w.re w.im), ⟨?_, ?_⟩, rfl⟩⟩
  · exact (pbn_patch_base P hp).1
  · rw [Metric.mem_closedBall, dist_zero_right]; exact pbn_logPolar_norm_le hw

theorem pbn_value_away (hπ : IsQuotientCoveringMap π G) (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {p : ℂ} (hp : p ∈ Metric.ball P.center P.outerRadius) {U : ℂ → Z}
    (hU : PbnExt (ρ P.meridian) (fun w => k (L p w)) U)
    (haway : ∀ b : B.crossings, ((P.chart.symm p : B.component P.component) : C.analyticSpace) ∉
      (protoCross T b).source)
    {w : ℂ} (hw : 0 < w.re) (hwr : Real.exp (-w.re) < V.innerRadius) :
    prototypeSection T k V (L p w) = U w := by
  have hbase := (pbn_patch_base P hp).1
  have hr := pbn_radii V
  have hz : ‖ksLogPolarPoint w.re w.im‖ < V.innerRadius := by rwa [protoAux_logPolar_norm]
  have hz1 := pbn_logPolar_norm_lt hw
  have hy : C.inclusion (π (L p w)) =
      protoExt T P.component P.frameCenter (P.chart.symm p, ksLogPolarPoint w.re w.im) :=
    hL3 p hp w hw.le
  have hopen : ∀ s, V.innerRadius ≤ s → π (L p w) ∈ T.openTubeUnion s := fun s hs =>
    protoTubeUnion_iff.mpr ⟨P.component, by
      rw [hy]; exact protoOpen_of hbase hz1 (hz.trans_le hs)⟩
  have hns : ∀ b : B.crossings, C.inclusion (π (L p w)) ∉ (protoCross T b).source := by
    intro b hb
    have hj := pbn_source_component P hp hw.le (by rw [← hL3 p hp w hw.le]; exact hb)
    rw [hy] at hb
    exact haway b (protoGeo_foot b hj hbase hz1 hb).1
  rw [pbn_inner_joined V (hopen _ le_rfl)]
  obtain ⟨Q, -, q, w₀, g₀, hx, hjx⟩ := V.away_model (L p w) (protoAway_iff.mpr hns)
    (hopen _ V.inner_small.le)
  have hw₀ : 0 < w₀.1.re := pbn_mem_half.mp w₀.2
  have hQy : C.inclusion (π (L p w)) = C.inclusion (π (Q.liftPoint q w₀.1)) := by
    rw [hx, hπ.map_smul]
  have hQp : (q.1 ∈ protoBase T Q.component Q.center) ∧ C.inclusion (π (Q.liftPoint q w₀.1)) =
      protoExt T Q.component Q.center (q.1, ksLogPolarPoint w₀.1.re w₀.1.im) :=
    Q.projection_eq q w₀.1 (by rw [diskProto_log_one]; exact hw₀.le)
  have hQj : Q.component = P.component := by
    by_contra hne
    obtain ⟨b, -, -, hb⟩ := protoOpen_overlap (T := T) hne (s := 1) (s' := 1)
      (y := C.inclusion (π (L p w)))
      (by rw [hQy, hQp.2]; exact protoOpen_of hQp.1 (pbn_logPolar_norm_lt hw₀)
            (pbn_logPolar_norm_lt hw₀))
      (by rw [hy]; exact protoOpen_of hbase hz1 hz1)
    exact hns b hb
  have hfoot := pbn_chart_match hbase hz1.le Q q hQj hw₀.le (hQy.symm.trans hy)
  rw [hjx]
  exact pbn_model_eq hπ hbase (hL2.comp (f := fun w : ℂ => ((p, w) : ℂ × ℂ))
    (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hp, hw⟩)
    (fun w hw => hL3 p hp w hw) (fun w hw => hL4 p hp w hw) hU.harm hU.equi hU.bdry hU.grow
    Q q hQj hfoot hw hx

/-- The radius ratio in the direction tangential to the axis. -/
theorem pbn_ratio_eq (b : B.crossings) (a : Bool) (w : ℂ × ℂ) :
    prototypeTangentialRadius T b a w =
      if a then Real.exp (-w.1.re) / protoRad₁ T b else Real.exp (-w.2.re) / protoRad₂ T b := by
  cases a
  · rw [protoTanRad_false]; simp
  · rw [protoTanRad_true]; simp

theorem pbn_value_crossing (hπ : IsQuotientCoveringMap π G)
    (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {p : ℂ} (hp : p ∈ Metric.ball P.center P.outerRadius) {U : ℂ → Z}
    (hU : PbnExt (ρ P.meridian) (fun w => k (L p w)) U)
    {b : B.crossings} (hj : b.1 ∈ B.component P.component)
    {w : ℂ} (hw : 0 < w.re) (hwr : Real.exp (-w.re) < V.innerRadius)
    {h : G} {w₁ : ℂ × ℂ} (hw₁ : w₁ ∈ protoDom T b)
    (hx : L p w = h • (V.crossing b).liftPoint w₁) :
    prototypeSection T k V (L p w) = catZeroGeodesic (ρ h ((V.crossing b).value w₁)) (U w)
      (V.χ (prototypeTangentialRadius T b (protoAxis T b ⟨P.component, hj⟩) w₁)) := by
  have hbase := (pbn_patch_base P hp).1
  have hr := pbn_radii V
  have hz : ‖ksLogPolarPoint w.re w.im‖ < V.innerRadius := by rwa [protoAux_logPolar_norm]
  have hz1 := pbn_logPolar_norm_lt hw
  have hy : C.inclusion (π (L p w)) =
      protoExt T P.component P.frameCenter (P.chart.symm p, ksLogPolarPoint w.re w.im) :=
    hL3 p hp w hw.le
  have hyx : π (L p w) = π ((V.crossing b).liftPoint w₁) := by rw [hx, hπ.map_smul]
  have hopen : ∀ s, V.innerRadius ≤ s → π ((V.crossing b).liftPoint w₁) ∈ T.openTubeUnion s :=
    fun s hs => protoTubeUnion_iff.mpr ⟨P.component, by
      rw [← hyx, hy]; exact protoOpen_of hbase hz1 (hz.trans_le hs)⟩
  have hsrc := (protoCrossing_mem_source (V.crossing b) hw₁).1
  -- the normal radius
  have hnrm : (if protoAxis T b ⟨P.component, hj⟩ then Real.exp (-w₁.2.re)
      else Real.exp (-w₁.1.re)) < V.innerRadius := by
    rw [← protoCrossing_nrm (V.crossing b) hw₁]
    refine (protoCross_tube_iff b ⟨P.component, hj⟩ hsrc V.inner_pos (by linarith [hr.1])).mp ?_
    rw [← hyx, hy]
    exact protoOpen_of hbase hz1 hz
  have hd₁ : Real.exp (-w₁.1.re) < protoRad₁ T b :=
    (protoAux_logRadius_lt (protoRad₁_pos T b)).mp hw₁.1
  have hd₂ : Real.exp (-w₁.2.re) < protoRad₂ T b :=
    (protoAux_logRadius_lt (protoRad₂_pos T b)).mp hw₁.2
  have hms : V.modelRadius < protoRad₁ T b / 2 ∧ V.modelRadius < protoRad₂ T b / 2 :=
    V.model_small_crossing b
  have hin := V.inner_small
  have hv : prototypeSection T k V (L p w) = ρ h (V.joined ((V.crossing b).liftPoint w₁)) := by
    rw [hx, prototypeSection_equivariant, pbn_inner_joined V (hopen _ le_rfl)]
  rw [hv]
  have hratio := pbn_ratio_eq (T := T) b (protoAxis T b ⟨P.component, hj⟩) w₁
  have hlt : prototypeTangentialRadius T b (protoAxis T b ⟨P.component, hj⟩) w₁ < 1 := by
    rw [hratio]
    split_ifs
    · rw [div_lt_one (protoRad₁_pos T b)]; exact hd₁
    · rw [div_lt_one (protoRad₂_pos T b)]; exact hd₂
  rcases le_or_gt (prototypeTangentialRadius T b (protoAxis T b ⟨P.component, hj⟩) w₁) (1 / 2)
    with hle | hgt
  · -- the flat core
    rw [V.χ_zero _ hle, catZeroGeodesic_zero]
    congr 1
    have hc : Real.exp (-w₁.1.re) ≤ protoRad₁ T b / 2 ∧
        Real.exp (-w₁.2.re) ≤ protoRad₂ T b / 2 := by
      rw [hratio] at hle
      split_ifs at hle hnrm with hax
      · rw [div_le_iff₀ (protoRad₁_pos T b)] at hle
        exact ⟨by linarith, by linarith [hms.2]⟩
      · rw [div_le_iff₀ (protoRad₂_pos T b)] at hle
        exact ⟨by linarith [hms.1], by linarith⟩
    exact V.crossing_core b w₁ hc.1 hc.2 (hopen _ hin.le)
  · -- the wing
    obtain ⟨Q, -, q, u₀, g₀, ⟨j', hj', hja⟩, hlift, hjoin⟩ := V.crossing_wing b w₁
      (protoAxis T b ⟨P.component, hj⟩) hw₁.1 hw₁.2 ⟨hgt, hlt⟩ (hnrm.trans hin)
    have hQj : Q.component = P.component := by
      have h1 : protoAxis T b j' = protoAxis T b ⟨P.component, hj⟩ := hja
      have h2 := (protoAxis T b).injective h1
      rw [← hj', h2]
    have hu₀ : 0 < u₀.1.re := pbn_mem_half.mp u₀.2
    have hx' : L p w = (h * g₀) • Q.liftPoint q u₀.1 := by rw [hx, hlift, smul_smul]
    have hfoot := pbn_chart_match hbase hz1.le Q q hQj hu₀.le (by
      rw [← hy, hx', hπ.map_smul])
    have hm := pbn_model_eq hπ hbase (hL2.comp (f := fun w : ℂ => ((p, w) : ℂ × ℂ))
      (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hp, hw⟩)
      (fun w hw => hL3 p hp w hw) (fun w hw => hL4 p hp w hw) hU.harm hU.equi hU.bdry hU.grow
      Q q hQj hfoot hw hx'
    rw [hjoin, Metric.catZeroGeodesic_isometryEquiv, ← hm, map_mul]
    rfl

-- Normal form of the crossing coordinates

/-- The radius of the crossing chart in the direction normal to the axis `a`. -/
def pbnRadN (T : C.NormalTubes B) (b : B.crossings) (a : Bool) : ℝ :=
  if a then protoRad₂ T b else protoRad₁ T b

/-- The radius of the crossing chart along the axis `a`. -/
def pbnRadT (T : C.NormalTubes B) (b : B.crossings) (a : Bool) : ℝ :=
  if a then protoRad₁ T b else protoRad₂ T b

theorem pbnRadN_pos (b : B.crossings) (a : Bool) : 0 < pbnRadN T b a := by
  cases a
  · simpa [pbnRadN] using protoRad₁_pos T b
  · simpa [pbnRadN] using protoRad₂_pos T b

theorem pbnRadT_pos (b : B.crossings) (a : Bool) : 0 < pbnRadT T b a := by
  cases a
  · simpa [pbnRadT] using protoRad₂_pos T b
  · simpa [pbnRadT] using protoRad₁_pos T b

theorem pbn_pt_target {b : B.crossings} {a : Bool} {ν τ : ℂ} :
    protoPt a ν τ ∈ (protoCross T b).target ↔ ‖ν‖ < pbnRadN T b a ∧ ‖τ‖ < pbnRadT T b a := by
  rw [protoCross_target]
  cases a <;> simp [protoPt, pbnRadN, pbnRadT, and_comm]

theorem pbn_pt_dom {b : B.crossings} {a : Bool} {ν τ : ℂ} :
    protoPt a ν τ ∈ protoDom T b ↔
      Real.exp (-ν.re) < pbnRadN T b a ∧ Real.exp (-τ.re) < pbnRadT T b a := by
  have h1 := protoAux_logRadius_lt (t := ν.re) (protoRad₁_pos T b)
  have h2 := protoAux_logRadius_lt (t := ν.re) (protoRad₂_pos T b)
  have h3 := protoAux_logRadius_lt (t := τ.re) (protoRad₁_pos T b)
  have h4 := protoAux_logRadius_lt (t := τ.re) (protoRad₂_pos T b)
  cases a
  · simp only [protoPt, pbnRadN, pbnRadT, protoDom, Bool.false_eq_true, if_false]
    exact and_congr h1 h4
  · simp only [protoPt, pbnRadN, pbnRadT, protoDom, if_true]
    exact (and_congr h3 h2).trans and_comm

theorem pbn_pt_eta (a : Bool) (c : ℂ × ℂ) : protoPt a (protoNrm a c) (protoTan a c) = c := by
  cases a <;> simp [protoPt, protoNrm, protoTan]

theorem pbn_pt_zero (a : Bool) (τ : ℂ) : protoPt a 0 τ = protoOnAxis a τ := by
  cases a <;> simp [protoPt, protoOnAxis]

theorem pbn_pt_log (a : Bool) (ν τ : ℂ) :
    (ksLogPolarPoint (protoPt a ν τ).1.re (protoPt a ν τ).1.im,
      ksLogPolarPoint (protoPt a ν τ).2.re (protoPt a ν τ).2.im) =
      protoPt a (ksLogPolarPoint ν.re ν.im) (ksLogPolarPoint τ.re τ.im) := by
  cases a <;> simp [protoPt]

theorem pbn_pt_ratio (b : B.crossings) (a : Bool) (ν τ : ℂ) :
    prototypeTangentialRadius T b a (protoPt a ν τ) = Real.exp (-τ.re) / pbnRadT T b a := by
  rw [pbn_ratio_eq]
  cases a <;> simp [protoPt, pbnRadT]

/-- The normal fibers in a crossing chart. -/
theorem pbn_cross_fiber {j : Fin B.numComponents} {a y₀ : B.component j}
    (hy₀ : y₀ ∈ protoBase T j a) {b : B.crossings} (hj : b.1 ∈ B.component j)
    (hb : (y₀ : C.analyticSpace) ∈ (protoCross T b).source) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖z‖ < pbnRadN T b (protoAxis T b ⟨j, hj⟩) →
      protoExt T j a (y₀, z) ∈ (protoCross T b).source ∧
        protoCross T b (protoExt T j a (y₀, z)) = protoPt (protoAxis T b ⟨j, hj⟩) (u * z)
          (protoTan (protoAxis T b ⟨j, hj⟩) (protoCross T b y₀)) := by
  let ax := protoAxis T b ⟨j, hj⟩
  let c₀ := protoCross T b y₀
  have hc₀ : c₀ ∈ (protoCross T b).target := (protoCross T b).map_source hb
  have hn₀ : protoNrm ax c₀ = 0 := (protoCross_component b ⟨j, hj⟩ hb).mp y₀.2
  have hc₀' : protoPt ax 0 (protoTan ax c₀) = c₀ := by
    have := pbn_pt_eta ax c₀
    rwa [hn₀] at this
  have hτ : ‖protoTan ax c₀‖ < pbnRadT T b ax := by
    have := hc₀
    rw [← hc₀'] at this
    exact (pbn_pt_target.mp this).2
  obtain ⟨x, hx⟩ := protoCross_decomp b ⟨j, hj⟩
  have hbx : y₀ ∈ protoBase T j x := by
    obtain ⟨p, hp, hpe, -⟩ := hx y₀ hb (by
      change ‖protoNrm ax c₀‖ < 1
      rw [hn₀, norm_zero]; exact one_pos)
    have h1 : protoExt T j x (p, 0) = y₀ := by
      have h2 : protoNrm (protoAxis T b ⟨j, hj⟩) (protoCross T b y₀) = 0 := hn₀
      rwa [h2] at hpe
    rw [protoExt_zero hp] at h1
    rwa [← Subtype.ext h1]
  obtain ⟨u, hu, hchg⟩ := protoExt_change hbx hy₀
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  refine ⟨u⁻¹, by rw [norm_inv, hu, inv_one], fun z hz hzn => ?_⟩
  have hν : ‖u⁻¹ * z‖ = ‖z‖ := by rw [norm_mul, norm_inv, hu, inv_one, one_mul]
  let c := protoPt ax (u⁻¹ * z) (protoTan ax c₀)
  have hc : c ∈ (protoCross T b).target := pbn_pt_target.mpr ⟨by rw [hν]; exact hzn, hτ⟩
  have hys := (protoCross T b).map_target hc
  have hyc : protoCross T b ((protoCross T b).symm c) = c := (protoCross T b).right_inv hc
  obtain ⟨p, hp, hpe, hps⟩ := hx _ hys (by
    rw [hyc]
    change ‖protoNrm ax c‖ < 1
    rw [protoNrm_pt, hν]; exact hz)
  have hpy : p = y₀ := by
    apply Subtype.ext
    rw [hps, hyc]
    change (protoCross T b).symm (protoOnAxis ax (protoTan ax c)) = y₀
    rw [protoTan_pt, ← pbn_pt_zero, hc₀']
    exact (protoCross T b).left_inv hb
  have key : protoExt T j a (y₀, z) = (protoCross T b).symm c := by
    rw [← hpe, hpy, hyc]
    change _ = protoExt T j x (y₀, protoNrm ax c)
    rw [protoNrm_pt, hchg _ (by rw [hν]; exact hz.le), mul_inv_cancel_left₀ hu0]
  rw [key]
  exact ⟨hys, hyc⟩

/-- The crossing model in coordinates normal to and along an axis. -/
theorem pbn_crossing_form {b : B.crossings} (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b)
    (a : Bool) : ∃ (m : G) (c : ℝ), 0 ≤ c ∧
      ContinuousOn (fun q : ℂ × ℂ => H.liftPoint (protoPt a q.1 q.2))
        {q | protoPt a q.1 q.2 ∈ protoDom T b} ∧
      (∀ ν τ : ℂ, protoPt a ν τ ∈ protoDom T b →
        H.liftPoint (protoPt a (ν + ⟨0, 2 * Real.pi⟩) τ) = m • H.liftPoint (protoPt a ν τ)) ∧
      (∀ ν τ : ℂ, H.value (protoPt a (ν + ⟨0, 2 * Real.pi⟩) τ) =
        ρ m (H.value (protoPt a ν τ))) ∧
      (∀ ν ν' τ : ℂ, dist (H.value (protoPt a ν τ)) (H.value (protoPt a ν' τ)) =
        Metric.translationLength (ρ m) / (2 * Real.pi) * |ν.im - ν'.im|) ∧
      ∀ ν τ τ' : ℂ, dist (H.value (protoPt a ν τ)) (H.value (protoPt a ν τ')) =
        c * |τ.im - τ'.im| := by
  have hpi := Real.two_pi_pos
  have hcont : ContinuousOn H.liftPoint (protoDom T b) := H.continuous_lift
  cases a
  · refine ⟨H.meridian₁, Metric.translationLength (ρ H.meridian₂) / (2 * Real.pi),
      div_nonneg (Metric.translationLength_nonneg _) hpi.le, ?_, ?_, ?_, ?_, ?_⟩
    · refine hcont.comp (f := fun q : ℂ × ℂ => protoPt false q.1 q.2) ?_ fun q hq => hq
      exact continuousOn_id
    · intro ν τ h
      exact (H.shifts (ν, τ) h.1 h.2).1
    · intro ν τ
      have := H.equivariant 1 0 ν.im τ.im
      simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero, zpow_one, zpow_zero]
        at this
      simpa [PrototypeCrossingModel.value, protoPt] using this
    · intro ν ν' τ
      have := H.speed₁ ν.im ν'.im τ.im
      simp only [PrototypeCrossingModel.value, protoPt, Bool.false_eq_true, if_false]
      rw [this]; ring
    · intro ν τ τ'
      have := H.speed₂ ν.im τ.im τ'.im
      simp only [PrototypeCrossingModel.value, protoPt, Bool.false_eq_true, if_false]
      rw [this]; ring
  · refine ⟨H.meridian₂, Metric.translationLength (ρ H.meridian₁) / (2 * Real.pi),
      div_nonneg (Metric.translationLength_nonneg _) hpi.le, ?_, ?_, ?_, ?_, ?_⟩
    · refine hcont.comp (f := fun q : ℂ × ℂ => protoPt true q.1 q.2) ?_ fun q hq => hq
      exact (continuous_snd.prodMk continuous_fst).continuousOn
    · intro ν τ h
      exact (H.shifts (τ, ν) h.1 h.2).2
    · intro ν τ
      have := H.equivariant 0 1 τ.im ν.im
      simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero, zpow_one, zpow_zero]
        at this
      simpa [PrototypeCrossingModel.value, protoPt] using this
    · intro ν ν' τ
      have := H.speed₂ τ.im ν.im ν'.im
      simp only [PrototypeCrossingModel.value, protoPt, if_true]
      rw [this]; ring
    · intro ν τ τ'
      have := H.speed₁ τ.im τ'.im ν.im
      simp only [PrototypeCrossingModel.value, protoPt, if_true]
      rw [this]; ring

theorem pbn_value_congr {b : B.crossings} (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b)
    (a : Bool) {ν ν' τ : ℂ} (h : ν.im = ν'.im) :
    H.value (protoPt a ν τ) = H.value (protoPt a ν' τ) := by
  cases a <;> simp [PrototypeCrossingModel.value, protoPt, h]

-- The local model near a base point

theorem pbn_tan_smooth (a : Bool) : ContDiff ℝ 1 (protoTan a) := by
  cases a
  · exact contDiff_snd
  · exact contDiff_fst

theorem pbn_nrm_smooth (a : Bool) : ContDiff ℝ 1 (protoNrm a) := by
  cases a
  · exact contDiff_fst
  · exact contDiff_snd

/-- Smoothness of the crossing coordinates along the base for a fixed normal coordinate. -/
theorem pbn_cross_smooth (P : PrototypeTubeDiskPatch (G := G) T π) {b : B.crossings} {p₀ w : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) (hw : 0 ≤ w.re)
    (hs : pbnPoint P (p₀, w) ∈ (protoCross T b).source) :
    ContDiffAt ℝ 1 (fun p : ℂ => protoCross T b (pbnPoint P (p, w))) p₀ := by
  letI := T.ambientCharts
  letI := T.ambientComplex
  have h1 := pbnPoint_smooth P (q := (p₀, w)) hp₀ hw
  have h2 : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) (⊤ : ℕ∞) (T.crossingChart b).chart
      (T.crossingChart b).chart.source :=
    (T.crossingChart b).holo.contMDiffOn (T.crossingChart b).chart.open_source
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (⊤ : ℕ∞) (protoCross T b)
      (pbnPoint P (p₀, w)) :=
    (h2.restrictScalars ℝ).contMDiffAt ((T.crossingChart b).chart.open_source.mem_nhds hs)
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (⊤ : ℕ∞) (fun p : ℂ => ((p, w) : ℂ × ℂ)) p₀ :=
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  have h5 := (h3.comp p₀ (h1.comp p₀ h4)).contDiffAt
  exact h5.of_le (by exact_mod_cast le_top)

theorem pbn_foot_continuousAt (P : PrototypeTubeDiskPatch (G := G) T π) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) :
    ContinuousAt (fun p : ℂ => ((P.chart.symm p : B.component P.component) : C.analyticSpace))
      p₀ :=
  continuous_subtype_val.continuousAt.comp (P.chart.continuousAt_symm (P.chart_domain hp₀))

/-- Local Lipschitz bound on a ball for a `C¹` function. -/
theorem pbn_local_lipschitz {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℂ → W}
    {p₀ : ℂ} (hf : ContDiffAt ℝ 1 f p₀) : ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, dist (f p) (f p') ≤ K * dist p p' := by
  obtain ⟨K, t, ht, hLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨r, hr, K, K.2, fun p hp p' hp' => hLip.dist_le_mul p (hball hp) p' (hball hp')⟩

theorem pbn_crossing_local (hπ : IsQuotientCoveringMap π G)
    (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {U : ℂ → ℂ → Z} (hU : ∀ p ∈ Metric.ball P.center P.outerRadius,
      PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p)) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) {b : B.crossings}
    (hb : ((P.chart.symm p₀ : B.component P.component) : C.analyticSpace) ∈
      (protoCross T b).source) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧
      ∃ (A : ℂ → ℝ → Z) (s : ℂ → ℝ) (K : ℝ), 0 ≤ K ∧
        (∀ p ∈ Metric.ball p₀ r, s p ∈ Icc (0 : ℝ) 1) ∧
        (∀ p ∈ Metric.ball p₀ r, ∀ θ θ' : ℝ, dist (A p θ) (A p θ') =
          Metric.translationLength (ρ P.meridian) / (2 * Real.pi) * |θ - θ'|) ∧
        (∀ p ∈ Metric.ball p₀ r, ∀ θ : ℝ, A p (θ + 2 * Real.pi) = ρ P.meridian (A p θ)) ∧
        (∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ θ : ℝ,
          dist (A p θ) (A p' θ) ≤ K * dist p p') ∧
        (∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, |s p - s p'| ≤ K * dist p p') ∧
        ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 < w.re → Real.exp (-w.re) < V.innerRadius →
          prototypeSection T k V (L p w) = catZeroGeodesic (A p w.im) (U p w) (s p) := by
  have hj : b.1 ∈ B.component P.component := by
    by_contra hcon
    exact protoCross_absent hcon hb (P.chart.symm p₀).2
  have hR := pbn_radii V
  have hin := V.inner_small
  have hinp := V.inner_pos
  have hinj : Function.Injective C.inclusion := protoIncl_embedding.injective
  -- the axis, the radii and the crossing model
  let ax := protoAxis T b ⟨P.component, hj⟩
  have hrnp : 0 < pbnRadN T b ax := pbnRadN_pos b ax
  have hrtp : 0 < pbnRadT T b ax := pbnRadT_pos b ax
  have hms : V.modelRadius < protoRad₁ T b / 2 ∧ V.modelRadius < protoRad₂ T b / 2 :=
    V.model_small_crossing b
  have hrn : V.innerRadius < pbnRadN T b ax := by
    unfold pbnRadN
    split_ifs
    · linarith [hms.2, protoRad₂_pos T b]
    · linarith [hms.1, protoRad₁_pos T b]
  obtain ⟨m, ct, hct, hHc, hHs, hHv, hHd, hHt⟩ := pbn_crossing_form (V.crossing b) ax
  -- a reference height
  let t₁ : ℝ := diskLogRadius V.innerRadius + 1
  have ht₁ : Real.exp (-t₁) < V.innerRadius :=
    (protoAux_logRadius_lt hinp).mp (lt_add_one _)
  have ht₁0 : 0 < t₁ := by
    by_contra hcon
    have h1 : (1 : ℝ) ≤ Real.exp (-t₁) := Real.one_le_exp (by linarith)
    linarith [hR.1]
  let w₁ : ℂ := ⟨t₁, 0⟩
  let z₁ : ℂ := ksLogPolarPoint w₁.re w₁.im
  have hz₁ : z₁ ≠ 0 := protoAux_logPolar_ne _ _
  have hz₁n : ‖z₁‖ = Real.exp (-t₁) := protoAux_logPolar_norm _ _
  -- the crossing coordinates at the reference height
  let κ : ℂ → ℂ × ℂ := fun p => protoCross T b (pbnPoint P (p, w₁))
  let τ : ℂ → ℂ := fun p => protoTan ax (κ p)
  let υ : ℂ → ℂ := fun p => protoNrm ax (κ p) / z₁
  have hfib : ∀ p ∈ Metric.ball P.center P.outerRadius,
      ((P.chart.symm p : B.component P.component) : C.analyticSpace) ∈ (protoCross T b).source →
      ‖υ p‖ = 1 ∧ τ p ≠ 0 ∧ ‖τ p‖ < pbnRadT T b ax ∧ ∀ w : ℂ, 0 < w.re →
        Real.exp (-w.re) < V.innerRadius → pbnPoint P (p, w) ∈ (protoCross T b).source ∧
          protoCross T b (pbnPoint P (p, w)) =
            protoPt ax (υ p * ksLogPolarPoint w.re w.im) (τ p) := by
    intro p hp hpb
    obtain ⟨u, hu, hfu⟩ := pbn_cross_fiber (pbn_patch_base P hp).1 hj hpb
    have hz : ∀ w : ℂ, 0 < w.re → Real.exp (-w.re) < V.innerRadius →
        pbnPoint P (p, w) ∈ (protoCross T b).source ∧ protoCross T b (pbnPoint P (p, w)) =
          protoPt ax (u * ksLogPolarPoint w.re w.im)
            (protoTan ax (protoCross T b (P.chart.symm p : B.component P.component))) :=
      fun w hw hwr => hfu _ (pbn_logPolar_norm_lt hw) (by
        rw [protoAux_logPolar_norm]; exact hwr.trans hrn)
    have h1 := (hz w₁ ht₁0 ht₁).2
    have hτ : τ p = protoTan ax (protoCross T b (P.chart.symm p : B.component P.component)) := by
      simp only [τ, κ]; rw [h1, protoTan_pt]
    have hυ : υ p = u := by
      simp only [υ, κ]; rw [h1, protoNrm_pt]; exact mul_div_cancel_right₀ u hz₁
    have hn₀ : protoNrm ax (protoCross T b (P.chart.symm p : B.component P.component)) = 0 :=
      (protoCross_component b ⟨P.component, hj⟩ hpb).mp (P.chart.symm p).2
    refine ⟨by rw [hυ]; exact hu, fun h0 => ?_, ?_, ?_⟩
    · have h2 := protoGeo_center hj (P.chart.symm p).2 hpb (by rw [← h0]; exact hτ.symm)
      exact (pbn_patch_base P hp).2 (by rw [h2]; exact b.2)
    · have h3 := (protoCross T b).map_source hpb
      rw [← pbn_pt_eta ax (protoCross T b _), hn₀] at h3
      rw [hτ]; exact (pbn_pt_target.mp h3).2
    · rw [hτ, hυ]; exact hz
  obtain ⟨hυ₀, hτ₀, -, hpt₀⟩ := hfib p₀ hp₀ hb
  have hυ₀' : υ p₀ ≠ 0 := fun h => by rw [h, norm_zero] at hυ₀; exact zero_ne_one hυ₀
  have hκs : ContDiffAt ℝ 1 κ p₀ :=
    pbn_cross_smooth P hp₀ ht₁0.le (hpt₀ w₁ ht₁0 ht₁).1
  have hτs : ContDiffAt ℝ 1 τ p₀ := (pbn_tan_smooth ax).contDiffAt.comp p₀ hκs
  have hυs : ContDiffAt ℝ 1 υ p₀ := by
    have h1 : ContDiffAt ℝ 1 (fun p => protoNrm ax (κ p)) p₀ :=
      (pbn_nrm_smooth ax).contDiffAt.comp p₀ hκs
    have h2 := h1.mul (contDiffAt_const (c := z₁⁻¹))
    simpa only [υ, div_eq_mul_inv] using h2
  -- logarithmic coordinates
  have hlog : ∀ {f : ℂ → ℂ}, ContDiffAt ℝ 1 f p₀ → f p₀ ≠ 0 →
      ContDiffAt ℝ 1 (fun p => Complex.log (f p / f p₀)) p₀ := by
    intro f hf hf0
    have h1 : ContDiffAt ℝ 1 (fun p => f p / f p₀) p₀ := by
      have h2 := hf.mul (contDiffAt_const (c := (f p₀)⁻¹))
      simpa only [div_eq_mul_inv] using h2
    have h3 : ContDiffAt ℝ 1 Complex.log (f p₀ / f p₀) := by
      rw [div_self hf0]
      exact (Complex.contDiffAt_log (n := 1) Complex.one_mem_slitPlane).restrict_scalars ℝ
    exact ContDiffAt.comp (f := fun p => f p / f p₀) p₀ h3 h1
  obtain ⟨l₀, hl₀, -⟩ := protoAux_logPolar_surj hτ₀
  obtain ⟨β₀, hβ₀⟩ := pbn_unit_angle hυ₀
  let lam : ℂ → ℂ := fun p => l₀ - (starRingEnd ℂ) (Complex.log (τ p / τ p₀))
  let β : ℂ → ℝ := fun p => β₀ + (Complex.log (υ p / υ p₀)).im
  have hlams : ContDiffAt ℝ 1 lam p₀ :=
    contDiffAt_const.sub (Complex.conjCLE.contDiff.contDiffAt.comp p₀ (hlog hτs hτ₀))
  have hβs : ContDiffAt ℝ 1 β p₀ :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp p₀ (hlog hυs hυ₀'))
  let s : ℂ → ℝ := fun p => V.χ (Real.exp (-(lam p).re) / pbnRadT T b ax)
  have hss : ContDiffAt ℝ 1 s p₀ := by
    have h1 : ContDiffAt ℝ 1 (fun p => Real.exp (-(lam p).re) / pbnRadT T b ax) p₀ := by
      have h2 : ContDiffAt ℝ 1 (fun p => (lam p).re) p₀ :=
        Complex.reCLM.contDiff.contDiffAt.comp p₀ hlams
      exact (h2.neg.exp).div_const _
    have h3 : ContDiff ℝ 1 V.χ := V.χ_smooth.of_le (by exact_mod_cast le_top)
    exact h3.contDiffAt.comp p₀ h1
  have hlamlog : ∀ p, τ p ≠ 0 → ksLogPolarPoint (lam p).re (lam p).im = τ p := by
    intro p hp
    have h1 : Complex.exp (Complex.log (τ p / τ p₀)) = τ p / τ p₀ :=
      Complex.exp_log (div_ne_zero hp hτ₀)
    have h2 : (-((lam p).re : ℂ) + ((lam p).im : ℂ) * Complex.I) =
        (-(l₀.re : ℂ) + (l₀.im : ℂ) * Complex.I) + Complex.log (τ p / τ p₀) := by
      apply Complex.ext <;> simp [lam] <;> ring
    unfold ksLogPolarPoint at hl₀ ⊢
    rw [h2, Complex.exp_add, h1, hl₀]
    field_simp
  have hβrot : ∀ p, ‖υ p‖ = 1 → ∀ w : ℂ, υ p * ksLogPolarPoint w.re w.im =
      ksLogPolarPoint (w + ⟨0, β p⟩).re (w + ⟨0, β p⟩).im := by
    intro p hp w
    have hne : υ p ≠ 0 := fun h => by rw [h, norm_zero] at hp; exact zero_ne_one hp
    have h1 : Complex.exp (Complex.log (υ p / υ p₀)) = υ p / υ p₀ :=
      Complex.exp_log (div_ne_zero hne hυ₀')
    have h2 : (Complex.log (υ p / υ p₀)).re = 0 := by
      rw [Complex.log_re, norm_div, hp, hυ₀, div_one, Real.log_one]
    have h3 := hβ₀ w
    have h4 : (-(((w + ⟨0, β p⟩ : ℂ).re : ℝ) : ℂ) +
        (((w + ⟨0, β p⟩ : ℂ).im : ℝ) : ℂ) * Complex.I) =
        (-(((w + ⟨0, β₀⟩ : ℂ).re : ℝ) : ℂ) + (((w + ⟨0, β₀⟩ : ℂ).im : ℝ) : ℂ) * Complex.I) +
          Complex.log (υ p / υ p₀) := by
      apply Complex.ext <;> simp [β, h2] <;> ring
    unfold ksLogPolarPoint at h3 ⊢
    rw [h4, Complex.exp_add _ (Complex.log (υ p / υ p₀)), h1, ← h3]
    field_simp
  -- a common neighbourhood
  obtain ⟨r₁, hr₁, K₁, hK₁, hLip₁⟩ := pbn_local_lipschitz hlams
  obtain ⟨r₂, hr₂, K₂, hK₂, hLip₂⟩ := pbn_local_lipschitz hβs
  obtain ⟨r₃, hr₃, K₃, hK₃, hLip₃⟩ := pbn_local_lipschitz hss
  obtain ⟨r₄, hr₄, hball₄⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p₀ hp₀
  obtain ⟨r₅, hr₅, hball₅⟩ := Metric.mem_nhds_iff.mp
    ((pbn_foot_continuousAt P hp₀).preimage_mem_nhds ((protoCross T b).open_source.mem_nhds hb))
  let r := min (min r₁ r₂) (min r₃ (min r₄ r₅))
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (lt_min hr₄ hr₅))
  have b1 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₂ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₄ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b5 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₅ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbP : Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius := b4.trans hball₄
  have hfib' := fun p (hp : p ∈ Metric.ball p₀ r) => hfib p (hbP hp) (hball₅ (b5 hp))
  -- the lift through the crossing model
  let W : ℂ → ℂ → ℂ × ℂ := fun p w => protoPt ax (w + ⟨0, β p⟩) (lam p)
  have hlamn : ∀ p ∈ Metric.ball p₀ r, Real.exp (-(lam p).re) < pbnRadT T b ax := fun p hp => by
    have h1 := hfib' p hp
    rw [← protoAux_logPolar_norm (lam p).re (lam p).im, hlamlog p h1.2.1]
    exact h1.2.2.1
  have hWd : ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, Real.exp (-w.re) < V.innerRadius →
      W p w ∈ protoDom T b := fun p hp w hw =>
    pbn_pt_dom.mpr ⟨by simpa using hw.trans hrn, hlamn p hp⟩
  have hWπ : ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 < w.re → Real.exp (-w.re) < V.innerRadius →
      π (L p w) = π ((V.crossing b).liftPoint (W p w)) := by
    intro p hp w hw hwr
    apply hinj
    obtain ⟨h1, h2, -, h3⟩ := hfib' p hp
    rw [hL3 p (hbP hp) w hw.le, protoCrossing_proj (V.crossing b) (hWd p hp w hwr), pbn_pt_log,
      ← hβrot p h1 w, hlamlog p h2, ← (h3 w hw hwr).2]
    exact ((protoCross T b).left_inv (h3 w hw hwr).1).symm
  let T₀ : ℝ := diskLogRadius V.innerRadius
  have hT₀ : ∀ w : ℂ, T₀ < w.re ↔ Real.exp (-w.re) < V.innerRadius := fun w =>
    protoAux_logRadius_lt hinp
  have hT₀p : ∀ w : ℂ, Real.exp (-w.re) < V.innerRadius → 0 < w.re := fun w hw => by
    by_contra hcon
    have h1 : (1 : ℝ) ≤ Real.exp (-w.re) := Real.one_le_exp (by linarith)
    linarith [hR.1]
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall p₀ r
  have hec : Continuous e := OpenPartialHomeomorph.continuous_univBall _ _
  have het : e.target = Metric.ball p₀ r := OpenPartialHomeomorph.univBall_target _ hr
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hem : ∀ x, e x ∈ Metric.ball p₀ r := fun x => by
    rw [← het]; exact e.map_source (by rw [hes]; trivial)
  have hEc := protoAux_E_continuous T₀
  have hEr : ∀ y, Real.exp (-(protoAux_E T₀ y).re) < V.innerRadius := fun y =>
    (hT₀ _).mp (protoAux_E_re T₀ y)
  have hlamc : Continuous fun x => lam (e x) := by
    have h1 : ContinuousOn lam (Metric.ball p₀ r) := by
      have h2 : LipschitzOnWith K₁.toNNReal lam (Metric.ball p₀ r) :=
        LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => by
          rw [Real.coe_toNNReal _ hK₁]; exact hLip₁ p (b1 hp) p' (b1 hp')
      exact h2.continuousOn
    exact h1.comp_continuous hec hem
  have hβc : Continuous fun x => β (e x) := by
    have h1 : ContinuousOn β (Metric.ball p₀ r) := by
      have h2 : LipschitzOnWith K₂.toNNReal β (Metric.ball p₀ r) :=
        LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => by
          rw [Real.coe_toNNReal _ hK₂]; exact hLip₂ p (b2 hp) p' (b2 hp')
      exact h2.continuousOn
    exact h1.comp_continuous hec hem
  obtain ⟨h₀, hh₀⟩ := protoAux_lift_deck hπ
    (F := fun q : ℂ × ℂ => (V.crossing b).liftPoint (W (e q.1) (protoAux_E T₀ q.2)))
    (F' := fun q : ℂ × ℂ => L (e q.1) (protoAux_E T₀ q.2))
    (by
      have h1 : Continuous fun q : ℂ × ℂ =>
          ((protoAux_E T₀ q.2 + ⟨0, β (e q.1)⟩, lam (e q.1)) : ℂ × ℂ) :=
        ((hEc.comp continuous_snd).add
          (pbn_mk_continuous continuous_const (hβc.comp continuous_fst))).prodMk
          (hlamc.comp continuous_fst)
      exact hHc.comp_continuous h1 fun q => hWd _ (hem q.1) _ (hEr q.2))
    (hL2.comp_continuous (f := fun q : ℂ × ℂ => ((e q.1, protoAux_E T₀ q.2) : ℂ × ℂ))
      ((hec.comp continuous_fst).prodMk (hEc.comp continuous_snd)) fun q =>
        ⟨hbP (hem q.1), (hT₀p _ (hEr q.2)).le⟩)
    (fun q => hWπ _ (hem q.1) _ (hT₀p _ (hEr q.2)) (hEr q.2))
  have hdeck : ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, Real.exp (-w.re) < V.innerRadius →
      L p w = h₀ • (V.crossing b).liftPoint (W p w) := by
    intro p hp w hw
    have h1 := hh₀ (e.symm p, protoAux_L T₀ w)
    simp only [protoAux_E_L ((hT₀ w).mpr hw), e.right_inv (by rw [het]; exact hp)] at h1
    exact h1
  -- the monodromy
  have hmon : P.meridian * h₀ = h₀ * m := by
    have hp := Metric.mem_ball_self (x := p₀) hr
    have h1 := hdeck p₀ hp w₁ ht₁
    have h2 := hdeck p₀ hp (w₁ + ⟨0, 2 * Real.pi⟩) (by simpa using ht₁)
    have h3 : W p₀ (w₁ + ⟨0, 2 * Real.pi⟩) =
        protoPt ax (w₁ + ⟨0, β p₀⟩ + ⟨0, 2 * Real.pi⟩) (lam p₀) := by
      simp only [W]; rw [pbn_shift_assoc]
    rw [hL4 p₀ hp₀ w₁ ht₁0.le, h1, h3, hHs _ _ (hWd p₀ hp w₁ ht₁), smul_smul, smul_smul] at h2
    exact protoAux_smul_cancel hπ h2
  have hconj : ρ P.meridian = ρ h₀ * ρ m * (ρ h₀)⁻¹ := by
    rw [← map_mul, ← hmon, map_mul, mul_assoc, mul_inv_cancel, mul_one]
  have htl : Metric.translationLength (ρ P.meridian) = Metric.translationLength (ρ m) := by
    rw [hconj]; exact Metric.translationLength_conj _ _
  have hmon' : ∀ z : Z, ρ P.meridian (ρ h₀ z) = ρ h₀ (ρ m z) := fun z => by
    have h1 : ρ (P.meridian * h₀) z = ρ (h₀ * m) z := by rw [hmon]
    rw [map_mul, map_mul] at h1
    exact h1
  let A : ℂ → ℝ → Z := fun p θ =>
    ρ h₀ ((V.crossing b).value (protoPt ax (⟨0, θ + β p⟩ : ℂ) (lam p)))
  refine ⟨r, hr, hbP, A, s, max (ct * K₁ +
    Metric.translationLength (ρ m) / (2 * Real.pi) * K₂) K₃, le_max_of_le_right hK₃,
    fun p _ => V.χ_range _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ θ θ'
    simp only [A]
    rw [IsometryEquiv.dist_eq, hHd, htl]
    congr 2
    simp
  · intro p _ θ
    simp only [A]
    rw [hmon', ← hHv]
    congr 1
    refine pbn_value_congr _ _ ?_
    simp only [Complex.add_im]; ring
  · intro p hp p' hp' θ
    simp only [A]
    rw [IsometryEquiv.dist_eq]
    refine (dist_triangle _
      ((V.crossing b).value (protoPt ax (⟨0, θ + β p'⟩ : ℂ) (lam p))) _).trans ?_
    rw [hHd, hHt]
    have h1 := hLip₁ p (b1 hp) p' (b1 hp')
    have h2 := hLip₂ p (b2 hp) p' (b2 hp')
    have h3 : |(lam p).im - (lam p').im| ≤ K₁ * dist p p' :=
      (diskExhaustion_imDist _ _).trans h1
    have h4 : |(⟨0, θ + β p⟩ : ℂ).im - (⟨0, θ + β p'⟩ : ℂ).im| ≤ K₂ * dist p p' := by
      rw [Real.dist_eq] at h2
      simpa using h2
    have h5 : 0 ≤ Metric.translationLength (ρ m) / (2 * Real.pi) :=
      div_nonneg (Metric.translationLength_nonneg _) Real.two_pi_pos.le
    calc _ ≤ Metric.translationLength (ρ m) / (2 * Real.pi) * (K₂ * dist p p') +
          ct * (K₁ * dist p p') := add_le_add (mul_le_mul_of_nonneg_left h4 h5)
            (mul_le_mul_of_nonneg_left h3 hct)
      _ = (ct * K₁ + Metric.translationLength (ρ m) / (2 * Real.pi) * K₂) * dist p p' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · intro p hp p' hp'
    have h1 := hLip₃ p (b3 hp) p' (b3 hp')
    rw [Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro p hp w hw hwr
    rw [pbn_value_crossing hπ V P hL2 hL3 hL4 (hbP hp) (hU p (hbP hp)) hj hw hwr
      (hWd p hp w hwr) (hdeck p hp w hwr)]
    simp only [A, s, W]
    rw [pbn_pt_ratio]
    congr 2
    refine pbn_value_congr _ _ ?_
    simp

/-- Near a base point off the crossing charts the prototype is the harmonic extension. -/
theorem pbn_away_local (hπ : IsQuotientCoveringMap π G)
    (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {U : ℂ → ℂ → Z} (hU : ∀ p ∈ Metric.ball P.center P.outerRadius,
      PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p)) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius)
    (haway : ∀ b : B.crossings, ((P.chart.symm p₀ : B.component P.component) :
      C.analyticSpace) ∉ (protoCross T b).source) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧
      ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 < w.re → Real.exp (-w.re) < V.innerRadius →
        prototypeSection T k V (L p w) = U p w := by
  let D : B.crossings → Set (ℂ × ℂ) := fun b =>
    Metric.closedBall 0 (3 / 4 * protoRad₁ T b) ×ˢ Metric.closedBall 0 (3 / 4 * protoRad₂ T b)
  have hDt : ∀ b, D b ⊆ (protoCross T b).target := fun b c hc => by
    rw [protoCross_target]
    have h1 := protoRad₁_pos T b
    have h2 := protoRad₂_pos T b
    exact ⟨Metric.closedBall_subset_ball (by linarith) hc.1,
      Metric.closedBall_subset_ball (by linarith) hc.2⟩
  let K : B.crossings → Set C.analyticSpace := fun b => (protoCross T b).symm '' D b
  have hKc : ∀ b, IsClosed (K b) := fun b =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((protoCross T b).continuousOn_symm.mono (hDt b))).isClosed
  have hKs : ∀ b, K b ⊆ (protoCross T b).source := by
    rintro b _ ⟨c, hc, rfl⟩
    exact (protoCross T b).map_target (hDt b hc)
  have hfin : Finite B.crossings := (protoCrossings_finite T).to_subtype
  have hN : IsOpen (⋂ b, (K b)ᶜ) := isOpen_iInter_of_finite fun b => (hKc b).isOpen_compl
  have hN₀ : ((P.chart.symm p₀ : B.component P.component) : C.analyticSpace) ∈ ⋂ b, (K b)ᶜ :=
    mem_iInter.mpr fun b h => haway b (hKs b h)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p₀ hp₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    ((pbn_foot_continuousAt P hp₀).preimage_mem_nhds (hN.mem_nhds hN₀))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁,
    fun p hp w hw hwr => ?_⟩
  have hpP := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hp)
  have hpN := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hp)
  by_cases hex : ∃ b : B.crossings, ((P.chart.symm p : B.component P.component) :
      C.analyticSpace) ∈ (protoCross T b).source
  swap
  · push Not at hex
    exact pbn_value_away hπ V P hL2 hL3 hL4 hpP (hU p hpP) hex hw hwr
  obtain ⟨b, hb⟩ := hex
  have hj : b.1 ∈ B.component P.component := by
    by_contra hcon
    exact protoCross_absent hcon hb (P.chart.symm p).2
  let ax := protoAxis T b ⟨P.component, hj⟩
  have hms : V.modelRadius < protoRad₁ T b / 2 ∧ V.modelRadius < protoRad₂ T b / 2 :=
    V.model_small_crossing b
  have hin := V.inner_small
  have hrn : V.innerRadius < pbnRadN T b ax := by
    unfold pbnRadN
    split_ifs
    · linarith [hms.2, protoRad₂_pos T b]
    · linarith [hms.1, protoRad₁_pos T b]
  obtain ⟨u, hu, hfu⟩ := pbn_cross_fiber (pbn_patch_base P hpP).1 hj hb
  obtain ⟨hys, hyc⟩ := hfu (ksLogPolarPoint w.re w.im) (pbn_logPolar_norm_lt hw) (by
    rw [protoAux_logPolar_norm]; exact hwr.trans hrn)
  have hy : C.inclusion (π (L p w)) = protoExt T P.component P.frameCenter
      (P.chart.symm p, ksLogPolarPoint w.re w.im) := hL3 p hpP w hw.le
  obtain ⟨w₁, hw₁, h, hx⟩ := protoCrossing_reach hπ (V.crossing b) (x := L p w) (by
    rw [hy]; exact hys)
  rw [pbn_value_crossing hπ V P hL2 hL3 hL4 hpP (hU p hpP) hj hw hwr hw₁ hx]
  -- the tangential radius is at least three quarters
  let τ := protoTan ax (protoCross T b (P.chart.symm p : B.component P.component))
  have hn₀ : protoNrm ax (protoCross T b (P.chart.symm p : B.component P.component)) = 0 :=
    (protoCross_component b ⟨P.component, hj⟩ hb).mp (P.chart.symm p).2
  have hτ : 3 / 4 * pbnRadT T b ax < ‖τ‖ := by
    by_contra hcon
    push Not at hcon
    refine mem_iInter.mp hpN b ⟨protoCross T b (P.chart.symm p : B.component P.component), ?_,
      (protoCross T b).left_inv hb⟩
    have h1 := pbn_pt_eta ax (protoCross T b (P.chart.symm p : B.component P.component))
    rw [hn₀] at h1
    rw [← h1]
    have h2 := protoRad₁_pos T b
    have h3 := protoRad₂_pos T b
    change protoPt ax 0 τ ∈ D b
    revert hcon
    cases ax
    · intro hcon
      refine ⟨Metric.mem_closedBall_self (by positivity), ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [pbnRadT, protoPt] using hcon
    · intro hcon
      refine ⟨?_, Metric.mem_closedBall_self (by positivity)⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [pbnRadT, protoPt] using hcon
  have hratio : prototypeTangentialRadius T b ax w₁ = ‖τ‖ / pbnRadT T b ax := by
    have h1 := (protoCrossing_mem_source (V.crossing b) hw₁).2
    have h2 : C.inclusion (π ((V.crossing b).liftPoint w₁)) = protoExt T P.component P.frameCenter
        (P.chart.symm p, ksLogPolarPoint w.re w.im) := by
      rw [← hy, hx, hπ.map_smul]
    rw [h2, hyc] at h1
    have h3 := pbn_pt_eta ax w₁
    have h4 := pbn_pt_log ax (protoNrm ax w₁) (protoTan ax w₁)
    rw [h3, ← h1] at h4
    have h5 := congrArg (protoTan ax) h4
    rw [protoTan_pt, protoTan_pt] at h5
    have h7 : τ = ksLogPolarPoint (protoTan ax w₁).re (protoTan ax w₁).im := h5
    rw [h7, protoAux_logPolar_norm, ← pbn_pt_ratio b ax (protoNrm ax w₁), h3]
  have hrt := pbnRadT_pos (T := T) b ax
  have h34 : prototypeTangentialRadius T b ax w₁ ≥ 3 / 4 := by
    rw [hratio, ge_iff_le, le_div_iff₀ hrt]; exact hτ.le
  change catZeroGeodesic _ (U p w) (V.χ (prototypeTangentialRadius T b ax w₁)) = _
  rw [V.χ_one _ h34, catZeroGeodesic_one]

/-- The local form of the prototype near a base point: geodesic interpolation, with a parameter
constant on normal disks, between a flat family and the harmonic extension. -/
structure PbnLocal (g : Z ≃ᵢ Z) (v U : ℂ → ℂ → Z) (R₀ : ℝ) (p₀ : ℂ) (r : ℝ)
    (A : ℂ → ℝ → Z) (s : ℂ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  range : ∀ p ∈ Metric.ball p₀ r, s p ∈ Icc (0 : ℝ) 1
  flat : ∀ p ∈ Metric.ball p₀ r, ∀ θ θ' : ℝ, dist (A p θ) (A p θ') =
    Metric.translationLength g / (2 * Real.pi) * |θ - θ'|
  equi : ∀ p ∈ Metric.ball p₀ r, ∀ θ : ℝ, A p (θ + 2 * Real.pi) = g (A p θ)
  lipA : ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ θ : ℝ,
    dist (A p θ) (A p' θ) ≤ K * dist p p'
  lips : ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, |s p - s p'| ≤ K * dist p p'
  value : ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 < w.re → Real.exp (-w.re) < R₀ →
    v p w = catZeroGeodesic (A p w.im) (U p w) (s p)

theorem pbn_local_model (hπ : IsQuotientCoveringMap π G)
    (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) (hs : Metric.IsSemisimple (ρ P.meridian))
    {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {U : ℂ → ℂ → Z} (hU : ∀ p ∈ Metric.ball P.center P.outerRadius,
      PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p)) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧
      ∃ (A : ℂ → ℝ → Z) (s : ℂ → ℝ) (K : ℝ),
        PbnLocal (ρ P.meridian) (fun p w => prototypeSection T k V (L p w)) U V.innerRadius
          p₀ r A s K := by
  by_cases hex : ∃ b : B.crossings, ((P.chart.symm p₀ : B.component P.component) :
      C.analyticSpace) ∈ (protoCross T b).source
  · obtain ⟨b, hb⟩ := hex
    obtain ⟨r, hr, hrP, A, s, K, h1, h2, h3, h4, h5, h6, h7⟩ :=
      pbn_crossing_local hπ V P hL2 hL3 hL4 hU hp₀ hb
    exact ⟨r, hr, hrP, A, s, K, h1, h2, h3, h4, h5, h6, h7⟩
  · push Not at hex
    obtain ⟨r, hr, hrP, h⟩ := pbn_away_local hπ V P hL2 hL3 hL4 hU hp₀ hex
    obtain ⟨base, hbase⟩ := hs
    obtain ⟨γ, -, hγ1, hγ2⟩ := diskProto_angular hbase
    refine ⟨r, hr, hrP, fun _ θ => circleReparametrize γ θ, fun _ => 1, 0, le_rfl,
      fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => hγ2, fun _ _ => hγ1, ?_, ?_, ?_⟩
    · intro p _ p' _ θ; simp
    · intro p _ p' _; simp
    · intro p hp w hw hwr
      rw [catZeroGeodesic_one]
      exact h p hp w hw hwr

theorem PbnLocal.shrink {g : Z ≃ᵢ Z} {v U : ℂ → ℂ → Z} {R₀ : ℝ} {p₀ : ℂ} {r r' : ℝ}
    {A : ℂ → ℝ → Z} {s : ℂ → ℝ} {K K' : ℝ} (h : PbnLocal g v U R₀ p₀ r A s K) (hr : r' ≤ r)
    (hK : K ≤ K') : PbnLocal g v U R₀ p₀ r' A s K' := by
  have hb := Metric.ball_subset_ball (x := p₀) hr
  exact ⟨h.nonneg.trans hK, fun p hp => h.range p (hb hp), fun p hp => h.flat p (hb hp),
    fun p hp => h.equi p (hb hp),
    fun p hp p' hp' θ => (h.lipA p (hb hp) p' (hb hp') θ).trans
      (mul_le_mul_of_nonneg_right hK dist_nonneg),
    fun p hp p' hp' => (h.lips p (hb hp) p' (hb hp')).trans
      (mul_le_mul_of_nonneg_right hK dist_nonneg), fun p hp => h.value p (hb hp)⟩

-- Uniform estimates near a base point

theorem pbn_local_dist {g : Z ≃ᵢ Z} {v U Kb : ℂ → ℂ → Z} {R₀ : ℝ} {p₀ : ℂ} {r : ℝ}
    {A : ℂ → ℝ → Z} {s : ℂ → ℝ} {K : ℝ} (hr : 0 < r) (h : PbnLocal g v U R₀ p₀ r A s K)
    (hU : ∀ p ∈ Metric.ball p₀ r, PbnExt g (Kb p) (U p))
    (hUl : ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re →
      dist (U p w) (U p' w) ≤ K * dist p p') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re →
      dist (U p w) (A p w.im) ≤ D := by
  have hp₀ : p₀ ∈ Metric.ball p₀ r := Metric.mem_ball_self hr
  have hσ : 0 ≤ Metric.translationLength g / (2 * Real.pi) :=
    div_nonneg (Metric.translationLength_nonneg _) Real.two_pi_pos.le
  have hflat := pbn_flat_harmonic hσ (h.flat p₀ hp₀)
  have heq : ∀ w : ℂ, 0 ≤ w.re → A p₀ (w + ⟨0, 2 * Real.pi⟩ : ℂ).im = g (A p₀ w.im) :=
    fun w _ => by
      have := h.equi p₀ hp₀ w.im
      simpa using this
  obtain ⟨D₀, hD₀, hD⟩ := pbn_circle_bound (hU p₀ hp₀).harm.1 hflat.1 (hU p₀ hp₀).equi heq
  have hmain : ∀ w : ℂ, 0 ≤ w.re → dist (U p₀ w) (A p₀ w.im) ≤ D₀ := fun w hw =>
    pbn_maxPrinciple (hU p₀ hp₀).harm hflat (hU p₀ hp₀).equi heq (hU p₀ hp₀).grow
      (pbnSubLog_flat hσ (h.flat p₀ hp₀)) hD hw
  refine ⟨D₀ + 2 * (K * r), by have := h.nonneg; positivity, fun p hp w hw => ?_⟩
  have h1 := hUl p hp p₀ hp₀ w hw
  have h2 := h.lipA p₀ hp₀ p hp w.im
  have h3 := dist_triangle4 (U p w) (U p₀ w) (A p₀ w.im) (A p w.im)
  have h4 : K * dist p p₀ ≤ K * r := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hp).le h.nonneg
  rw [dist_comm p₀ p] at h2
  linarith [hmain w hw]

theorem pbn_local_tangential {g : Z ≃ᵢ Z} {v U : ℂ → ℂ → Z} {R₀ : ℝ} {p₀ : ℂ} {r : ℝ}
    {A : ℂ → ℝ → Z} {s : ℂ → ℝ} {K D : ℝ} (h : PbnLocal g v U R₀ p₀ r A s K)
    (hUl : ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re →
      dist (U p w) (U p' w) ≤ K * dist p p')
    (hD : ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re → dist (U p w) (A p w.im) ≤ D)
    {p p' : ℂ} (hp : p ∈ Metric.ball p₀ r) (hp' : p' ∈ Metric.ball p₀ r) {w : ℂ} (hw : 0 < w.re)
    (hwr : Real.exp (-w.re) < R₀) :
    dist (v p w) (v p' w) ≤ (2 * K + K * D) * dist p p' := by
  rw [h.value p hp w hw hwr, h.value p' hp' w hw hwr]
  refine (diskExhaustion_distInterpolate _ _ _ _ (h.range p hp) (h.range p' hp')).trans ?_
  have h1 := h.lipA p hp p' hp' w.im
  have h2 := hUl p hp p' hp' w hw.le
  have h3 := h.lips p hp p' hp'
  have h4 := hD p hp w hw.le
  rw [dist_comm] at h4
  have h5 : |s p - s p'| * dist (A p w.im) (U p w) ≤ K * dist p p' * D :=
    mul_le_mul h3 h4 dist_nonneg (mul_nonneg h.nonneg dist_nonneg)
  calc _ ≤ K * dist p p' + K * dist p p' + K * dist p p' * D := by linarith
    _ = _ := by ring

theorem pbn_local_energy {g : Z ≃ᵢ Z} {v U Kb : ℂ → ℂ → Z} {R₀ : ℝ} {p₀ : ℂ} {r : ℝ}
    {A : ℂ → ℝ → Z} {s : ℂ → ℝ} {K D : ℝ} (h : PbnLocal g v U R₀ p₀ r A s K)
    (hU : ∀ p ∈ Metric.ball p₀ r, PbnExt g (Kb p) (U p))
    (hD : ∀ p ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re → dist (U p w) (A p w.im) ≤ D)
    {p : ℂ} (hp : p ∈ Metric.ball p₀ r) {F : ℂ → Z}
    (hF : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) F)
    (hFc : ContinuousOn F (diskHalfCylinder 1)) (hFv : ∀ w : ℂ, 0 < w.re → F w = v p w)
    {a b : ℝ} (ha : 3 ≤ a) (hab : a < b) (haR : Real.exp (-a) ≤ R₀) :
    ksEnergy 𝓘(ℝ, ℂ) hF (diskCylinderRect a b) ≤ ENNReal.ofReal (circleEnergy g * (b - a) +
      (4 * circleEnergy g + 8 * (4 * D ^ 2 * (8 * Real.pi)))) := by
  have hpi := Real.two_pi_pos
  have hσ : 0 ≤ Metric.translationLength g / (2 * Real.pi) :=
    div_nonneg (Metric.translationLength_nonneg _) hpi.le
  have hJ : (Metric.translationLength g / (2 * Real.pi)) ^ 2 * (2 * Real.pi) = circleEnergy g := by
    unfold circleEnergy
    field_simp
  have hJ0 := pbn_circleEnergy_nonneg g
  have hflat := pbn_flat_harmonic hσ (h.flat p hp)
  have hupper := pbn_energy_upper (hU p hp).harm (hU p hp).equi hσ (h.flat p hp) (h.equi p hp)
    (hD p hp) ha hab
  rw [hJ] at hupper
  have hflatE := pbn_flat_energy (h.flat p hp) (hflat.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
    (by linarith : (1 : ℝ) ≤ a) hab.le
  rw [hJ] at hflatE
  refine pbn_energy_interpolate (hflat.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ))
    ((hU p hp).harm.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) hF hFc (h.range p hp)
    (by linarith : (0 : ℝ) < a) (fun w hw => ?_) ?_ hupper
  · have hw0 : 0 < w.re := by linarith [hw.1.1]
    rw [hFv w hw0]
    refine h.value p hp w hw0 (lt_of_lt_of_le ?_ haR)
    exact Real.exp_lt_exp.mpr (by linarith [hw.1.1])
  · rw [hflatE]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ 8 * (4 * D ^ 2 * (8 * Real.pi)) := by have := Real.pi_pos; positivity
    linarith

/-- The slices of the cylinder section, in terms of the extended lift. -/
theorem pbn_slice_data (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) {L : ℂ → ℂ → X}
    (hL1 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 < w.re →
      L p w = P.liftPoint (normalTubeCylinderPoint p w.re w.im))
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hv : PrototypeLocallyLipschitz E π (prototypeSection T k V : X → Z)) {p : ℂ}
    (hp : p ∈ P.disk) :
    (∀ w : ℂ, 0 < w.re → ((P.cylinderSection V).diskSlice ⟨p, hp⟩).ambient w =
      prototypeSection T k V (L p w)) ∧
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1)
      ((P.cylinderSection V).diskSlice ⟨p, hp⟩).ambient ∧
    ContinuousOn ((P.cylinderSection V).diskSlice ⟨p, hp⟩).ambient (diskHalfCylinder 1) := by
  have hpo : p ∈ Metric.ball P.center P.outerRadius :=
    Metric.ball_subset_ball P.radius_lt.le hp
  have hamb : ∀ w : ℂ, 0 < w.re → ((P.cylinderSection V).diskSlice ⟨p, hp⟩).ambient w =
      prototypeSection T k V (L p w) := fun w hw => by
    rw [diskProto_ambient_eq _ (pbn_mem_half.mpr hw), hL1 p hpo w hw]
    rfl
  have hloc : ∀ w ∈ diskHalfCylinder 1, ∃ (W : Set ℂ) (K : NNReal), IsOpen W ∧ w ∈ W ∧
      W ⊆ diskHalfCylinder 1 ∧
      LipschitzOnWith K ((P.cylinderSection V).diskSlice ⟨p, hp⟩).ambient W := by
    intro w hw
    have hw0 := pbn_mem_half.mp hw
    obtain ⟨ε, hε, K, hK, h⟩ := pbn_lift_lipschitz P hL2 hL3 hv hpo hw0.le
    refine ⟨Metric.ball w ε ∩ diskHalfCylinder 1, K.toNNReal, Metric.isOpen_ball.inter
      pbn_half_open, ⟨Metric.mem_ball_self hε, hw⟩, inter_subset_right, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have hy0 := pbn_mem_half.mp hy.2
    have hz0 := pbn_mem_half.mp hz.2
    rw [hamb y hy0, hamb z hz0, Real.coe_toNNReal _ hK]
    have h1 := h (p, y) (p, z) (by
      rw [Prod.dist_eq]; simpa [hε] using hy.1) (by
      rw [Prod.dist_eq]; simpa [hε] using hz.1) hpo hy0.le hpo hz0.le
    rw [Prod.dist_eq] at h1
    simpa using h1
  refine ⟨hamb, hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) pbn_half_open hloc, ?_⟩
  intro w hw
  obtain ⟨W, K, hW, hwW, -, hLip⟩ := hloc w hw
  exact (hLip.continuousOn.continuousAt (hW.mem_nhds hwW)).continuousWithinAt

theorem pbn_log4 : 1 < Real.log 4 := by
  have h1 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  rw [h1]; linarith

/-- The integrated excess is bounded near every base point. -/
theorem pbn_excess_local (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z)) (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) (hs : Metric.IsSemisimple (ρ P.meridian))
    (hv : PrototypeLocallyLipschitz E π (prototypeSection T k V : X → Z))
    {L : ℂ → ℂ → X}
    (hL1 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 < w.re →
      L p w = P.liftPoint (normalTubeCylinderPoint p w.re w.im))
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {p₀ : ℂ} (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ Metric.ball p₀ r, ∀ hp : p ∈ P.disk,
      (∫⁻ t in Ioi (Real.log 4),
        (normalTubeEnergyExcess (P.cylinderSection V) ⟨p, hp⟩ t).toENNReal) ≤
          ENNReal.ofReal c := by
  obtain ⟨U, hU⟩ := pbn_family hk P hs hL2 hL3 hL4
  obtain ⟨r₁, hr₁, hrP₁, A, s, K₁, hloc₁⟩ := pbn_local_model hπ V P hs hL2 hL3 hL4 hU hp₀
  obtain ⟨r₂, hr₂, hrP₂, K₂, hK₂, hUl₂⟩ := pbn_family_lipschitz hk P hL2 hL3 hL4 hU hp₀
  let b₁ : ℝ := max 3 (diskLogRadius V.innerRadius + 1)
  have hb₁3 : 3 ≤ b₁ := le_max_left _ _
  have hb₁R : Real.exp (-b₁) ≤ V.innerRadius :=
    ((protoAux_logRadius_lt V.inner_pos).mp
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))).le
  have hl4 := pbn_log4
  have hl4' : Real.log 4 < 3 := by
    have h1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h1]; linarith [pbn_logTwo_lt_one]
  obtain ⟨r₃, hr₃, hrP₃, K₃, hK₃, hLip⟩ := pbn_lift_uniform P hL2 hL3 hv hp₀
    (pbn_box_compact (Real.log 4) b₁) (fun w hw => by linarith [hw.1.1])
  let r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have b1 : r ≤ r₁ := min_le_left _ _
  have b2 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hloc := hloc₁.shrink b1 (le_max_left K₁ K₂)
  have hUl : ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re →
      dist (U p w) (U p' w) ≤ max K₁ K₂ * dist p p' := fun p hp p' hp' w hw =>
    (hUl₂ p (b2 hp) p' (b2 hp') w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hUr : ∀ p ∈ Metric.ball p₀ r, PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p) :=
    fun p hp => hU p (hrP₂ (b2 hp))
  obtain ⟨D, hD0, hD⟩ := pbn_local_dist (Kb := fun p w => k (L p w)) hr hloc hUr hUl
  have hJ0 := pbn_circleEnergy_nonneg (ρ P.meridian)
  have hpi := Real.pi_pos
  let c₁ : ℝ := 2 * K₃ ^ 2 * (2 * Real.pi) * (b₁ - Real.log 4)
  let c₂ : ℝ := 4 * circleEnergy (ρ P.meridian) + 8 * (4 * D ^ 2 * (8 * Real.pi))
  have hc₁ : 0 ≤ c₁ := by
    have : 0 ≤ b₁ - Real.log 4 := by linarith
    positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨r, hr, c₁ + c₂, by positivity, fun p hp hpd => ?_⟩
  obtain ⟨hamb, hfin, hcont⟩ := pbn_slice_data V P hL1 hL2 hL3 hv hpd
  refine pbn_slice_excess ((P.cylinderSection V).diskSlice ⟨p, hpd⟩) hfin hcont
    (by linarith) (by positivity) fun b hb => ?_
  -- the compact part
  have hE₁ : ksEnergy 𝓘(ℝ, ℂ) hfin (diskCylinderRect (Real.log 4) b₁) ≤ ENNReal.ofReal c₁ := by
    refine pbn_energy_lipschitz hfin (by linarith) (by linarith) fun w hw => ?_
    obtain ⟨ε, hε, h⟩ := hLip w ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
    have hw0 : 0 < w.re := by linarith [hw.1.1]
    refine ⟨Metric.ball w ε ∩ {z : ℂ | 0 < z.re}, Filter.inter_mem (Metric.ball_mem_nhds w hε)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw0), fun y hy z hz => ?_⟩
    rw [hamb y hy.2, hamb z hz.2]
    have h1 := h p (b3 hp) p (b3 hp) y z hy.1 hz.1 (le_of_lt hy.2) (le_of_lt hz.2)
    rwa [dist_self, max_eq_right dist_nonneg] at h1
  have hmono : ∀ {x y : ℝ}, x ≤ y → diskCylinderRect (Real.log 4) x ⊆
      diskCylinderRect (Real.log 4) y := fun hxy w hw =>
    ⟨⟨hw.1.1, hw.1.2.trans_le hxy⟩, hw.2⟩
  change ksEnergy 𝓘(ℝ, ℂ) hfin (diskCylinderRect (Real.log 4) b) ≤
    ENNReal.ofReal (circleEnergy (ρ P.meridian) * (b - Real.log 4) + (c₁ + c₂))
  have hJb : 0 ≤ circleEnergy (ρ P.meridian) * (b - Real.log 4) :=
    mul_nonneg hJ0 (by linarith)
  rcases le_or_gt b b₁ with hbb | hbb
  · have h1 : ksEnergy 𝓘(ℝ, ℂ) hfin (diskCylinderRect (Real.log 4) b) ≤
        ksEnergy 𝓘(ℝ, ℂ) hfin (diskCylinderRect (Real.log 4) b₁) := lintegral_mono_set (hmono hbb)
    exact (h1.trans hE₁).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have hE₂ := pbn_local_energy (Kb := fun p w => k (L p w)) hloc hUr hD hp hfin hcont hamb
      hb₁3 hbb hb₁R
    rw [diskDirichlet_ksEnergy_split hfin (split := b₁) (by linarith) hbb.le]
    refine (add_le_add hE₁ hE₂).trans ?_
    have hJb' : 0 ≤ circleEnergy (ρ P.meridian) * (b - b₁) := mul_nonneg hJ0 (by linarith)
    rw [← ENNReal.ofReal_add hc₁ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : circleEnergy (ρ P.meridian) * (b - b₁) ≤
        circleEnergy (ρ P.meridian) * (b - Real.log 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hJ0
    have h3 : 4 * circleEnergy (ρ P.meridian) + 8 * (4 * D ^ 2 * (8 * Real.pi)) = c₂ := rfl
    linarith

theorem pbn_uniform_excess (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z)) (hss : PrototypePeripheralSemisimple T π ρ)
    (V : PrototypeSectionData (π := π) T k) (P : PrototypeTubeDiskPatch (G := G) T π)
    (hv : PrototypeLocallyLipschitz E π (prototypeSection T k V : X → Z)) :
    (⨆ p : P.disk, ∫⁻ t in Ioi (Real.log 4),
      (normalTubeEnergyExcess (P.cylinderSection V) p t).toENNReal) < ∞ := by
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := pbn_patch_lift hπ P
  have hs := pbn_patch_semisimple hss P hL2 hL3 hL4
  have hcover : ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ Metric.closedBall P.center P.radius, ∀ hp : p ∈ P.disk,
      (∫⁻ t in Ioi (Real.log 4),
        (normalTubeEnergyExcess (P.cylinderSection V) ⟨p, hp⟩ t).toENNReal) ≤
          ENNReal.ofReal c := by
    refine (isCompact_closedBall P.center P.radius).induction_on
      (p := fun A => ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ A, ∀ hp : p ∈ P.disk,
        (∫⁻ t in Ioi (Real.log 4),
          (normalTubeEnergyExcess (P.cylinderSection V) ⟨p, hp⟩ t).toENNReal) ≤
            ENNReal.ofReal c) ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun p hp => absurd hp (notMem_empty p)⟩
    · rintro A A' hAA ⟨c, hc, h⟩
      exact ⟨c, hc, fun p hp => h p (hAA hp)⟩
    · rintro A A' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      refine ⟨max c c', le_max_of_le_left hc, ?_⟩
      rintro p (hp | hp) hpd
      · exact (h p hp hpd).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact (h' p hp hpd).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · intro p₀ hp₀
      obtain ⟨r, hr, c, hc, h⟩ := pbn_excess_local hπ hk V P hs hv hL1 hL2 hL3 hL4
        (Metric.closedBall_subset_ball P.radius_lt hp₀)
      exact ⟨Metric.ball p₀ r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p₀ hr), c, hc, h⟩
  obtain ⟨c, -, h⟩ := hcover
  refine lt_of_le_of_lt (iSup_le fun p => ?_) (ENNReal.ofReal_lt_top (r := c))
  exact h p.1 (Metric.ball_subset_closedBall p.2) p.2

-- Tangential estimates and the weighted integral

theorem pbn_tangential_local (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z)) (V : PrototypeSectionData (π := π) T k)
    (P : PrototypeTubeDiskPatch (G := G) T π) (hs : Metric.IsSemisimple (ρ P.meridian))
    (hv : PrototypeLocallyLipschitz E π (prototypeSection T k V : X → Z))
    {L : ℂ → ℂ → X}
    (hL2 : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2)
      (Metric.ball P.center P.outerRadius ×ˢ {w : ℂ | 0 ≤ w.re}))
    (hL3 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      C.inclusion (π (L p w)) = pbnPoint P (p, w))
    (hL4 : ∀ p ∈ Metric.ball P.center P.outerRadius, ∀ w : ℂ, 0 ≤ w.re →
      L p (w + ⟨0, 2 * Real.pi⟩) = P.meridian • L p w)
    {p₀ : ℂ} (hp₀ : p₀ ∈ Metric.ball P.center P.outerRadius) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ w : ℂ, Real.log 4 < w.re → w.im ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) → ∃ ε : ℝ, 0 < ε ∧
        ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ y : ℂ, dist y w < ε →
          0 < y.re ∧ dist (prototypeSection T k V (L p y)) (prototypeSection T k V (L p' y)) ≤
            Λ * dist p p' := by
  obtain ⟨U, hU⟩ := pbn_family hk P hs hL2 hL3 hL4
  obtain ⟨r₁, hr₁, hrP₁, A, s, K₁, hloc₁⟩ := pbn_local_model hπ V P hs hL2 hL3 hL4 hU hp₀
  obtain ⟨r₂, hr₂, hrP₂, K₂, hK₂, hUl₂⟩ := pbn_family_lipschitz hk P hL2 hL3 hL4 hU hp₀
  let b₀ : ℝ := diskLogRadius V.innerRadius
  have hl4 := pbn_log4
  obtain ⟨r₃, hr₃, hrP₃, K₃, hK₃, hLip⟩ := pbn_lift_uniform P hL2 hL3 hv hp₀
    (diskExhaustion_compactBox (Real.log 4) (b₀ + 1) (-1) (2 * Real.pi + 1))
    (fun w hw => by linarith [hw.1.1])
  let r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have b1 : r ≤ r₁ := min_le_left _ _
  have b2 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : Metric.ball p₀ r ⊆ Metric.ball p₀ r₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hloc := hloc₁.shrink b1 (le_max_left K₁ K₂)
  have hUl : ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ w : ℂ, 0 ≤ w.re →
      dist (U p w) (U p' w) ≤ max K₁ K₂ * dist p p' := fun p hp p' hp' w hw =>
    (hUl₂ p (b2 hp) p' (b2 hp') w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hUr : ∀ p ∈ Metric.ball p₀ r, PbnExt (ρ P.meridian) (fun w => k (L p w)) (U p) :=
    fun p hp => hU p (hrP₂ (b2 hp))
  obtain ⟨D, hD0, hD⟩ := pbn_local_dist (Kb := fun p w => k (L p w)) hr hloc hUr hUl
  refine ⟨r, hr, b2.trans hrP₂, max K₃ (2 * max K₁ K₂ + max K₁ K₂ * D), le_max_of_le_left hK₃,
    fun w hw hwi => ?_⟩
  rcases le_or_gt w.re (b₀ + 1) with hwb | hwb
  · obtain ⟨ε, hε, h⟩ := hLip w ⟨⟨hw.le, hwb⟩, hwi⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun p hp p' hp' y hy => ?_⟩
    have hy0 : 0 < y.re := by
      have h1 := (diskExhaustion_realDist y w).trans_lt (hy.trans_le (min_le_right _ _))
      have h2 := (abs_lt.mp h1).1
      linarith
    refine ⟨hy0, ?_⟩
    have h1 := h p (b3 hp) p' (b3 hp') y y (hy.trans_le (min_le_left _ _))
      (hy.trans_le (min_le_left _ _)) hy0.le hy0.le
    rw [dist_self, max_eq_left dist_nonneg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · refine ⟨1, one_pos, fun p hp p' hp' y hy => ?_⟩
    have h1 := (diskExhaustion_realDist y w).trans_lt hy
    have h2 := (abs_lt.mp h1).1
    have hy0 : 0 < y.re := by linarith
    refine ⟨hy0, ?_⟩
    have h3 := pbn_local_tangential hloc hUl hD hp hp' hy0
      ((protoAux_logRadius_lt V.inner_pos).mp (by change b₀ < y.re; linarith))
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem pbn_cylinder_eta (y : NormalTubeCylinder) :
    normalTubeCylinderPoint ⟨y 0, y 1⟩ (y 2) (y 3) = y := by
  ext i
  fin_cases i <;> simp [normalTubeCylinderPoint]

/-- The two real base directions. -/
def pbnBaseDir (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

/-- The corresponding cylinder coordinates. -/
def pbnBaseIdx (i : Fin 2) : Fin 4 := if i = 0 then 0 else 1

theorem pbn_cylinder_shift (i : Fin 2) (y : NormalTubeCylinder) (t : ℝ) :
    let y' := y + t • (EuclideanSpace.single (pbnBaseIdx i) (1 : ℝ) : NormalTubeCylinder)
    (⟨y' 0, y' 1⟩ : ℂ) = ⟨y 0, y 1⟩ + t • pbnBaseDir i ∧ y' 2 = y 2 ∧ y' 3 = y 3 := by
  fin_cases i
  · refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [pbnBaseIdx, pbnBaseDir]
    · simp [pbnBaseIdx]
    · simp [pbnBaseIdx]
  · refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [pbnBaseIdx, pbnBaseDir]
    · simp [pbnBaseIdx]
    · simp [pbnBaseIdx]

theorem pbn_cylinder_coord_continuous (i : Fin 4) :
    Continuous fun y : NormalTubeCylinder => y i :=
  (EuclideanSpace.proj i : NormalTubeCylinder →L[ℝ] ℝ).continuous

theorem pbn_weighted_parallel (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z)) (hss : PrototypePeripheralSemisimple T π ρ)
    (V : PrototypeSectionData (π := π) T k) (P : PrototypeTubeDiskPatch (G := G) T π)
    (hv : PrototypeLocallyLipschitz E π (prototypeSection T k V : X → Z))
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
      (normalTubeCylinderDomain P.disk) (P.cylinderSection V).lift) :
    (∫⁻ q in P.disk ×ˢ (Ioi (Real.log 4) ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (normalTubeParallelEnergy (f := P.cylinderSection V) hf
        (normalTubeCylinderPoint q.1 q.2.1 q.2.2) / q.2.1 ^ 2)
      ∂(normalTubeBaseArea.prod (volume.prod volume))) < ∞ := by
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := pbn_patch_lift hπ P
  have hs := pbn_patch_semisimple hss P hL2 hL3 hL4
  have hl4 := pbn_log4
  -- a uniform tangential constant over the closed disk
  have hcover : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ p₀ ∈ Metric.closedBall P.center P.radius,
      ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧
      ∀ w : ℂ, Real.log 4 < w.re → w.im ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) → ∃ ε : ℝ, 0 < ε ∧
        ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ y : ℂ, dist y w < ε →
          0 < y.re ∧ dist (prototypeSection T k V (L p y)) (prototypeSection T k V (L p' y)) ≤
            Λ * dist p p' := by
    refine (isCompact_closedBall P.center P.radius).induction_on
      (p := fun A => ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ p₀ ∈ A,
        ∃ r : ℝ, 0 < r ∧ Metric.ball p₀ r ⊆ Metric.ball P.center P.outerRadius ∧
        ∀ w : ℂ, Real.log 4 < w.re → w.im ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) → ∃ ε : ℝ, 0 < ε ∧
          ∀ p ∈ Metric.ball p₀ r, ∀ p' ∈ Metric.ball p₀ r, ∀ y : ℂ, dist y w < ε →
            0 < y.re ∧ dist (prototypeSection T k V (L p y)) (prototypeSection T k V (L p' y)) ≤
              Λ * dist p p') ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun p hp => absurd hp (notMem_empty p)⟩
    · rintro A A' hAA ⟨c, hc, h⟩
      exact ⟨c, hc, fun p hp => h p (hAA hp)⟩
    · rintro A A' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      refine ⟨max c c', le_max_of_le_left hc, ?_⟩
      rintro p₀ (hp | hp)
      · obtain ⟨r, hr, hrP, h1⟩ := h p₀ hp
        refine ⟨r, hr, hrP, fun w hw hwi => ?_⟩
        obtain ⟨ε, hε, h2⟩ := h1 w hw hwi
        exact ⟨ε, hε, fun p hp p' hp' y hy => ⟨(h2 p hp p' hp' y hy).1,
          (h2 p hp p' hp' y hy).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩⟩
      · obtain ⟨r, hr, hrP, h1⟩ := h' p₀ hp
        refine ⟨r, hr, hrP, fun w hw hwi => ?_⟩
        obtain ⟨ε, hε, h2⟩ := h1 w hw hwi
        exact ⟨ε, hε, fun p hp p' hp' y hy => ⟨(h2 p hp p' hp' y hy).1,
          (h2 p hp p' hp' y hy).2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩⟩
    · intro p₀ hp₀
      obtain ⟨r, hr, hrP, Λ, hΛ, h⟩ := pbn_tangential_local hπ hk V P hs hv hL2 hL3 hL4
        (Metric.closedBall_subset_ball P.radius_lt hp₀)
      refine ⟨Metric.ball p₀ (r / 2), mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds p₀ (by positivity)), Λ, hΛ, fun p₁ hp₁ => ?_⟩
      have hsub : Metric.ball p₁ (r / 2) ⊆ Metric.ball p₀ r := fun z hz => by
        rw [Metric.mem_ball] at hz hp₁ ⊢
        have := dist_triangle z p₁ p₀
        linarith
      refine ⟨r / 2, by positivity, hsub.trans hrP, fun w hw hwi => ?_⟩
      obtain ⟨ε, hε, h1⟩ := h w hw hwi
      exact ⟨ε, hε, fun p hp p' hp' y hy => h1 p (hsub hp) p' (hsub hp') y hy⟩
  obtain ⟨Λ, hΛ, hunif⟩ := hcover
  -- the open region in the cylinder
  let base : NormalTubeCylinder → ℂ := fun y => ⟨y 0, y 1⟩
  let fib : NormalTubeCylinder → ℂ := fun y => ⟨y 2, y 3⟩
  have hbase : Continuous base :=
    pbn_mk_continuous (pbn_cylinder_coord_continuous 0) (pbn_cylinder_coord_continuous 1)
  have hfib : Continuous fib :=
    pbn_mk_continuous (pbn_cylinder_coord_continuous 2) (pbn_cylinder_coord_continuous 3)
  let W : Set NormalTubeCylinder := base ⁻¹' P.disk ∩ fib ⁻¹'
    {w : ℂ | Real.log 4 < w.re ∧ w.im ∈ Ioo (-1 : ℝ) (2 * Real.pi + 1)}
  have hWmem : ∀ y, y ∈ W ↔ base y ∈ P.disk ∧ Real.log 4 < y 2 ∧
      y 3 ∈ Ioo (-1 : ℝ) (2 * Real.pi + 1) := fun y => Iff.rfl
  have hWo : IsOpen W :=
    (Metric.isOpen_ball.preimage hbase).inter (IsOpen.preimage hfib
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)))
  have hWU : W ⊆ normalTubeCylinderDomain P.disk := fun y hy => by
    obtain ⟨h1, h2, -⟩ := (hWmem y).mp hy
    exact ⟨h1, by linarith⟩
  have hlift : ∀ y : NormalTubeCylinder, base y ∈ Metric.ball P.center P.outerRadius → 0 < y 2 →
      (P.cylinderSection V).lift y = prototypeSection T k V (L (base y) (fib y)) := by
    intro y hy hy2
    rw [hL1 _ hy (fib y) hy2]
    change prototypeSection T k V (P.liftPoint y) = _
    rw [show normalTubeCylinderPoint (base y) (fib y).re (fib y).im = y from pbn_cylinder_eta y]
  -- directional bounds
  have hdir : ∀ i : Fin 2, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, NormalTubeCylinder)
      NormalTubeCylinder).restrict W,
      normalTubeDirectionalEnergy (f := P.cylinderSection V) hf (pbnBaseIdx i) x ≤ Λ ^ 2 := by
    intro i
    refine pbn_directional_bound hf (EuclideanSpace.single (pbnBaseIdx i) (1 : ℝ)) hWo hWU ?_
    intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := (hWmem x).mp hx
    obtain ⟨r, hr, hrP, h⟩ := hunif (base x) (Metric.ball_subset_closedBall hx1)
    obtain ⟨ε, hε, h1⟩ := h (fib x) hx2 ⟨hx3.1.le, hx3.2.le⟩
    refine ⟨base ⁻¹' Metric.ball (base x) (r / 2) ∩ fib ⁻¹' Metric.ball (fib x) ε,
      Filter.inter_mem (hbase.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (by positivity)))
        (hfib.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), r / 2, by positivity,
      fun y hy t ht => ?_⟩
    obtain ⟨s1, s2, s3⟩ := pbn_cylinder_shift i y t
    set y' := y + t • (EuclideanSpace.single (pbnBaseIdx i) (1 : ℝ) : NormalTubeCylinder) with hy'
    have hb' : base y' = base y + t • pbnBaseDir i := s1
    have hf' : fib y' = fib y := by
      change (⟨y' 2, y' 3⟩ : ℂ) = ⟨y 2, y 3⟩
      rw [s2, s3]
    have hd : dist (base y') (base y) = t := by
      rw [hb', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      have : ‖pbnBaseDir i‖ = 1 := by
        unfold pbnBaseDir; split_ifs <;> simp
      rw [this, mul_one]
    have hy1 : dist (base y) (base x) < r / 2 := hy.1
    have m1 : base y ∈ Metric.ball (base x) r := by
      rw [Metric.mem_ball]; linarith
    have m2 : base y' ∈ Metric.ball (base x) r := by
      have h3 := dist_triangle (base y') (base y) (base x)
      rw [Metric.mem_ball]
      linarith [ht.2]
    obtain ⟨h4, h5⟩ := h1 (base y') m2 (base y) m1 (fib y) hy.2
    have h6 : 0 < y 2 := h4
    rw [hlift y' (hrP m2) (by rw [s2]; exact h6), hlift y (hrP m1) h6, hf']
    rwa [hd] at h5
  have hpar : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, NormalTubeCylinder) NormalTubeCylinder).restrict W,
      normalTubeParallelEnergy (f := P.cylinderSection V) hf x ≤ 2 * Λ ^ 2 := by
    filter_upwards [hdir 0, hdir 1] with x h0 h1
    have e0 : normalTubeDirectionalEnergy (f := P.cylinderSection V) hf 0 x ≤ Λ ^ 2 := h0
    have e1 : normalTubeDirectionalEnergy (f := P.cylinderSection V) hf 1 x ≤ Λ ^ 2 := h1
    unfold normalTubeParallelEnergy
    linarith
  have hprod := pbn_pack_ae hWo.measurableSet hpar
  -- integration
  have hmeas : MeasurableSet (P.disk ×ˢ (Ioi (Real.log 4) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
    Metric.isOpen_ball.measurableSet.prod (measurableSet_Ioi.prod measurableSet_Icc)
  have hbound : (∫⁻ q in P.disk ×ˢ (Ioi (Real.log 4) ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (normalTubeParallelEnergy (f := P.cylinderSection V) hf
        (normalTubeCylinderPoint q.1 q.2.1 q.2.2) / q.2.1 ^ 2)
      ∂(normalTubeBaseArea.prod (volume.prod volume))) ≤
      ∫⁻ q in P.disk ×ˢ (Ioi (Real.log 4) ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
        (1 : ℝ≥0∞) * (ENNReal.ofReal (2 * Λ ^ 2 * q.2.1 ^ (-2 : ℝ)) * 1)
        ∂((volume : Measure ℂ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    refine setLIntegral_mono_ae' hmeas ?_
    filter_upwards [hprod] with q hq hqm
    rw [one_mul, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have hq2 : 0 < q.2.1 := by
      have : Real.log 4 < q.2.1 := hqm.2.1
      linarith
    have h1 := hq ((hWmem _).mpr ⟨by simpa [base, normalTubeCylinderPoint] using hqm.1,
      by simpa [normalTubeCylinderPoint] using hqm.2.1, by
        have h2 := hqm.2.2
        simp only [normalTubeCylinderPoint]
        exact ⟨by simpa using (show (-1 : ℝ) < q.2.2 by linarith [h2.1]),
          by simpa using (show q.2.2 < 2 * Real.pi + 1 by linarith [h2.2])⟩⟩)
    rw [Real.rpow_neg hq2.le, Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  refine lt_of_le_of_lt hbound ?_
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  have hint : IntegrableOn (fun t : ℝ => 2 * Λ ^ 2 * t ^ (-2 : ℝ)) (Ioi (Real.log 4)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
  have hm1 : AEMeasurable (fun t : ℝ => ENNReal.ofReal (2 * Λ ^ 2 * t ^ (-2 : ℝ)))
      ((volume : Measure ℝ).restrict (Ioi (Real.log 4))) :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_prod_mul (f := fun _ : ℂ => (1 : ℝ≥0∞))
    (g := fun q : ℝ × ℝ => ENNReal.ofReal (2 * Λ ^ 2 * q.1 ^ (-2 : ℝ)) * 1) aemeasurable_const
    ((hm1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul aemeasurable_const),
    lintegral_prod_mul (f := fun t : ℝ => ENNReal.ofReal (2 * Λ ^ 2 * t ^ (-2 : ℝ)))
      (g := fun _ : ℝ => (1 : ℝ≥0∞)) hm1 aemeasurable_const]
  refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top hint.lintegral_lt_top ?_)
  · rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact Metric.isBounded_ball.measure_lt_top
  · rw [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

/-- The integrated normal excess of the prototype is bounded uniformly over
all normal disks above the coordinate disk, not merely almost all of them. -/
theorem prototypeSection_uniform_normalExcess
    (hπ : IsQuotientCoveringMap π G) [SimplyConnectedSpace X]
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hss : PrototypePeripheralSemisimple T π ρ)
    (P : PrototypeTubeDiskPatch (G := G) T π)
    (hv : PrototypeLocallyLipschitz E π
      (prototypeSection T k (buildPrototypeSection T k hπ hk hss) : X → Z)) :
    let f := P.cylinderSection (buildPrototypeSection T k hπ hk hss)
    (⨆ p : P.disk, ∫⁻ t in Ioi (Real.log 4), (normalTubeEnergyExcess f p t).toENNReal) < ∞ := by
  exact pbn_uniform_excess hπ hk hss (buildPrototypeSection T k hπ hk hss) P hv

/-- The weighted tangential energy of the prototype over the same disk and
one angular period is finite. -/
theorem prototypeSection_weighted_parallelEnergy
    (hπ : IsQuotientCoveringMap π G) [SimplyConnectedSpace X]
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hss : PrototypePeripheralSemisimple T π ρ)
    (P : PrototypeTubeDiskPatch (G := G) T π)
    (hv : PrototypeLocallyLipschitz E π
      (prototypeSection T k (buildPrototypeSection T k hπ hk hss) : X → Z)) :
    let f := P.cylinderSection (buildPrototypeSection T k hπ hk hss)
    ∀ hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
        (normalTubeCylinderDomain P.disk) f.lift,
      (∫⁻ q in P.disk ×ˢ (Ioi (Real.log 4) ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
        ENNReal.ofReal (normalTubeParallelEnergy (f := f) hf
          (normalTubeCylinderPoint q.1 q.2.1 q.2.2) / q.2.1 ^ 2)
        ∂(normalTubeBaseArea.prod (volume.prod volume))) < ∞ := by
  intro f hf
  exact pbn_weighted_parallel hπ hk hss (buildPrototypeSection T k hπ hk hss) P hv hf