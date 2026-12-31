-- lemma_exhaustion: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_exhaustion_ec71be9f) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Set Filter Manifold TauCeti
open scoped Topology Manifold ENNReal

open MeasureTheory in
theorem diskExhaustion_energyLocal {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U V B : Set ℂ} {f g : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) V g)
    {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ U) (hWV : W ⊆ V) (hBW : B ⊆ W)
    (hcont : ContinuousOn f W) (heq : EqOn f g W) :
    ksEnergy 𝓘(ℝ, ℂ) hf B = ksEnergy 𝓘(ℝ, ℂ) hg B := by
  let hg' := hg.restrict 𝓘(ℝ, ℂ) hW hWV
  exact (diskProto_energy_congr hf hg' hW hWU hcont heq hBW).trans
    (diskProto_energy_congr hg hg' hW hWV (hcont.congr heq.symm) (fun _ _ ↦ rfl) hBW).symm

open MeasureTheory in
theorem diskExhaustion_harmonicRestrict {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U V : Set ℂ} {f : ℂ → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) V f := by
  classical
  have hlip := IsKSHarmonicOn.locallyLipschitzOn 𝓘(ℝ, ℂ) hf
  obtain ⟨hcont, hfe, hmin⟩ := hf
  refine ⟨hcont, hfe.restrict 𝓘(ℝ, ℂ) hV hVU, ?_⟩
  intro point hp
  obtain ⟨A, hA, hpA, hcA, hAU, hcomparison⟩ := hmin point (hVU hp)
  obtain ⟨radius, hrad, hball⟩ := Metric.isOpen_iff.mp (hA.inter hV) point ⟨hpA, hp⟩
  let B := Metric.ball point (radius / 2)
  have hB : IsOpen B := Metric.isOpen_ball
  have hBp : point ∈ B := Metric.mem_ball_self (half_pos hrad)
  have hBc : IsCompact (closure B) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hBAV : closure B ⊆ A ∩ V := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_ball (half_lt_self hrad)).trans hball)
  have hBA : B ⊆ A := subset_closure.trans (hBAV.trans inter_subset_left)
  have hBV : B ⊆ V := subset_closure.trans (hBAV.trans inter_subset_right)
  refine ⟨B, hB, hBp, hBc, hBAV.trans inter_subset_right, ?_⟩
  intro competitor hw hk
  obtain ⟨K, hK, hKB, heq⟩ := hk
  have hKV : K ⊆ V := hKB.trans hBV
  have hW : IsOpen (U \ K) := hfe.1.sdiff hK.isClosed
  let cover : Bool → Set ℂ := fun flag ↦ cond flag V (U \ K)
  have hcover : U = ⋃ flag, cover flag := by
    rw [show (⋃ flag, cover flag) = V ∪ (U \ K) from iSup_bool_eq]
    ext p
    constructor
    · intro hpU
      exact if hpK : p ∈ K then Or.inl (hKV hpK) else Or.inr ⟨hpU, hpK⟩
    · rintro (hpV | hpW)
      · exact hVU hpV
      · exact hpW.1
  have hwU : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U competitor := by
    apply hasLocallyFiniteKSEnergy_of_openCover 𝓘(ℝ, ℂ) cover
      (Bool.forall_bool.mpr ⟨hW, hV⟩) hcover
    refine Bool.forall_bool.mpr ⟨?_, hw⟩
    apply hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) hW
    intro p hpW
    obtain ⟨D, L, hD, hpD, _, hL⟩ := hlip p hpW.1
    refine ⟨D ∩ (U \ K), L, hD.inter hW, ⟨hpD, hpW⟩, inter_subset_right, ?_⟩
    intro x hx y hy
    rw [heq hx.2.2, heq hy.2.2]
    exact hL hx.1 hy.1
  have hle := hcomparison competitor hwU ⟨K, hK, hKB.trans hBA, heq⟩
  have hsplit (test : ℂ → Z) (ht : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U test) :
      ksEnergy 𝓘(ℝ, ℂ) ht A = ksEnergy 𝓘(ℝ, ℂ) ht B + ksEnergy 𝓘(ℝ, ℂ) ht (A \ B) := by
    unfold ksEnergy
    nth_rw 1 [← union_sdiff_cancel hBA]
    exact lintegral_union (hA.measurableSet.diff hB.measurableSet) disjoint_sdiff_right
  have hout : A \ B ⊆ U \ K := fun p hp ↦ ⟨hAU (subset_closure hp.1), fun hpK ↦ hp.2 (hKB hpK)⟩
  have he : ksEnergy 𝓘(ℝ, ℂ) hwU (A \ B) = ksEnergy 𝓘(ℝ, ℂ) hfe (A \ B) :=
    (diskExhaustion_energyLocal hfe hwU hW sdiff_subset sdiff_subset hout hcont.continuousOn
      (fun _ hp ↦ (heq hp.2).symm)).symm
  rw [hsplit _ hfe, hsplit _ hwU, he] at hle
  have hfin : ksEnergy 𝓘(ℝ, ℂ) hfe (A \ B) < ⊤ :=
    (lintegral_mono' (Measure.restrict_mono sdiff_subset le_rfl) le_rfl).trans_lt
      (ksEnergy_lt_top_of_locallyFinite 𝓘(ℝ, ℂ) hfe hA hcA hAU)
  have hsmall := ENNReal.le_of_add_le_add_right hfin.ne hle
  have hrestrict {test : ℂ → Z} (ht : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U test) :
      ksEnergy 𝓘(ℝ, ℂ) (ht.restrict 𝓘(ℝ, ℂ) hV hVU) B = ksEnergy 𝓘(ℝ, ℂ) ht B := by
    apply lintegral_congr_ae
    have hm := ae_mono (Measure.restrict_mono hBV (μ := riemannianVolume 𝓘(ℝ, ℂ) ℂ) le_rfl)
    exact ((ksEnergyDensity_restrict 𝓘(ℝ, ℂ) ht hV hVU).filter_mono hm).fun_comp ENNReal.ofReal
  rw [hrestrict hfe]
  exact hsmall.trans_eq (hrestrict hwU).symm

theorem diskExhaustion_compactBox (left right bottom top : ℝ) :
    IsCompact {p : ℂ | p.re ∈ Icc left right ∧ p.im ∈ Icc bottom top} :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

theorem diskExhaustion_stripComparison {f : ℂ → ℝ} {T period bound : ℝ}
    (hT : 0 < T) (hperiod : 0 < period)
    (hsub : SubharmonicOn f {p : ℂ | p.re ∈ Ioo 0 T})
    (hcont : ContinuousOn f {p : ℂ | p.re ∈ Icc 0 T})
    (hperiodic : ∀ t ∈ Icc 0 T, Function.Periodic (fun θ : ℝ ↦ f ⟨t, θ⟩) period)
    (hbottom : ∀ p : ℂ, p.re = 0 → f p ≤ 0)
    (htop : ∀ p : ℂ, p.re = T → f p ≤ bound)
    {point : ℂ} (hpoint : point.re ∈ Icc 0 T) : f point ≤ (bound / T) * point.re := by
  let slope := bound / T
  let g : ℂ → ℝ := fun p ↦ f p - slope * p.re
  let fundamental : Set ℂ := {p | p.re ∈ Icc 0 T ∧ p.im ∈ Icc 0 period}
  have hfund : IsCompact fundamental := diskExhaustion_compactBox 0 T 0 period
  have hgc : ContinuousOn g {p : ℂ | p.re ∈ Icc 0 T} :=
    hcont.sub (continuous_const.mul Complex.continuous_re).continuousOn
  obtain ⟨maximizer, -, hmax⟩ := hfund.exists_isMaxOn (⟨0, by
    exact ⟨⟨le_rfl, hT.le⟩, ⟨le_rfl, hperiod.le⟩⟩⟩ : fundamental.Nonempty)
    (hgc.mono fun _ hp ↦ hp.1)
  have hbound (p : ℂ) (hp : p.re ∈ Icc 0 T) : g p ≤ g maximizer := by
    obtain ⟨θ, hθ, hvalue⟩ := (hperiodic _ hp).exists_mem_Ico₀ hperiod p.im
    have hmem : (⟨p.re, θ⟩ : ℂ) ∈ fundamental := ⟨hp, ⟨hθ.1, hθ.2.le⟩⟩
    have hle := hmax hmem
    have heq : (⟨p.re, p.im⟩ : ℂ) = p := Complex.ext rfl rfl
    rw [heq] at hvalue
    change f p - slope * p.re ≤ g maximizer
    rw [hvalue]
    exact hle
  have hends (p : ℂ) (hp : p.re = 0 ∨ p.re = T) : g p ≤ 0 := by
    rcases hp with hp | hp
    · simpa [g, hp] using hbottom p hp
    · have hs : slope * T = bound := div_mul_cancel₀ _ hT.ne'
      simpa [g, hp, hs] using sub_nonpos.mpr (htop p hp)
  have hlinear : InnerProductSpace.HarmonicOnNhd (fun p : ℂ ↦ slope * p.re) Set.univ := by
    intro p _
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      (AnalyticAt.harmonicAt_re (f := fun z : ℂ ↦ (slope : ℂ) * z) (x := p) (by fun_prop))
  have hstrip : IsOpen {p : ℂ | p.re ∈ Ioo 0 T} :=
    isOpen_Ioo.preimage Complex.continuous_re
  have hgsub : SubharmonicOn g {p : ℂ | p.re ∈ Ioo 0 T} :=
    hsub.sub_harmonicOnNhd (hlinear.mono (subset_univ _)) hstrip
  have hle : g point ≤ 0 := by
    rcases lt_or_eq_of_le hpoint.1 with hlo | hlo
    swap
    · exact hends point (Or.inl hlo.symm)
    rcases lt_or_eq_of_le hpoint.2 with hhi | hhi
    swap
    · exact hends point (Or.inr hhi)
    apply le_of_forall_pos_le_add
    intro δ hδ
    let coefficient : ℝ := δ / (T ^ 2 + point.im ^ 2 + 1)
    have hc : 0 < coefficient := div_pos hδ (by positivity)
    let radius := max (|point.im| + 1) (Real.sqrt (max 0 (g maximizer) / coefficient))
    have hradius : |point.im| < radius := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hlarge : g maximizer ≤ coefficient * radius ^ 2 := by
      have hratio : 0 ≤ max 0 (g maximizer) / coefficient :=
        div_nonneg (le_max_left _ _) hc.le
      have hsqrt := le_max_right (|point.im| + 1)
        (Real.sqrt (max 0 (g maximizer) / coefficient))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rw [Real.sq_sqrt hratio] at hsq
      have hle₁ : max 0 (g maximizer) ≤ radius ^ 2 * coefficient := (div_le_iff₀ hc).mp hsq
      exact (le_max_right _ _).trans (hle₁.trans_eq (mul_comm _ _))
    let box : Set ℂ := {p | p.re ∈ Ioo 0 T ∧ p.im ∈ Ioo (-radius) radius}
    let closedBox : Set ℂ := {p | p.re ∈ Icc 0 T ∧ p.im ∈ Icc (-radius) radius}
    have hcbox : IsCompact closedBox := diskExhaustion_compactBox 0 T (-radius) radius
    have hbox : IsOpen box := hstrip.inter (isOpen_Ioo.preimage Complex.continuous_im)
    have hboxSub : box ⊆ closedBox := fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hclosure : closure box ⊆ closedBox := closure_minimal hboxSub hcbox.isClosed
    let barrier (p : ℂ) : ℝ := coefficient * (T ^ 2 + p.im ^ 2 - p.re ^ 2)
    have hbarrier : InnerProductSpace.HarmonicOnNhd barrier box := by
      intro p _
      have heq : barrier = fun p : ℂ ↦ ((coefficient : ℂ) * ((T : ℂ)^2 - p^2)).re := by
        funext z
        simp only [barrier, pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, zero_mul, sub_zero]
        ring
      rw [heq]
      exact AnalyticAt.harmonicAt_re (by fun_prop)
    have hbarrierCont : Continuous barrier := by unfold barrier; fun_prop
    have hcomparison := hgsub.mono (show box ⊆ {p : ℂ | p.re ∈ Ioo 0 T} from fun _ hp ↦ hp.1)
    have hlefront (p : ℂ) (hp : p ∈ frontier box) : g p ≤ barrier p := by
      have hpc := hclosure (frontier_subset_closure hp)
      have htime : p.re ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hpc.1.1 hpc.1.2 2
      by_cases hend : p.re = 0 ∨ p.re = T
      · exact (hends p hend).trans (mul_nonneg hc.le (by nlinarith [sq_nonneg p.im]))
      · have hnopen : p ∉ box := by
          rw [hbox.frontier_eq] at hp
          exact hp.2
        have hangular : p.im = -radius ∨ p.im = radius := by
          contrapose! hnopen
          exact ⟨⟨lt_of_le_of_ne hpc.1.1 (Ne.symm (not_or.mp hend).1),
              lt_of_le_of_ne hpc.1.2 (not_or.mp hend).2⟩,
            ⟨lt_of_le_of_ne hpc.2.1 hnopen.1.symm, lt_of_le_of_ne hpc.2.2 hnopen.2⟩⟩
        have him : p.im ^ 2 = radius ^ 2 := by rcases hangular with ht | ht <;> simp [ht]
        exact (hbound p hpc.1).trans (hlarge.trans (mul_le_mul_of_nonneg_left (by
          rw [him]
          linarith) hc.le))
    have hpmem : point ∈ box := ⟨⟨hlo, hhi⟩, abs_lt.mp hradius⟩
    have hcompare := SubharmonicOn.le_of_le_frontier hbox (hcbox.isBounded.subset hboxSub)
      hcomparison (hgc.mono fun p hp ↦ (hclosure hp).1) hbarrier hbarrierCont.continuousOn
      hlefront point (subset_closure hpmem)
    have hdelta : coefficient * (T ^ 2 + point.im ^ 2 + 1) = δ :=
      div_mul_cancel₀ _ (by positivity)
    rw [zero_add, ← hdelta]
    exact hcompare.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg point.re]) hc.le)
  exact sub_nonpos.mp hle

theorem diskExhaustion_compareMaps {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {deck : Z ≃ᵢ Z} {f g : ℂ → Z} {T M : ℝ} (hT : 0 < T)
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} f)
    (hg : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} g)
    (hfeq : ∀ p : ℂ, p.re ∈ Icc 0 T → f (p + ⟨0, 2 * Real.pi⟩) = deck (f p))
    (hgeq : ∀ p : ℂ, p.re ∈ Icc 0 T → g (p + ⟨0, 2 * Real.pi⟩) = deck (g p))
    (hbottom : EqOn f g {p : ℂ | p.re = 0})
    (htop : ∀ p : ℂ, p.re = T → dist (f p) (g p) ≤ M)
    {point : ℂ} (hp : point.re ∈ Icc 0 T) : dist (f point) (g point) ≤ (M / T) * point.re := by
  let Ω : TopologicalSpace.Opens ℂ := ⟨{p : ℂ | p.re ∈ Ioo 0 T},
    isOpen_Ioo.preimage Complex.continuous_re⟩
  have hs := (IsKSHarmonicOn.subharmonic_dist_euclidean (Ω := Ω) hf hg).1
  refine diskExhaustion_stripComparison hT Real.two_pi_pos hs
    (hf.1.dist hg.1).continuousOn ?_ ?_ htop hp
  · intro time htime angle
    have hadd : (⟨time, angle + 2 * Real.pi⟩ : ℂ) = ⟨time, angle⟩ + ⟨0, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
    dsimp only
    rw [hadd, hfeq _ htime, hgeq _ htime, deck.isometry.dist_eq]
  · intro p hp0
    rw [hbottom hp0, dist_self]

theorem diskExhaustion_limit_of_comparison {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {deck : Z ≃ᵢ Z} {family : ℝ → ℂ → Z} {boundary : ℂ → Z} {M : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ T : ℝ, 1 ≤ T → Continuous (family T))
    (hequiv : ∀ T : ℝ, 1 ≤ T → ∀ p : ℂ, p.re ∈ Icc 0 T →
      family T (p + ⟨0, 2 * Real.pi⟩) = deck (family T p))
    (hbottom : ∀ T : ℝ, 1 ≤ T → EqOn (family T) boundary {p : ℂ | p.re = 0})
    (hcompare : ∀ T S : ℝ, 1 ≤ T → T < S → ∀ p : ℂ, p.re ∈ Icc 0 T →
      dist (family T p) (family S p) ≤ (M / T) * p.re) :
    ∃ U : ℂ → Z, Continuous U ∧
      (∀ p : ℂ, 0 ≤ p.re → U (p + ⟨0, 2 * Real.pi⟩) = deck (U p)) ∧
      EqOn U boundary {p : ℂ | p.re = 0} ∧
      ∀ B : ℝ, TendstoUniformlyOn family U atTop {p : ℂ | p.re ∈ Icc 0 B} := by
  classical
  let clamp (p : ℂ) : ℂ := ⟨max 0 p.re, p.im⟩
  have hclamp (p : ℂ) (hp : 0 ≤ p.re) : clamp p = p := Complex.ext (max_eq_right hp) rfl
  have hclampCont : Continuous clamp := by
    have hh : clamp = fun p : ℂ ↦ Complex.equivRealProdCLM.symm (max 0 p.re, p.im) := by
      funext p
      apply Complex.ext <;> simp [clamp, Complex.equivRealProdCLM_symm_apply]
    rw [hh]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.max Complex.continuous_re).prodMk Complex.continuous_im)
  let extension (T : ℝ) (p : ℂ) := family T (clamp p)
  have hcauchy (B : ℝ) (hB : 0 ≤ B) :
      UniformCauchySeqOn extension atTop {p : ℂ | p.re ≤ B} := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    let N := max 1 (max B (M * B / ε + 1))
    have hN1 : 1 ≤ N := le_max_left ..
    have hNB : B ≤ N := (le_max_left B _).trans (le_max_right 1 _)
    have hNε : M * B / ε < N := (lt_add_one _).trans_le
      ((le_max_right B _).trans (le_max_right 1 _))
    have hordered (T S : ℝ) (hT : N ≤ T) (hTS : T ≤ S) (p : ℂ) (hp : p.re ≤ B) :
        dist (extension T p) (extension S p) < ε := by
      rcases lt_or_eq_of_le hTS with hlt | rfl
      · have hpos : 0 < T := zero_lt_one.trans_le (hN1.trans hT)
        have hcl : (clamp p).re ≤ B := max_le hB hp
        have hpt : (clamp p).re ∈ Icc 0 T := ⟨le_max_left .., hcl.trans (hNB.trans hT)⟩
        calc
          dist (extension T p) (extension S p) ≤ (M / T) * (clamp p).re :=
            hcompare T S (hN1.trans hT) hlt _ hpt
          _ ≤ (M / T) * B := mul_le_mul_of_nonneg_left hcl (div_nonneg hM hpos.le)
          _ = M * B / T := div_mul_eq_mul_div _ _ _
          _ < ε := (div_lt_iff₀ hpos).mpr (by
            have hh := (div_lt_iff₀ hε).mp (hNε.trans_le hT)
            simpa only [mul_comm T ε] using hh)
      · simpa only [dist_self] using hε
    refine ⟨N, fun T hT S hS p hp ↦ ?_⟩
    rcases le_total T S with hTS | hST
    · exact hordered T S hT hTS p hp
    · rw [dist_comm]
      exact hordered S T hS hST p hp
  have hpw (p : ℂ) : ∃ q : Z, Tendsto (fun T ↦ extension T p) atTop (𝓝 q) :=
    cauchy_map_iff_exists_tendsto.mp
      ((hcauchy (max 0 p.re) (le_max_left ..)).cauchy_map
        (by change p.re ≤ max 0 p.re; exact le_max_right _ _))
  choose U hU using hpw
  have hUuniform (B : ℝ) (hB : 0 ≤ B) :
      TendstoUniformlyOn extension U atTop {p : ℂ | p.re ≤ B} :=
    (hcauchy B hB).tendstoUniformlyOn_of_tendsto (fun p _ ↦ hU p)
  have hUcont : Continuous U := by
    refine continuousOn_univ.mp (continuousOn_of_locally_continuousOn fun p _ ↦ ?_)
    let B := max 0 p.re + 1
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hlocal := (hUuniform B hB).continuousOn
      (((eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦
        ((hcont T hT).comp hclampCont).continuousOn).frequently)
    refine ⟨{q : ℂ | q.re < B}, isOpen_Iio.preimage Complex.continuous_re, ?_, hlocal.mono ?_⟩
    · exact (le_max_right 0 p.re).trans_lt (lt_add_one _)
    · intro q hq
      change q.re ≤ B
      exact (show q.re < B from hq.2).le
  refine ⟨U, hUcont, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : 0 ≤ (p + ⟨0, 2 * Real.pi⟩).re := by simpa [Complex.add_re] using hp
    refine tendsto_nhds_unique_of_eventuallyEq (hU _) (deck.continuous.continuousAt.tendsto.comp (hU p)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop p.re] with T hT ht
    simpa only [Function.comp_apply, extension, hclamp p hp, hclamp _ hp'] using
      hequiv T hT p ⟨hp, ht⟩
  · intro p hp
    refine tendsto_nhds_unique_of_eventuallyEq (hU p) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (by simpa only [extension, hclamp p (le_of_eq hp.symm)] using hbottom T hT hp)
  · intro B
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (hUuniform (max 0 B) (le_max_left ..)) ε hε] with T hT p hp
    have h := hT p (hp.2.trans (le_max_right ..))
    simpa only [extension, hclamp p hp.1] using h

theorem diskExhaustion_limit_from_reference {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {deck : Z ≃ᵢ Z} {family : ℝ → ℂ → Z} {reference boundary : ℂ → Z}
    (hfamily : ∀ T : ℝ, 1 ≤ T → IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T}
      (family T))
    (href : ∀ T : ℝ, 1 ≤ T → IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} reference)
    (hfeq : ∀ T : ℝ, 1 ≤ T → ∀ p : ℂ, p.re ∈ Icc 0 T →
      family T (p + ⟨0, 2 * Real.pi⟩) = deck (family T p))
    (hreq : ∀ p : ℂ, reference (p + ⟨0, 2 * Real.pi⟩) = deck (reference p))
    (hbottom : ∀ T : ℝ, 1 ≤ T → EqOn (family T) boundary {p : ℂ | p.re = 0})
    (htop : ∀ T : ℝ, 1 ≤ T → EqOn (family T) reference {p : ℂ | p.re = T}) :
    ∃ U : ℂ → Z, Continuous U ∧
      (∀ p : ℂ, 0 ≤ p.re → U (p + ⟨0, 2 * Real.pi⟩) = deck (U p)) ∧
      EqOn U boundary {p : ℂ | p.re = 0} ∧
      (∀ B : ℝ, TendstoUniformlyOn family U atTop {p : ℂ | p.re ∈ Icc 0 B}) ∧
      ∃ bound : ℝ, 0 ≤ bound ∧ ∀ p : ℂ, 0 ≤ p.re → dist (U p) (reference p) ≤ bound := by
  have hdist_periodic (T : ℝ) (hT : 1 ≤ T) (time : ℝ) (ht : time ∈ Icc 0 T) :
      Function.Periodic (fun θ : ℝ ↦ dist (family T ⟨time, θ⟩) (reference ⟨time, θ⟩))
        (2 * Real.pi) := by
    intro angle
    have hadd : (⟨time, angle + 2 * Real.pi⟩ : ℂ) = ⟨time, angle⟩ + ⟨0, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
    dsimp only
    rw [hadd, hfeq _ hT _ ht, hreq, deck.isometry.dist_eq]
  let bottomBox : Set ℂ := {p | p.re ∈ Icc 0 0 ∧ p.im ∈ Icc 0 (2 * Real.pi)}
  let bottomDist (p : ℂ) := dist (family 1 p) (reference p)
  obtain ⟨maximizer, -, hmax⟩ := (diskExhaustion_compactBox 0 0 0 (2 * Real.pi)).exists_isMaxOn
    (⟨0, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩⟩ : bottomBox.Nonempty)
    (((hfamily 1 le_rfl).1.dist (href 1 le_rfl).1).continuousOn : ContinuousOn bottomDist bottomBox)
  let M := bottomDist maximizer
  have hM : 0 ≤ M := dist_nonneg
  have hbounded (T : ℝ) (hT : 1 ≤ T) (p : ℂ) (hp : p.re ∈ Icc 0 T) :
      dist (family T p) (reference p) ≤ M := by
    let f (p : ℂ) := dist (family T p) (reference p) - M
    let Ω : TopologicalSpace.Opens ℂ := ⟨{p : ℂ | p.re ∈ Ioo 0 T},
      isOpen_Ioo.preimage Complex.continuous_re⟩
    have hdistSub :=
      (IsKSHarmonicOn.subharmonic_dist_euclidean (Ω := Ω) (hfamily T hT) (href T hT)).1
    have hsub : SubharmonicOn f (Ω : Set ℂ) :=
      hdistSub.sub_harmonicOnNhd (InnerProductSpace.harmonicOnNhd_const M) Ω.isOpen
    have hcont : Continuous f := ((hfamily T hT).1.dist (href T hT).1).sub continuous_const
    have hper (time : ℝ) (ht : time ∈ Icc 0 T) :
        Function.Periodic (fun θ : ℝ ↦ f ⟨time, θ⟩) (2 * Real.pi) := by
      intro θ
      exact congrArg (fun x : ℝ ↦ x - M) (hdist_periodic T hT time ht θ)
    have hbottom' (q : ℂ) (hq : q.re = 0) : f q ≤ 0 := by
      apply sub_nonpos.mpr
      have heq := (hbottom T hT (x := q) hq).trans (hbottom 1 le_rfl (x := q) hq).symm
      rw [heq]
      obtain ⟨θ, hθ, he⟩ := (hdist_periodic 1 le_rfl q.re (by simp [hq])).exists_mem_Ico₀
        Real.two_pi_pos q.im
      have hmem : (⟨q.re, θ⟩ : ℂ) ∈ bottomBox := ⟨by simp [hq], ⟨hθ.1, hθ.2.le⟩⟩
      have hle := hmax hmem
      have hext : (⟨q.re, q.im⟩ : ℂ) = q := Complex.ext rfl rfl
      rw [hext] at he
      exact he.trans_le hle
    have htop' (q : ℂ) (hq : q.re = T) : f q ≤ -M := by
      simp [f, htop T hT (x := q) hq]
    have hpos := zero_lt_one.trans_le hT
    have hle := diskExhaustion_stripComparison hpos Real.two_pi_pos hsub hcont.continuousOn
      hper hbottom' htop' hp
    exact sub_nonpos.mp (hle.trans (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) hpos.le) hp.1))
  have hcomp (T S : ℝ) (hT : 1 ≤ T) (hTS : T < S) (p : ℂ) (hp : p.re ∈ Icc 0 T) :
      dist (family T p) (family S p) ≤ (M / T) * p.re := by
    have hsh := diskExhaustion_harmonicRestrict (hfamily S (hT.trans hTS.le))
      (isOpen_Ioo.preimage Complex.continuous_re) (fun _ hq ↦ ⟨hq.1, hq.2.trans hTS⟩)
    refine diskExhaustion_compareMaps (zero_lt_one.trans_le hT) (hfamily T hT) hsh
      (hfeq T hT) (fun q hq ↦ hfeq S (hT.trans hTS.le) q ⟨hq.1, hq.2.trans hTS.le⟩)
      (fun q hq ↦ (hbottom T hT hq).trans (hbottom S (hT.trans hTS.le) hq).symm) ?_ hp
    intro q hq
    rw [htop T hT (x := q) hq, dist_comm]
    exact hbounded S (hT.trans hTS.le) q ⟨hq.symm ▸ (zero_lt_one.trans_le hT).le, hq ▸ hTS.le⟩
  obtain ⟨u, huc, hue, hub, hul⟩ := diskExhaustion_limit_of_comparison hM
    (fun T hT ↦ (hfamily T hT).1) hfeq hbottom hcomp
  refine ⟨u, huc, hue, hub, hul, M, hM, ?_⟩
  intro p hp
  have hlim := (hul p.re).tendsto_at (show p.re ∈ Icc 0 p.re from ⟨hp, le_rfl⟩)
  apply le_of_tendsto (hlim.dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop p.re] with T hT hTp
  exact hbounded T hT p ⟨hp, hTp⟩

open MeasureTheory in
theorem diskExhaustion_sqIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {q : α → ℝ} {slope : ℝ} (hq : Integrable q μ)
    (hs : ∫ p, q p ∂μ = slope * μ.real univ) :
    ENNReal.ofReal (slope ^ 2) * μ univ ≤ ∫⁻ p, ENNReal.ofReal (q p ^ 2) ∂μ := by
  by_cases h : (∫⁻ p, ENNReal.ofReal (q p ^ 2) ∂μ) = ⊤
  · rw [h]
    exact le_top
  have hq2 : Integrable (fun p ↦ q p ^ 2) μ := by
    have hm : AEMeasurable (fun p ↦ ENNReal.ofReal (q p ^ 2)) μ :=
      (hq.aemeasurable.pow_const 2).ennreal_ofReal
    exact (integrable_toReal_of_lintegral_ne_top hm h).congr
      (Eventually.of_forall fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _))
  have hle : (∫ p, 2 * slope * q p - slope ^ 2 ∂μ) ≤ ∫ p, q p ^ 2 ∂μ := by
    refine integral_mono ((hq.const_mul (2 * slope)).sub (integrable_const _)) hq2 ?_
    intro p
    nlinarith [sq_nonneg (q p - slope)]
  rw [integral_sub (hq.const_mul (2 * slope)) (integrable_const _), integral_const_mul,
    hs, integral_const, smul_eq_mul] at hle
  have he : slope ^ 2 * μ.real univ ≤ ∫ p, q p ^ 2 ∂μ := by nlinarith only [hle]
  rw [← ofReal_integral_eq_lintegral_ofReal hq2 (Eventually.of_forall fun p ↦ sq_nonneg (q p)),
    ← ENNReal.ofReal_toReal (measure_ne_top μ univ), ← ENNReal.ofReal_mul (sq_nonneg slope)]
  exact ENNReal.ofReal_le_ofReal he

open MeasureTheory in
theorem diskExhaustion_integrableTranslate {g : ℂ → ℝ} (hg : Integrable g volume)
    (shift : ℂ) : Integrable (fun x : ℂ ↦ g (x + shift)) volume :=
  (measurePreserving_add_right (volume : Measure ℂ) shift).integrable_comp_of_integrable hg

open MeasureTheory in
set_option maxHeartbeats 3000000 in
theorem diskExhaustion_geodesicHarmonic {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {curve : ℝ → Z} {speed : ℝ} (hspeed : 0 ≤ speed)
    (hdist : ∀ s t : ℝ, dist (curve s) (curve t) = speed * |s - t|) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) (univ : Set ℂ) (fun p : ℂ ↦ curve p.im) := by
  let reference (p : ℂ) := curve p.im
  have hLip : LipschitzWith ⟨speed, hspeed⟩ reference := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (curve p.im) (curve q.im) ≤ speed * dist p q
    rw [hdist, dist_eq_norm]
    have hnorm : |p.im - q.im| ≤ ‖p - q‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (p - q)
    exact mul_le_mul_of_nonneg_left hnorm hspeed
  let hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (univ : Set ℂ) reference :=
    diskProto_localEnergy isOpen_univ hLip.locallyLipschitz (fun _ _ ↦ rfl)
  refine ⟨hLip.continuous, hf, ?_⟩
  intro p _
  let B := Metric.ball p 1
  have hB : IsOpen B := Metric.isOpen_ball
  have hcB : IsCompact (closure B) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  refine ⟨B, hB, Metric.mem_ball_self zero_lt_one, hcB, subset_univ _, ?_⟩
  intro competitor hw hperturb
  have hdiag (direction : ℂ) : (fun x ↦ (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form x direction direction)
      =ᵐ[volume] (fun _ ↦ (speed * |direction.im|) ^ 2) := by
    rw [← diskProto_volume, ← Measure.restrict_univ (μ := riemannianVolume 𝓘(ℝ, ℂ) ℂ)]
    apply diskProto_diagUnique hf isOpen_univ subset_rfl hLip.continuous.continuousOn
    · exact fun _ _ _ ↦ aemeasurable_const
    · intro S _ _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have heq (x : ℂ) : dist (reference (x + t • direction)) (reference x) ^ 2 / t ^ 2 =
          (speed * |direction.im|) ^ 2 := by
        simp only [reference, hdist, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, add_sub_cancel_left, abs_mul,
          abs_of_pos ht]
        field_simp <;> ring
      simp only [heq, sub_self, abs_zero, ENNReal.ofReal_zero, lintegral_zero]
  have hEref : ksEnergy 𝓘(ℝ, ℂ) hf B = ENNReal.ofReal (speed ^ 2) * volume B := by
    unfold ksEnergy
    rw [diskProto_volume, ← Measure.restrict_apply_univ]
    refine (lintegral_congr_ae ?_).trans (lintegral_const _)
    filter_upwards [(hdiag (1 : ℂ)).filter_mono (ae_mono Measure.restrict_le_self),
      (hdiag Complex.I).filter_mono (ae_mono Measure.restrict_le_self)] with x h₁ h₂
    rw [diskProto_density, h₁, h₂]
    simp
  by_cases hzero : speed = 0
  · simp [hEref, hzero]
  have hpos : 0 < speed := lt_of_le_of_ne hspeed (Ne.symm hzero)
  have hcurve : Function.Injective curve := by
    intro s t hst
    have he := (hdist s t).symm.trans (by rw [hst, dist_self])
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hzero))
  let projected : Z → ℝ := Function.extend curve (fun t ↦ speed * t) (fun _ ↦ 0)
  have hprojected (t : ℝ) : projected (curve t) = speed * t := hcurve.extend_apply _ _ _
  have hprojLip : LipschitzOnWith 1 projected (range curve) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [hprojected, hprojected, hdist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hpos]
    simp
  obtain ⟨project, hproject, hextend⟩ := hprojLip.extend_real
  have hproject_curve (t : ℝ) : project (curve t) = speed * t :=
    (hextend (mem_range_self t)).symm.trans (hprojected t)
  obtain ⟨K, hK, hKB, heq⟩ := hperturb
  let correction (x : ℂ) := project (competitor x) - speed * x.im
  have hzeroCorrection (x : ℂ) (hx : x ∉ K) : correction x = 0 := by
    simp [correction, heq hx, hproject_curve]
  have hcint : Integrable correction volume := by
    have hfmeas : AEStronglyMeasurable competitor (volume : Measure ℂ) := by
      simpa [diskProto_volume] using hw.2.1
    have hpmeas := hproject.continuous.comp_aestronglyMeasurable hfmeas
    let base := curve 0
    have hd2lt : (∫⁻ x in K, edist (competitor x) base ^ (2 : ℕ) ∂volume) < ⊤ := by
      simpa [diskProto_volume] using (hw.2.2 K hK (subset_univ _) ).1 base
    have hd2meas : AEMeasurable (fun x ↦ edist (competitor x) base ^ (2 : ℕ))
        ((volume : Measure ℂ).restrict K) :=
      ((hfmeas.mono_measure Measure.restrict_le_self).edist aestronglyMeasurable_const).pow_const _
    have hd2 : IntegrableOn (fun x ↦ dist (competitor x) base ^ (2 : ℕ)) K volume :=
      (integrable_toReal_of_lintegral_ne_top hd2meas hd2lt.ne).congr
        (Eventually.of_forall fun x ↦ by simp [edist_dist, dist_nonneg])
    have hpK : IntegrableOn (fun x ↦ project (competitor x)) K volume := by
      have hone : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) K volume :=
        integrableOn_const (hK.measure_lt_top (μ := volume)).ne
      refine (hone.add hd2).mono'
        (hpmeas.mono_measure Measure.restrict_le_self) (Eventually.of_forall fun x ↦ ?_)
      have hdist' := hproject.dist_le_mul (competitor x) base
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist'
      have hpb : project base = 0 := by simp [base, hproject_curve]
      rw [hpb, sub_zero] at hdist'
      change ‖project (competitor x)‖ ≤ (1 : ℝ) + dist (competitor x) base ^ 2
      rw [Real.norm_eq_abs]
      exact hdist'.trans (by nlinarith [sq_nonneg (dist (competitor x) base - 1)])
    have hcorrK : IntegrableOn correction K volume := hpK.sub
      ((continuous_const.mul Complex.continuous_im).continuousOn.integrableOn_compact hK)
    have hind : K.indicator correction = correction :=
      funext fun x ↦ by by_cases hx : x ∈ K <;> simp [hx, hzeroCorrection]
    rw [← hind]
    exact (integrable_indicator_iff hK.measurableSet).2 hcorrK
  let angular (x : ℂ) := (ksPullbackTensor 𝓘(ℝ, ℂ) hw).form x Complex.I Complex.I
  let error (t : ℝ) : ℝ≥0∞ := ∫⁻ x in closure B, ENNReal.ofReal
    |dist (competitor (x + t • Complex.I)) (competitor x) ^ 2 / t ^ 2 - angular x| ∂volume
  have herror : Tendsto error (𝓝[>] 0) (𝓝 0) := by
    simpa only [error, angular, diskProto_volume] using
      diskProto_directionalLimit hw Complex.I hcB (subset_univ _)
  have hangmeas : AEMeasurable angular ((volume : Measure ℂ).restrict B) := by
    rw [← diskProto_volume]
    exact (diskProto_diagMeasurable hw Complex.I hcB (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal (speed ^ 2) * volume B ≤
      (∫⁻ x in B, ENNReal.ofReal (angular x) ∂volume) + error t := by
    filter_upwards [self_mem_nhdsWithin, diskProto_smallTranslation hB hK hKB (-Complex.I)]
      with t (ht : 0 < t) hshift
    let shifted (x : ℂ) := correction (x + t • Complex.I)
    let signed (x : ℂ) := (project (competitor (x + t • Complex.I)) - project (competitor x)) / t
    have hsint : Integrable shifted volume :=
      diskExhaustion_integrableTranslate (g := correction) hcint (t • Complex.I)
    have houtside (x : ℂ) (hx : x ∉ B) : shifted x = 0 := by
      apply hzeroCorrection
      intro hk
      apply hx
      have hh := hshift hk
      simpa [smul_neg, shifted] using hh
    have hcancel : (∫ x in B, shifted x ∂volume) = ∫ x in B, correction x ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero houtside,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ hzeroCorrection x (fun hxK ↦ hx (hKB hxK)))]
      exact integral_add_right_eq_self correction (t • Complex.I)
    have hsigned : signed = fun x ↦ speed + (shifted x - correction x) / t := by
      funext x
      simp only [signed, correction, shifted, Complex.add_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      field_simp
      ring
    have hfin : IsFiniteMeasure ((volume : Measure ℂ).restrict B) :=
      ⟨by simpa using (measure_mono subset_closure).trans_lt hcB.measure_lt_top⟩
    have hdiff : IntegrableOn (fun x ↦ (shifted x - correction x) / t) B volume :=
      ((hsint.sub hcint).div_const _).integrableOn
    have hint : IntegrableOn signed B volume := by
      rw [hsigned]
      exact (integrable_const _).add hdiff
    have hmean : (∫ x in B, signed x ∂volume) = speed * ((volume : Measure ℂ).restrict B).real univ := by
      rw [hsigned, integral_add (integrable_const _) hdiff, integral_div,
        integral_sub hsint.integrableOn hcint.integrableOn, hcancel, integral_const, sub_self,
        zero_div, add_zero, smul_eq_mul, mul_comm]
    have hsq := diskExhaustion_sqIntegral _ hint hmean
    rw [Measure.restrict_apply_univ] at hsq
    refine hsq.trans ?_
    refine (lintegral_mono (f := fun x ↦ ENNReal.ofReal (signed x ^ 2))
      (g := fun x ↦ ENNReal.ofReal (angular x) + ENNReal.ofReal
        |dist (competitor (x + t • Complex.I)) (competitor x) ^ 2 / t ^ 2 - angular x|) ?_).trans ?_
    · intro x
      have hdist' := hproject.dist_le_mul (competitor (x + t • Complex.I)) (competitor x)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist'
      have hsq' := pow_le_pow_left₀ (abs_nonneg _) hdist' 2
      rw [sq_abs] at hsq'
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      calc
        signed x ^ 2 ≤ dist (competitor (x + t • Complex.I)) (competitor x) ^ 2 / t ^ 2 := by
          dsimp only [signed]
          rw [div_pow]
          exact div_le_div_of_nonneg_right hsq' (sq_nonneg t)
        _ ≤ angular x + |dist (competitor (x + t • Complex.I)) (competitor x) ^ 2 / t ^ 2 - angular x| := by
          linarith [le_abs_self (dist (competitor (x + t • Complex.I)) (competitor x) ^ 2 / t ^ 2 - angular x)]
    · rw [lintegral_add_left' hangmeas.ennreal_ofReal]
      change (∫⁻ x in B, ENNReal.ofReal (angular x)) + _ ≤
        (∫⁻ x in B, ENNReal.ofReal (angular x)) + error t
      gcongr
      exact lintegral_mono' (Measure.restrict_mono subset_closure le_rfl) le_rfl
  rw [hEref]
  have hle : ENNReal.ofReal (speed ^ 2) * volume B ≤
      ∫⁻ x in B, ENNReal.ofReal (angular x) := by
    apply ge_of_tendsto _ hsmall
    simpa only [add_zero] using (tendsto_const_nhds.add herror)
  refine hle.trans ?_
  unfold ksEnergy
  rw [diskProto_volume]
  apply lintegral_mono_ae
  have hae := (ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, ℂ) hw).filter_mono
    (ae_mono (Measure.restrict_mono (subset_univ B) (μ := riemannianVolume 𝓘(ℝ, ℂ) ℂ) le_rfl))
  rw [diskProto_volume] at hae
  filter_upwards [hae] with x hx
  rw [diskProto_density]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (hx.2 (1 : ℂ)))

theorem diskExhaustion_logExp (T : ℝ) : diskLogRadius (Real.exp (-T)) = T := by
  simp [diskLogRadius, one_div, Real.log_inv, Real.log_exp]

theorem diskExhaustion_expLog (r : ℝ) (hr : 0 < r) :
    Real.exp (-diskLogRadius r) = r := by
  rw [diskLogRadius, Real.exp_neg, Real.exp_log (one_div_pos.mpr hr)]
  simp

theorem diskExhaustion_tendsto_logRadius :
    Tendsto diskLogRadius (nhdsWithin 0 (Ioo (0 : ℝ) (1 / 2))) atTop := by
  rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
  unfold diskLogRadius
  simp only [one_div, Real.log_inv]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem diskExhaustion_logTwo_lt : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  norm_num at h ⊢
  exact h

theorem diskExhaustion_stripFrontier {T : ℝ} (hT : 0 < T) :
    frontier {p : ℂ | p.re ∈ Ioo 0 T} = {p : ℂ | p.re = 0 ∨ p.re = T} := by
  change frontier (Complex.re ⁻¹' Ioo 0 T) = _
  rw [← Complex.isOpenMap_re.preimage_frontier_eq_frontier_preimage Complex.continuous_re,
    frontier_Ioo hT]
  ext p
  simp

theorem diskExhaustion_squaredTriangle {Z : Type*} [MetricSpace Z]
    (start center finish : Z) :
    |dist start finish ^ 2 - dist start center ^ 2 - dist center finish ^ 2| ≤
      2 * dist start center * dist center finish := by
  have hl : |dist start center - dist center finish| ≤ dist start finish := by
    apply abs_le.mpr
    constructor
    · linarith [dist_triangle center start finish, dist_comm center start]
    · linarith [dist_triangle start finish center, dist_comm finish center]
  have hlo := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hlo
  have hup := pow_le_pow_left₀ dist_nonneg (dist_triangle start center finish) 2
  exact abs_le.mpr ⟨by nlinarith only [hlo], by nlinarith only [hup]⟩

theorem diskExhaustion_quadrilateral {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    (a b c d : Z) :
    dist a d ^ 2 + dist c b ^ 2 ≤
      dist a b ^ 2 + dist c d ^ 2 + dist a c ^ 2 + dist b d ^ 2 := by
  let midpointAD := catZeroGeodesic a d (1 / 2)
  let midpointCB := catZeroGeodesic c b (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hc := (isGeodesicSegment_catZeroGeodesic a d).dist_sq_le c hhalf
  have hb := (isGeodesicSegment_catZeroGeodesic a d).dist_sq_le b hhalf
  have hm := (isGeodesicSegment_catZeroGeodesic c b).dist_sq_le midpointAD hhalf
  change dist midpointAD midpointCB ^ 2 ≤ (1 - 1 / 2) * dist midpointAD c ^ 2 +
    (1 / 2) * dist midpointAD b ^ 2 - (1 / 2) * (1 - 1 / 2) * dist c b ^ 2 at hm
  rw [dist_comm midpointAD c, dist_comm midpointAD b] at hm
  rw [dist_comm c a] at hc
  rw [dist_comm b a] at hb
  change dist c midpointAD ^ 2 ≤ _ at hc
  change dist b midpointAD ^ 2 ≤ _ at hb
  linarith only [hc, hb, hm, sq_nonneg (dist midpointAD midpointCB)]

theorem diskExhaustion_interpolationDifference {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    (a b c d : Z) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (catZeroGeodesic a c s) (catZeroGeodesic b d t) ^ 2 - dist a b ^ 2 ≤
      s * (dist c d ^ 2 - dist a b ^ 2) +
        (t - s) * (dist a d ^ 2 - dist a b ^ 2 - dist b d ^ 2) +
        |t - s| * s * (2 * dist b d * (dist a b + dist c d)) +
        (t - s) ^ 2 * dist b d ^ 2 := by
  let p := catZeroGeodesic a c s
  let q := catZeroGeodesic b d t
  have ha := (isGeodesicSegment_catZeroGeodesic a c).dist_sq_le b hs
  have hd := (isGeodesicSegment_catZeroGeodesic a c).dist_sq_le d hs
  have hq := (isGeodesicSegment_catZeroGeodesic b d).dist_sq_le p ht
  rw [dist_comm p b, dist_comm p d] at hq
  rw [dist_comm b a, dist_comm b c] at ha
  rw [dist_comm d a, dist_comm d c] at hd
  have hab := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)
  have hcd := mul_le_mul_of_nonneg_left hd ht.1
  have hquad := mul_le_mul_of_nonneg_left (diskExhaustion_quadrilateral a b c d)
    (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
  have hacross := diskExhaustion_squaredTriangle a b d
  have hdcross := diskExhaustion_squaredTriangle c d b
  rw [dist_comm d b] at hdcross
  have habs : |dist a b ^ 2 + dist c d ^ 2 - dist a d ^ 2 - dist c b ^ 2 +
      2 * dist b d ^ 2| ≤ 2 * dist b d * (dist a b + dist c d) := by
    rw [show dist a b ^ 2 + dist c d ^ 2 - dist a d ^ 2 - dist c b ^ 2 +
        2 * dist b d ^ 2 =
      -(dist a d ^ 2 - dist a b ^ 2 - dist b d ^ 2) +
        -(dist c b ^ 2 - dist c d ^ 2 - dist b d ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    linarith only [hacross, hdcross]
  have hcross :
      (t - s) * s * (dist a b ^ 2 + dist c d ^ 2 - dist a d ^ 2 - dist c b ^ 2 +
        2 * dist b d ^ 2) ≤ |t - s| * s * (2 * dist b d * (dist a b + dist c d)) := by
    rw [mul_right_comm (t - s), mul_right_comm |t - s|]
    apply mul_le_mul_of_nonneg_right _ hs.1
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  change dist p q ^ 2 - dist a b ^ 2 ≤ _
  change dist p q ^ 2 ≤ (1 - t) * dist b p ^ 2 + t * dist d p ^ 2 - _ at hq
  change (1 - t) * dist b p ^ 2 ≤ _ at hab
  change t * dist d p ^ 2 ≤ _ at hcd
  linarith only [hq, hab, hcd, hquad, hcross]

theorem diskExhaustion_scaledInterpolation {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    (a b c d : Z) {s t scale h L : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hscale : scale ∈ Icc 0 1) (hh : 0 < h) (hL : 0 ≤ L) (hLip : |t - s| ≤ L * h) :
    let old := dist a b / h
    let new := dist c d / h
    let gap := dist b d
    (dist (catZeroGeodesic a c (scale * s)) (catZeroGeodesic b d (scale * t)) / h) ^ 2 - old ^ 2 ≤
      scale * (s * (new ^ 2 - old ^ 2) +
        (t - s) * (dist a d ^ 2 - dist a b ^ 2 - gap ^ 2) / h ^ 2) +
      scale ^ 2 * (L * (old ^ 2 + new ^ 2) + (2 * L + L ^ 2) * gap ^ 2) := by
  dsimp only
  let old := dist a b / h
  let new := dist c d / h
  let gap := dist b d
  let midStart := catZeroGeodesic a c (scale * s)
  let midFinish := catZeroGeodesic b d (scale * t)
  have hscales : scale * s ∈ Icc 0 1 := ⟨mul_nonneg hscale.1 hs.1,
    mul_le_one₀ hscale.2 hs.1 hs.2⟩
  have hscalet : scale * t ∈ Icc 0 1 := ⟨mul_nonneg hscale.1 ht.1,
    mul_le_one₀ hscale.2 ht.1 ht.2⟩
  have hv := diskExhaustion_interpolationDifference a b c d hscales hscalet
  rw [← mul_sub] at hv
  have hscaled : |scale * (t - s)| ≤ scale * (L * h) := by
    rw [abs_mul, abs_of_nonneg hscale.1]
    exact mul_le_mul_of_nonneg_left hLip hscale.1
  have hgap : 0 ≤ gap := dist_nonneg
  have herror₁ : |scale * (t - s)| * (scale * s) * (2 * gap * (dist a b + dist c d)) ≤
      (scale * h) ^ 2 * L * (old ^ 2 + new ^ 2 + 2 * gap ^ 2) := by
    calc
      _ ≤ (scale * (L * h)) * scale * (2 * gap * (dist a b + dist c d)) := by
        have hnonneg := mul_nonneg hscale.1 hs.1
        have hle := mul_le_of_le_one_right hscale.1 hs.2
        have hmul := mul_nonneg hscale.1 (mul_nonneg hL hh.le)
        gcongr
      _ = (scale * h) ^ 2 * L * (2 * gap * (old + new)) := by
        dsimp only [old, new]
        field_simp <;> ring
      _ ≤ _ := by
        gcongr
        nlinarith only [sq_nonneg (old - gap), sq_nonneg (new - gap)]
  have herror₂ : (scale * (t - s)) ^ 2 * gap ^ 2 ≤ (scale * h) ^ 2 * L ^ 2 * gap ^ 2 := by
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) hscaled 2
    rw [sq_abs] at hsquare
    calc
      _ ≤ (scale * (L * h)) ^ 2 * gap ^ 2 := mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
      _ = _ := by ring
  change (dist midStart midFinish / h) ^ 2 - old ^ 2 ≤ _
  calc
    _ = (dist midStart midFinish ^ 2 - dist a b ^ 2) / h ^ 2 := by
      rw [div_pow, sub_div]
      simp only [old, div_pow]
    _ ≤ (scale * s * (dist c d ^ 2 - dist a b ^ 2) +
        scale * (t - s) * (dist a d ^ 2 - dist a b ^ 2 - gap ^ 2) +
        (scale * h) ^ 2 * (L * (old ^ 2 + new ^ 2) + (2 * L + L ^ 2) * gap ^ 2)) / h ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      change dist midStart midFinish ^ 2 - dist a b ^ 2 ≤ _ at hv
      change _ ≤ _ at hv
      linarith only [hv, herror₁, herror₂]
    _ = _ := by
      dsimp only [old, new]
      field_simp
      ring

theorem diskExhaustion_le_of_smallVariation {left right error : ℝ}
    (h : ∀ scale ∈ Ioo (0 : ℝ) 1, scale * left ≤ scale * right + scale ^ 2 * error) : left ≤ right := by
  have hcont : Continuous (fun t : ℝ ↦ right + t * error) := by fun_prop
  have hlimit : Tendsto (fun t : ℝ ↦ right + t * error) (𝓝[>] 0) (𝓝 right) := by
    simpa only [zero_mul, add_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlimit ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  apply (mul_le_mul_iff_right₀ ht.1).1
  convert h t ht using 1
  ring

theorem diskExhaustion_translationFlow {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (direction : ℂ) :
    IsKSLocalFlow 𝓘(ℝ, ℂ) (U := U) (fun _ ↦ direction)
      {p : ℝ × ℂ | p.2 ∈ U ∧ p.2 + p.1 • direction ∈ U}
      (fun t p ↦ p + t • direction) := by
  let speed := (1 : ℝ →L[ℝ] ℝ).smulRight direction
  have hcont : Continuous (fun p : ℝ × ℂ ↦ p.2 + p.1 • direction) := by fun_prop
  refine ⟨(hU.preimage continuous_snd).inter (hU.preimage hcont), ?_, ?_,
    hcont.continuousOn, ?_, ?_, ?_⟩
  · rintro ⟨time, point⟩ ⟨ht, hp⟩
    have hzero : time = 0 := ht
    subst time
    exact ⟨hp, by simpa using hp⟩
  · intro p hp
    have hc := ((hconv.translate_preimage_right p).linear_preimage speed.toLinearMap).ordConnected
    have heq : {t : ℝ | p ∈ U ∧ p + t • direction ∈ U} =
        speed.toLinearMap ⁻¹' ((fun x ↦ p + x) ⁻¹' U) := by
      ext t
      simp [hp, speed]
    change OrdConnected {t : ℝ | p ∈ U ∧ p + t • direction ∈ U}
    rw [heq]
    exact hc
  · intro p _
    simp
  · intro p _ t ht
    refine ⟨ht.2, ?_⟩
    exact (show HasFDerivAt (fun s : ℝ ↦ p + s • direction) speed t by
      simpa [speed] using speed.hasFDerivAt.const_add p).hasMFDerivAt
  · intro p _ s t _ _ _
    simp only [add_smul]
    abel

open MeasureTheory in
theorem diskExhaustion_directionIntegral {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U W : Set ℂ} {f : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hconv : Convex ℝ U)
    (hW : IsOpen W) (hcW : IsCompact (closure W)) (hWU : closure W ⊆ U)
    (direction : ℂ) :
    let approx := fun (t : ℝ) (p : ℂ) ↦ (dist (f (p + t • direction)) (f p) / t) ^ 2
    let diagonal := fun p ↦ (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction
    IntegrableOn diagonal W volume ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, IntegrableOn (approx t) W volume) ∧
      ∀ weight : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun t ↦ ∫ p in W, weight p * approx t p ∂volume) (𝓝[>] 0)
          (𝓝 (∫ p in W, weight p * diagonal p ∂volume)) := by
  let D := {p : ℝ × ℂ | p.2 ∈ U ∧ p.2 + p.1 • direction ∈ U}
  obtain ⟨hi, ha, hlim⟩ := ks_directionalSpeed_localFlow 𝓘(ℝ, ℂ) hf
    (fun _ ↦ direction) (diskProto_constField U direction) D (fun t p ↦ p + t • direction)
    (diskExhaustion_translationFlow hf.1 hconv direction) f EventuallyEq.rfl W hW hcW hWU
  rw [diskProto_volume] at hi ha hlim
  dsimp only
  refine ⟨(integrableOn_iff_comap_subtypeVal hW.measurableSet).mpr hi,
    ha.mono (fun t ht ↦ (integrableOn_iff_comap_subtypeVal hW.measurableSet).mpr ht), ?_⟩
  intro weight
  have hh := hlim (weight.compContinuous ⟨Subtype.val, continuous_subtype_val⟩)
  change Tendsto (fun t ↦ ∫ p : W, weight p * (dist (f (p + t • direction)) (f p) / t) ^ 2
      ∂Measure.comap Subtype.val volume) (𝓝[>] 0)
    (𝓝 (∫ p : W, weight p * (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction
      ∂Measure.comap Subtype.val volume)) at hh
  have happrox (t : ℝ) := integral_subtype_comap (μ := (volume : Measure ℂ)) hW.measurableSet
    (fun p ↦ weight p * (dist (f (p + t • direction)) (f p) / t) ^ 2)
  have hdiag := integral_subtype_comap (μ := (volume : Measure ℂ)) hW.measurableSet
    (fun p ↦ weight p * (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p direction direction)
  simp_rw [happrox, hdiag] at hh
  exact hh

noncomputable def diskExhaustion_sampledEnergy {Z : Type*} [MetricSpace Z]
    (f : ℂ → Z) (t : ℝ) (p : ℂ) : ℝ :=
  (dist (f (p + t • (1 : ℂ))) (f p) / t) ^ 2 +
    (dist (f (p + t • Complex.I)) (f p) / t) ^ 2

noncomputable def diskExhaustion_crossTerm {Z : Type*} [MetricSpace Z]
    (η : ℂ → ℝ) (f g : ℂ → Z) (h : ℝ) (p direction : ℂ) : ℝ :=
  let next := p + h • direction
  (η next - η p) * (dist (f p) (g next) ^ 2 - dist (f p) (f next) ^ 2 -
    dist (f next) (g next) ^ 2) / h ^ 2

theorem diskExhaustion_gapSq {Z : Type*} [MetricSpace Z]
    (a b c d : Z) {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1) :
    dist b d ^ 2 ≤ 3 * (dist a c ^ 2 + (dist a b / h) ^ 2 + (dist c d / h) ^ 2) := by
  have hleft : dist a b ≤ dist a b / h := by
    rw [le_div_iff₀ hh]
    exact mul_le_of_le_one_right dist_nonneg hsmall
  have hright : dist c d ≤ dist c d / h := by
    rw [le_div_iff₀ hh]
    exact mul_le_of_le_one_right dist_nonneg hsmall
  have hbound : dist b d ≤ dist a c + dist a b / h + dist c d / h := by
    have hh := dist_triangle4 b a c d
    rw [dist_comm b a] at hh
    linarith only [hh, hleft, hright]
  refine (pow_le_pow_left₀ dist_nonneg hbound 2).trans ?_
  nlinarith only [sq_nonneg (dist a c - dist a b / h),
    sq_nonneg (dist a c - dist c d / h), sq_nonneg (dist a b / h - dist c d / h)]

theorem diskExhaustion_sampledVariation {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    (f g : ℂ → Z) {η : ℂ → ℝ} {L : NNReal} (hL : LipschitzWith L η)
    (hrange : ∀ p, η p ∈ Icc 0 1) {scale h : ℝ} (hscale : scale ∈ Icc 0 1) (hh : h ∈ Ioo 0 1)
    (p : ℂ) :
    let test := fun q ↦ catZeroGeodesic (f q) (g q) (scale * η q)
    let coefficient := (L : ℝ) + 3 * (2 * (L : ℝ) + (L : ℝ) ^ 2)
    diskExhaustion_sampledEnergy test h p - diskExhaustion_sampledEnergy f h p ≤
      scale * (η p * (diskExhaustion_sampledEnergy g h p - diskExhaustion_sampledEnergy f h p) +
        diskExhaustion_crossTerm η f g h p 1 + diskExhaustion_crossTerm η f g h p Complex.I) +
      scale ^ 2 * coefficient * (diskExhaustion_sampledEnergy f h p +
        diskExhaustion_sampledEnergy g h p + 2 * dist (f p) (g p) ^ 2) := by
  dsimp only
  let test := fun q ↦ catZeroGeodesic (f q) (g q) (scale * η q)
  let factor := 2 * (L : ℝ) + (L : ℝ) ^ 2
  let speed := (L : ℝ) + 3 * factor
  have hdir (direction : ℂ) (hnorm : ‖direction‖ = 1) :
      let q := p + h • direction
      (dist (test q) (test p) / h) ^ 2 - (dist (f q) (f p) / h) ^ 2 ≤
        scale * (η p * ((dist (g q) (g p) / h) ^ 2 - (dist (f q) (f p) / h) ^ 2) +
          diskExhaustion_crossTerm η f g h p direction) +
        scale ^ 2 * speed * ((dist (f q) (f p) / h) ^ 2 + (dist (g q) (g p) / h) ^ 2 +
          dist (f p) (g p) ^ 2) := by
    let q := p + h • direction
    have hqp : dist q p = h := by
      rw [dist_eq_norm]
      simp [q, norm_smul, Real.norm_of_nonneg hh.1.le, hnorm]
    have hLip : |η q - η p| ≤ (L : ℝ) * h := by
      rw [← hqp, ← Real.dist_eq]
      exact hL.dist_le_mul q p
    have hi := diskExhaustion_scaledInterpolation (f p) (f q) (g p) (g q)
      (hrange p) (hrange q) hscale hh.1 NNReal.zero_le_coe hLip
    have herr := diskExhaustion_gapSq (f p) (f q) (g p) (g q) hh.1 hh.2.le
    have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
    change (dist (test q) (test p) / h) ^ 2 - _ ≤ _
    rw [dist_comm (test q) (test p), dist_comm (f q) (f p), dist_comm (g q) (g p)]
    dsimp only at hi
    refine hi.trans ?_
    have hbound := mul_le_mul_of_nonneg_left herr hfactor
    dsimp only [test, diskExhaustion_crossTerm, q, speed, factor] at *
    have hadd := mul_nonneg (NNReal.zero_le_coe : 0 ≤ (L : ℝ)) (sq_nonneg (dist (f p) (g p)))
    rw [mul_assoc (scale ^ 2)]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg scale)
    linarith only [hbound, hadd]
  have hre := hdir 1 (by simp)
  have him := hdir Complex.I (by simp)
  dsimp only [diskExhaustion_sampledEnergy] at *
  change diskExhaustion_sampledEnergy test h p - _ ≤ _
  dsimp only [diskExhaustion_sampledEnergy]
  linarith only [hre, him]

open MeasureTheory in
theorem diskExhaustion_mulWeight {μ : Measure ℂ} {g : ℂ → ℝ}
    (hg : Integrable g μ) (weight : BoundedContinuousFunction ℂ ℝ) :
    Integrable (fun p ↦ weight p * g p) μ :=
  hg.bdd_mul weight.continuous.aestronglyMeasurable
    (Eventually.of_forall weight.norm_coe_le_norm)

open MeasureTheory in
theorem diskExhaustion_sampledIntegral {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U W : Set ℂ} {f : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hconv : Convex ℝ U)
    (hW : IsOpen W) (hcW : IsCompact (closure W)) (hWU : closure W ⊆ U) :
    IntegrableOn (ksEnergyDensity 𝓘(ℝ, ℂ) hf) W volume ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, IntegrableOn (diskExhaustion_sampledEnergy f t) W volume) ∧
      ∀ weight : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun t ↦ ∫ p in W, weight p * diskExhaustion_sampledEnergy f t p ∂volume)
          (𝓝[>] 0) (𝓝 (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume)) := by
  obtain ⟨horiz, hHoriz, hlimHoriz⟩ := diskExhaustion_directionIntegral hf hconv hW hcW hWU 1
  obtain ⟨vert, hVert, hlimVert⟩ := diskExhaustion_directionIntegral hf hconv hW hcW hWU Complex.I
  have hsample := (hHoriz.and hVert).mono (fun _ h ↦ h.1.add h.2)
  refine ⟨?_, hsample, ?_⟩
  · convert horiz.add vert using 1
    funext p
    exact diskProto_density hf p
  · intro weight
    have hsum := (hlimHoriz weight).add (hlimVert weight)
    have heq : (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume) =
        (∫ p in W, weight p * (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p (1 : ℂ) (1 : ℂ) ∂volume) +
          (∫ p in W, weight p * (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p Complex.I Complex.I ∂volume) := by
      simp only [diskProto_density, mul_add]
      exact integral_add
        (diskExhaustion_mulWeight (μ := (volume : Measure ℂ).restrict W) horiz weight)
        (diskExhaustion_mulWeight (μ := (volume : Measure ℂ).restrict W) vert weight)
    rw [heq]
    refine hsum.congr' ?_
    filter_upwards [hHoriz, hVert] with t htH htV
    simp only [diskExhaustion_sampledEnergy, mul_add]
    exact (integral_add (diskExhaustion_mulWeight htH weight) (diskExhaustion_mulWeight htV weight)).symm

open MeasureTheory in
theorem diskExhaustion_realEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U W : Set ℂ} {f : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hWU : W ⊆ U)
    (hfin : IntegrableOn (ksEnergyDensity 𝓘(ℝ, ℂ) hf) W volume) :
    0 ≤ (∫ p in W, ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume) ∧
      ENNReal.ofReal (∫ p in W, ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume) =
        ksEnergy 𝓘(ℝ, ℂ) hf W := by
  have hnonneg := (ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, ℂ) hf).filter_mono
    (ae_mono (Measure.restrict_mono hWU (μ := riemannianVolume 𝓘(ℝ, ℂ) ℂ) le_rfl))
  rw [diskProto_volume] at hnonneg
  have h : ∀ᵐ p ∂(volume : Measure ℂ).restrict W, 0 ≤ ksEnergyDensity 𝓘(ℝ, ℂ) hf p :=
    hnonneg.mono (fun p hp ↦ by
    rw [diskProto_density]
    exact add_nonneg (hp.2 _) (hp.2 _))
  refine ⟨integral_nonneg_of_ae h, ?_⟩
  rw [ksEnergy, diskProto_volume]
  exact ofReal_integral_eq_lintegral_ofReal hfin h

open MeasureTheory in
noncomputable def diskExhaustion_ballAverage {Z : Type*} [MetricSpace Z]
    (U : Set ℂ) (f : ℂ → Z) (r : NNReal) (p : ℂ) : ENNReal :=
  let B := Metric.eball p (r : ENNReal) ∩ U
  (∫⁻ q in B, edist (f p) (f q) ^ 2 ∂volume) / ((r : ENNReal) ^ 2 * volume B)

open MeasureTheory in
theorem diskExhaustion_ballAverage_measurable {Z : Type*} [MetricSpace Z]
    {U : Set ℂ} (hU : MeasurableSet U) {f : ℂ → Z} (hf : StronglyMeasurable f) (r : NNReal) :
    Measurable (diskExhaustion_ballAverage U f r) := by
  let pairBall := {pair : ℂ × ℂ | edist pair.1 pair.2 < (r : ENNReal) ∧ pair.2 ∈ U}
  have hpair : MeasurableSet pairBall :=
    (measurableSet_lt measurable_edist measurable_const).inter (measurable_snd hU)
  have hsection (p : ℂ) : Prod.mk p ⁻¹' pairBall = Metric.eball p (r : ENNReal) ∩ U := by
    ext q
    change (edist p q < (r : ENNReal) ∧ q ∈ U) ↔ (edist q p < (r : ENNReal) ∧ q ∈ U)
    rw [edist_comm p q]
  let squared (pair : ℂ × ℂ) : ENNReal := edist (f pair.1) (f pair.2) ^ 2
  have hsquared : Measurable squared := ((continuous_edist.comp_stronglyMeasurable
    ((hf.comp_measurable measurable_fst).prodMk
      (hf.comp_measurable measurable_snd))).measurable).pow_const 2
  have hnum : Measurable (fun p ↦ ∫⁻ q in Metric.eball p (r : ENNReal) ∩ U,
      edist (f p) (f q) ^ 2 ∂volume) := by
    have hm := ((hsquared.indicator hpair).lintegral_prod_right' (ν := (volume : Measure ℂ)))
    convert hm using 1
    funext p
    rw [← hsection p, ← lintegral_indicator (measurable_prodMk_left hpair)]
    rfl
  have hden := (measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) hpair).const_mul
    ((r : ENNReal) ^ 2)
  simp_rw [hsection] at hden
  exact hnum.div hden

open MeasureTheory in
theorem diskExhaustion_ballAverage_congr {Z : Type*} [MetricSpace Z]
    {U K : Set ℂ} {f g : ℂ → Z} (hKU : K ⊆ U)
    (heq : f =ᵐ[(volume : Measure ℂ).restrict U] g) (r : NNReal) :
    diskExhaustion_ballAverage U f r =ᵐ[(volume : Measure ℂ).restrict K]
      diskExhaustion_ballAverage U g r := by
  filter_upwards [heq.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl))] with p hp
  dsimp only [diskExhaustion_ballAverage]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [heq.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))]
    with q hq
  rw [hp, hq]

open MeasureTheory in
theorem diskExhaustion_ballAverage_aemeasurable {Z : Type*} [MetricSpace Z]
    {U K : Set ℂ} (hU : MeasurableSet U) (hKU : K ⊆ U) {f : ℂ → Z}
    (hf : AEStronglyMeasurable f ((volume : Measure ℂ).restrict U)) (r : NNReal) :
    AEMeasurable (diskExhaustion_ballAverage U f r) ((volume : Measure ℂ).restrict K) :=
  (diskExhaustion_ballAverage_measurable hU hf.stronglyMeasurable_mk r).aemeasurable.congr
    (diskExhaustion_ballAverage_congr hKU hf.ae_eq_mk r).symm

open MeasureTheory Bundle in
theorem diskExhaustion_energy_iff_ballAverage {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {U : Set ℂ} {f : ℂ → Z} :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f ↔
      IsOpen U ∧ AEStronglyMeasurable f ((volume : Measure ℂ).restrict U) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ U →
          (∀ q : Z, (∫⁻ p in K, edist (f p) q ^ 2 ∂volume) < ⊤) ∧
            ∃ C : ENNReal, C < ⊤ ∧ ∃ δ : NNReal, 0 < δ ∧
              ∀ r : NNReal, 0 < r → r < δ →
                (∫⁻ p in K, diskExhaustion_ballAverage U f r p ∂volume) ≤ C := by
  unfold HasLocallyFiniteKSEnergy diskExhaustion_ballAverage
  rw [diskProto_volume]
  have hball (p : ℂ) (r : NNReal) :
      {q : ℂ | riemannianEDist 𝓘(ℝ, ℂ) p q < (r : ENNReal)} = Metric.eball p (r : ENNReal) := by
    ext q
    rw [mem_ofPred_eq, Metric.mem_eball, ← IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)), edist_comm]
  simp only [hball]

open MeasureTheory in
theorem diskExhaustion_ballAverage_le {Z : Type*} [MetricSpace Z]
    {U : Set ℂ} (hU : MeasurableSet U) {f g w : ℂ → Z}
    (hf : AEStronglyMeasurable f ((volume : Measure ℂ).restrict U))
    (hg : AEStronglyMeasurable g ((volume : Measure ℂ).restrict U)) (L : NNReal)
    (hincr : ∀ p ∈ U, ∀ q ∈ U, edist (w p) (w q) ^ 2 ≤ (L : ENNReal) *
      (edist (f p) (f q) ^ 2 + edist (g p) (g q) ^ 2 +
        edist p q ^ 2 * edist (f p) (g p) ^ 2))
    (r : NNReal) {p : ℂ} (hp : p ∈ U) :
    diskExhaustion_ballAverage U w r p ≤ (L : ENNReal) *
      (diskExhaustion_ballAverage U f r p + diskExhaustion_ballAverage U g r p +
        edist (f p) (g p) ^ 2) := by
  let B := Metric.eball p (r : ENNReal) ∩ U
  let μ := (volume : Measure ℂ).restrict B
  let distance := edist (f p) (g p) ^ 2
  let scale := (r : ENNReal) ^ 2 * volume B
  let fdist := fun q ↦ edist (f p) (f q) ^ 2
  let gdist := fun q ↦ edist (g p) (g q) ^ 2
  have hμ : μ ≤ (volume : Measure ℂ).restrict U := Measure.restrict_mono inter_subset_right le_rfl
  have hfmeas : AEMeasurable fdist μ :=
    (aestronglyMeasurable_const.edist (hf.mono_measure hμ)).pow_const 2
  have hgmeas : AEMeasurable gdist μ :=
    (aestronglyMeasurable_const.edist (hg.mono_measure hμ)).pow_const 2
  have hB : MeasurableSet B := Metric.isOpen_eball.measurableSet.inter hU
  have hintegral : (∫⁻ q, edist (w p) (w q) ^ 2 ∂μ) ≤ (L : ENNReal) *
      ((∫⁻ q, fdist q ∂μ) + (∫⁻ q, gdist q ∂μ) + (r : ENNReal) ^ 2 * distance * volume B) := by
    calc
      _ ≤ ∫⁻ q, (L : ENNReal) * (fdist q + gdist q + (r : ENNReal) ^ 2 * distance) ∂μ := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem hB fun q hq ↦ (hincr p hp q hq.2).trans ?_)
        have hdist : edist p q ≤ (r : ENNReal) := by
          rw [edist_comm p q]
          exact (Metric.mem_eball.mp hq.1).le
        gcongr
      _ = _ := by
        have hs : AEMeasurable (fun q ↦ fdist q + gdist q) μ := hfmeas.add hgmeas
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' hs,
          lintegral_add_left' hfmeas, lintegral_const]
        simp only [μ, Measure.restrict_apply_univ]
  change (∫⁻ q, edist (w p) (w q) ^ 2 ∂μ) / scale ≤
    (L : ENNReal) * ((∫⁻ q, fdist q ∂μ) / scale + (∫⁻ q, gdist q ∂μ) / scale + distance)
  refine (ENNReal.div_le_div_right hintegral scale).trans ?_
  rw [mul_div_assoc, ENNReal.add_div, ENNReal.add_div]
  gcongr
  change (r : ENNReal) ^ 2 * distance * volume B / scale ≤ distance
  calc
    _ = distance * (scale * scale⁻¹) := by simp only [scale, div_eq_mul_inv]; ac_rfl
    _ ≤ distance * 1 := by gcongr; exact ENNReal.mul_inv_le_one _
    _ = _ := mul_one _

open MeasureTheory in
theorem diskExhaustion_localEnergy_of_increment {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {U : Set ℂ} {f g w : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g) (L : NNReal)
    (hw : AEStronglyMeasurable w ((volume : Measure ℂ).restrict U))
    (hL2 : ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      (∀ q : Z, (∫⁻ p in K, edist (w p) q ^ 2 ∂volume) < ⊤) ∧
        (∫⁻ p in K, edist (f p) (g p) ^ 2 ∂volume) < ⊤)
    (hincr : ∀ p ∈ U, ∀ q ∈ U, edist (w p) (w q) ^ 2 ≤ (L : ENNReal) *
      (edist (f p) (f q) ^ 2 + edist (g p) (g q) ^ 2 +
        edist p q ^ 2 * edist (f p) (g p) ^ 2)) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U w := by
  obtain ⟨hU, hfmeas, hfb⟩ := diskExhaustion_energy_iff_ballAverage.mp hf
  obtain ⟨_, hgmeas, hgb⟩ := diskExhaustion_energy_iff_ballAverage.mp hg
  apply diskExhaustion_energy_iff_ballAverage.mpr
  refine ⟨hU, hw, ?_⟩
  intro K hK hKU
  obtain ⟨_, Cf, hCf, δf, hδf, hfb⟩ := hfb K hK hKU
  obtain ⟨_, Cg, hCg, δg, hδg, hgb⟩ := hgb K hK hKU
  obtain ⟨hWsq, hDist⟩ := hL2 K hK hKU
  refine ⟨hWsq, (L : ENNReal) * (Cf + Cg + ∫⁻ p in K, edist (f p) (g p) ^ 2 ∂volume),
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hCf, hCg⟩, hDist⟩), min δf δg, lt_min hδf hδg, ?_⟩
  intro r hr hrδ
  have ha := diskExhaustion_ballAverage_aemeasurable hU.measurableSet hKU hfmeas r
  have hb := diskExhaustion_ballAverage_aemeasurable hU.measurableSet hKU hgmeas r
  calc
    _ ≤ ∫⁻ p in K, (L : ENNReal) * (diskExhaustion_ballAverage U f r p +
        diskExhaustion_ballAverage U g r p + edist (f p) (g p) ^ 2) ∂volume :=
      lintegral_mono_ae (ae_restrict_of_forall_mem hK.measurableSet fun p hp ↦
        diskExhaustion_ballAverage_le hU.measurableSet hfmeas hgmeas L hincr r (hKU hp))
    _ ≤ _ := by
      have hs : AEMeasurable (fun p ↦ diskExhaustion_ballAverage U f r p +
        diskExhaustion_ballAverage U g r p) ((volume : Measure ℂ).restrict K) := ha.add hb
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' hs,
        lintegral_add_left' ha]
      gcongr
      · exact hfb r hr (hrδ.trans_le (min_le_left _ _))
      · exact hgb r hr (hrδ.trans_le (min_le_right _ _))

theorem diskExhaustion_distInterpolate {Z : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    (a b c d : Z) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (catZeroGeodesic a c s) (catZeroGeodesic b d t) ≤
      dist a b + dist c d + |s - t| * dist a c := by
  have hmove := (isGeodesicSegment_catZeroGeodesic a c).dist_eq s hs t ht
  have hcomp := (isGeodesicSegment_catZeroGeodesic a c).dist_le_add
    (isGeodesicSegment_catZeroGeodesic b d) ht
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) ht.1)
    (dist_nonneg (x := a) (y := b))
  have h₂ := mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x := c) (y := d))
  have htri := dist_triangle (catZeroGeodesic a c s) (catZeroGeodesic a c t) (catZeroGeodesic b d t)
  rw [hmove] at htri
  linarith only [hcomp, h₁, h₂, htri]

open MeasureTheory in
theorem diskExhaustion_integral_sqDist_le {Z : Type*} [MetricSpace Z]
    {μ : Measure ℂ} {f g : ℂ → Z} (q₀ : Z)
    (hf : AEStronglyMeasurable f μ) {w₁ w₂ : ℂ → Z}
    (hfE : (∫⁻ p, edist (f p) q₀ ^ 2 ∂μ) < ⊤) (hgE : (∫⁻ p, edist (g p) q₀ ^ 2 ∂μ) < ⊤)
    (hd : ∀ p, dist (w₁ p) (w₂ p) ≤ dist (f p) q₀ + dist (g p) q₀) :
    (∫⁻ p, edist (w₁ p) (w₂ p) ^ 2 ∂μ) < ⊤ := by
  have hmeas : AEMeasurable (fun p ↦ edist (f p) q₀ ^ (2 : ℕ)) μ :=
    (hf.edist aestronglyMeasurable_const).pow_const 2
  calc
    _ ≤ ∫⁻ p, 2 * (edist (f p) q₀ ^ 2 + edist (g p) q₀ ^ 2) ∂μ := by
      apply lintegral_mono
      intro p
      have h := (pow_le_pow_left₀ dist_nonneg (hd p) 2).trans
        (show (dist (f p) q₀ + dist (g p) q₀) ^ 2 ≤
          2 * (dist (f p) q₀ ^ 2 + dist (g p) q₀ ^ 2) by
          nlinarith only [sq_nonneg (dist (f p) q₀ - dist (g p) q₀)])
      simpa only [edist_dist, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow dist_nonneg] using
        ENNReal.ofReal_le_ofReal h
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hmeas]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨hfE, hgE⟩)

open MeasureTheory in
theorem diskExhaustion_interpolationLocalEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U : Set ℂ} {f g : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g)
    {η : ℂ → ℝ} {L : NNReal} (hL : LipschitzWith L η) (hrange : ∀ p, η p ∈ Icc 0 1) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (fun p ↦ catZeroGeodesic (f p) (g p) (η p)) := by
  let w := fun p ↦ catZeroGeodesic (f p) (g p) (η p)
  obtain ⟨_, hfmeas, hfK⟩ := diskExhaustion_energy_iff_ballAverage.mp hf
  obtain ⟨_, hgmeas, hgK⟩ := diskExhaustion_energy_iff_ballAverage.mp hg
  have hwmeas : AEStronglyMeasurable w ((volume : Measure ℂ).restrict U) :=
    continuous_catZeroGeodesic.comp_aestronglyMeasurable
      (hfmeas.prodMk (hgmeas.prodMk hL.continuous.aestronglyMeasurable))
  apply diskExhaustion_localEnergy_of_increment hf hg (3 * (1 + L ^ 2)) hwmeas
  · intro K hK hKU
    have hfKmeas := hfmeas.mono_measure (Measure.restrict_mono hKU le_rfl)
    have hl2 (q₀ : Z) := And.intro ((hfK K hK hKU).1 q₀) ((hgK K hK hKU).1 q₀)
    refine ⟨fun q₀ ↦ diskExhaustion_integral_sqDist_le q₀ hfKmeas (hl2 q₀).1 (hl2 q₀).2 ?_,
      diskExhaustion_integral_sqDist_le (f 0) hfKmeas (hl2 (f 0)).1 (hl2 (f 0)).2 ?_⟩
    · intro p
      have h := (isGeodesicSegment_catZeroGeodesic (f p) (g p)).dist_le_add
        (isGeodesicSegment_catZeroGeodesic q₀ q₀) (hrange p)
      rw [catZeroGeodesic_self] at h
      have ha := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) (hrange p).1)
        (dist_nonneg (x := f p) (y := q₀))
      have hb := mul_le_mul_of_nonneg_right (hrange p).2 (dist_nonneg (x := g p) (y := q₀))
      change dist (w p) q₀ ≤ _
      linarith only [h, ha, hb]
    · intro p
      rw [dist_comm (g p) (f 0)]
      exact dist_triangle _ _ _
  · intro p _ q _
    let left := dist (f p) (f q)
    let right := dist (g p) (g q)
    let mix := dist p q * dist (f p) (g p)
    have hLpq : |η p - η q| ≤ (L : ℝ) * dist p q := by
      rw [← Real.dist_eq]
      exact hL.dist_le_mul p q
    have hd : dist (w p) (w q) ≤ left + right + (L : ℝ) * mix := by
      refine (diskExhaustion_distInterpolate _ _ _ _ (hrange p) (hrange q)).trans ?_
      dsimp only [left, right, mix]
      rw [← mul_assoc]
      gcongr
    have hsquare : dist (w p) (w q) ^ 2 ≤
        3 * (1 + (L : ℝ) ^ 2) * (left ^ 2 + right ^ 2 + mix ^ 2) := by
      refine (pow_le_pow_left₀ dist_nonneg hd 2).trans ?_
      nlinarith only [sq_nonneg (left - right), sq_nonneg (left - (L : ℝ) * mix),
        sq_nonneg (right - (L : ℝ) * mix), sq_nonneg mix,
        mul_nonneg (sq_nonneg (L : ℝ)) (add_nonneg (sq_nonneg left) (sq_nonneg right))]
    have hsum : 0 ≤ left ^ 2 + right ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hmul : 0 ≤ 3 * (1 + (L : ℝ) ^ 2) := by positivity
    have hcast := ENNReal.ofReal_le_ofReal hsquare
    rw [ENNReal.ofReal_mul hmul, ENNReal.ofReal_add hsum (sq_nonneg mix),
      ENNReal.ofReal_add (sq_nonneg left) (sq_nonneg right)] at hcast
    dsimp only [left, right, mix] at hcast
    simpa [edist_dist, ENNReal.ofReal_add zero_le_one (sq_nonneg (L : ℝ)),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num), ENNReal.ofReal_pow, mul_pow] using hcast

open MeasureTheory in
theorem diskExhaustion_sqDistanceIntegrable {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {U W : Set ℂ} {f g : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g)
    (hW : IsCompact (closure W)) (hWU : closure W ⊆ U) :
    IntegrableOn (fun p ↦ dist (f p) (g p) ^ 2) W volume := by
  obtain ⟨_, hmF, hF⟩ := diskExhaustion_energy_iff_ballAverage.mp hf
  obtain ⟨_, hmG, hG⟩ := diskExhaustion_energy_iff_ballAverage.mp hg
  have hsub := Measure.restrict_mono hWU (μ := (volume : Measure ℂ)) le_rfl
  have hm := ((hmF.mono_measure hsub).edist (hmG.mono_measure hsub)).pow_const (2 : ℕ)
  have hfin := diskExhaustion_integral_sqDist_le (f 0) (hmF.mono_measure hsub)
    ((hF (closure W) hW hWU).1 (f 0)) ((hG (closure W) hW hWU).1 (f 0))
    (w₁ := f) (w₂ := g) (fun p ↦ by simpa only [dist_comm (g p) (f 0)] using dist_triangle (f p) (f 0) (g p))
  have hwhole : IntegrableOn (fun p ↦ dist (f p) (g p) ^ 2) (closure W) volume :=
    (integrable_toReal_of_lintegral_ne_top hm hfin.ne).congr
      (Eventually.of_forall fun p ↦ by
        change (edist (f p) (g p) ^ (2 : ℕ)).toReal = dist (f p) (g p) ^ (2 : ℕ)
        rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg])
  exact hwhole.mono_set subset_closure

open MeasureTheory in
theorem diskExhaustion_extendComparison {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U D W K : Set ℂ} {f g : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g)
    (hcont : Continuous f) (hD : IsOpen D) (hW : IsOpen W) (hDW : D ⊆ W) (hWU : W ⊆ U)
    (hK : IsCompact K) (hKD : K ⊆ D) (heq : EqOn g f Kᶜ)
    (hcomp : ksEnergy 𝓘(ℝ, ℂ) hf D ≤ ksEnergy 𝓘(ℝ, ℂ) hg D) :
    ksEnergy 𝓘(ℝ, ℂ) hf W ≤ ksEnergy 𝓘(ℝ, ℂ) hg W := by
  have hsplit {w : ℂ → Z} (hw : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U w) :
      ksEnergy 𝓘(ℝ, ℂ) hw W = ksEnergy 𝓘(ℝ, ℂ) hw D + ksEnergy 𝓘(ℝ, ℂ) hw (W \ D) := by
    unfold ksEnergy
    nth_rw 1 [← union_sdiff_cancel hDW]
    exact lintegral_union (hW.measurableSet.diff hD.measurableSet) disjoint_sdiff_right
  have hsd : W \ D ⊆ U \ K := fun _ hp ↦ ⟨hWU hp.1, fun hk ↦ hp.2 (hKD hk)⟩
  have he := diskExhaustion_energyLocal hf hg (hf.1.sdiff hK.isClosed) sdiff_subset sdiff_subset hsd
    hcont.continuousOn (fun _ hp ↦ (heq hp.2).symm)
  rw [hsplit hf, hsplit hg, he]
  exact add_le_add_left hcomp _

open scoped BigOperators in
theorem diskExhaustion_sampledPartition {Z ι : Type*} [MetricSpace Z] [IsCATZeroSpace Z]
    [Fintype ι] (f g : ℂ → Z) (η : ι → ℂ → ℝ) (weight : ℂ → ℝ) {L : NNReal}
    (hL : ∀ i, LipschitzWith L (η i)) (hrange : ∀ i p, η i p ∈ Icc 0 1)
    (hsum : ∀ p, (∑ i, η i p) = weight p) {scale h : ℝ}
    (hscale : scale ∈ Icc 0 1) (hh : h ∈ Ioo 0 1) (p : ℂ) :
    let test := fun i q ↦ catZeroGeodesic (f q) (g q) (scale * η i q)
    let coefficient := (Fintype.card ι : ℝ) * ((L : ℝ) + 3 * (2 * (L : ℝ) + (L : ℝ) ^ 2))
    (∑ i, (diskExhaustion_sampledEnergy (test i) h p - diskExhaustion_sampledEnergy f h p)) ≤
      scale * (weight p * (diskExhaustion_sampledEnergy g h p - diskExhaustion_sampledEnergy f h p) +
        (diskExhaustion_crossTerm weight f g h p 1 + diskExhaustion_crossTerm weight f g h p Complex.I)) +
      scale ^ 2 * coefficient * (diskExhaustion_sampledEnergy f h p +
        diskExhaustion_sampledEnergy g h p + 2 * dist (f p) (g p) ^ 2) := by
  classical
  dsimp only
  let diff := diskExhaustion_sampledEnergy g h p - diskExhaustion_sampledEnergy f h p
  let rem := scale ^ 2 * ((L : ℝ) + 3 * (2 * (L : ℝ) + (L : ℝ) ^ 2)) *
    (diskExhaustion_sampledEnergy f h p + diskExhaustion_sampledEnergy g h p +
      2 * dist (f p) (g p) ^ 2)
  have hcross (dir : ℂ) : (∑ i, diskExhaustion_crossTerm (η i) f g h p dir) =
      diskExhaustion_crossTerm weight f g h p dir := by
    simp only [diskExhaustion_crossTerm]
    rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum, hsum]
  refine (Finset.sum_le_sum (fun i _ ↦
    diskExhaustion_sampledVariation f g (hL i) (hrange i) hscale hh p)).trans ?_
  change (∑ i, (scale * (η i p * diff + diskExhaustion_crossTerm (η i) f g h p 1 +
    diskExhaustion_crossTerm (η i) f g h p Complex.I) + rem)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, hcross, hcross, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [diff, rem]
  apply le_of_eq
  ring

open MeasureTheory in
open scoped BigOperators in
set_option maxHeartbeats 2000000 in
theorem diskExhaustion_weightedComparisonOn {Z ι : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] [Fintype ι] {U W : Set ℂ} {f g : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g) (hconv : Convex ℝ U)
    (hW : IsOpen W) (hcW : IsCompact (closure W)) (hWU : closure W ⊆ U)
    (η : ι → ℂ → ℝ) (weight : BoundedContinuousFunction ℂ ℝ) {L : NNReal}
    (hL : ∀ i, LipschitzWith L (η i)) (hrange : ∀ i p, η i p ∈ Icc 0 1)
    (hsum : ∀ p, (∑ i, η i p) = weight p)
    (hmin : ∀ scale ∈ Ioo (0 : ℝ) 1, ∀ i,
      ∀ ht : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (fun p ↦ catZeroGeodesic (f p) (g p) (scale * η i p)),
        ksEnergy 𝓘(ℝ, ℂ) hf W ≤ ksEnergy 𝓘(ℝ, ℂ) ht W)
    (loss : BoundedContinuousFunction ℂ ℝ) {bound : ℝ}
    (hcross : ∀ᶠ step : ℝ in 𝓝[>] 0,
      let cross := fun p ↦ diskExhaustion_crossTerm weight f g step p 1 +
        diskExhaustion_crossTerm weight f g step p Complex.I
      IntegrableOn cross W volume ∧ (∫ p in W, cross p ∂volume) ≤
        (∫ p in W, loss p * diskExhaustion_sampledEnergy f step p ∂volume) + bound) :
    (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume) ≤
      (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) +
        (∫ p in W, loss p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume) + bound := by
  classical
  let unitWeight := BoundedContinuousFunction.const ℂ (1 : ℝ)
  let gap := fun p ↦ 2 * dist (f p) (g p) ^ 2
  let μ := (volume : Measure ℂ).restrict W
  let Q := @diskExhaustion_sampledEnergy Z _
  let coeff := (Fintype.card ι : ℝ) * ((L : ℝ) + 3 * (2 * (L : ℝ) + (L : ℝ) ^ 2))
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hgap : Integrable gap μ := (diskExhaustion_sqDistanceIntegrable hf hg hcW hWU).const_mul 2
  obtain ⟨hif, hqf, hlimf⟩ := diskExhaustion_sampledIntegral hf hconv hW hcW hWU
  obtain ⟨hig, hqg, hlimg⟩ := diskExhaustion_sampledIntegral hg hconv hW hcW hWU
  have hUnit {map : ℂ → Z} {hm : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U map}
      (h : ∀ weight : BoundedContinuousFunction ℂ ℝ,
        Tendsto (fun t ↦ ∫ p, weight p * Q map t p ∂μ) (𝓝[>] 0)
          (𝓝 (∫ p, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hm p ∂μ))) :
      Tendsto (fun t ↦ ∫ p, Q map t p ∂μ) (𝓝[>] 0)
        (𝓝 (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hm p ∂μ)) := by
    simpa [unitWeight] using h unitWeight
  let error := (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) +
    (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂μ) + (∫ p, gap p ∂μ) + 1
  have herror := ((hUnit hlimf).add (hUnit hlimg)).add
    (tendsto_const_nhds (x := ∫ p, gap p ∂μ) (f := 𝓝[>] (0 : ℝ)))
  have hlimitLt : (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) +
      (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂μ) + (∫ p, gap p ∂μ) < error := by
    dsimp only [error]
    exact lt_add_one _
  have herror_bdd := herror.eventually (Iio_mem_nhds hlimitLt)
  let lhs := (∫ p, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) -
    ((∫ p, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂μ) +
      (∫ p, loss p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ))
  have hle : lhs ≤ bound := by
    apply diskExhaustion_le_of_smallVariation (error := coeff * error)
    intro scale hscale
    have hscale' : scale ∈ Icc (0 : ℝ) 1 := ⟨hscale.1.le, hscale.2.le⟩
    let test (i : ι) (p : ℂ) := catZeroGeodesic (f p) (g p) (scale * η i p)
    have ht (i : ι) : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (test i) := by
      apply diskExhaustion_interpolationLocalEnergy hf hg (L := L)
      · apply LipschitzWith.of_dist_le_mul
        intro p q
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hscale.1.le]
        refine (mul_le_of_le_one_left (abs_nonneg _) hscale.2.le).trans ?_
        simpa only [Real.dist_eq] using (hL i).dist_le_mul p q
      · exact fun p ↦ ⟨mul_nonneg hscale.1.le (hrange i p).1,
          mul_le_one₀ hscale.2.le (hrange i p).1 (hrange i p).2⟩
    have htest (i : ι) := diskExhaustion_sampledIntegral (ht i) hconv hW hcW hWU
    have hminReal (i : ι) : (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) ≤
        ∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) (ht i) p ∂μ := by
      obtain ⟨_, hEqf⟩ := diskExhaustion_realEnergy hf (subset_closure.trans hWU) hif
      obtain ⟨hNt, hEqt⟩ := diskExhaustion_realEnergy (ht i) (subset_closure.trans hWU) (htest i).1
      exact (ENNReal.ofReal_le_ofReal_iff hNt).mp (hEqf.trans_le ((hmin scale hscale i (ht i)).trans_eq hEqt.symm))
    have ha : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ i, Integrable (Q (test i) step) μ :=
      Filter.eventually_all.mpr (fun i ↦ (htest i).2.1)
    have hvarlim := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦
      (hUnit (htest i).2.2).sub (hUnit hlimf))
    have hlimit := ((hlimf weight).sub ((hlimg weight).add (hlimf loss))).const_mul scale |>.add hvarlim
    have hineq : scale * lhs + (∑ i, ((∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) (ht i) p ∂μ) -
        (∫ p, ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ))) ≤ scale * bound + scale ^ 2 * (coeff * error) := by
      apply le_of_tendsto hlimit
      filter_upwards [ha, hqf, hqg, hcross, herror_bdd, Ioo_mem_nhdsGT zero_lt_one]
        with step htestq hF hG hC hE hs
      let cross := fun p ↦ diskExhaustion_crossTerm weight f g step p 1 +
        diskExhaustion_crossTerm weight f g step p Complex.I
      let err := fun p ↦ Q f step p + Q g step p + gap p
      let weighted := fun p ↦ weight p * (Q g step p - Q f step p)
      let diffs := fun i p ↦ Q (test i) step p - Q f step p
      have hi (i : ι) : Integrable (diffs i) μ := (htestq i).sub hF
      have hw : Integrable weighted μ := diskExhaustion_mulWeight (hG.sub hF) weight
      have hz : Integrable cross μ := hC.1
      have he : Integrable err μ := (hF.add hG).add hgap
      have hm := integral_mono (integrable_finsetSum _ (fun i _ ↦ hi i))
        (((hw.add hz).const_mul scale).add (he.const_mul (scale ^ 2 * coeff)))
        (diskExhaustion_sampledPartition f g η weight hL hrange hsum hscale' hs)
      change (∫ p, (∑ i, diffs i p) ∂μ) ≤
        ∫ p, scale * (weighted p + cross p) + scale ^ 2 * coeff * err p ∂μ at hm
      have hsplit : (∫ p, scale * (weighted p + cross p) + scale ^ 2 * coeff * err p ∂μ) =
          (∫ p, scale * (weighted p + cross p) ∂μ) + (∫ p, scale ^ 2 * coeff * err p ∂μ) :=
        integral_add ((hw.add hz).const_mul scale) (he.const_mul (scale ^ 2 * coeff))
      have hsumInt : (∫ p, weighted p + cross p ∂μ) =
          (∫ p, weighted p ∂μ) + (∫ p, cross p ∂μ) := integral_add hw hz
      rw [integral_finsetSum _ (fun i _ ↦ hi i), hsplit, integral_const_mul, integral_const_mul,
        hsumInt] at hm
      have hdiff (i : ι) : (∫ p, diffs i p ∂μ) = (∫ p, Q (test i) step p ∂μ) -
          (∫ p, Q f step p ∂μ) := integral_sub (htestq i) hF
      have hweighted : (∫ p, weighted p ∂μ) = (∫ p, weight p * Q g step p ∂μ) -
          (∫ p, weight p * Q f step p ∂μ) := by
        simp only [weighted, mul_sub]
        exact integral_sub (diskExhaustion_mulWeight hG weight) (diskExhaustion_mulWeight hF weight)
      have hErrEq : (∫ p, err p ∂μ) = (∫ p, Q f step p ∂μ) +
          (∫ p, Q g step p ∂μ) + (∫ p, gap p ∂μ) := by
        calc
          _ = (∫ p, (Q f step + Q g step) p ∂μ) + (∫ p, gap p ∂μ) :=
            integral_add (hF.add hG) hgap
          _ = _ := by rw [show (∫ p, (Q f step + Q g step) p ∂μ) =
            (∫ p, Q f step p ∂μ) + (∫ p, Q g step p ∂μ) from integral_add hF hG]
      simp only [hdiff, hweighted, hErrEq] at hm
      change scale * ((∫ p, weight p * Q f step p ∂μ) -
        ((∫ p, weight p * Q g step p ∂μ) + (∫ p, loss p * Q f step p ∂μ))) +
        (∑ i, ((∫ p, Q (test i) step p ∂μ) - (∫ p, Q f step p ∂μ))) ≤ _
      let removed := ∫ p, loss p * Q f step p ∂μ
      have hCe : (∫ p, cross p ∂μ) - removed ≤ bound := sub_le_iff_le_add'.mpr hC.2
      have hEe : (∫ p, Q f step p ∂μ) + (∫ p, Q g step p ∂μ) + (∫ p, gap p ∂μ) ≤ error :=
        (mem_Iio.mp hE).le
      let left := ∫ p, weight p * Q f step p ∂μ
      let right := ∫ p, weight p * Q g step p ∂μ
      let crossIntegral := ∫ p, cross p ∂μ
      let errorIntegral := (∫ p, Q f step p ∂μ) + (∫ p, Q g step p ∂μ) + (∫ p, gap p ∂μ)
      let variation := ∑ i, ((∫ p, Q (test i) step p ∂μ) - (∫ p, Q f step p ∂μ))
      change variation ≤ scale * (right - left + crossIntegral) + scale ^ 2 * coeff * errorIntegral at hm
      change scale * (left - (right + removed)) + variation ≤ _
      calc
        _ ≤ scale * (left - (right + removed)) +
            (scale * (right - left + crossIntegral) + scale ^ 2 * coeff * errorIntegral) :=
          add_le_add_right hm _
        _ = scale * (crossIntegral - removed) + scale ^ 2 * coeff * errorIntegral := by ring
        _ ≤ scale * bound + scale ^ 2 * (coeff * error) := by
          rw [← mul_assoc (scale ^ 2) coeff error]
          exact add_le_add (mul_le_mul_of_nonneg_left hCe hscale.1.le)
            (mul_le_mul_of_nonneg_left hEe (mul_nonneg (sq_nonneg scale) hcoeff))
    have hN := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) (fun i _ ↦ sub_nonneg.mpr (hminReal i))
    exact (le_add_of_nonneg_right hN).trans hineq
  exact (sub_le_iff_le_add.mp hle).trans_eq (add_comm _ _)

theorem diskExhaustion_lipschitzMul {α : Type*} [MetricSpace α] {f g : α → ℝ} {L M : NNReal}
    (hf : LipschitzWith L f) (hg : LipschitzWith M g)
    (hrf : ∀ p, f p ∈ Icc 0 1) (hrg : ∀ p, g p ∈ Icc 0 1) :
    LipschitzWith (L + M) (fun p ↦ f p * g p) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hpq : f p * g p - f q * g q = g p * (f p - f q) + f q * (g p - g q) := by ring
  rw [Real.dist_eq, hpq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hrg p).1, abs_of_nonneg (hrf q).1, NNReal.coe_add, add_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hrg p).2).trans (by
    simpa only [Real.dist_eq] using hf.dist_le_mul p q))
    ((mul_le_of_le_one_left (abs_nonneg _) (hrf q).2).trans (by
      simpa only [Real.dist_eq] using hg.dist_le_mul p q))

open MeasureTheory in
open scoped BigOperators ContDiff in
set_option maxHeartbeats 2000000 in
theorem diskExhaustion_cutoffComparison {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U W : Set ℂ} {f g : ℂ → Z}
    (hh : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g) (hconv : Convex ℝ U)
    (hW : IsOpen W) (hcW : IsCompact (closure W)) (hWU : closure W ⊆ U)
    (weight loss : BoundedContinuousFunction ℂ ℝ) {L : NNReal}
    (hL : LipschitzWith L weight) (hrange : ∀ p, weight p ∈ Icc 0 1)
    (hSupp : tsupport weight ⊆ W) {bound : ℝ}
    (hcross : ∀ᶠ step : ℝ in 𝓝[>] 0,
      let cross := fun p ↦ diskExhaustion_crossTerm weight f g step p 1 +
        diskExhaustion_crossTerm weight f g step p Complex.I
      IntegrableOn cross W volume ∧ (∫ p in W, cross p ∂volume) ≤
        (∫ p in W, loss p * diskExhaustion_sampledEnergy f step p ∂volume) + bound) :
    (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hh.hasLocallyFiniteKSEnergy p ∂volume) ≤
      (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) +
        (∫ p in W, loss p * ksEnergyDensity 𝓘(ℝ, ℂ) hh.hasLocallyFiniteKSEnergy p ∂volume) + bound := by
  classical
  let hf := hh.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
  have hWU' := subset_closure.trans hWU
  obtain ⟨hcont, hlocal, hmin⟩ := diskExhaustion_harmonicRestrict hh hW hWU'
  choose! D hD hpD hcD hDW hcomp using hmin
  let K := tsupport weight
  have hK : IsCompact K := hcW.of_isClosed_subset isClosed_closure (hSupp.trans subset_closure)
  obtain ⟨ι, bumps, hbumps⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, ℂ) hK.isClosed
    (fun p hp ↦ (hD p (hSupp hp)).mem_nhds (hpD p (hSupp hp)))
  let φ := bumps.toSmoothPartitionOfUnity
  let indices : Finset ι := (φ.locallyFinite.finite_nonempty_inter_compact hK).toFinset
  let η (i : indices) (p : ℂ) := weight p * φ i.1 p
  have hsupport (i : ι) : tsupport (φ i) ⊆ D (bumps.c i) := hbumps.toSmoothPartitionOfUnity i
  have hcenter (i : indices) : bumps.c i.1 ∈ W := hSupp (bumps.c_mem' i.1)
  have hφRange (i : ι) (p : ℂ) : φ i p ∈ Icc 0 1 := ⟨φ.nonneg i p, φ.le_one i p⟩
  have hηLip (i : indices) : ∃ Lip, LipschitzWith Lip (η i) := by
    have hφComp : HasCompactSupport (φ i.1) :=
      (hcD _ (hcenter i)).of_isClosed_subset isClosed_closure ((hsupport _).trans subset_closure)
    have hφSmooth : ContDiff ℝ ∞ (φ i.1) := contMDiff_iff_contDiff.mp (φ i.1).contMDiff
    obtain ⟨Lip, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφComp hφSmooth (by simp)
    exact ⟨L + Lip, diskExhaustion_lipschitzMul hL hLip hrange (hφRange _)⟩
  choose constants hconstants using hηLip
  let common := Finset.univ.sup constants
  have hcommon (i : indices) : LipschitzWith common (η i) :=
    (hconstants i).weaken (Finset.le_sup (f := constants) (Finset.mem_univ _))
  have hηRange (i : indices) (p : ℂ) : η i p ∈ Icc 0 1 :=
    ⟨mul_nonneg (hrange p).1 (hφRange _ p).1,
      (mul_le_of_le_one_right (hrange p).1 (hφRange _ p).2).trans (hrange p).2⟩
  have hsum (p : ℂ) : (∑ i : indices, η i p) = weight p := by
    by_cases hp : weight p = 0
    · simp [η, hp]
    have hpK : p ∈ K := subset_closure hp
    have hfin : Function.support (fun i ↦ φ i p) ⊆ (indices : Set ι) := by
      intro i hi
      change i ∈ (φ.locallyFinite.finite_nonempty_inter_compact hK).toFinset
      rw [Set.Finite.mem_toFinset]
      exact ⟨p, hi, hpK⟩
    rw [show (∑ i : indices, η i p) = weight p * ∑ i : indices, φ i.1 p from
      (Finset.mul_sum ..).symm, indices.sum_coe_sort (fun i ↦ φ i p),
      ← finsum_eq_sum_of_support_subset _ hfin, φ.sum_eq_one hpK, mul_one]
  apply diskExhaustion_weightedComparisonOn hf hg hconv hW hcW hWU η weight hcommon hηRange hsum ?_ loss hcross
  intro scale _ i ht
  let support := tsupport (η i)
  have hks : IsCompact support := hK.of_isClosed_subset isClosed_closure tsupport_mul_subset_left
  have hkD : support ⊆ D (bumps.c i.1) := tsupport_mul_subset_right.trans (hsupport _)
  have heq : EqOn (fun p ↦ catZeroGeodesic (f p) (g p) (scale * η i p)) f supportᶜ := by
    intro p hp
    have hz : η i p = 0 := by simpa only [support] using image_eq_zero_of_notMem_tsupport hp
    simpa only [hz, mul_zero] using (isGeodesicSegment_catZeroGeodesic (f p) (g p)).source
  let ht' := ht.restrict 𝓘(ℝ, ℂ) hW hWU'
  have hmin' := hcomp _ (hcenter i) _ ht' ⟨support, hks, hkD, heq⟩
  change ksEnergy 𝓘(ℝ, ℂ) (hf.restrict 𝓘(ℝ, ℂ) hW hWU') _ ≤ ksEnergy 𝓘(ℝ, ℂ) ht' _ at hmin'
  have hsub : D (bumps.c i.1) ⊆ W := subset_closure.trans (hDW _ (hcenter i))
  have heT := diskProto_energy_restrict ht hW hWU'
  have hcompW := diskExhaustion_extendComparison hlocal ht' hcont (hD _ (hcenter i)) hW hsub
    Subset.rfl hks hkD heq hmin'
  have heW := diskProto_energy_restrict hf hW hWU'
  rw [← heW, ← heT]
  exact hcompW

theorem diskExhaustion_crossBound {Z : Type*} [MetricSpace Z] (f g : ℂ → Z)
    (ψ : ℂ → ℝ) (p direction : ℂ) {step L mask : ℝ} (hstep : 0 < step)
    (hψ : 0 ≤ ψ p) (hL : 0 ≤ L) (hm : mask ∈ Icc 0 1)
    (hdiff : |ψ (p + step • direction) - ψ p| ≤ step * L * mask) :
    let q := p + step • direction
    let gap := dist (f q) (g q)
    let slope := dist (f p) (f q) / step
    |diskExhaustion_crossTerm (fun x ↦ ψ x ^ 2) f g step p direction| ≤
      (ψ p ^ 2 / 2) * mask * slope ^ 2 + 8 * L ^ 2 * mask * gap ^ 2 +
        step * L ^ 2 * (gap ^ 2 + slope ^ 2) := by
  dsimp only
  let q := p + step • direction
  let gap := dist (f q) (g q)
  let slope := dist (f p) (f q) / step
  let diff := ψ q - ψ p
  have hslope : 0 ≤ slope := div_nonneg dist_nonneg hstep.le
  have hgap : 0 ≤ gap := dist_nonneg
  change |diskExhaustion_crossTerm (fun x ↦ ψ x ^ 2) f g step p direction| ≤
    (ψ p ^ 2 / 2) * mask * slope ^ 2 + 8 * L ^ 2 * mask * gap ^ 2 +
      step * L ^ 2 * (gap ^ 2 + slope ^ 2)
  have hd : |diff| ≤ step * L * mask := hdiff
  have hdSq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hdSq
  have hmSq : mask ^ 2 ≤ 1 := pow_le_one₀ hm.1 hm.2
  have hweight : |ψ q ^ 2 - ψ p ^ 2| ≤ 2 * ψ p * (step * L * mask) + (step * L) ^ 2 := by
    rw [show ψ q ^ 2 - ψ p ^ 2 = 2 * ψ p * diff + diff ^ 2 by dsimp only [diff]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hψ), abs_of_nonneg (sq_nonneg diff)]
    have hds : diff ^ 2 ≤ (step * L) ^ 2 := by
      refine hdSq.trans ?_
      rw [mul_pow]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hmSq (sq_nonneg (step * L))
    exact add_le_add (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hψ)) hds
  calc
    _ ≤ (2 * ψ p * (step * L * mask) + (step * L) ^ 2) *
        (2 * dist (f p) (f q) * gap) / step ^ 2 := by
      unfold diskExhaustion_crossTerm
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg step)]
      apply div_le_div_of_nonneg_right _ (sq_nonneg step)
      exact mul_le_mul hweight (diskExhaustion_squaredTriangle (f p) (f q) (g q))
        (abs_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hψ)
          (mul_nonneg (mul_nonneg hstep.le hL) hm.1)) (sq_nonneg _))
    _ = mask * (4 * ψ p * slope * (L * gap)) + step * L ^ 2 * (2 * gap * slope) := by
      dsimp only [slope]
      field_simp
      <;> ring
    _ ≤ _ := by
      have hleft : 4 * ψ p * slope * (L * gap) ≤ (ψ p ^ 2 / 2) * slope ^ 2 +
          8 * L ^ 2 * gap ^ 2 := by nlinarith only [sq_nonneg (ψ p * slope - 4 * L * gap)]
      have hright : 2 * gap * slope ≤ gap ^ 2 + slope ^ 2 := by
        nlinarith only [sq_nonneg (gap - slope)]
      calc
        _ ≤ mask * ((ψ p ^ 2 / 2) * slope ^ 2 + 8 * L ^ 2 * gap ^ 2) +
            step * L ^ 2 * (gap ^ 2 + slope ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hleft hm.1)
            (mul_le_mul_of_nonneg_left hright (mul_nonneg hstep.le (sq_nonneg L)))
        _ = _ := by ring

open MeasureTheory in
theorem diskExhaustion_translateIntegral {a : ℂ → ℝ} (ha : Continuous a)
    (W : Set ℂ) (hW : IsCompact (closure W)) (weight : BoundedContinuousFunction ℂ ℝ)
    (direction : ℂ) :
    Tendsto (fun step : ℝ ↦ ∫ p in W, weight p * a (p + step • direction) ∂volume)
      (𝓝[>] 0) (𝓝 (∫ p in W, weight p * a p ∂volume)) := by
  have hcompact : IsCompact (Icc (-1 : ℝ) 1 ×ˢ closure W) := isCompact_Icc.prod hW
  have hcont : Continuous (fun z : ℝ × ℂ ↦ weight z.2 * a (z.2 + z.1 • direction)) := by
    exact (weight.continuous.comp continuous_snd).mul
      (ha.comp (continuous_snd.add (continuous_fst.smul continuous_const)))
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hcont.norm.continuousOn
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict W) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hW.measure_lt_top⟩
  have hsmall (step : ℝ) : Continuous (fun p ↦ weight p * a (p + step • direction)) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
  · exact Eventually.of_forall fun step ↦ (hsmall step).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with step hs
    have hae : ∀ᵐ p ∂(volume : Measure ℂ).restrict W, p ∈ closure W :=
      ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
    filter_upwards [hae] with p hp
    exact hC ⟨(step, p), ⟨⟨by linarith [hs.1], hs.2.le⟩, hp⟩, rfl⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun p ↦ by
      have hs : Continuous (fun step : ℝ ↦ weight p * a (p + step • direction)) :=
        hcont.comp (continuous_id.prodMk (continuous_const (y := p)))
      have h := (hs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [zero_smul, add_zero] using h

open MeasureTheory in
set_option maxHeartbeats 1500000 in
theorem diskExhaustion_directionCross {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U W : Set ℂ} {f g g₀ : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hconv : Convex ℝ U)
    (hW : IsOpen W) (hcW : IsCompact (closure W)) (hWU : closure W ⊆ U)
    (hfc : Continuous f) (hgc : Continuous g₀) (ψ loss mask : BoundedContinuousFunction ℂ ℝ)
    (hψ : ∀ p, 0 ≤ ψ p) (hm : ∀ p, mask p ∈ Icc 0 1)
    (hloss : ∀ p, ψ p ^ 2 / 2 * mask p ≤ loss p) (direction : ℂ)
    (L : BoundedContinuousFunction ℂ ℝ) (hL : ∀ p, 0 ≤ L p)
    (hdiff : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ p ∈ W,
      |ψ (p + step • direction) - ψ p| ≤ step * L p * mask p ∧
        (ψ (p + step • direction) = ψ p ∨ g (p + step • direction) = g₀ (p + step • direction)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ step : ℝ in 𝓝[>] 0,
      let cross := fun p ↦ diskExhaustion_crossTerm (fun q ↦ ψ q ^ 2) f g step p direction
      IntegrableOn cross W volume ∧ (∫ p in W, cross p ∂volume) ≤
        (∫ p in W, loss p * (dist (f (p + step • direction)) (f p) / step) ^ 2 ∂volume) +
          (8 * (∫ p in W, L p ^ 2 * mask p * dist (f p) (g₀ p) ^ 2 ∂volume) + ε) := by
  let μ := (volume : Measure ℂ).restrict W
  let gap p := dist (f p) (g₀ p) ^ 2
  let shifted (step : ℝ) (p : ℂ) := gap (p + step • direction)
  let squared (step : ℝ) (p : ℂ) := (dist (f (p + step • direction)) (f p) / step) ^ 2
  let Lsq := L * L
  let mL := Lsq * mask
  have hLsq (p : ℂ) : Lsq p = L p ^ 2 := (pow_two _).symm
  have hmL (p : ℂ) : mL p = L p ^ 2 * mask p := congrArg (· * mask p) (hLsq p)
  let cost := 8 * (∫ p, mL p * gap p ∂μ)
  have hgap : Continuous gap := (hfc.dist hgc).pow 2
  have hgapLim := diskExhaustion_translateIntegral hgap W hcW mL direction
  have hgapTend := diskExhaustion_translateIntegral hgap W hcW Lsq direction
  obtain ⟨_, hsample, hlim⟩ := diskExhaustion_directionIntegral hf hconv hW hcW hWU direction
  have hq := hlim Lsq
  let err (step : ℝ) := 8 * (∫ p, mL p * shifted step p ∂μ) +
    step * ((∫ p, Lsq p * shifted step p ∂μ) + (∫ p, Lsq p * squared step p ∂μ))
  have herr : Tendsto err (𝓝[>] 0) (𝓝 cost) := by
    have hs : Tendsto (fun step : ℝ ↦ step) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (hgapLim.const_mul 8).add (hs.mul (hgapTend.add hq))
    simpa only [err, cost, shifted, squared, μ, zero_mul, add_zero] using h
  have hclose := herr.eventually (Iio_mem_nhds (lt_add_of_pos_right cost hε))
  filter_upwards [hdiff, hsample, hclose, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with step hs hqS he hh
  let cross' p := diskExhaustion_crossTerm (fun q ↦ ψ q ^ 2) f g₀ step p direction
  let cross p := diskExhaustion_crossTerm (fun q ↦ ψ q ^ 2) f g step p direction
  have hψC : Continuous ψ := ψ.continuous
  have hcrossC : Continuous cross' := by
    unfold cross' diskExhaustion_crossTerm
    dsimp only
    fun_prop
  have hiCross' : Integrable cross' μ := (hcrossC.continuousOn.integrableOn_compact hcW).mono_set subset_closure
  have hEqOn : EqOn cross' cross W := by
    intro p hp
    unfold cross' cross diskExhaustion_crossTerm
    dsimp only
    rcases (hs p hp).2 with h | h
    · simp only [h, sub_self, zero_mul, zero_div]
    · rw [h]
  have hiCross : Integrable cross μ := hiCross'.congr
    ((ae_restrict_mem hW.measurableSet).mono fun p hp ↦ hEqOn hp)
  have hiShift : Integrable (shifted step) μ := by
    have h : Continuous (shifted step) := hgap.comp (continuous_id.add continuous_const)
    exact (h.continuousOn.integrableOn_compact hcW).mono_set subset_closure
  have hiQ : Integrable (squared step) μ := hqS
  let masked p := mL p * shifted step p
  let term₁ p := loss p * squared step p
  let term₂ p := 8 * masked p
  let term₃ p := step * (Lsq p * shifted step p + Lsq p * squared step p)
  have hMasked := diskExhaustion_mulWeight hiShift mL
  have hLs := diskExhaustion_mulWeight hiShift Lsq
  have hLq := diskExhaustion_mulWeight hiQ Lsq
  have h₁ : Integrable term₁ μ := diskExhaustion_mulWeight hiQ loss
  have h₂ : Integrable term₂ μ := hMasked.const_mul _
  have h₃ : Integrable term₃ μ := (hLs.add hLq).const_mul _
  refine ⟨hiCross, ?_⟩
  simp only [← hmL]
  change (∫ p, cross p ∂μ) ≤ (∫ p, term₁ p ∂μ) + (cost + ε)
  have hLe : (∫ p, cross p ∂μ) ≤ ∫ p, term₁ p + term₂ p + term₃ p ∂μ := by
    apply integral_mono_ae hiCross ((h₁.add h₂).add h₃)
    filter_upwards [ae_restrict_mem hW.measurableSet] with p hp
    rw [← hEqOn hp]
    have hpt := diskExhaustion_crossBound f g₀ ψ p direction hh (hψ p) (hL p) (hm p) (hs p hp).1
    have hle := mul_le_mul_of_nonneg_right (hloss p) (sq_nonneg (dist (f p) (f (p + step • direction)) / step))
    dsimp only at hpt
    rw [dist_comm (f p) (f (p + step • direction))] at hpt hle
    refine (le_abs_self _).trans (hpt.trans ?_)
    change _ ≤ term₁ p + term₂ p + term₃ p
    unfold term₁ term₂ term₃ masked squared shifted gap
    rw [hLsq, hmL, ← mul_add]
    have hmain := add_le_add_left (add_le_add_left hle
      (8 * (L p ^ 2 * mask p * dist (f (p + step • direction)) (g₀ (p + step • direction)) ^ 2)))
      (step * (L p ^ 2 * (dist (f (p + step • direction)) (g₀ (p + step • direction)) ^ 2 +
        (dist (f (p + step • direction)) (f p) / step) ^ 2)))
    convert hmain using 1 <;> ring
  have hsum : (∫ p, term₁ p + term₂ p + term₃ p ∂μ) =
      (∫ p, term₁ p ∂μ) + (∫ p, term₂ p ∂μ) + (∫ p, term₃ p ∂μ) := by
    exact (integral_add (h₁.add h₂) h₃).trans (congrArg (· + _) (integral_add h₁ h₂))
  have hErr : (∫ p, term₂ p ∂μ) + (∫ p, term₃ p ∂μ) = err step := by
    change (∫ p, 8 * masked p ∂μ) +
      (∫ p, step * (Lsq p * shifted step p + Lsq p * squared step p) ∂μ) = _
    rw [integral_const_mul, integral_const_mul]
    exact congrArg (fun value ↦ 8 * (∫ p, masked p ∂μ) + step * value)
      (integral_add hLs hLq)
  exact hLe.trans (hsum.trans_le ((add_assoc _ _ _).trans_le
    (add_le_add_right (hErr.trans_le (mem_Iio.mp he).le) _)))

open MeasureTheory in
set_option maxHeartbeats 1500000 in
theorem diskExhaustion_squaredCutoffComparison {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U W : Set ℂ} {f g g₀ : ℂ → Z}
    (hh : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g) (hconv : Convex ℝ U)
    (hW : IsOpen W) (hcW : IsCompact (closure W)) (hWU : closure W ⊆ U)
    (hgc : Continuous g₀) (ψ loss realMask imagMask : BoundedContinuousFunction ℂ ℝ)
    {Lip : NNReal} (hLip : LipschitzWith Lip ψ) (hψ : ∀ p, ψ p ∈ Icc 0 1) (hSupp : tsupport ψ ⊆ W)
    (hmR : ∀ p, realMask p ∈ Icc 0 1) (hmI : ∀ p, imagMask p ∈ Icc 0 1)
    (hlR : ∀ p, ψ p ^ 2 / 2 * realMask p ≤ loss p) (hlI : ∀ p, ψ p ^ 2 / 2 * imagMask p ≤ loss p)
    {realLip imagLip : ℝ} (hRL : 0 ≤ realLip) (hIL : 0 ≤ imagLip)
    (hdR : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ p ∈ W,
      |ψ (p + step • (1 : ℂ)) - ψ p| ≤ step * realLip * realMask p ∧
        (ψ (p + step • (1 : ℂ)) = ψ p ∨ g (p + step • (1 : ℂ)) = g₀ (p + step • (1 : ℂ))))
    (hdI : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ p ∈ W,
      |ψ (p + step • Complex.I) - ψ p| ≤ step * imagLip * imagMask p ∧
        (ψ (p + step • Complex.I) = ψ p ∨ g (p + step • Complex.I) = g₀ (p + step • Complex.I))) :
    let e := ksEnergyDensity 𝓘(ℝ, ℂ) hh.hasLocallyFiniteKSEnergy
    (∫ p in W, (ψ p ^ 2 - loss p) * e p ∂volume) ≤
      (∫ p in W, ψ p ^ 2 * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) +
        8 * realLip ^ 2 * (∫ p in W, realMask p * dist (f p) (g₀ p) ^ 2 ∂volume) +
        8 * imagLip ^ 2 * (∫ p in W, imagMask p * dist (f p) (g₀ p) ^ 2 ∂volume) := by
  dsimp only
  let hf := hh.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
  let μ := (volume : Measure ℂ).restrict W
  let weight := ψ * ψ
  let gap p := dist (f p) (g₀ p) ^ 2
  let costR := 8 * realLip ^ 2 * (∫ p, realMask p * gap p ∂μ)
  let costI := 8 * imagLip ^ 2 * (∫ p, imagMask p * gap p ∂μ)
  have hweight (p : ℂ) : weight p = ψ p ^ 2 := (pow_two _).symm
  have hwl : LipschitzWith (Lip + Lip) weight := diskExhaustion_lipschitzMul hLip hLip hψ hψ
  have hwr (p : ℂ) : weight p ∈ Icc 0 1 :=
    ⟨mul_nonneg (hψ p).1 (hψ p).1, (mul_le_of_le_one_right (hψ p).1 (hψ p).2).trans (hψ p).2⟩
  have hws : tsupport weight ⊆ W := tsupport_mul_subset_left.trans hSupp
  have hc := hh.continuous 𝓘(ℝ, ℂ)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hR := diskExhaustion_directionCross hf hconv hW hcW hWU hc hgc ψ loss realMask
    (fun p ↦ (hψ p).1) hmR hlR 1 (BoundedContinuousFunction.const ℂ realLip)
    (fun _ ↦ hRL) hdR (half_pos hε)
  have hI := diskExhaustion_directionCross hf hconv hW hcW hWU hc hgc ψ loss imagMask
    (fun p ↦ (hψ p).1) hmI hlI Complex.I (BoundedContinuousFunction.const ℂ imagLip)
    (fun _ ↦ hIL) hdI (half_pos hε)
  have hqR := (diskExhaustion_directionIntegral hf hconv hW hcW hWU 1).2.1
  have hqI := (diskExhaustion_directionIntegral hf hconv hW hcW hWU Complex.I).2.1
  have hbound : ∀ᶠ step : ℝ in 𝓝[>] 0,
      let cross := fun p ↦ diskExhaustion_crossTerm weight f g step p 1 +
        diskExhaustion_crossTerm weight f g step p Complex.I
      IntegrableOn cross W volume ∧ (∫ p in W, cross p ∂volume) ≤
        (∫ p in W, loss p * diskExhaustion_sampledEnergy f step p ∂volume) + (costR + costI + ε) := by
    filter_upwards [hR, hI, hqR, hqI] with step hr hi hqr hqi
    have hw : (⇑weight : ℂ → ℝ) = fun p ↦ ψ p ^ 2 := funext hweight
    rw [hw]
    let crossR p := diskExhaustion_crossTerm (fun q ↦ ψ q ^ 2) f g step p 1
    let crossI p := diskExhaustion_crossTerm (fun q ↦ ψ q ^ 2) f g step p Complex.I
    refine ⟨hr.1.add hi.1, ?_⟩
    change (∫ p, crossR p + crossI p ∂μ) ≤ _
    rw [show (∫ p, crossR p + crossI p ∂μ) = (∫ p, crossR p ∂μ) + (∫ p, crossI p ∂μ) from
      integral_add hr.1 hi.1]
    refine (add_le_add hr.2 hi.2).trans_eq ?_
    have hsum : (∫ p, loss p * diskExhaustion_sampledEnergy f step p ∂μ) =
        (∫ p, loss p * (dist (f (p + step • (1 : ℂ))) (f p) / step) ^ 2 ∂μ) +
        (∫ p, loss p * (dist (f (p + step • Complex.I)) (f p) / step) ^ 2 ∂μ) := by
      simp only [diskExhaustion_sampledEnergy, mul_add]
      exact integral_add (diskExhaustion_mulWeight hqr loss) (diskExhaustion_mulWeight hqi loss)
    change _ = (∫ p, loss p * diskExhaustion_sampledEnergy f step p ∂μ) + (costR + costI + ε)
    rw [hsum]
    simp only [BoundedContinuousFunction.const_apply, costR, costI, gap, μ, mul_assoc (realLip ^ 2),
      mul_assoc (imagLip ^ 2), integral_const_mul]
    ring
  have hcomp := diskExhaustion_cutoffComparison hh hg hconv hW hcW hWU weight loss hwl hwr hws hbound
  have hInt := (diskExhaustion_sampledIntegral hf hconv hW hcW hWU).1
  have hsub : (∫ p, (ψ p ^ 2 - loss p) * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) =
      (∫ p, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) -
      (∫ p, loss p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) := by
    simp only [sub_mul, ← hweight]
    exact integral_sub (diskExhaustion_mulWeight hInt weight) (diskExhaustion_mulWeight hInt loss)
  change (∫ p, (ψ p ^ 2 - loss p) * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂μ) ≤
    (∫ p, ψ p ^ 2 * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂μ) + costR + costI + ε
  rw [hsub]
  have hrew : (∫ p, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hh.hasLocallyFiniteKSEnergy p ∂μ) ≤
      (∫ p, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂μ) +
        (∫ p, loss p * ksEnergyDensity 𝓘(ℝ, ℂ) hh.hasLocallyFiniteKSEnergy p ∂μ) +
          (costR + costI + ε) := hcomp
  rw [sub_le_iff_le_add, ← integral_congr_ae (Eventually.of_forall (fun p ↦ congrArg (· * _) (hweight p)))]
  exact hrew.trans_eq (by ring)

def diskExhaustion_box (a b l r : ℝ) : Set ℂ :=
  {p | p.re ∈ Ioo a b ∧ p.im ∈ Ioo l r}

theorem diskExhaustion_boxOpen (a b l r : ℝ) : IsOpen (diskExhaustion_box a b l r) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem diskExhaustion_boxClosure (a b l r : ℝ) :
    closure (diskExhaustion_box a b l r) ⊆ {p | p.re ∈ Icc a b ∧ p.im ∈ Icc l r} :=
  closure_minimal (fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    (diskExhaustion_compactBox a b l r).isClosed

theorem diskExhaustion_boxCompact (a b l r : ℝ) : IsCompact (closure (diskExhaustion_box a b l r)) :=
  (diskExhaustion_compactBox a b l r).of_isClosed_subset isClosed_closure
    (diskExhaustion_boxClosure a b l r)

theorem diskExhaustion_convexStrip (a b : ℝ) : Convex ℝ {p : ℂ | p.re ∈ Ioo a b} :=
  (convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap

open MeasureTheory in
theorem diskExhaustion_boxIntegral {q : ℂ → ℝ} (hq : Continuous q) (a b l r : ℝ) :
    (∫ p in diskExhaustion_box a b l r, q p ∂volume) =
      ∫ t in Ioo a b, ∫ θ in Ioo l r, q ⟨t, θ⟩ ∂volume ∂volume := by
  let e := Complex.measurableEquivRealProd
  have hm := Complex.volume_preserving_equiv_real_prod.symm e
  rw [← hm.setIntegral_preimage_emb e.symm.measurableEmbedding q]
  change (∫ p in Ioo a b ×ˢ Ioo l r, q ⟨p.1, p.2⟩ ∂volume) = _
  have hcomp : Continuous (fun p : ℝ × ℝ ↦ q ⟨p.1, p.2⟩) :=
    hq.comp Complex.equivRealProdCLM.symm.continuous
  have hInt : IntegrableOn (fun p : ℝ × ℝ ↦ q ⟨p.1, p.2⟩) (Ioo a b ×ˢ Ioo l r) volume :=
    (hcomp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hInt ⊢
  exact setIntegral_prod _ hInt

noncomputable def diskExhaustion_clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem diskExhaustion_clampRange (t : ℝ) : diskExhaustion_clamp t ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem diskExhaustion_clampZero {t : ℝ} (ht : t ≤ 0) : diskExhaustion_clamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

theorem diskExhaustion_clampOne {t : ℝ} (ht : 1 ≤ t) : diskExhaustion_clamp t = 1 := by
  simp [diskExhaustion_clamp, min_eq_left ht]

theorem diskExhaustion_clampLip : LipschitzWith 1 diskExhaustion_clamp := by
  unfold diskExhaustion_clamp
  have hzero : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := LipschitzWith.const _
  have hone : LipschitzWith 0 (fun _ : ℝ ↦ (1 : ℝ)) := LipschitzWith.const _
  simpa only [zero_sup, max_eq_right zero_le_one, id] using
    hzero.max (hone.min (LipschitzWith.id (α := ℝ)))

noncomputable def diskExhaustion_bounded {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) (hr : ∀ p, f p ∈ Icc 0 1) : BoundedContinuousFunction α ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 (fun p q ↦ by
    change dist (f p) (f q) ≤ 1
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hr p).1, (hr q).2], by linarith [(hr p).2, (hr q).1]⟩)

theorem diskExhaustion_boundedEval {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) (hr : ∀ p, f p ∈ Icc 0 1) (p : α) :
    diskExhaustion_bounded f hf hr p = f p := rfl

noncomputable def diskExhaustion_hat (period angle : ℝ) : ℝ := max 0 (1 - |angle| / period)

theorem diskExhaustion_hatRange {period : ℝ} (hP : 0 < period) (angle : ℝ) :
    diskExhaustion_hat period angle ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hP.le))⟩

theorem diskExhaustion_hatZero {period angle : ℝ} (hP : 0 < period) (h : period ≤ |angle|) :
    diskExhaustion_hat period angle = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div hP).mpr h))

theorem diskExhaustion_hatSum {period angle : ℝ} (hP : 0 < period) (h : angle ∈ Icc 0 period) :
    diskExhaustion_hat period (angle - period) + diskExhaustion_hat period angle = 1 := by
  have ha : 0 ≤ 1 - angle / period := sub_nonneg.mpr ((div_le_one₀ hP).mpr h.2)
  have hb : 0 ≤ 1 - (-(angle - period)) / period := sub_nonneg.mpr ((div_le_one₀ hP).mpr (by linarith [h.1]))
  rw [diskExhaustion_hat, diskExhaustion_hat, abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonneg h.1,
    max_eq_right hb, max_eq_right ha]
  field_simp
  <;> ring

theorem diskExhaustion_hatLip {period : ℝ} (hP : 0 < period) :
    LipschitzWith ((1 / period).toNNReal) (diskExhaustion_hat period) := by
  unfold diskExhaustion_hat
  have h : LipschitzWith ((1 / period).toNNReal) (fun t : ℝ ↦ 1 - |t| / period) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.coe_toNNReal _ (one_div_nonneg.mpr hP.le), Real.dist_eq, Real.dist_eq,
      show (1 - |p| / period) - (1 - |q| / period) = (|q| - |p|) / period by ring,
      abs_div, abs_of_pos hP, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa only [abs_sub_comm q p] using abs_abs_sub_abs_le_abs_sub q p) hP.le
  have hzero : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := LipschitzWith.const _
  simpa only [diskExhaustion_hat, zero_sup, max_eq_right (show (0 : NNReal) ≤ (1 / period).toNNReal from zero_le)] using hzero.max h

open MeasureTheory in
theorem diskExhaustion_hatIntegral {period shift : ℝ} (hP : 0 < period) (hs : |shift| ≤ period)
    {q : ℝ → ℝ} (hq : Continuous q) (hper : Function.Periodic q period) :
    (∫ θ in (-2 * period)..(2 * period), diskExhaustion_hat period (θ + shift) * q θ) =
      ∫ θ in 0..period, q θ := by
  let a := -period - shift
  let mid := -shift
  let b := period - shift
  let f θ := diskExhaustion_hat period (θ + shift) * q θ
  have hf : Continuous f := (((diskExhaustion_hatLip hP).continuous).comp
    (continuous_id.add continuous_const)).mul hq
  have hsplit (l m r : ℝ) : (∫ θ in l..m, f θ) + (∫ θ in m..r, f θ) = ∫ θ in l..r, f θ :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hlow : -2 * period ≤ a := by dsimp only [a]; linarith [(abs_le.mp hs).2]
  have hhigh : b ≤ 2 * period := by dsimp only [b]; linarith [(abs_le.mp hs).1]
  have hzeroL : (∫ θ in (-2 * period)..a, f θ) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hlow]
    intro θ hθ
    have hz : diskExhaustion_hat period (θ + shift) = 0 :=
      diskExhaustion_hatZero hP ((neg_le_abs _).trans' (by linarith [hθ.2]))
    simp only [f, hz, zero_mul]
  have hzeroR : (∫ θ in b..(2 * period), f θ) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hhigh]
    intro θ hθ
    have hz : diskExhaustion_hat period (θ + shift) = 0 :=
      diskExhaustion_hatZero hP ((le_abs_self _).trans' (by linarith [hθ.1]))
    simp only [f, hz, zero_mul]
  have hshift : (∫ θ in a..mid, f θ) = ∫ θ in mid..b, f (θ + -period) := by
    rw [intervalIntegral.integral_comp_add_right]
    have ha : mid + -period = a := by dsimp [mid, a]; ring
    have hb : b + -period = mid := by dsimp [b, mid]; ring
    rw [ha, hb]
  have htwo : (∫ θ in mid..b, f (θ + -period)) + (∫ θ in mid..b, f θ) =
      ∫ θ in mid..b, q θ := by
    have hf' : Continuous (fun θ ↦ f (θ + -period)) := hf.comp (continuous_id.add continuous_const)
    rw [← intervalIntegral.integral_add (hf'.intervalIntegrable mid b) (hf.intervalIntegrable mid b)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show mid ≤ b by dsimp [mid, b]; linarith)]
    intro θ hθ
    have ha : θ + shift ∈ Icc 0 period := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    dsimp only [f]
    rw [hper.neg, show θ + -period + shift = θ + shift - period by ring, ← add_mul,
      diskExhaustion_hatSum hP ha, one_mul]
  change (∫ θ in (-2 * period)..(2 * period), f θ) = _
  rw [← hsplit (-2 * period) b (2 * period), ← hsplit (-2 * period) a b,
    hzeroL, hzeroR, zero_add, add_zero, ← hsplit a mid b,
    hshift, htwo, show b = mid + period by dsimp [b, mid]; ring]
  simpa only [zero_add] using hper.intervalIntegral_add_eq mid 0

open MeasureTheory in
theorem diskExhaustion_hatBox {q : ℂ → ℝ} (hq : Continuous q) (a b : ℝ)
    {period shift : ℝ} (hP : 0 < period) (hs : |shift| ≤ period)
    (hper : ∀ t ∈ Ioo a b, Function.Periodic (fun θ : ℝ ↦ q ⟨t, θ⟩) period) :
    (∫ p in diskExhaustion_box a b (-2 * period) (2 * period),
      diskExhaustion_hat period (p.im + shift) * q p ∂volume) =
        ∫ p in diskExhaustion_box a b 0 period, q p ∂volume := by
  have hz : Continuous (fun p : ℂ ↦ diskExhaustion_hat period (p.im + shift) * q p) :=
    (((diskExhaustion_hatLip hP).continuous.comp (Complex.continuous_im.add continuous_const)).mul hq)
  rw [diskExhaustion_boxIntegral hz, diskExhaustion_boxIntegral hq]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro time ht
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -2 * period ≤ 2 * period),
    ← intervalIntegral.integral_of_le hP.le]
  have hqt : Continuous (fun θ : ℝ ↦ q ⟨time, θ⟩) :=
    (hq.comp Complex.equivRealProdCLM.symm.continuous).comp (continuous_const.prodMk continuous_id)
  exact diskExhaustion_hatIntegral hP hs hqt (hper time ht)

open MeasureTheory in
theorem diskExhaustion_energyNonneg {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U W : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (hWU : W ⊆ U) :
    ∀ᵐ p ∂(volume : Measure ℂ).restrict W, 0 ≤ ksEnergyDensity 𝓘(ℝ, ℂ) hf p := by
  have h := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, ℂ) hf
  rw [diskProto_volume] at h
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWU h] with p hp
  rw [diskProto_density]
  exact add_nonneg (hp.2 _) (hp.2 _)

open MeasureTheory in
theorem diskExhaustion_energyRestrictOn {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U V W : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hV : IsOpen V) (hVU : V ⊆ U) (hWV : W ⊆ V) :
    ksEnergy 𝓘(ℝ, ℂ) (hf.restrict 𝓘(ℝ, ℂ) hV hVU) W = ksEnergy 𝓘(ℝ, ℂ) hf W := by
  unfold ksEnergy
  apply lintegral_congr_ae
  have h := ksEnergyDensity_restrict 𝓘(ℝ, ℂ) hf hV hVU
  exact (h.filter_mono (ae_mono (Measure.restrict_mono hWV le_rfl))).mono (fun p hp ↦ congrArg ENNReal.ofReal hp)

open MeasureTheory in
theorem diskExhaustion_energyLe_of_weights {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U W A : Set ℂ} {f g : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g) (hW : IsOpen W) (hWU : W ⊆ U)
    (hA : MeasurableSet A) (hAW : A ⊆ W) (α β : BoundedContinuousFunction ℂ ℝ)
    (hα : ∀ p ∈ W, 0 ≤ α p) (hαA : ∀ p ∈ A, α p = 1) (hβ : ∀ p ∈ W, β p ≤ 1)
    (hif : IntegrableOn (ksEnergyDensity 𝓘(ℝ, ℂ) hf) W volume)
    (hig : IntegrableOn (ksEnergyDensity 𝓘(ℝ, ℂ) hg) W volume) {cost : ℝ} (hcost : 0 ≤ cost)
    (hcomp : (∫ p in W, α p * ksEnergyDensity 𝓘(ℝ, ℂ) hf p ∂volume) ≤
      (∫ p in W, β p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) + cost) :
    ksEnergy 𝓘(ℝ, ℂ) hf A ≤ ksEnergy 𝓘(ℝ, ℂ) hg W + ENNReal.ofReal cost := by
  let e := ksEnergyDensity 𝓘(ℝ, ℂ) hf
  let e' := ksEnergyDensity 𝓘(ℝ, ℂ) hg
  have hIf : (∫ p in A, e p ∂volume) ≤ ∫ p in W, α p * e p ∂volume := by
    rw [← setIntegral_congr_fun hA (f := fun p ↦ α p * e p) (g := e)
      (fun p hp ↦ by simp only [hαA p hp, one_mul])]
    apply setIntegral_mono_set (diskExhaustion_mulWeight hif α) ?_ (Eventually.of_forall hAW)
    filter_upwards [ae_restrict_mem hW.measurableSet, diskExhaustion_energyNonneg hf hWU] with p hmem hp
    exact mul_nonneg (hα p hmem) hp
  have hIg : (∫ p in W, β p * e' p ∂volume) ≤ ∫ p in W, e' p ∂volume := by
    apply integral_mono_ae (diskExhaustion_mulWeight hig β) hig
    filter_upwards [ae_restrict_mem hW.measurableSet, diskExhaustion_energyNonneg hg hWU] with p hp he
    exact mul_le_of_le_one_left he (hβ p hp)
  obtain ⟨_, hEqF⟩ := diskExhaustion_realEnergy hf (hAW.trans hWU) (hif.mono_set hAW)
  obtain ⟨hnG, hEqG⟩ := diskExhaustion_realEnergy hg hWU hig
  rw [← hEqF, ← hEqG, ← ENNReal.ofReal_add hnG hcost]
  exact ENNReal.ofReal_le_ofReal (hIf.trans (hcomp.trans (add_le_add_left hIg _)))

open MeasureTheory in
set_option maxHeartbeats 1500000 in
theorem diskExhaustion_ballComparison {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {U : Set ℂ} {f g g₀ : ℂ → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U g)
    (hconv : Convex ℝ U) (hgc : Continuous g₀) (center : ℂ) {radius s : ℝ} (hs : 0 < s)
    (hWU : Metric.closedBall center (radius + 3 * s) ⊆ U)
    (heq : EqOn g g₀ (Metric.ball center radius)ᶜ) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ p ∈ Metric.ball center (radius + 3 * s), dist (f p) (g₀ p) ≤ ε) :
    ksEnergy 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy (Metric.ball center radius) ≤
      ksEnergy 𝓘(ℝ, ℂ) hg (Metric.ball center (radius + 3 * s)) +
        ENNReal.ofReal (16 * (1 / s) ^ 2 * (ε ^ 2 * volume.real (Metric.ball center (radius + 3 * s)))) := by
  let W := Metric.ball center (radius + 3 * s)
  let A := Metric.ball center radius
  let μ := (volume : Measure ℂ).restrict W
  let distTo p := dist p center
  have hdist : LipschitzWith 1 distTo := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_dist_sub_le p q center
  let L := (1 / s).toNNReal
  let funψ p := diskExhaustion_clamp ((radius + 2 * s - distTo p) / s)
  have hl : LipschitzWith L (fun p ↦ (radius + 2 * s - distTo p) / s) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, show (radius + 2 * s - distTo p) / s - (radius + 2 * s - distTo q) / s =
      (distTo q - distTo p) / s from by ring, abs_div, abs_of_pos hs,
      Real.coe_toNNReal _ (one_div_nonneg.mpr hs.le), one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm q p] using hdist.dist_le_mul q p
  have hlψ : LipschitzWith L funψ := by simpa [funψ, Function.comp_def] using diskExhaustion_clampLip.comp hl
  let ψ := diskExhaustion_bounded funψ hlψ.continuous (fun _ ↦ diskExhaustion_clampRange _)
  let funMask p := diskExhaustion_clamp ((distTo p - radius) / (s / 2))
  have hmcont : Continuous funMask := diskExhaustion_clampLip.continuous.comp
    ((hdist.continuous.sub continuous_const).div_const _)
  let mask := diskExhaustion_bounded funMask hmcont (fun _ ↦ diskExhaustion_clampRange _)
  let weight := ψ * ψ
  let loss := weight * mask * BoundedContinuousFunction.const ℂ (1 / 2 : ℝ)
  have hwp (p : ℂ) : weight p = ψ p ^ 2 := (pow_two _).symm
  have hlossp (p : ℂ) : loss p = ψ p ^ 2 / 2 * mask p := by
    change weight p * mask p * (1 / 2) = _
    rw [hwp]; ring
  have hψ (p : ℂ) : ψ p ∈ Icc 0 1 := diskExhaustion_clampRange _
  have hm (p : ℂ) : mask p ∈ Icc 0 1 := diskExhaustion_clampRange _
  have hψ1 {p : ℂ} (hp : dist p center ≤ radius + s) : ψ p = 1 :=
    diskExhaustion_clampOne ((le_div_iff₀ hs).2 (by
      change 1 * s ≤ radius + 2 * s - dist p center
      linarith))
  have hψS : tsupport ψ ⊆ W := by
    refine (closure_minimal ?_ Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (show radius + 2 * s < radius + 3 * s by linarith))
    intro p hp
    change dist p center ≤ radius + 2 * s
    by_contra! h
    exact hp (diskExhaustion_clampZero (div_nonpos_of_nonpos_of_nonneg
      (show radius + 2 * s - dist p center ≤ 0 by linarith) hs.le))
  have hD (direction : ℂ) (hnorm : ‖direction‖ = 1) : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ p ∈ W,
      |ψ (p + step • direction) - ψ p| ≤ step * (1 / s) * mask p ∧
        (ψ (p + step • direction) = ψ p ∨ g (p + step • direction) = g₀ (p + step • direction)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with step hh p hp
    let q := p + step • direction
    have hdistq : dist q p = step := by
      simp [q, dist_eq_norm, norm_smul, Real.norm_of_nonneg hh.1.le, hnorm]
    by_cases h : dist p center < radius + s / 2
    · have h1 : ψ p = 1 := hψ1 (by linarith)
      have h2 : ψ q = 1 := hψ1 ((dist_triangle q p center).trans (by linarith [hh.2]))
      change |ψ q - ψ p| ≤ _ ∧ _
      rw [h1, h2, sub_self, abs_zero]
      exact ⟨mul_nonneg (mul_nonneg hh.1.le (one_div_nonneg.mpr hs.le)) (hm p).1, Or.inl rfl⟩
    have hm1 : mask p = 1 := diskExhaustion_clampOne ((le_div_iff₀ (half_pos hs)).2 (by
      change 1 * (s / 2) ≤ dist p center - radius
      linarith))
    have hq : q ∉ A := by
      intro hpA
      change dist q center < radius at hpA
      have hd := dist_triangle p q center
      rw [dist_comm p q, hdistq] at hd
      linarith [hh.2]
    refine ⟨?_, Or.inr (heq hq)⟩
    change |funψ q - funψ p| ≤ step * (1 / s) * mask p
    have hLq := hlψ.dist_le_mul q p
    rw [hm1, mul_one]
    simpa only [Real.dist_eq, Real.coe_toNNReal _ (one_div_nonneg.mpr hs.le), hdistq, mul_comm, L] using hLq
  have hW : IsOpen W := Metric.isOpen_ball
  have hWc : IsCompact (closure W) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
  have hWsub : closure W ⊆ U := Metric.closure_ball_subset_closedBall.trans hWU
  have hbound := diskExhaustion_squaredCutoffComparison hf hg hconv hW hWc hWsub hgc ψ loss mask mask
    hlψ hψ hψS hm hm (fun p ↦ (hlossp p).ge) (fun p ↦ (hlossp p).ge)
    (one_div_nonneg.mpr hs.le) (one_div_nonneg.mpr hs.le) (hD 1 norm_one) (hD Complex.I Complex.norm_I)
  have htab : (∫ p in W, mask p * dist (f p) (g₀ p) ^ 2 ∂volume) ≤ ε ^ 2 * volume.real W := by
    have hc := (mask.continuous.mul (((hf.1.dist hgc)).pow 2)).continuousOn.integrableOn_compact
      (μ := (volume : Measure ℂ)) hWc
    haveI : IsFiniteMeasure μ := ⟨by
      dsimp [μ]
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hWc.measure_lt_top (μ := (volume : Measure ℂ)))⟩
    have hmInt : (∫ p in W, mask p * dist (f p) (g₀ p) ^ 2 ∂volume) ≤ ∫ _ in W, ε ^ 2 ∂volume := by
      apply setIntegral_mono_on (hc.mono_set subset_closure) (integrable_const _) hW.measurableSet
      intro p hp
      exact (mul_le_of_le_one_left (sq_nonneg _) (hm p).2).trans
        (pow_le_pow_left₀ dist_nonneg (hclose p hp) 2)
    simpa [integral_const, Measure.real, mul_comm] using hmInt
  have hcombined : (∫ p in W, (weight - loss) p * ksEnergyDensity 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy p ∂volume) ≤
      (∫ p in W, weight p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) +
        16 * (1 / s) ^ 2 * (ε ^ 2 * volume.real W) := by
    have hi := mul_le_mul_of_nonneg_left htab (show 0 ≤ 8 * (1 / s) ^ 2 by positivity)
    change (∫ p in W, (weight p - loss p) * ksEnergyDensity 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy p ∂volume) ≤ _
    simp only [hwp]
    refine hbound.trans ?_
    let integral := ∫ p in W, ψ p ^ 2 * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume
    let cost := 8 * (1 / s) ^ 2 * (ε ^ 2 * volume.real W)
    calc
      _ ≤ integral + cost + cost := add_le_add (add_le_add_right hi _) hi
      _ = _ := by dsimp only [cost]; ring
  apply diskExhaustion_energyLe_of_weights hf.hasLocallyFiniteKSEnergy hg hW
    (subset_closure.trans hWsub) Metric.isOpen_ball.measurableSet
    (Metric.ball_subset_ball (show radius ≤ radius + 3 * s by linarith)) (weight - loss) weight
  · intro p _
    change 0 ≤ weight p - loss p
    rw [hwp, hlossp]
    have ht := mul_le_of_le_one_left (show 0 ≤ ψ p ^ 2 / 2 by positivity) (hm p).2
    linarith [sq_nonneg (ψ p)]
  · intro p hp
    have h1 : ψ p = 1 := hψ1 (by have := Metric.mem_ball.mp hp; linarith)
    have hm0 : mask p = 0 := diskExhaustion_clampZero
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Metric.mem_ball.mp hp).le) (half_pos hs).le)
    change weight p - loss p = 1
    rw [hwp, hlossp, h1, hm0]
    norm_num
  · intro p _
    rw [hwp]
    exact pow_le_one₀ (hψ p).1 (hψ p).2
  · exact (diskExhaustion_sampledIntegral hf.hasLocallyFiniteKSEnergy hconv hW hWc hWsub).1
  · exact (diskExhaustion_sampledIntegral hg hconv hW hWc hWsub).1
  · positivity
  · exact hcombined

theorem diskExhaustion_convexHalf : Convex ℝ {p : ℂ | 0 < p.re} :=
  (convex_Ioi 0).linear_preimage Complex.reCLM.toLinearMap

theorem diskExhaustion_imDist (p q : ℂ) : |p.im - q.im| ≤ dist p q := by
  rw [dist_eq_norm, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

theorem diskExhaustion_realDist (p q : ℂ) : |p.re - q.re| ≤ dist p q := by
  rw [dist_eq_norm, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

noncomputable def diskExhaustion_hatWeight (period : ℝ) (hP : 0 < period) :
    BoundedContinuousFunction ℂ ℝ :=
  diskExhaustion_bounded (fun p : ℂ ↦ diskExhaustion_hat period p.im)
    ((diskExhaustion_hatLip hP).continuous.comp Complex.continuous_im)
    (fun p ↦ diskExhaustion_hatRange hP p.im)

theorem diskExhaustion_hatWeightLip {period : ℝ} (hP : 0 < period) :
    LipschitzWith ((1 / period).toNNReal) (diskExhaustion_hatWeight period hP) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  exact ((diskExhaustion_hatLip hP).dist_le_mul p.im q.im).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.dist_eq] using diskExhaustion_imDist p q) (by positivity))

theorem diskExhaustion_radialPeriodic {q : ℂ → ℝ} {period a b : ℝ}
    (hq : ∀ p : ℂ, 0 < p.re → q (p + ⟨0, period⟩) = q p) (ha : 0 ≤ a) :
    ∀ t ∈ Ioo a b, Function.Periodic (fun θ : ℝ ↦ q ⟨t, θ⟩) period := by
  intro t ht θ
  have h := hq ⟨t, θ⟩ (ha.trans_lt ht.1)
  convert h using 2 <;> apply Complex.ext <;> simp

theorem diskExhaustion_sampledInvariance {Z : Type*} [MetricSpace Z]
    {f : ℂ → Z} {deck : Z ≃ᵢ Z} {period step : ℝ}
    (hf : ∀ p : ℂ, 0 < p.re → f (p + ⟨0, period⟩) = deck (f p)) (hh : 0 < step)
    (p : ℂ) (hp : 0 < p.re) :
    diskExhaustion_sampledEnergy f step (p + ⟨0, period⟩) = diskExhaustion_sampledEnergy f step p := by
  have hdir (dir : ℂ) (hdir : 0 ≤ dir.re) :
      dist (f (p + ⟨0, period⟩ + step • dir)) (f (p + ⟨0, period⟩)) =
        dist (f (p + step • dir)) (f p) := by
    rw [add_right_comm, hf p hp, hf (p + step • dir), deck.isometry.dist_eq]
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using
      add_pos_of_pos_of_nonneg hp (mul_nonneg hh.le hdir)
  simp only [diskExhaustion_sampledEnergy, hdir 1 (by simp), hdir Complex.I (by simp)]

open MeasureTheory in
theorem diskExhaustion_hatSample {Z : Type*} [MetricSpace Z]
    {f : ℂ → Z} {deck : Z ≃ᵢ Z} {period a b step : ℝ}
    (hP : 0 < period) (ha : 0 < a) (hh : 0 < step) (hf : Continuous f)
    (heq : ∀ p : ℂ, 0 < p.re → f (p + ⟨0, period⟩) = deck (f p))
    (weight : BoundedContinuousFunction ℝ ℝ) :
    let B := weight.compContinuous ⟨Complex.re, Complex.continuous_re⟩
    let χ := diskExhaustion_hatWeight period hP
    (∫ p in diskExhaustion_box a b (-2 * period) (2 * period),
      (χ * B) p * diskExhaustion_sampledEnergy f step p ∂volume) =
      ∫ p in diskExhaustion_box a b 0 period, B p * diskExhaustion_sampledEnergy f step p ∂volume := by
  dsimp only
  let Q := diskExhaustion_sampledEnergy f step
  have hQ : Continuous Q := by unfold Q diskExhaustion_sampledEnergy; fun_prop
  have hW : Continuous (fun p : ℂ ↦ weight p.re * Q p) :=
    (weight.continuous.comp Complex.continuous_re).mul hQ
  have hper : ∀ p : ℂ, 0 < p.re → weight (p + ⟨0, period⟩).re * Q (p + ⟨0, period⟩) = weight p.re * Q p := by
    intro p hp
    simp only [Complex.add_re, add_zero, Q, diskExhaustion_sampledInvariance heq hh p hp]
  have hb := diskExhaustion_hatBox hW a b hP (shift := 0) (by simpa using hP.le)
    (diskExhaustion_radialPeriodic (q := fun p ↦ weight p.re * Q p) hper ha.le)
  simpa only [add_zero, Q, mul_assoc, diskExhaustion_hatWeight, diskExhaustion_boundedEval,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, FunLike.coe_mul, Pi.mul_apply] using hb

open MeasureTheory in
theorem diskExhaustion_hatEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : ℂ → Z} {deck : Z ≃ᵢ Z} {period a b : ℝ}
    (hP : 0 < period) (ha : 0 < a) (hf : Continuous f)
    (heq : ∀ p : ℂ, 0 < p.re → f (p + ⟨0, period⟩) = deck (f p))
    (hE : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} f)
    (weight : BoundedContinuousFunction ℝ ℝ) :
    let B := weight.compContinuous ⟨Complex.re, Complex.continuous_re⟩
    let χ := diskExhaustion_hatWeight period hP
    (∫ p in diskExhaustion_box a b (-2 * period) (2 * period),
      (χ * B) p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) =
      ∫ p in diskExhaustion_box a b 0 period, B p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume := by
  dsimp only
  let B := weight.compContinuous ⟨Complex.re, Complex.continuous_re⟩
  let χ := diskExhaustion_hatWeight period hP
  have hsub (l r : ℝ) : closure (diskExhaustion_box a b l r) ⊆ {p : ℂ | 0 < p.re} :=
    fun p hp ↦ ha.trans_le (diskExhaustion_boxClosure _ _ _ _ hp).1.1
  have hlim l r := (diskExhaustion_sampledIntegral hE diskExhaustion_convexHalf
    (diskExhaustion_boxOpen a b l r) (diskExhaustion_boxCompact a b l r) (hsub l r)).2.2
  apply tendsto_nhds_unique ((hlim (-2 * period) (2 * period) (χ * B)).congr' ?_) (hlim 0 period B)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with step hh
  exact diskExhaustion_hatSample hP ha hh hf heq weight

open MeasureTheory in
set_option maxHeartbeats 2000000 in
theorem diskExhaustion_periodicCutoff {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f g : ℂ → Z} {deck : Z ≃ᵢ Z} {period a b : ℝ}
    (hP : 0 < period) (ha : 0 < a)
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} g) (hgc : Continuous g)
    (heqf : ∀ p : ℂ, 0 < p.re → f (p + ⟨0, period⟩) = deck (f p))
    (heqg : ∀ p : ℂ, 0 < p.re → g (p + ⟨0, period⟩) = deck (g p))
    (ψ mask L : BoundedContinuousFunction ℝ ℝ)
    (hψ : ∀ t, ψ t ∈ Icc 0 1) (hm : ∀ t, mask t ∈ Icc 0 1) (hL : ∀ t, 0 ≤ L t)
    (hSupp : tsupport ψ ⊆ Ioo a b) {lip : NNReal} (hLip : LipschitzWith lip ψ)
    (hdiff : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ t ∈ Ioo a b,
      |ψ (t + step) - ψ t| ≤ step * L t * mask t) :
    let D := diskExhaustion_box a b 0 period
    (∫ p in D, (ψ p.re ^ 2 - ψ p.re ^ 2 / 2 * mask p.re) *
      ksEnergyDensity 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy p ∂volume) ≤
    (∫ p in D, ψ p.re ^ 2 * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) +
      8 * (∫ p in D, L p.re ^ 2 * mask p.re * dist (f p) (g p) ^ 2 ∂volume) := by
  dsimp only
  let H : Set ℂ := {p | 0 < p.re}
  let D := diskExhaustion_box a b 0 period
  let W := diskExhaustion_box a b (-2 * period) (2 * period)
  let hE := hf.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
  let reMap : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩
  let χ := diskExhaustion_hatWeight period hP
  let η := ψ.compContinuous reMap
  let weight := ψ * ψ
  let loss := weight * mask * BoundedContinuousFunction.const ℝ (1 / 2 : ℝ)
  let β := weight.compContinuous reMap
  let B := loss.compContinuous reMap
  let ω := χ * β
  let C := χ * B
  let slope := L.compContinuous reMap
  let m := mask.compContinuous reMap
  let cost := 8 * (∫ p in D, L p.re ^ 2 * mask p.re * dist (f p) (g p) ^ 2 ∂volume)
  have hfc : Continuous f := hf.1
  have hw (p : ℂ) : β p = η p ^ 2 := (pow_two _).symm
  have hl (p : ℂ) : B p = η p ^ 2 / 2 * m p := by
    change β p * m p * (1 / 2) = _
    rw [hw]
    ring
  have hη : LipschitzWith lip η := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    exact ((hLip.dist_le_mul p.re q.re)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.dist_eq] using diskExhaustion_realDist p q) (by positivity))
  have hβ : LipschitzWith (lip + lip) β := diskExhaustion_lipschitzMul hη hη (fun p ↦ hψ p.re) (fun p ↦ hψ p.re)
  have hβr (p : ℂ) : β p ∈ Icc 0 1 := ⟨mul_nonneg (hψ _).1 (hψ _).1,
    (mul_le_of_le_one_right (hψ _).1 (hψ _).2).trans (hψ _).2⟩
  have hχr (p : ℂ) : χ p ∈ Icc 0 1 := diskExhaustion_hatRange hP p.im
  have hω := diskExhaustion_lipschitzMul (diskExhaustion_hatWeightLip hP) hβ hχr hβr
  have hωr (p : ℂ) : ω p ∈ Icc 0 1 := ⟨mul_nonneg (hχr p).1 (hβr p).1,
    (mul_le_of_le_one_right (hχr p).1 (hβr p).2).trans (hχr p).2⟩
  have hWs : tsupport ω ⊆ W := by
    let supportBox := {p : ℂ | p.re ∈ tsupport ψ ∧ p.im ∈ Icc (-period) period}
    have hc : IsClosed supportBox := (isClosed_closure.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
    refine (closure_minimal ?_ hc).trans (fun p hp ↦ ⟨hSupp hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
    intro p hp
    have hneψ : ψ p.re ≠ 0 := fun h ↦ hp (show χ p * (ψ p.re * ψ p.re) = 0 by simp [h])
    have hneχ : χ p ≠ 0 := fun h ↦ hp (show χ p * β p = 0 by simp [h])
    refine ⟨subset_closure hneψ, ?_⟩
    exact Ioo_subset_Icc_self (abs_lt.mp (lt_of_not_ge (fun h ↦ hneχ (diskExhaustion_hatZero hP h))))
  have hsub (l r : ℝ) : closure (diskExhaustion_box a b l r) ⊆ H :=
    fun p hp ↦ ha.trans_le (diskExhaustion_boxClosure _ _ _ _ hp).1.1
  have hD := diskExhaustion_boxOpen a b 0 period
  have hW := diskExhaustion_boxOpen a b (-2 * period) (2 * period)
  have hcD := diskExhaustion_boxCompact a b 0 period
  have hcW := diskExhaustion_boxCompact a b (-2 * period) (2 * period)
  have hdR : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ p ∈ D,
      |η (p + step • (1 : ℂ)) - η p| ≤ step * slope p * m p ∧
        (η (p + step • (1 : ℂ)) = η p ∨ g (p + step • (1 : ℂ)) = g (p + step • (1 : ℂ))) := by
    filter_upwards [hdiff] with step hs p hp
    refine ⟨?_, Or.inr rfl⟩
    change |ψ ((p + step • (1 : ℂ)).re) - ψ p.re| ≤ step * L p.re * mask p.re
    simpa only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] using hs p.re hp.1
  apply le_of_forall_pos_le_add
  intro ε hε
  have hdc := diskExhaustion_directionCross hE diskExhaustion_convexHalf hD hcD (hsub _ _)
    hfc hgc η B m (fun p ↦ (hψ p.re).1) (fun p ↦ hm p.re) (fun p ↦ (hl p).ge) 1
    slope (fun p ↦ hL p.re) hdR hε
  have hcross : ∀ᶠ step : ℝ in 𝓝[>] 0,
      let plus := fun p ↦ diskExhaustion_crossTerm ω f g step p 1 +
        diskExhaustion_crossTerm ω f g step p Complex.I
      IntegrableOn plus W volume ∧ (∫ p in W, plus p ∂volume) ≤
        (∫ p in W, C p * diskExhaustion_sampledEnergy f step p ∂volume) + (cost + ε) := by
    filter_upwards [hdc, Ioo_mem_nhdsGT hP] with step hcrossR hstep
    let X (dir p : ℂ) := diskExhaustion_crossTerm ω f g step p dir
    let R p := diskExhaustion_crossTerm β f g step p 1
    let K (dir p : ℂ) := let q := p + step • dir
      (dist (f p) (g q) ^ 2 - dist (f p) (f q) ^ 2 - dist (f q) (g q) ^ 2) / step ^ 2
    have hX (dir : ℂ) : Continuous (X dir) := by
      have hωc : Continuous ω := ω.continuous
      unfold X diskExhaustion_crossTerm
      dsimp only
      fun_prop
    have hR : Continuous R := by
      have hβc : Continuous β := β.continuous
      unfold R diskExhaustion_crossTerm
      dsimp only
      fun_prop
    have hK (dir : ℂ) : Continuous (K dir) := by unfold K; dsimp only; fun_prop
    have hKper (dir : ℂ) (hdir : 0 ≤ dir.re) (p : ℂ) (hp : 0 < p.re) :
        K dir (p + ⟨0, period⟩) = K dir p := by
      let q := p + step • dir
      have hq : 0 < q.re := by
        simpa only [q, Complex.add_re, Complex.smul_re, smul_eq_mul] using
          add_pos_of_pos_of_nonneg hp (mul_nonneg hstep.1.le hdir)
      change (dist (f (p + ⟨0, period⟩)) (g (p + ⟨0, period⟩ + step • dir)) ^ 2 -
        dist (f (p + ⟨0, period⟩)) (f (p + ⟨0, period⟩ + step • dir)) ^ 2 -
        dist (f (p + ⟨0, period⟩ + step • dir)) (g (p + ⟨0, period⟩ + step • dir)) ^ 2) / step ^ 2 =
        (dist (f p) (g q) ^ 2 - dist (f p) (f q) ^ 2 - dist (f q) (g q) ^ 2) / step ^ 2
      have hshift : p + ⟨0, period⟩ + step • dir = q + ⟨0, period⟩ := add_right_comm _ _ _
      rw [hshift, heqf p hp, heqf q hq, heqg q hq]
      simp only [deck.isometry.dist_eq]
    have hRper (p : ℂ) (hp : 0 < p.re) : R (p + ⟨0, period⟩) = R p := by
      have hh (x : ℂ) : R x = (β (x + step • (1 : ℂ)) - β x) * K 1 x := by
        unfold R diskExhaustion_crossTerm K
        dsimp only
        rw [mul_div_assoc]
      rw [hh, hh, hKper _ (by simp) _ hp]
      congr 1
      simp only [β, BoundedContinuousFunction.compContinuous_apply, reMap, ContinuousMap.coe_mk,
        Complex.add_re, add_zero]
    have hXR (p : ℂ) : X 1 p = diskExhaustion_hat period p.im * R p := by
      unfold X R diskExhaustion_crossTerm
      dsimp only
      have hχeq : χ (p + step • (1 : ℂ)) = χ p := by
        change diskExhaustion_hat period (p + step • (1 : ℂ)).im = _
        simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_zero, add_zero]
        rfl
      let next := p + step • (1 : ℂ)
      let F := dist (f p) (g next) ^ 2 - dist (f p) (f next) ^ 2 - dist (f next) (g next) ^ 2
      change (χ next * β next - χ p * β p) * F / step ^ 2 =
        χ p * ((β next - β p) * F / step ^ 2)
      rw [show χ next = χ p from hχeq]
      ring
    let kernel (p : ℂ) := β p * K Complex.I p
    have hkernel : Continuous kernel := β.continuous.mul (hK _)
    have hkper (p : ℂ) (hp : 0 < p.re) : kernel (p + ⟨0, period⟩) = kernel p := by
      dsimp only [kernel]
      rw [hKper _ (by simp) _ hp]
      simp only [β, BoundedContinuousFunction.compContinuous_apply, reMap, ContinuousMap.coe_mk,
        Complex.add_re, add_zero]
    have hXI (p : ℂ) : X Complex.I p =
        diskExhaustion_hat period (p.im + step) * kernel p - diskExhaustion_hat period p.im * kernel p := by
      have hβeq : β (p + step • Complex.I) = β p := by
        change weight ((p + step • Complex.I).re) = weight p.re
        simp only [Complex.add_re, Complex.smul_re, Complex.I_re, smul_zero, add_zero]
      have hχeq : χ (p + step • Complex.I) = diskExhaustion_hat period (p.im + step) := by
        change diskExhaustion_hat period (p + step • Complex.I).im = _
        simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
      unfold X diskExhaustion_crossTerm
      dsimp only
      let next := p + step • Complex.I
      let F := dist (f p) (g next) ^ 2 - dist (f p) (f next) ^ 2 - dist (f next) (g next) ^ 2
      change (χ next * β next - χ p * β p) * F / step ^ 2 =
        diskExhaustion_hat period (p.im + step) * (β p * (F / step ^ 2)) - χ p * (β p * (F / step ^ 2))
      rw [show β next = β p from hβeq, show χ next = _ from hχeq]
      ring
    have hRX : (∫ p in W, X 1 p ∂volume) = ∫ p in D, R p ∂volume := by
      simp_rw [hXR]
      simpa only [W, D, add_zero] using diskExhaustion_hatBox hR a b hP (shift := 0)
        (by simpa using hP.le) (diskExhaustion_radialPeriodic hRper ha.le)
    have hIX : (∫ p in W, X Complex.I p ∂volume) = 0 := by
      simp_rw [hXI]
      have hi (shift : ℝ) : Integrable (fun p : ℂ ↦ diskExhaustion_hat period (p.im + shift) * kernel p)
          ((volume : Measure ℂ).restrict W) :=
        (((diskExhaustion_hatLip hP).continuous.comp (Complex.continuous_im.add continuous_const)).mul
          hkernel).continuousOn.integrableOn_compact hcW |>.mono_set subset_closure
      have hs : |step| ≤ period := by rw [abs_of_pos hstep.1]; exact hstep.2.le
      have hper := diskExhaustion_radialPeriodic (b := b) hkper ha.le
      have hshifted := diskExhaustion_hatBox hkernel a b hP hs hper
      have hunshifted : (∫ p in W, diskExhaustion_hat period p.im * kernel p ∂volume) =
          (∫ p in D, kernel p ∂volume) := by
        simpa only [W, D, add_zero] using
          diskExhaustion_hatBox hkernel a b hP (shift := 0) (by simpa using hP.le) hper
      rw [show (∫ p in W, diskExhaustion_hat period (p.im + step) * kernel p -
        diskExhaustion_hat period p.im * kernel p ∂volume) =
          (∫ p in W, diskExhaustion_hat period (p.im + step) * kernel p ∂volume) -
            (∫ p in W, diskExhaustion_hat period p.im * kernel p ∂volume) from
        integral_sub (hi step) (by simpa only [add_zero] using hi 0), hshifted, hunshifted, sub_self]
    have hi (dir : ℂ) : IntegrableOn (X dir) W volume :=
      ((hX dir).continuousOn.integrableOn_compact hcW).mono_set subset_closure
    refine ⟨(hi 1).add (hi Complex.I), ?_⟩
    change (∫ p in W, X 1 p + X Complex.I p ∂volume) ≤ _
    rw [show (∫ p in W, X 1 p + X Complex.I p ∂volume) =
      (∫ p in W, X 1 p ∂volume) + (∫ p in W, X Complex.I p ∂volume) from integral_add (hi 1) (hi _),
      hRX, hIX, add_zero]
    rw [show (∫ p in W, C p * diskExhaustion_sampledEnergy f step p ∂volume) =
      (∫ p in D, B p * diskExhaustion_sampledEnergy f step p ∂volume) from
        diskExhaustion_hatSample hP ha hstep.1 hfc heqf loss]
    have hle : (∫ p in D, B p * (dist (f (p + step • (1 : ℂ))) (f p) / step) ^ 2 ∂volume) ≤
        ∫ p in D, B p * diskExhaustion_sampledEnergy f step p ∂volume := by
      have hQ : Continuous (fun p ↦ diskExhaustion_sampledEnergy f step p) := by
        unfold diskExhaustion_sampledEnergy; fun_prop
      have hQ' : Continuous (fun p ↦ (dist (f (p + step • (1 : ℂ))) (f p) / step) ^ 2) := by fun_prop
      apply integral_mono ((B.continuous.mul hQ').continuousOn.integrableOn_compact hcD |>.mono_set subset_closure)
        ((B.continuous.mul hQ).continuousOn.integrableOn_compact hcD |>.mono_set subset_closure)
      intro p
      have hB : 0 ≤ B p := by rw [hl]; exact mul_nonneg (by positivity) (hm _).1
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hB
    have hh : (∫ p in D, R p ∂volume) ≤
        (∫ p in D, B p * (dist (f (p + step • (1 : ℂ))) (f p) / step) ^ 2 ∂volume) + (cost + ε) := by
      unfold R
      rw [show (β : ℂ → ℝ) = (fun p ↦ η p ^ 2) from funext hw]
      exact hcrossR.2
    exact hh.trans (add_le_add_left hle (cost + ε))
  have hcomp := diskExhaustion_cutoffComparison hf hg diskExhaustion_convexHalf hW hcW (hsub _ _)
    ω C hω hωr hWs hcross
  rw [show (∫ p in W, ω p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) =
      (∫ p in D, β p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) from diskExhaustion_hatEnergy hP ha hfc heqf hE weight,
    show (∫ p in W, ω p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) =
      (∫ p in D, β p * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) from diskExhaustion_hatEnergy hP ha hgc heqg hg weight,
    show (∫ p in W, C p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) =
      (∫ p in D, B p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) from diskExhaustion_hatEnergy hP ha hfc heqf hE loss] at hcomp
  have hiD := (diskExhaustion_sampledIntegral hE diskExhaustion_convexHalf hD hcD (hsub 0 period)).1
  have hsubD : (∫ p in D, (β p - B p) * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) =
      (∫ p in D, β p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) -
        (∫ p in D, B p * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) := by
    simp only [sub_mul]
    exact integral_sub (diskExhaustion_mulWeight (μ := (volume : Measure ℂ).restrict D) hiD β)
      (diskExhaustion_mulWeight (μ := (volume : Measure ℂ).restrict D) hiD B)
  change (∫ p in D, (η p ^ 2 - η p ^ 2 / 2 * m p) * ksEnergyDensity 𝓘(ℝ, ℂ) hE p ∂volume) ≤
    (∫ p in D, η p ^ 2 * ksEnergyDensity 𝓘(ℝ, ℂ) hg p ∂volume) + cost + ε
  simp_rw [← hl, ← hw, hsubD]
  apply sub_le_iff_le_add.mpr
  exact hcomp.trans_eq (by ring)

theorem diskExhaustion_logRadius_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    diskLogRadius b < diskLogRadius a :=
  Real.log_lt_log (one_div_pos.mpr (ha.trans hab)) (one_div_lt_one_div_of_lt ha hab)

open MeasureTheory in
theorem diskExhaustion_outerEnergy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1) {f : ℂ → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) f)
    (heq : ∀ p : ℂ, p.re ∈ Icc (diskLogRadius 1) (diskLogRadius r) →
      f (p + ⟨0, 2 * Real.pi⟩) = I (f p))
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ksEnergy 𝓘(ℝ, ℂ) (hf.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskAnnulusRect r 1) ≤
      ENNReal.ofReal (circleEnergy I * Real.log (1 / r) + C)) :
    ksEnergy 𝓘(ℝ, ℂ) (hf.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskAnnulusRect ρ 1) ≤
      ENNReal.ofReal (circleEnergy I * Real.log (1 / ρ)) + ENNReal.ofReal C := by
  let U := diskAnnulusLift r 1
  let W := diskAnnulusLift r ρ
  let inner := diskAnnulusRect r ρ
  let outer := diskAnnulusRect ρ 1
  let energy := hf.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)
  have hlogρ := diskExhaustion_logRadius_lt (hr.trans hrρ) hρ
  have hlogr := diskExhaustion_logRadius_lt hr hrρ
  have hWU : W ⊆ U := fun _ hp ↦ ⟨hlogρ.trans hp.1, hp.2⟩
  have hW : IsOpen W := isOpen_Ioo.preimage Complex.continuous_re
  have houter : outer ⊆ diskAnnulusRect r 1 := fun _ hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hlogr⟩, hp.2⟩
  have hinner : inner ⊆ diskAnnulusRect r 1 := fun _ hp ↦
    ⟨⟨hlogρ.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have hdisjoint : Disjoint outer inner := disjoint_left.mpr (fun _ hp hq ↦
    (not_lt_of_ge hp.1.2.le) hq.1.1)
  let clamp (p : ℂ) : ℂ := ⟨min p.re (diskLogRadius r), p.im⟩
  let tailSection : DiskSection ρ I := ⟨fun p ↦ f (clamp p.val), by
    intro point
    have hp : diskLogRadius ρ < point.val.re := point.property
    have hmin : diskLogRadius 1 ≤ min point.val.re (diskLogRadius r) :=
      le_min (hlogρ.trans hp).le (hlogρ.trans hlogr).le
    have hs : clamp (diskAngularShift ρ point).val = clamp point.val + ⟨0, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp [clamp, diskAngularShift, Complex.add_re, Complex.add_im]
    rw [hs]
    exact heq (clamp point.val) ⟨hmin, min_le_right _ _⟩⟩
  have hequal : EqOn f tailSection.ambient W := by
    intro p hp
    have hp' : p ∈ diskHalfCylinder ρ := hp.1
    rw [diskProto_ambient_eq tailSection hp']
    congr 1
    exact Complex.ext (min_eq_left hp.2.le).symm rfl
  have hsection : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) W tailSection.ambient := by
    apply hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) hW
    intro point hp
    obtain ⟨D, L, hD, hpD, _, hLip⟩ := hf.locallyLipschitzOn 𝓘(ℝ, ℂ) point (hWU hp)
    refine ⟨D ∩ W, L, hD.inter hW, ⟨hpD, hp⟩, inter_subset_right, ?_⟩
    intro x hx y hy
    rw [← hequal hx.2, ← hequal hy.2]
    exact hLip hx.1 hy.1
  have he : ksEnergy 𝓘(ℝ, ℂ) energy inner = ksEnergy 𝓘(ℝ, ℂ) hsection inner :=
    diskProto_energy_congr energy hsection hW hWU hf.1.continuousOn hequal
      (diskAnnulusRect_subset_lift r ρ)
  have hb : ENNReal.ofReal (circleEnergy I * Real.log (ρ / r)) ≤
      ksEnergy 𝓘(ℝ, ℂ) energy inner := by
    rw [he]
    apply DiskSection.circleEnergy_mul_log_le_energy hI hr hrρ tailSection hsection
    unfold DiskSection.energy
    rw [← he]
    exact (lintegral_mono_set hinner).trans_lt (hE.trans_lt ENNReal.ofReal_lt_top)
  have hadd : ksEnergy 𝓘(ℝ, ℂ) energy outer + ksEnergy 𝓘(ℝ, ℂ) energy inner ≤
      ksEnergy 𝓘(ℝ, ℂ) energy (diskAnnulusRect r 1) := by
    unfold ksEnergy
    have hmeas : MeasurableSet inner := (diskCylinderRect_isOpen _ _).measurableSet
    rw [← lintegral_union hmeas hdisjoint]
    exact lintegral_mono_set (union_subset houter hinner)
  have hlog : Real.log (1 / r) = Real.log (1 / ρ) + Real.log (ρ / r) := by
    rw [← Real.log_mul (one_div_ne_zero (hr.trans hrρ).ne') (div_ne_zero (hr.trans hrρ).ne' hr.ne')]
    congr 1
    field_simp [(hr.trans hrρ).ne', hr.ne']
  have hcirc : 0 ≤ circleEnergy I := (circleEnergy_nonneg_and_zero_iff I hI).1
  have hmain : 0 ≤ circleEnergy I * Real.log (1 / ρ) := mul_nonneg hcirc
    (Real.log_nonneg ((le_div_iff₀ (hr.trans hrρ)).mpr (by simpa using hρ.le)))
  have htail : 0 ≤ circleEnergy I * Real.log (ρ / r) := mul_nonneg hcirc
    (Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hrρ.le)))
  have hsum : circleEnergy I * Real.log (1 / r) + C =
      (circleEnergy I * Real.log (1 / ρ) + C) + circleEnergy I * Real.log (ρ / r) := by
    rw [hlog]
    ring
  rw [hsum, ENNReal.ofReal_add (add_nonneg hmain hC) htail, ENNReal.ofReal_add hmain hC] at hE
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    (((add_le_add_right hb (ksEnergy 𝓘(ℝ, ℂ) energy outer)).trans hadd).trans hE)

open MeasureTheory in
theorem diskExhaustion_energyLe_of_uniformlyOn {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {D : Set ℂ} {u : ℂ → Z} {seq : ℕ → ℂ → Z}
    (hu : Continuous u) (hconv : TendstoUniformlyOn seq u atTop D)
    (hseq : ∀ j, HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) D (seq j))
    {A : ENNReal} (hA : A < ⊤) (hE : ∀ j, ksEnergy 𝓘(ℝ, ℂ) (hseq j) D ≤ A) :
    ∃ h : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) D u, ksEnergy 𝓘(ℝ, ℂ) h D ≤ A := by
  have hcompact : ∀ K : Set ℂ, IsCompact K → K ⊆ D →
      Tendsto (fun j ↦ ∫⁻ p in K, edist (seq j p) (u p) ^ (2 : ℕ)
        ∂(riemannianVolume 𝓘(ℝ, ℂ) ℂ)) atTop (𝓝 0) := by
    intro K hK hKD
    rw [diskProto_volume, ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hδlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ ^ 2 * volume K) (𝓝 0) (𝓝 0) := by
      have hz : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
      simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) hz)
        (Or.inr hK.measure_lt_top.ne)
    have hsmall := hδlim.eventually (Iio_mem_nhds hε)
    obtain ⟨δ, hδ, hδle⟩ := Metric.mem_nhds_iff.mp hsmall
    have hbound : ENNReal.ofReal (δ / 2) ^ 2 * volume K < ε := by
      apply hδle
      change dist (δ / 2) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (δ / 2) (half_pos hδ)] with j hj
    refine le_trans ?_ hbound.le
    rw [← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem hK.measurableSet fun p hp ↦ ?_)
    rw [edist_dist]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by
      rw [dist_comm]
      exact (hj p (hKD hp)).le)) 2
  have hlim (B : Set ℂ) (hBD : B ⊆ D) :
      liminf (fun j ↦ ksEnergy 𝓘(ℝ, ℂ) (hseq j) B) atTop ≤ A :=
    (liminf_le_limsup (f := atTop) (u := fun j ↦ ksEnergy 𝓘(ℝ, ℂ) (hseq j) B)).trans
      (limsup_le_of_le (h := Eventually.of_forall fun j ↦ (lintegral_mono_set hBD).trans (hE j)))
  have hfin : ∀ B : Set ℂ, IsOpen B → IsCompact (closure B) → closure B ⊆ D →
      liminf (fun j ↦ ksEnergy 𝓘(ℝ, ℂ) (hseq j) B) atTop < ⊤ :=
    fun B _ _ hBD ↦ (hlim B (subset_closure.trans hBD)).trans_lt hA
  have hmeas : AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, ℂ) ℂ).restrict D) :=
    hu.aestronglyMeasurable
  refine ⟨hasLocallyFiniteKSEnergy_of_liminf 𝓘(ℝ, ℂ) hseq hmeas hcompact hfin, ?_⟩
  exact (ksEnergy_le_liminf 𝓘(ℝ, ℂ) hseq hmeas hcompact hfin D (hseq 0).1
    Subset.rfl).trans (hlim D Subset.rfl)

theorem diskExhaustion_limitBoundOn {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {D : Set ℂ} {u : ℂ → Z} {family : ℝ → ℂ → Z}
    (hu : Continuous u) (hD : IsOpen D) (hconv : TendstoUniformlyOn family u atTop D)
    {A : ENNReal} (hA : A < ⊤)
    (hE : ∀ᶠ T : ℝ in atTop, D ⊆ {p : ℂ | p.re ∈ Ioo 0 T} ∧
      ∃ h : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} (family T),
        ksEnergy 𝓘(ℝ, ℂ) h D ≤ A) :
    ∃ h : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) D u, ksEnergy 𝓘(ℝ, ℂ) h D ≤ A := by
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp hE
  let time (n : ℕ) := threshold + (n : ℝ)
  have hh (n : ℕ) := hthreshold (time n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  choose h hE' using fun n ↦ (hh n).2
  have hseq (n : ℕ) := (h n).restrict 𝓘(ℝ, ℂ) hD (hh n).1
  refine diskExhaustion_energyLe_of_uniformlyOn hu (seq := family ∘ time) ?_ hseq hA ?_
  · have ht : Tendsto time atTop atTop :=
      tendsto_atTop_add_const_left atTop threshold tendsto_natCast_atTop_atTop
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact ht.eventually (Metric.tendstoUniformlyOn_iff.mp hconv ε hε)
  · intro n
    rw [show ksEnergy 𝓘(ℝ, ℂ) (hseq n) D = ksEnergy 𝓘(ℝ, ℂ) (h n) D from
      diskProto_energy_restrict (h n) hD (hh n).1]
    exact hE' n

theorem diskExhaustion_ballStrip {center : ℂ} {radius T : ℝ} (h₀ : radius < center.re)
    (hT : center.re + radius < T) : Metric.closedBall center radius ⊆ {p : ℂ | p.re ∈ Ioo 0 T} := by
  intro p hp
  have h := abs_le.mp ((diskExhaustion_realDist p center).trans (Metric.mem_closedBall.mp hp))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

open MeasureTheory in
set_option maxHeartbeats 2200000 in
theorem diskExhaustion_harmonicLimit {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {family : ℝ → ℂ → Z} {u : ℂ → Z} (hu : Continuous u)
    (hfam : ∀ T : ℝ, 1 ≤ T → IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} (family T))
    (hconv : ∀ B : ℝ, TendstoUniformlyOn family u atTop {p : ℂ | p.re ∈ Icc 0 B}) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} u := by
  let H : Set ℂ := {p | 0 < p.re}
  let balls (center : H) := Metric.ball center.val (center.val.re / 4)
  have hballpos {center : ℂ} {radius : ℝ} (h : radius < center.re) : Metric.closedBall center radius ⊆ H :=
    fun _ hp ↦ (diskExhaustion_ballStrip h (lt_add_one (center.re + radius)) hp).1
  have hBall (center : ℂ) {radius : ℝ} (h : radius < center.re) :
      TendstoUniformlyOn family u atTop (Metric.closedBall center radius) :=
    (hconv (center.re + radius)).mono fun _ hp ↦ by
      have h' := abs_le.mp ((diskExhaustion_realDist _ center).trans (Metric.mem_closedBall.mp hp))
      exact ⟨(hballpos h hp).le, by linarith [h'.2]⟩
  have hlocal (center : H) : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (balls center) u := by
    let point := center.val
    let radius := center.val.re / 4
    let s := radius / 2
    let W' := Metric.ball point (radius + 3 * s)
    let constMap : ℂ → Z := fun _ ↦ u point
    have hc : Continuous constMap := continuous_const
    have hpos : 0 < point.re := center.prop
    have hr : 0 < radius := by dsimp only [radius]; positivity
    have hs : 0 < s := half_pos hr
    have hrad : radius + 3 * s < point.re := by dsimp only [s, radius, point]; linarith
    have hW'c : IsCompact (Metric.closedBall point (radius + 3 * s)) := isCompact_closedBall _ _
    obtain ⟨bound, hb⟩ := hW'c.bddAbove_image (hu.dist hc).continuousOn
    let ε := max 0 bound + 1
    let cost := 16 * (1 / s) ^ 2 * (ε ^ 2 * volume.real W')
    have huni := (Metric.tendstoUniformlyOn_iff.mp (hBall point hrad)) 1 zero_lt_one
    have hE : ∀ᶠ T : ℝ in atTop, balls center ⊆ {p : ℂ | p.re ∈ Ioo 0 T} ∧
        ∃ h : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} (family T),
          ksEnergy 𝓘(ℝ, ℂ) h (balls center) ≤ ENNReal.ofReal cost := by
      filter_upwards [huni, eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (point.re + (radius + 3 * s))]
        with T hT hT₁ hT₂
      let strip : Set ℂ := {p | p.re ∈ Ioo 0 T}
      have hwT := diskExhaustion_ballStrip hrad hT₂
      have hBsub : balls center ⊆ Metric.closedBall point (radius + 3 * s) :=
        (Metric.ball_subset_ball (show radius ≤ radius + 3 * s by linarith)).trans Metric.ball_subset_closedBall
      have hcontE : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) strip constMap :=
        hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) (isOpen_Ioo.preimage Complex.continuous_re)
          (fun p hp ↦ ⟨strip, 0, isOpen_Ioo.preimage Complex.continuous_re, hp, Subset.rfl,
            (LipschitzWith.const (u point)).lipschitzOnWith⟩)
      have hzero : ksEnergy 𝓘(ℝ, ℂ) hcontE W' = 0 := by
        refine le_antisymm ?_ bot_le
        have hmono : ksEnergy 𝓘(ℝ, ℂ) hcontE W' ≤ ksEnergy 𝓘(ℝ, ℂ) hcontE strip :=
          lintegral_mono_set (Metric.ball_subset_closedBall.trans hwT)
        refine hmono.trans ?_
        simpa only [ENNReal.coe_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using
          ksEnergy_le_of_lipschitzOnWith 𝓘(ℝ, ℂ) hcontE (L := (0 : NNReal))
          (LipschitzWith.const (u point)).lipschitzOnWith
      have he := diskExhaustion_ballComparison (hfam T hT₁) hcontE (diskExhaustion_convexStrip 0 T)
        hc point hs hwT (fun _ _ ↦ rfl) (ε := ε) (by dsimp only [ε]; positivity) (by
          intro p hp
          have hp' := Metric.ball_subset_closedBall hp
          have hu₀ := hb ⟨p, hp', rfl⟩
          exact (dist_triangle _ (u p) _).trans (by
            have hd := hT p hp'
            rw [dist_comm] at hd
            exact add_le_add hd.le (hu₀.trans (le_max_right 0 bound)) |>.trans_eq (add_comm _ _)))
      rw [hzero, zero_add] at he
      exact ⟨hBsub.trans hwT, (hfam T hT₁).hasLocallyFiniteKSEnergy _, he⟩
    exact (diskExhaustion_limitBoundOn hu Metric.isOpen_ball
      ((hBall point (by dsimp only [radius]; linarith : radius < point.re)).mono Metric.ball_subset_closedBall)
      ENNReal.ofReal_lt_top hE).choose
  have hcover : H = ⋃ center : H, balls center := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by change 0 < p.re / 4; exact div_pos hp (by norm_num))⟩
    · intro hp
      obtain ⟨center, hp⟩ := mem_iUnion.mp hp
      exact hballpos (by have h := center.prop; change 0 < center.val.re at h; linarith : center.val.re / 4 < center.val.re)
        (Metric.ball_subset_closedBall hp)
  let henergy := hasLocallyFiniteKSEnergy_of_openCover 𝓘(ℝ, ℂ) balls (fun _ ↦ Metric.isOpen_ball) hcover hlocal
  refine ⟨hu, henergy, ?_⟩
  intro point hp
  let radius := point.re / 4
  let B := Metric.ball point radius
  have hp0 : 0 < point.re := hp
  have hr : 0 < radius := by dsimp only [radius]; positivity
  have hrp : radius < point.re := by dsimp only [radius]; linarith
  have hBc : IsCompact (closure B) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hBH : closure B ⊆ H := Metric.closure_ball_subset_closedBall.trans (hballpos hrp)
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hr, hBc, hBH, ?_⟩
  intro competitor hcompetitor hk
  obtain ⟨K, hK, hKB, heq⟩ := hk
  obtain ⟨initial, hi, hKi⟩ := exists_pos_lt_subset_ball hr hK.isClosed hKB
  have hsmall (inner : ℝ) (hi' : inner < radius) (hi₀ : initial ≤ inner) :
      ksEnergy 𝓘(ℝ, ℂ) henergy (Metric.ball point inner) ≤ ksEnergy 𝓘(ℝ, ℂ) hcompetitor B := by
    let A := Metric.ball point inner
    let s := (radius - inner) / 4
    let R := inner + 3 * s
    let W := Metric.ball point R
    have hs : 0 < s := by dsimp [s]; linarith
    have hR : R < radius := by dsimp [R, s]; linarith
    have hWB : W ⊆ B := Metric.ball_subset_ball hR.le
    have hAW' : A ⊆ Metric.closedBall point R :=
      (Metric.ball_subset_ball (by dsimp [R]; linarith : inner ≤ R)).trans Metric.ball_subset_closedBall
    have hEq : EqOn competitor u Aᶜ := heq.mono (compl_subset_compl.mpr (hKi.trans (Metric.ball_subset_ball hi₀)))
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ hfin
    let C (ε : ℝ) := 16 * (1 / s) ^ 2 * (ε ^ 2 * volume.real W)
    have hcc : Continuous C := by unfold C; fun_prop
    have hct : Tendsto (fun ε ↦ ENNReal.ofReal (C ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht := (ENNReal.continuous_ofReal.comp hcc).tendsto (0 : ℝ)
      have he0 : ENNReal.ofReal (C 0) = 0 := by simp [C]
      change Tendsto (fun ε ↦ ENNReal.ofReal (C ε)) (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal (C 0))) at ht
      rw [he0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have he := hct.eventually (Iio_mem_nhds (show (0 : ENNReal) < δ by exact_mod_cast hδ))
    obtain ⟨ε, hε, hε₀⟩ := (he.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hpos : 0 < ε := hε₀
    have huni := Metric.tendstoUniformlyOn_iff.mp (hBall point (hR.trans hrp)) ε hpos
    have hcomp : ∀ᶠ T : ℝ in atTop, A ⊆ {p : ℂ | p.re ∈ Ioo 0 T} ∧
        ∃ hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} (family T),
          ksEnergy 𝓘(ℝ, ℂ) hf A ≤ ksEnergy 𝓘(ℝ, ℂ) hcompetitor B + (δ : ENNReal) := by
      filter_upwards [huni, eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (point.re + R)]
        with T hT hT₁ hT₂
      have hsub := diskExhaustion_ballStrip (hR.trans hrp) hT₂
      have hS : IsOpen {p : ℂ | p.re ∈ Ioo 0 T} := isOpen_Ioo.preimage Complex.continuous_re
      have hSH : {p : ℂ | p.re ∈ Ioo 0 T} ⊆ H := fun _ hp ↦ hp.1
      let hG := hcompetitor.restrict 𝓘(ℝ, ℂ) hS hSH
      have hb := diskExhaustion_ballComparison (hfam T hT₁) hG (diskExhaustion_convexStrip 0 T) hu
        point hs hsub hEq hpos.le (fun p hp ↦ by
          rw [dist_comm]
          exact (hT p (Metric.ball_subset_closedBall hp)).le)
      have heqE := diskExhaustion_energyRestrictOn hcompetitor hS hSH (Metric.ball_subset_closedBall.trans hsub)
      exact ⟨hAW'.trans hsub, (hfam T hT₁).hasLocallyFiniteKSEnergy _, hb.trans (add_le_add
        (heqE.trans_le (lintegral_mono_set hWB)) (mem_Iio.mp hε).le)⟩
    obtain ⟨hA, hbound⟩ := diskExhaustion_limitBoundOn hu Metric.isOpen_ball
      ((hBall point (hR.trans hrp)).mono hAW') (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.coe_lt_top⟩) hcomp
    have heqA : ksEnergy 𝓘(ℝ, ℂ) hA A = ksEnergy 𝓘(ℝ, ℂ) henergy A :=
      diskProto_energy_congr henergy hA Metric.isOpen_ball
        (hAW'.trans (hballpos (hR.trans hrp))) hu.continuousOn (fun _ _ ↦ rfl) Subset.rfl |>.symm
    exact heqA.symm.trans_le hbound
  let r (n : ℕ) := max initial (radius - 1 / ((n : ℝ) + 1))
  have hrlt (n : ℕ) : r n < radius := max_lt hi.2 (sub_lt_self _ (by positivity))
  have hrmono : Monotone r := by
    intro i j hij
    exact max_le_max le_rfl (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by gcongr)) _)
  have hUnion : (⋃ n : ℕ, Metric.ball point (r n)) = B := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hp⟩ := mem_iUnion.mp hp
      exact Metric.ball_subset_ball (hrlt n).le hp
    · intro hp
      have hd : dist p point < radius := hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hd)
      exact mem_iUnion.mpr ⟨n, (show dist p point < radius - 1 / ((n : ℝ) + 1) by linarith).trans_le (le_max_right _ _)⟩
  change ksEnergy 𝓘(ℝ, ℂ) henergy B ≤ _
  nth_rw 1 [← hUnion]
  unfold ksEnergy
  rw [setLIntegral_iUnion_of_directed _ (fun i j ↦ ⟨max i j,
    Metric.ball_subset_ball (hrmono (le_max_left _ _)), Metric.ball_subset_ball (hrmono (le_max_right _ _))⟩)]
  exact iSup_le fun n ↦ hsmall (r n) (hrlt n) (le_max_left _ _)

theorem diskExhaustion_gapPeriodic {Z : Type*} [MetricSpace Z] {f g : ℂ → Z}
    {deck : Z ≃ᵢ Z} {period : ℝ}
    (hf : ∀ p : ℂ, 0 ≤ p.re → f (p + ⟨0, period⟩) = deck (f p))
    (hg : ∀ p : ℂ, 0 ≤ p.re → g (p + ⟨0, period⟩) = deck (g p)) (time : ℝ) (ht : 0 ≤ time) :
    Function.Periodic (fun θ : ℝ ↦ dist (f ⟨time, θ⟩) (g ⟨time, θ⟩)) period := by
  intro θ
  have heq : (⟨time, θ + period⟩ : ℂ) = ⟨time, θ⟩ + ⟨0, period⟩ := by
    apply Complex.ext <;> simp
  dsimp only
  rw [heq, hf _ ht, hg _ ht, deck.isometry.dist_eq]

theorem diskExhaustion_gapBound {Z : Type*} [MetricSpace Z] {f g : ℂ → Z}
    {deck : Z ≃ᵢ Z} {period : ℝ} (hP : 0 < period) (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ p : ℂ, 0 ≤ p.re → f (p + ⟨0, period⟩) = deck (f p))
    (hg : ∀ p : ℂ, 0 ≤ p.re → g (p + ⟨0, period⟩) = deck (g p))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p : ℂ, 1 ≤ p.re → dist (f p) (g p) ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℂ, 0 ≤ p.re → dist (f p) (g p) ≤ A := by
  obtain ⟨bound, hbound⟩ := (diskExhaustion_compactBox 0 1 0 period).bddAbove_image (hfc.dist hgc).continuousOn
  refine ⟨max M bound, hM.trans (le_max_left _ _), ?_⟩
  intro p hp
  by_cases ht : 1 ≤ p.re
  · exact (hb p ht).trans (le_max_left _ _)
  obtain ⟨θ, hθ, heq⟩ := (diskExhaustion_gapPeriodic hf hg p.re hp).exists_mem_Ico₀ hP p.im
  have hext : (⟨p.re, p.im⟩ : ℂ) = p := Complex.ext rfl rfl
  rw [hext] at heq
  rw [heq]
  exact (hbound ⟨⟨p.re, θ⟩, ⟨⟨hp, le_of_not_ge ht⟩, ⟨hθ.1, hθ.2.le⟩⟩, rfl⟩).trans (le_max_right _ _)

set_option maxHeartbeats 1700000 in
theorem diskExhaustion_gapNearBottom {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f g : ℂ → Z} {deck : Z ≃ᵢ Z} {period M : ℝ} (hP : 0 < period) (hM : 0 ≤ M)
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} f) (hg : LocallyLipschitz g)
    (heqf : ∀ p : ℂ, 0 ≤ p.re → f (p + ⟨0, period⟩) = deck (f p))
    (heqg : ∀ p : ℂ, 0 ≤ p.re → g (p + ⟨0, period⟩) = deck (g p))
    (hB : ∀ p : ℂ, 0 ≤ p.re → dist (f p) (g p) ≤ M)
    (hbottom : EqOn f g {p : ℂ | p.re = 0}) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℂ, p.re ∈ Icc 0 1 → dist (f p) (g p) ^ 2 ≤ A * p.re := by
  let fixedBox : Set ℂ := {p | p.re ∈ Icc 0 1 ∧ p.im ∈ Icc (-1) (period + 1)}
  obtain ⟨lip, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (diskExhaustion_compactBox 0 1 (-1) (period + 1)) hg.locallyLipschitzOn
  let L := (lip : ℝ)
  let C := (M + 2 * L) ^ 2 + L ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let A := 4 * C + 2 * L ^ 2
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro p hp
  obtain ⟨θ, hθ, heq⟩ := (diskExhaustion_gapPeriodic heqf heqg p.re hp.1).exists_mem_Ico₀ hP p.im
  let z : ℂ := ⟨p.re, θ⟩
  have hext : (⟨p.re, p.im⟩ : ℂ) = p := Complex.ext rfl rfl
  rw [hext] at heq
  change dist (f p) (g p) = dist (f z) (g z) at heq
  rw [heq]
  let base : ℂ := ⟨0, θ⟩
  let W := diskExhaustion_box 0 1 (θ - 1) (θ + 1)
  let v : ℂ → Z := fun _ ↦ g base
  let ψ (q : ℂ) := dist (f q) (g base) ^ 2
  let barrier (q : ℂ) := C * (2 * q.re + (q.im - θ) ^ 2 - q.re ^ 2)
  have hbase : base ∈ fixedBox := ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  have hWide : closure W ⊆ fixedBox := by
    intro q hq
    have h := diskExhaustion_boxClosure _ _ _ _ hq
    exact ⟨h.1, ⟨by linarith [h.2.1, hθ.1], by linarith [h.2.2, hθ.2]⟩⟩
  have hGap (q : ℂ) (hq : q ∈ closure W) : dist (g q) (g base) ≤ L * dist q base :=
    hLip.dist_le_mul q (hWide hq) base hbase
  have hW := diskExhaustion_boxOpen 0 1 (θ - 1) (θ + 1)
  let H : TopologicalSpace.Opens ℂ := ⟨{q | 0 < q.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  have hv : IsKSHarmonicOn 𝓘(ℝ, ℂ) (H : Set ℂ) v := by
    apply diskExhaustion_harmonicRestrict _ H.isOpen (subset_univ _)
    exact diskExhaustion_geodesicHarmonic (curve := fun _ ↦ g base) (speed := 0) le_rfl (by simp)
  have hsub : SubharmonicOn ψ W :=
    ((IsKSHarmonicOn.subharmonic_dist_euclidean (Ω := H) hf hv).2.1).mono (fun _ h ↦ h.1.1)
  have hΨ : Continuous ψ := ((hf.1.dist continuous_const)).pow 2
  have hbar : InnerProductSpace.HarmonicOnNhd barrier W := by
    have heqB : barrier = fun q : ℂ ↦ ((C : ℂ) * (2 * q - (q - (θ : ℂ) * Complex.I) ^ 2)).re := by
      funext q
      simp only [barrier, pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [heqB]
    intro q _
    exact AnalyticAt.harmonicAt_re (by fun_prop)
  have hbarC : Continuous barrier := by unfold barrier; fun_prop
  have hfront (q : ℂ) (hq : q ∈ frontier W) : ψ q ≤ barrier q := by
    have hc := frontier_subset_closure hq
    have hqc := diskExhaustion_boxClosure _ _ _ _ hc
    have hu : |q.im - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hqc.2.1], by linarith [hqc.2.2]⟩
    have hdist : dist q base ≤ q.re + |q.im - θ| := by
      rw [dist_eq_norm]
      simpa only [Complex.sub_re, Complex.sub_im, base, sub_zero, abs_of_nonneg hqc.1.1] using
        Complex.norm_le_abs_re_add_abs_im (q - base)
    by_cases hlo : q.re = 0
    · have hb : dist (g q) (g base) ≤ L * |q.im - θ| := (hGap q hc).trans
        (mul_le_mul_of_nonneg_left (by simpa only [hlo, zero_add] using hdist) (by positivity))
      have he := hbottom (x := q) hlo
      change dist (f q) (g base) ^ 2 ≤ C * (2 * q.re + (q.im - θ) ^ 2 - q.re ^ 2)
      rw [he]
      calc
        _ ≤ (L * |q.im - θ|) ^ 2 := pow_le_pow_left₀ dist_nonneg hb 2
        _ = L ^ 2 * (q.im - θ) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ C * (q.im - θ) ^ 2 := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (sq_nonneg (M + 2 * L))) (sq_nonneg _)
        _ = _ := by rw [hlo]; ring
    · have ht : q.re = 1 ∨ q.im = θ - 1 ∨ q.im = θ + 1 := by
        by_contra! hh
        rw [hW.frontier_eq] at hq
        exact hq.2 ⟨⟨lt_of_le_of_ne hqc.1.1 (Ne.symm hlo), lt_of_le_of_ne hqc.1.2 hh.1⟩,
          ⟨lt_of_le_of_ne hqc.2.1 (Ne.symm hh.2.1), lt_of_le_of_ne hqc.2.2 hh.2.2⟩⟩
      have hd : dist (f q) (g base) ≤ M + 2 * L := by
        refine (dist_triangle _ (g q) _).trans (add_le_add (hB q hqc.1.1) ?_)
        exact (hGap q hc).trans ((mul_le_mul_of_nonneg_left (hdist.trans (by linarith [hqc.1.2]))
          (by positivity)).trans_eq (mul_comm _ _))
      have hb : 1 ≤ 2 * q.re + (q.im - θ) ^ 2 - q.re ^ 2 := by
        rcases ht with ht | ht | ht
        · rw [ht]; nlinarith [sq_nonneg (q.im - θ)]
        · rw [ht]; nlinarith [mul_nonneg hqc.1.1 (sub_nonneg.mpr hqc.1.2)]
        · rw [ht]; nlinarith [mul_nonneg hqc.1.1 (sub_nonneg.mpr hqc.1.2)]
      exact (pow_le_pow_left₀ dist_nonneg hd 2).trans ((le_add_of_nonneg_right (sq_nonneg L)).trans
        (le_mul_of_one_le_right hC hb))
  have hz : z ∈ closure W := by
    have hzBox : z ∈ {q : ℂ | q.re ∈ Icc 0 1 ∧ q.im ∈ Icc (θ - 1) (θ + 1)} :=
      ⟨hp, ⟨by change θ - 1 ≤ θ; linarith, by change θ ≤ θ + 1; linarith⟩⟩
    have hcl : closure W = {q : ℂ | q.re ∈ Icc 0 1 ∧ q.im ∈ Icc (θ - 1) (θ + 1)} := by
      let e := Complex.equivRealProdCLM.toHomeomorph
      have he : W = e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (θ - 1) (θ + 1)) := rfl
      rw [he, ← e.preimage_closure, closure_prod_eq, closure_Ioo zero_ne_one,
        closure_Ioo (show θ - 1 ≠ θ + 1 by linarith)]
      rfl
    rwa [hcl]
  have hcomp := SubharmonicOn.le_of_le_frontier hW
    ((diskExhaustion_boxCompact _ _ _ _).isBounded.subset subset_closure) hsub hΨ.continuousOn
    hbar hbarC.continuousOn hfront z hz
  have hgp₁ : dist (f z) (g base) ^ 2 ≤ 2 * C * p.re := by
    refine hcomp.trans ?_
    change C * (2 * p.re + (θ - θ) ^ 2 - p.re ^ 2) ≤ _
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hC).trans_eq (by ring)
  have hgp₂ : dist (g z) (g base) ≤ L * p.re := by
    refine (hGap z hz).trans ?_
    have hd : dist z base = p.re := by
      rw [dist_eq_norm]
      have h : z - base = (p.re : ℂ) := by apply Complex.ext <;> simp [z, base]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]
    rw [hd]
  have htriangle := pow_le_pow_left₀ dist_nonneg (dist_triangle (f z) (g base) (g z)) 2
  rw [dist_comm (g base) (g z)] at htriangle
  have hgp₂' := pow_le_pow_left₀ dist_nonneg hgp₂ 2
  have hsq : p.re ^ 2 ≤ p.re := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg L)
  dsimp only [A]
  nlinarith only [hgp₁, hgp₂', htriangle, hmul, sq_nonneg (dist (f z) (g base) - dist (g z) (g base))]

theorem diskExhaustion_rampLip (a : ℝ) {width : ℝ} (hw : 0 < width) :
    LipschitzWith (1 / width).toNNReal (fun t : ℝ ↦ diskExhaustion_clamp ((t - a) / width)) := by
  have h : LipschitzWith (1 / width).toNNReal (fun t : ℝ ↦ (t - a) / width) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hw,
      Real.coe_toNNReal _ (one_div_nonneg.mpr hw.le), one_div_mul_eq_div]
  simpa only [one_mul, Function.comp_def] using diskExhaustion_clampLip.comp h

theorem diskExhaustion_rampDownLip (a : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ diskExhaustion_clamp (a - t)) := by
  have h : LipschitzWith 1 (fun t : ℝ ↦ a - t) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show a - p - (a - q) = q - p by ring, abs_sub_comm]
  simpa only [one_mul, Function.comp_def] using diskExhaustion_clampLip.comp h

open MeasureTheory in
theorem diskExhaustion_realRectVolume {a b : ℝ} (hab : a ≤ b) :
    (volume : Measure ℂ).real (diskCylinderRect a b) = (b - a) * (2 * Real.pi) := by
  rw [Measure.real, ← diskProto_volume, diskProto_rectVolume, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal Real.two_pi_pos.le]

open MeasureTheory in
set_option maxHeartbeats 2800000 in
theorem diskExhaustion_outerCutoff {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f g : ℂ → Z} {deck : Z ≃ᵢ Z} {G M T δ : ℝ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hT : 0 < T) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8))
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) {p : ℂ | 0 < p.re} g) (hgc : Continuous g)
    (heqf : ∀ p : ℂ, 0 < p.re → f (p + ⟨0, 2 * Real.pi⟩) = deck (f p))
    (heqg : ∀ p : ℂ, 0 < p.re → g (p + ⟨0, 2 * Real.pi⟩) = deck (g p))
    (hgap : ∀ p : ℂ, 0 ≤ p.re → dist (f p) (g p) ≤ M)
    (hbottom : ∀ p : ℂ, p.re ∈ Icc 0 1 → dist (f p) (g p) ^ 2 ≤ G * p.re) :
    ksEnergy 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy (diskCylinderRect (4 * δ) T) ≤
      ksEnergy 𝓘(ℝ, ℂ) hg (diskCylinderRect (δ / 2) (max 2 (T + 1) + 3)) +
        ENNReal.ofReal (8 * (16 * G * (2 * Real.pi) + 4 * M ^ 2 * (2 * Real.pi))) := by
  let period := 2 * Real.pi
  have hP : 0 < period := Real.two_pi_pos
  let R := max 2 (T + 1)
  have hR : 2 ≤ R := le_max_left _ _
  have hR' : T + 1 ≤ R := le_max_right _ _
  have hδ4 : 4 * δ < 1 := by linarith [hδ.2]
  let a := δ / 2
  let b := R + 3
  let D := diskCylinderRect a b
  let A := diskCylinderRect (4 * δ) T
  let lo (t : ℝ) := diskExhaustion_clamp ((t - δ) / δ)
  let hi (t : ℝ) := diskExhaustion_clamp (R + 2 - t)
  let funψ t := lo t * hi t
  let maskB (t : ℝ) := diskExhaustion_clamp ((4 * δ - t) / δ)
  let maskT (t : ℝ) := diskExhaustion_clamp (t - (R - 1))
  have hlo := diskExhaustion_rampLip δ hδ.1
  have hhi := diskExhaustion_rampDownLip (R + 2)
  have hψLip : LipschitzWith ((1 / δ).toNNReal + 1) funψ :=
    diskExhaustion_lipschitzMul hlo hhi (fun _ ↦ diskExhaustion_clampRange _) (fun _ ↦ diskExhaustion_clampRange _)
  have hψr (t : ℝ) : funψ t ∈ Icc 0 1 := by
    obtain ⟨h₁, h₂⟩ := diskExhaustion_clampRange ((t - δ) / δ)
    obtain ⟨h₃, h₄⟩ := diskExhaustion_clampRange (R + 2 - t)
    exact ⟨mul_nonneg h₁ h₃, (mul_le_of_le_one_right h₁ h₄).trans h₂⟩
  let ψ := diskExhaustion_bounded funψ hψLip.continuous hψr
  have hmB : Continuous maskB := diskExhaustion_clampLip.continuous.comp
    ((continuous_const.sub continuous_id).div_const _)
  have hmT : Continuous maskT := diskExhaustion_clampLip.continuous.comp (continuous_id.sub continuous_const)
  let mB := diskExhaustion_bounded maskB hmB (fun _ ↦ diskExhaustion_clampRange _)
  let mT := diskExhaustion_bounded maskT hmT (fun _ ↦ diskExhaustion_clampRange _)
  let mask := mB ⊔ mT
  let L := BoundedContinuousFunction.const ℝ (1 / δ) * mB + mT
  have hm (t : ℝ) : mask t ∈ Icc 0 1 := by
    change max (mB t) (mT t) ∈ Icc 0 1
    exact ⟨(diskExhaustion_clampRange _).1.trans (le_max_left _ _),
      max_le (diskExhaustion_clampRange _).2 (diskExhaustion_clampRange _).2⟩
  have hL (t : ℝ) : 0 ≤ L t := by
    change 0 ≤ (1 / δ) * maskB t + maskT t
    exact add_nonneg (mul_nonneg (one_div_nonneg.mpr hδ.1.le) (diskExhaustion_clampRange _).1)
      (diskExhaustion_clampRange _).1
  have hlo0 {t : ℝ} (ht : t ≤ δ) : lo t = 0 := diskExhaustion_clampZero
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.1.le)
  have hlo1 {t : ℝ} (ht : 2 * δ ≤ t) : lo t = 1 := diskExhaustion_clampOne
    ((le_div_iff₀ hδ.1).2 (by linarith))
  have hhi0 {t : ℝ} (ht : R + 2 ≤ t) : hi t = 0 := diskExhaustion_clampZero (by linarith)
  have hhi1 {t : ℝ} (ht : t ≤ R + 1) : hi t = 1 := diskExhaustion_clampOne (by linarith)
  have hmB0 {t : ℝ} (ht : 4 * δ ≤ t) : mB t = 0 := diskExhaustion_clampZero
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.1.le)
  have hmB1 {t : ℝ} (ht : t ≤ 3 * δ) : mB t = 1 := diskExhaustion_clampOne
    ((le_div_iff₀ hδ.1).2 (show 1 * δ ≤ 4 * δ - t by linarith))
  have hmT0 {t : ℝ} (ht : t ≤ R - 1) : mT t = 0 := diskExhaustion_clampZero (sub_nonpos.mpr ht)
  have hmT1 {t : ℝ} (ht : R ≤ t) : mT t = 1 := diskExhaustion_clampOne (show 1 ≤ t - (R - 1) by linarith)
  have hSupp : tsupport ψ ⊆ Ioo a b := by
    refine (closure_minimal ?_ (isClosed_Icc (a := δ) (b := R + 2))).trans fun t ht ↦
      ⟨(half_lt_self hδ.1).trans_le ht.1, ht.2.trans_lt (by change R + 2 < R + 3; linarith)⟩
    intro t ht
    have ht' : lo t * hi t ≠ 0 := ht
    exact ⟨le_of_not_gt fun h ↦ ht' (by rw [hlo0 h.le, zero_mul]),
      le_of_not_gt fun h ↦ ht' (by rw [hhi0 h.le, mul_zero])⟩
  have hdiff : ∀ᶠ step : ℝ in 𝓝[>] 0, ∀ t ∈ Ioo a b,
      |ψ (t + step) - ψ t| ≤ step * L t * mask t := by
    filter_upwards [Ioo_mem_nhdsGT hδ.1] with step hs t ht
    change |lo (t + step) * hi (t + step) - lo t * hi t| ≤ step * L t * mask t
    by_cases hlow : t ≤ 3 * δ
    · have hc₁ : hi (t + step) = 1 := hhi1 (by linarith [hs.2, hδ.2])
      have hc₂ : hi t = 1 := hhi1 (by linarith [hδ.2])
      have hm1 : mask t = 1 := by change max (mB t) (mT t) = 1; rw [hmB1 hlow];
                                  exact max_eq_left (diskExhaustion_clampRange _).2
      have hL1 : L t = 1 / δ := by
        change (1 / δ) * mB t + mT t = _
        rw [hmB1 hlow, hmT0 (by linarith), mul_one, add_zero]
      rw [hc₁, hc₂, hm1, hL1, mul_one, mul_one, mul_one]
      simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1,
        Real.coe_toNNReal _ (one_div_nonneg.mpr hδ.1.le), mul_comm] using hlo.dist_le_mul (t + step) t
    have hc₁ : lo (t + step) = 1 := hlo1 (by linarith [hs.1, hδ.1])
    have hc₂ : lo t = 1 := hlo1 (by linarith [hδ.1])
    rw [hc₁, hc₂, one_mul, one_mul]
    by_cases htop : R ≤ t
    · have hm1 : mask t = 1 := by change max (mB t) (mT t) = 1; rw [hmT1 htop];
                                  exact max_eq_right (diskExhaustion_clampRange _).2
      have hL1 : L t = 1 := by
        change (1 / δ) * mB t + mT t = _
        rw [hmB0 (by linarith), hmT1 htop, mul_zero, zero_add]
      rw [hm1, hL1, mul_one, mul_one]
      simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1, NNReal.coe_one, one_mul] using
        hhi.dist_le_mul (t + step) t
    rw [hhi1 (by linarith [hs.2, hδ.2]), hhi1 (by linarith), sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hs.1.le (hL t)) (hm t).1
  have hweighted := diskExhaustion_periodicCutoff hP (half_pos hδ.1) hf hg hgc heqf heqg ψ mask L
    hψr hm hL hSupp hψLip hdiff
  let gap p := dist (f p) (g p) ^ 2
  let q (p : ℂ) := L p.re ^ 2 * mask p.re * gap p
  let Dlo := diskCylinderRect a (4 * δ)
  let Dhi := diskCylinderRect (R - 1) b
  have hDlo : Dlo ⊆ D := fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans (by change 4 * δ < R + 3; linarith)⟩, hp.2⟩
  have hDhi : Dhi ⊆ D := fun p hp ↦ ⟨⟨(show a ≤ R - 1 by dsimp [a]; linarith [hδ.2]).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
  let lowCost := 4 * G / δ
  have hlowC : 0 ≤ lowCost := div_nonneg (mul_nonneg (by norm_num) hG) hδ.1.le
  have hcost : (∫ p in D, q p ∂volume) ≤ 16 * G * period + 4 * M ^ 2 * period := by
    let low := Dlo.indicator (fun _ ↦ lowCost)
    let high := Dhi.indicator (fun _ ↦ M ^ 2)
    have hqC : Continuous q := ((L.continuous.comp Complex.continuous_re).pow 2).mul
      (mask.continuous.comp Complex.continuous_re) |>.mul ((hf.1.dist hgc).pow 2)
    have hcD : IsCompact (closure D) := diskCylinderRect_isCompact_closure a b
    have hDi : IntegrableOn q D volume := (hqC.continuousOn.integrableOn_compact hcD).mono_set subset_closure
    haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict D) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hcD.measure_lt_top (μ := (volume : Measure ℂ)))⟩
    have hLoM := (diskCylinderRect_isOpen a (4 * δ)).measurableSet
    have hHiM := (diskCylinderRect_isOpen (R - 1) b).measurableSet
    have hLo : IntegrableOn low D volume := (integrable_const _).indicator hLoM
    have hHi : IntegrableOn high D volume := (integrable_const _).indicator hHiM
    have hLe : (∫ p in D, q p ∂volume) ≤ ∫ p in D, low p + high p ∂volume := by
      apply setIntegral_mono_on hDi (hLo.add hHi) (diskCylinderRect_isOpen _ _).measurableSet
      intro p hp
      have hp₀ : 0 < p.re := (half_pos hδ.1).trans hp.1.1
      have hβ := hm p.re
      by_cases hl : p.re < 4 * δ
      · have hpL : p ∈ Dlo := ⟨⟨hp.1.1, hl⟩, hp.2⟩
        have hT0 := hmT0 (t := p.re) (by linarith)
        have hL' : L p.re ≤ 1 / δ := by
          change (1 / δ) * mB p.re + mT p.re ≤ _
          rw [hT0, add_zero]
          exact mul_le_of_le_one_right (one_div_nonneg.mpr hδ.1.le) (diskExhaustion_clampRange _).2
        have hgap' : gap p ≤ 4 * G * δ := (hbottom p ⟨hp₀.le, (hl.trans hδ4).le⟩).trans
          ((mul_le_mul_of_nonneg_left hl.le hG).trans_eq (by ring))
        have hbound : q p ≤ lowCost := by
          change (L p.re ^ 2 * mask p.re) * gap p ≤ _
          have hweight := (mul_le_of_le_one_right (sq_nonneg (L p.re)) hβ.2).trans
            (pow_le_pow_left₀ (hL _) hL' 2)
          refine (mul_le_mul hweight hgap' (sq_nonneg _) (by positivity)).trans_eq ?_
          dsimp only [lowCost]
          field_simp
          <;> ring
        exact hbound.trans (by
          have hnon : 0 ≤ high p := by exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
          change _ ≤ Dlo.indicator (fun _ ↦ lowCost) p + high p
          rw [indicator_of_mem hpL]
          exact le_add_of_nonneg_right hnon)
      by_cases ht : R - 1 < p.re
      · have hpH : p ∈ Dhi := ⟨⟨ht, hp.1.2⟩, hp.2⟩
        have hL' : L p.re ≤ 1 := by
          change (1 / δ) * mB p.re + mT p.re ≤ _
          rw [hmB0 (le_of_not_gt hl), mul_zero, zero_add]
          exact (diskExhaustion_clampRange _).2
        have hbound : q p ≤ M ^ 2 := by
          change (L p.re ^ 2 * mask p.re) * gap p ≤ _
          have hh : L p.re ^ 2 * mask p.re ≤ 1 :=
            (mul_le_of_le_one_right (sq_nonneg _) hβ.2).trans (pow_le_one₀ (hL _) hL')
          exact (mul_le_of_le_one_left (sq_nonneg _) hh).trans (pow_le_pow_left₀ dist_nonneg (hgap p hp₀.le) 2)
        exact hbound.trans (by
          have hnon : 0 ≤ low p := by exact indicator_nonneg (fun _ _ ↦ hlowC) _
          change _ ≤ low p + Dhi.indicator (fun _ ↦ M ^ 2) p
          rw [indicator_of_mem hpH]
          exact le_add_of_nonneg_left hnon)
      have hz : L p.re = 0 := by
        change (1 / δ) * mB p.re + mT p.re = _
        rw [hmB0 (le_of_not_gt hl), hmT0 (le_of_not_gt ht), mul_zero, add_zero]
      have hqz : q p = 0 := by simp [q, hz]
      rw [hqz]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ hlowC) _) (indicator_nonneg (fun _ _ ↦ sq_nonneg M) _)
    have hInt (S : Set ℂ) (hS : MeasurableSet S) (hSD : S ⊆ D) (c : ℝ) :
        (∫ p in D, S.indicator (fun _ ↦ c) p ∂volume) = c * volume.real S := by
      rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSD, integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    have hEq : (∫ p in D, low p + high p ∂volume) = lowCost * ((4 * δ - a) * period) +
        M ^ 2 * ((b - (R - 1)) * period) := by
      have he := integral_add hLo hHi
      change (∫ p in D, low p + high p ∂volume) = _ at he
      rw [he, hInt Dlo hLoM hDlo, hInt Dhi hHiM hDhi,
        diskExhaustion_realRectVolume (show a ≤ 4 * δ by dsimp [a]; linarith [hδ.1]),
        diskExhaustion_realRectVolume (show R - 1 ≤ b by dsimp [b]; linarith)]
    refine hLe.trans (hEq.trans_le ?_)
    have hscale : lowCost * (4 * δ) = 16 * G := by
      dsimp [lowCost]
      field_simp [ne_of_gt hδ.1]
      <;> ring
    have hb' : b - (R - 1) = 4 := by dsimp [b]; ring
    rw [hb', ← hscale]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (sub_le_self (4 * δ) (half_pos hδ.1).le) hP.le) hlowC).trans_eq (by ring)
    · ring_nf
      exact le_rfl
  let weight := (ψ * ψ).compContinuous ⟨Complex.re, Complex.continuous_re⟩
  let loss := ((ψ * ψ) * mask * BoundedContinuousFunction.const ℝ (1 / 2 : ℝ)).compContinuous
    ⟨Complex.re, Complex.continuous_re⟩
  have hw (p : ℂ) : weight p = ψ p.re ^ 2 := (pow_two _).symm
  have hl (p : ℂ) : loss p = ψ p.re ^ 2 / 2 * mask p.re := by
    change weight p * mask p.re * (1 / 2) = _
    rw [hw]; ring
  have hD := diskCylinderRect_isOpen a b
  have hcD := diskCylinderRect_isCompact_closure a b
  have hDU : closure D ⊆ {p : ℂ | 0 < p.re} := fun p hp ↦
    (half_pos hδ.1).trans_le (diskExhaustion_boxClosure a b 0 period hp).1.1
  have hAD : A ⊆ D := fun p hp ↦ ⟨⟨(show a ≤ 4 * δ by dsimp [a]; linarith [hδ.1]).trans_lt hp.1.1,
    hp.1.2.trans (by change T < R + 3; linarith)⟩, hp.2⟩
  apply diskExhaustion_energyLe_of_weights hf.hasLocallyFiniteKSEnergy hg hD (subset_closure.trans hDU)
    (diskCylinderRect_isOpen _ _).measurableSet hAD (weight - loss) weight
  · intro p hp
    change 0 ≤ weight p - loss p
    rw [hw, hl]
    have hs := mul_le_of_le_one_left (show 0 ≤ ψ p.re ^ 2 / 2 by positivity) (hm p.re).2
    linarith [sq_nonneg (ψ p.re)]
  · intro p hp
    have hψ1 : ψ p.re = 1 := by
      change lo p.re * hi p.re = 1
      rw [hlo1 (by linarith [hp.1.1, hδ.1]), hhi1 (by linarith [hp.1.2]), one_mul]
    have hm0 : mask p.re = 0 := by
      change max (mB p.re) (mT p.re) = 0
      rw [hmB0 hp.1.1.le, hmT0 (by linarith [hp.1.2]), max_self]
    change weight p - loss p = 1
    rw [hw, hl, hψ1, hm0]
    norm_num
  · intro p hp
    rw [hw]
    exact pow_le_one₀ (hψr _).1 (hψr _).2
  · exact (diskExhaustion_sampledIntegral hf.hasLocallyFiniteKSEnergy diskExhaustion_convexHalf
        hD hcD hDU).1
  · exact (diskExhaustion_sampledIntegral hg diskExhaustion_convexHalf hD hcD hDU).1
  · positivity
  · change (∫ p in D, (weight p - loss p) * ksEnergyDensity 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy p ∂volume) ≤ _
    simp only [hw, hl]
    exact hweighted.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcost (by norm_num)) _)

theorem diskExhaustion_clippedExtension {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z}
    {v : DiskSection 1 I} {V : ℂ → Z} (hv : v.IsLocallyLipschitzExtension V) :
    ∃ W : ℂ → Z, LocallyLipschitz W ∧ EqOn W V {p : ℂ | 0 ≤ p.re} := by
  let clip (p : ℂ) : ℂ := ⟨max p.re 0, p.im⟩
  have hre : LipschitzWith 1 Complex.re := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using diskExhaustion_realDist p q
  have him : LipschitzWith 1 Complex.im := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using diskExhaustion_imDist p q
  have hclip : LipschitzWith _ clip := Complex.equivRealProdCLM.symm.lipschitzWith.comp
    ((hre.max_const 0).prodMk him)
  have hclipMem (p : ℂ) : clip p ∈ {q : ℂ | diskLogRadius 1 ≤ q.re} := by
    change diskLogRadius 1 ≤ max p.re 0
    rw [diskProto_log_one]
    exact le_max_right _ _
  refine ⟨V ∘ clip, ?_, ?_⟩
  · intro p
    obtain ⟨D, hD, lip, hLip⟩ := hv.2.2 (clip p) (hclipMem p)
    refine ⟨_, clip ⁻¹' D, hclip.continuous.continuousAt.preimage_mem_nhds hD,
      hLip.comp hclip.lipschitzOnWith ?_⟩
    intro q hq
    exact ⟨hclipMem q, hq⟩
  · intro p hp
    have heq : clip p = p := Complex.ext (max_eq_left hp) rfl
    exact congrArg V heq

open MeasureTheory in
/-- Harmonic exhaustion with the prototype's boundary values. Uniform convergence
is measured in a closed fundamental rectangle of the logarithmic lift. In the
comparison argument the maximum principle is `TauCeti.SubharmonicOn.le_of_le_frontier`;
it is a proof ingredient rather than a hypothesis on the sections. -/
theorem diskSection_harmonic_exhaustion {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I)
    (k v : DiskSection 1 I) (K V : ℂ → Z)
    (hk : k.IsLocallyLipschitzExtension K) (hv : v.IsLocallyLipschitzExtension V)
    (hvE : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) v.ambient)
    (hvk : EqOn V K {p : ℂ | p.re = diskLogRadius 1})
    (hvRadial : ∀ p q : diskHalfCylinder 1, Real.log 2 ≤ p.val.re → Real.log 2 ≤ q.val.re →
      p.val.im = q.val.im → v.toFun p = v.toFun q)
    (hvCircle : ∃ (P : Z) (γ : ℝ → Z), P ∈ Metric.minSet I ∧
      IsGeodesicSegment γ P (I P) ∧
      ∀ p : diskHalfCylinder 1, Real.log 2 ≤ p.val.re →
        p.val.im ∈ Icc 0 (2 * Real.pi) → v.toFun p = circleReparametrize γ p.val.im)
    (hvBound : ∃ C₀ : ℝ, ∀ r R : ℝ, 0 < r → r < R → R ≤ 1 →
      let E := ksEnergy 𝓘(ℝ, ℂ) hvE (diskAnnulusRect r R)
      ENNReal.ofReal (circleEnergy I * Real.log (R / r)) ≤ E ∧
        E ≤ ENNReal.ofReal (circleEnergy I * Real.log (R / r) + C₀))
    (ur : ℝ → ℂ → Z)
    (hur : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskAnnulusLift r 1) (ur r) ∧
      (∀ p : ℂ, p.re ∈ Icc (diskLogRadius 1) (diskLogRadius r) →
        ur r (p + ⟨0, 2 * Real.pi⟩) = I (ur r p)) ∧
      EqOn (ur r) V (frontier (diskAnnulusLift r 1))) :
    ∃ (u : DiskSection 1 I) (U : ℂ → Z)
      (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U),
      EqOn U u.ambient (diskHalfCylinder 1) ∧
      EqOn U K {p : ℂ | p.re = diskLogRadius 1} ∧
      (∀ ρ : ℝ, 0 < ρ → TendstoUniformlyOn ur U (nhdsWithin 0 (Ioo (0 : ℝ) (1 / 2)))
        {p : ℂ | p.re ∈ Icc (diskLogRadius 1) (diskLogRadius ρ) ∧
          p.im ∈ Icc 0 (2 * Real.pi)}) ∧
      ∃ C : NNReal, ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ksEnergy 𝓘(ℝ, ℂ) (hu.hasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ)) (diskAnnulusRect ρ 1) ≤
          v.energy hvE ρ 1 (diskAnnulusRect_subset_halfCylinder ρ 1)
            (diskAnnulusRect_subset_halfCylinder ρ 1) + (C : ENNReal) := by
  obtain ⟨base, geodesic, hbase, hgeo, hprototype⟩ := hvCircle
  obtain ⟨axis, haxis, hstep, haxisDist⟩ := diskProto_angular hbase
  let reference (p : ℂ) := circleReparametrize axis p.im
  have hshift (p : ℂ) : reference (p + ⟨0, 2 * Real.pi⟩) = I (reference p) := hstep p.im
  have hspeed : 0 ≤ Metric.translationLength I / (2 * Real.pi) := by
    have hh := haxisDist 1 0
    simpa using (hh ▸ dist_nonneg : (0 : ℝ) ≤
      (Metric.translationLength I / (2 * Real.pi)) * |(1 : ℝ) - 0|)
  have href := diskExhaustion_geodesicHarmonic hspeed haxisDist
  have heqAxis (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
      circleReparametrize geodesic θ = circleReparametrize axis θ := by
    let t := θ / (2 * Real.pi)
    have ht : t ∈ Icc 0 1 := ⟨div_nonneg hθ.1 Real.two_pi_pos.le,
      (div_le_one₀ Real.two_pi_pos).mpr hθ.2⟩
    have h := haxis.dist_sq_le (geodesic t) ht
    rw [dist_comm (geodesic t) base, hgeo.dist_source_apply ht, hgeo.dist_apply_target ht] at h
    have hzero : dist (geodesic t) (axis t) ^ 2 ≤ 0 := by
      convert h using 1 <;> ring
    change geodesic t = axis t
    exact dist_eq_zero.mp (le_antisymm (by nlinarith only [hzero]) dist_nonneg)
  have htopV (T : ℝ) (hT : 1 ≤ T) : EqOn V reference {p : ℂ | p.re = T} := by
    intro point hp
    have hperiodic : Function.Periodic
        (fun θ : ℝ ↦ dist (V ⟨T, θ⟩) (reference ⟨T, θ⟩)) (2 * Real.pi) := by
      intro θ
      have heq : (⟨T, θ + 2 * Real.pi⟩ : ℂ) = ⟨T, θ⟩ + ⟨0, 2 * Real.pi⟩ := by
        apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
      have ht : ⟨T, θ⟩ ∈ {p : ℂ | diskLogRadius 1 ≤ p.re} := by
        simpa [diskProto_log_one] using (zero_lt_one.trans_le hT).le
      dsimp only
      rw [heq, hv.2.1 _ ht, hshift, I.isometry.dist_eq]
    obtain ⟨θ, hθ, hd⟩ := hperiodic.exists_mem_Ico₀ Real.two_pi_pos point.im
    let z : ℂ := ⟨T, θ⟩
    have hz : z ∈ diskHalfCylinder 1 := by simpa [diskHalfCylinder, diskProto_log_one, z] using
      (zero_lt_one.trans_le hT)
    have hvz : V z = reference z := by
      rw [hv.1 hz, diskProto_ambient_eq _ hz]
      exact (hprototype ⟨z, hz⟩ (diskExhaustion_logTwo_lt.le.trans hT) ⟨hθ.1, hθ.2.le⟩).trans
        (heqAxis θ ⟨hθ.1, hθ.2.le⟩)
    have hext : (⟨T, point.im⟩ : ℂ) = point := Complex.ext hp.symm rfl
    rw [hext] at hd
    exact dist_eq_zero.mp (hd.trans (dist_eq_zero.mpr hvz))
  let family (T : ℝ) := ur (Real.exp (-T))
  have hfam (T : ℝ) (hT : 1 ≤ T) :
      IsKSHarmonicOn 𝓘(ℝ, ℂ) {p : ℂ | p.re ∈ Ioo 0 T} (family T) ∧
      (∀ p : ℂ, p.re ∈ Icc 0 T → family T (p + ⟨0, 2 * Real.pi⟩) = I (family T p)) ∧
      EqOn (family T) V {p : ℂ | p.re = 0 ∨ p.re = T} := by
    have hr : Real.exp (-T) ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨Real.exp_pos _, ?_⟩
      calc
        Real.exp (-T) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr
          (neg_lt_neg (diskExhaustion_logTwo_lt.trans_le hT))
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hstrip : diskAnnulusLift (Real.exp (-T)) 1 = {p : ℂ | p.re ∈ Ioo 0 T} := by
      ext p
      simp [diskAnnulusLift, diskHalfCylinder, diskExhaustion_logExp, diskProto_log_one]
    simpa only [hstrip, diskExhaustion_logExp, diskProto_log_one,
      diskExhaustion_stripFrontier (zero_lt_one.trans_le hT), family] using hur _ hr
  obtain ⟨U, hUcont, hUeq, hUbottom, hUlimit, M₀, hM₀, hRefBound⟩ := diskExhaustion_limit_from_reference
    (fun T hT ↦ (hfam T hT).1)
    (fun _ _ ↦ diskExhaustion_harmonicRestrict href
      (isOpen_Ioo.preimage Complex.continuous_re) (subset_univ _))
    (fun T hT ↦ (hfam T hT).2.1) hshift
    (fun T hT _ hp ↦ ((hfam T hT).2.2 (Or.inl hp)).trans
      (hvk (by rwa [diskProto_log_one])))
    (fun T hT _ hp ↦ ((hfam T hT).2.2 (Or.inr hp)).trans (htopV T hT hp))
  let limitSection : DiskSection 1 I := ⟨fun p ↦ U p.val,
    fun p ↦ hUeq p.val (le_of_lt (by simpa [diskHalfCylinder, diskProto_log_one] using p.property))⟩
  have hlift : EqOn U limitSection.ambient (diskHalfCylinder 1) :=
    fun _ hp ↦ (diskProto_ambient_eq limitSection hp).symm
  have hconv (ρ : ℝ) (hρ : 0 < ρ) : TendstoUniformlyOn ur U
      (nhdsWithin 0 (Ioo (0 : ℝ) (1 / 2)))
      {p : ℂ | p.re ∈ Icc (diskLogRadius 1) (diskLogRadius ρ) ∧
        p.im ∈ Icc 0 (2 * Real.pi)} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hh := diskExhaustion_tendsto_logRadius.eventually
      (Metric.tendstoUniformlyOn_iff.mp (hUlimit (diskLogRadius ρ)) ε hε)
    filter_upwards [hh, self_mem_nhdsWithin] with radius hrad hrange p hp
    have hradPos : 0 < radius := hrange.1
    have hr : Real.exp (-diskLogRadius radius) = radius := diskExhaustion_expLog _ hradPos
    have h := hrad p (by simpa [diskProto_log_one] using hp.1)
    simpa only [family, hr] using h
  have hH : diskHalfCylinder 1 = {p : ℂ | 0 < p.re} := by rw [diskHalfCylinder, diskProto_log_one]
  have hHopen : IsOpen {p : ℂ | 0 < p.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUharm := diskExhaustion_harmonicLimit hUcont (fun T hT ↦ (hfam T hT).1) hUlimit
  have hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U := hH.symm ▸ hUharm
  obtain ⟨W, hWlip, hWV⟩ := diskExhaustion_clippedExtension hv
  have heqW (p : ℂ) (hp : 0 ≤ p.re) : W (p + ⟨0, 2 * Real.pi⟩) = I (W p) := by
    have hshiftMem : (p + ⟨0, 2 * Real.pi⟩) ∈ {q : ℂ | 0 ≤ q.re} := by
      change 0 ≤ (p + (⟨0, 2 * Real.pi⟩ : ℂ)).re
      simpa only [Complex.add_re, add_zero] using hp
    rw [hWV hshiftMem, hWV (x := p) hp]
    exact hv.2.1 p (by change diskLogRadius 1 ≤ p.re; rwa [diskProto_log_one])
  obtain ⟨M, hM, hgap⟩ := diskExhaustion_gapBound Real.two_pi_pos hUcont hWlip.continuous
    hUeq heqW hM₀ (fun p hp ↦ by
      rw [hWV (x := p) (zero_le_one.trans hp), htopV p.re hp (x := p) rfl]
      exact hRefBound p (zero_le_one.trans hp))
  have hbottom : EqOn U W {p : ℂ | p.re = 0} := by
    intro p hp
    exact (hUbottom hp).trans ((hvk (by simpa only [diskProto_log_one] using hp)).symm.trans
      (hWV (show 0 ≤ p.re from (show p.re = 0 from hp).ge)).symm)
  obtain ⟨G, hG, hnear⟩ := diskExhaustion_gapNearBottom Real.two_pi_pos hM hUharm hWlip hUeq
    heqW hgap hbottom
  let hWE := diskProto_localEnergy hHopen hWlip (f := W) (fun _ _ ↦ rfl)
  have hprotoEnergy {S : Set ℂ} (hS : S ⊆ {p : ℂ | 0 < p.re}) :
      ksEnergy 𝓘(ℝ, ℂ) hWE S = ksEnergy 𝓘(ℝ, ℂ) hvE S :=
    diskExhaustion_energyLocal hWE hvE hHopen (Subset.rfl) (by rw [hH]) hS
      hWlip.continuous.continuousOn
        (fun p hp ↦ (hWV (show 0 ≤ p.re from (show 0 < p.re from hp).le)).trans (hv.1 (by rwa [hH])))
  obtain ⟨C₀, hproto⟩ := hvBound
  have hcirc : 0 ≤ circleEnergy I := (circleEnergy_nonneg_and_zero_iff I hI).1
  let extra := 8 * (16 * G * (2 * Real.pi) + 4 * M ^ 2 * (2 * Real.pi))
  let excess := 5 * circleEnergy I + max 0 C₀
  have hextra : 0 ≤ extra := by dsimp [extra]; positivity
  have hexcess : 0 ≤ excess := add_nonneg (mul_nonneg (by norm_num) hcirc) (le_max_left _ _)
  let C : NNReal := ⟨excess + extra, add_nonneg hexcess hextra⟩
  refine ⟨limitSection, U, hu, hlift, by simpa [diskProto_log_one] using hUbottom, hconv, C, ?_⟩
  intro ρ hρ
  let T := diskLogRadius ρ
  have hT : 0 < T := Real.log_pos ((one_lt_div hρ.1).mpr hρ.2)
  let endTime := max 2 (T + 1) + 3
  let innerRadius := Real.exp (-endTime)
  have hEnd : 0 < endTime := by dsimp [endTime]; linarith [le_max_left (2 : ℝ) (T + 1)]
  have hlog : diskLogRadius innerRadius = endTime := diskExhaustion_logExp _
  have hEndLe : endTime ≤ T + 5 := by
    dsimp [endTime]
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  have hinner : innerRadius < 1 := by simpa [innerRadius] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hEnd)
  have hAnn : diskAnnulusRect innerRadius 1 = diskCylinderRect 0 endTime := by
    rw [diskAnnulusRect, diskProto_log_one, hlog]
  have hbound (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
      ksEnergy 𝓘(ℝ, ℂ) hUharm.hasLocallyFiniteKSEnergy (diskCylinderRect (4 * δ) T) ≤
        ENNReal.ofReal (circleEnergy I * T) + (C : ENNReal) := by
    have hsub : diskCylinderRect (δ / 2) endTime ⊆ diskCylinderRect 0 endTime :=
      fun p hp ↦ ⟨⟨(half_pos hδ.1).trans hp.1.1, hp.1.2⟩, hp.2⟩
    have hcut := diskExhaustion_outerCutoff hG hM hT hδ hUharm hWE hWlip.continuous
      (fun p hp ↦ hUeq p hp.le) (fun p hp ↦ heqW p hp.le) hgap hnear
    change _ ≤ ksEnergy 𝓘(ℝ, ℂ) hWE (diskCylinderRect (δ / 2) endTime) + ENNReal.ofReal extra at hcut
    have hlarge : ksEnergy 𝓘(ℝ, ℂ) hWE (diskCylinderRect (δ / 2) endTime) ≤
        ENNReal.ofReal (circleEnergy I * T + excess) := by
      calc
        _ ≤ ksEnergy 𝓘(ℝ, ℂ) hWE (diskCylinderRect 0 endTime) :=
          lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
        _ = ksEnergy 𝓘(ℝ, ℂ) hvE (diskAnnulusRect innerRadius 1) := by
          rw [hAnn, hprotoEnergy (S := diskCylinderRect 0 endTime) (fun _ hp ↦ hp.1.1)]
        _ ≤ ENNReal.ofReal (circleEnergy I * endTime + C₀) := by
          rw [← hlog]
          exact (hproto innerRadius 1 (Real.exp_pos _) hinner le_rfl).2
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [excess]
          nlinarith only [mul_le_mul_of_nonneg_left hEndLe hcirc, le_max_right 0 C₀]
    refine hcut.trans ((add_le_add_left hlarge _).trans_eq ?_)
    rw [ENNReal.ofReal_add (mul_nonneg hcirc hT.le) hexcess, add_assoc,
      ← ENNReal.ofReal_add hexcess hextra, show excess + extra = (C : ℝ) from rfl,
      ENNReal.ofReal_coe_nnreal]
  let δ (n : ℕ) := (1 / ((n : ℝ) + 1)) / 16
  have hδ (n : ℕ) : δ n ∈ Ioo (0 : ℝ) (1 / 8) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨by dsimp [δ]; positivity, ?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith)
    dsimp [δ]
    linarith
  let sets (n : ℕ) := diskCylinderRect (4 * δ n) T
  have hsets : Monotone sets := by
    intro m n hmn p hp
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hle : δ n ≤ δ m := by
      dsimp [δ]
      exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) (by norm_num)
    exact ⟨⟨(mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
  have hlim : Tendsto (fun n ↦ 4 * δ n) atTop (𝓝 0) := by
    simpa only [δ, zero_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (16 : ℝ)).const_mul (4 : ℝ)
  have hUnion : (⋃ n, sets n) = diskAnnulusRect ρ 1 := by
    rw [diskAnnulusRect, diskProto_log_one]
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨n, hp⟩ ↦ ⟨⟨(mul_pos (by norm_num) (hδ n).1).trans hp.1.1, hp.1.2⟩, hp.2⟩,
      fun hp ↦ by
        have he : ∀ᶠ n in atTop, 4 * δ n < p.re := hlim.eventually_lt_const hp.1.1
        obtain ⟨n, hn⟩ := he.exists
        exact ⟨n, ⟨⟨hn, hp.1.2⟩, hp.2⟩⟩⟩
  have hfull : ksEnergy 𝓘(ℝ, ℂ) hUharm.hasLocallyFiniteKSEnergy (diskAnnulusRect ρ 1) ≤
      ENNReal.ofReal (circleEnergy I * T) + (C : ENNReal) := by
    unfold ksEnergy
    rw [← hUnion, setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le hsets)]
    exact iSup_le fun n ↦ hbound (δ n) (hδ n)
  change ksEnergy 𝓘(ℝ, ℂ) hu.hasLocallyFiniteKSEnergy (diskAnnulusRect ρ 1) ≤ _
  rw [diskExhaustion_energyLocal hu.hasLocallyFiniteKSEnergy hUharm.hasLocallyFiniteKSEnergy
    hHopen (by rw [hH]) Subset.rfl (hH ▸ diskAnnulusRect_subset_halfCylinder ρ 1)
    hUcont.continuousOn (fun _ _ ↦ rfl)]
  exact hfull.trans (add_le_add_left (hproto ρ 1 hρ.1 hρ.2 le_rfl).1 _)