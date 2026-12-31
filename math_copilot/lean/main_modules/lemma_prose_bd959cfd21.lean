-- lemma_prose_bd959cfd21: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_bd959cfd21_c3c60df9) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open Filter
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}

open Set
open scoped BigOperators

theorem poincareChi_inclusion_not_mem (j : Fin B.numComponents) (x : M) :
    C.inclusion x ∉ B.component j := by
  intro hx
  have hboundary : C.inclusion x ∈ C.boundary := by
    rw [B.boundary_eq]
    exact mem_iUnion.2 ⟨j, hx⟩
  exact hboundary (mem_range_self x)

theorem poincareChi_normSq_smooth (P : C.PoincareKahlerInput N) (j : Fin B.numComponents) :
    letI := N.ambientCharts
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (P.sectionNorm j).normSq := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  let H := P.sectionNorm j
  intro y
  obtain ⟨frame, hy⟩ := H.line.covers y
  have hopen := H.line.isOpen_domain frame
  have heq : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ (H.equation frame)
      (H.line.domain frame) := (H.reduced frame).2.1.contMDiffOn hopen
  have heqReal : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (H.equation frame)
      (H.line.domain frame) := by simpa using heq.restrictScalars ℝ
  have hnorm : ContDiff ℝ ∞ Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = (fun z : ℂ ↦ ‖z‖ ^ 2) from
      funext Complex.normSq_eq_norm_sq]
    exact contDiff_norm_sq ℂ
  have hlocal : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞
      (fun z ↦ Complex.normSq (H.equation frame z) * H.weight frame z) (H.line.domain frame) :=
    fun z hz ↦ (hnorm.comp_contMDiffWithinAt (heqReal z hz)).mul (H.weight_smooth frame z hz)
  exact (hlocal.congr (H.normSq_eq frame)).contMDiffAt (hopen.mem_nhds hy)

theorem poincareChi_normSq_eq_zero (P : C.PoincareKahlerInput N) (j : Fin B.numComponents)
    (y : C.analyticSpace) :
    letI := N.ambientCharts
    (P.sectionNorm j).normSq y = 0 ↔ y ∈ B.component j := by
  letI := N.ambientCharts
  let H := P.sectionNorm j
  obtain ⟨frame, hy⟩ := H.line.covers y
  change H.normSq y = 0 ↔ y ∈ B.component j
  rw [H.normSq_eq frame y hy, mul_eq_zero, or_iff_left (H.weight_pos frame y hy).ne',
    Complex.normSq_eq_zero]
  exact (H.reduced frame).2.2.1 y hy

theorem poincareChi_normSq_inclusion_pos (P : C.PoincareKahlerInput N)
    (j : Fin B.numComponents) (x : M) :
    letI := N.ambientCharts
    0 < (P.sectionNorm j).normSq (C.inclusion x) := by
  letI := N.ambientCharts
  let H := P.sectionNorm j
  obtain ⟨frame, hx⟩ := H.line.covers (C.inclusion x)
  have hnonneg : 0 ≤ H.normSq (C.inclusion x) := by
    rw [H.normSq_eq frame _ hx]
    exact mul_nonneg (Complex.normSq_nonneg _) (H.weight_pos frame _ hx).le
  exact lt_of_le_of_ne hnonneg fun heq ↦
    poincareChi_inclusion_not_mem j x ((poincareChi_normSq_eq_zero P j _).mp heq.symm)

theorem poincareChi_height_smooth (P : C.PoincareKahlerInput N) (j : Fin B.numComponents) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (P.T j) := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) C.inclusion :=
    (N.analytic_compatibility C.inclusion).mpr C.interior_holomorphic
  have hcomplex : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) ∞ C.inclusion := hhol.contMDiff
  have hreal : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) ∞ C.inclusion := by
    simpa using hcomplex.restrictScalars ℝ
  have hnorm := (poincareChi_normSq_smooth P j).comp hreal
  intro x
  have hlog : ContDiffAt ℝ ∞ Real.log ((P.sectionNorm j).normSq (C.inclusion x)) :=
    Real.contDiffAt_log.2 (poincareChi_normSq_inclusion_pos P j x).ne'
  exact contMDiffAt_const.sub (hlog.contMDiffAt.comp x (hnorm x))

theorem poincareChi_rescaled_pos (P : C.PoincareKahlerInput N) (j : Fin B.numComponents)
    (n : ℕ+) (x : M) : 0 < P.T j x / (n : ℝ) := by
  exact div_pos (zero_lt_one.trans_le (P.height_ge_one j _ (poincareChi_inclusion_not_mem j x)))
    (by exact_mod_cast n.pos)

theorem poincareCutoff_contMDiff (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) (n : ℕ+) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (P.cutoff η n) := by
  unfold QPCompactification.PoincareKahlerInput.cutoff
  apply contMDiff_finsetProd
  intro j _ x
  have hη := η.smooth.contMDiffOn.contMDiffAt (Ici_mem_nhds (poincareChi_rescaled_pos P j n x))
  exact hη.comp x ((poincareChi_height_smooth P j x).div_const (n : ℝ))

theorem poincareCutoff_hasCompactSupport (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) (n : ℕ+) :
    HasCompactSupport (P.cutoff η n) := by
  letI := N.ambientCharts
  let lower := Real.exp (P.c₀ - (2 / 3 : ℝ) * (n : ℝ))
  let L : Set C.analyticSpace := ⋂ j, (P.sectionNorm j).normSq ⁻¹' Ici lower
  have hclosed : IsClosed L := isClosed_iInter fun j ↦
    isClosed_Ici.preimage (poincareChi_normSq_smooth P j).continuous
  have hrange : L ⊆ range C.inclusion := by
    intro y hy
    by_contra hnot
    have hboundary : y ∈ C.boundary := hnot
    rw [B.boundary_eq] at hboundary
    obtain ⟨j, hj⟩ := mem_iUnion.1 hboundary
    have hlower : lower ≤ (P.sectionNorm j).normSq y := mem_iInter.1 hy j
    rw [(poincareChi_normSq_eq_zero P j y).2 hj] at hlower
    exact (Real.exp_pos _).not_ge hlower
  have hemb : Topology.IsEmbedding C.inclusion := C.interior_embedding
  have hcompact : IsCompact (C.inclusion ⁻¹' L) := by
    apply hemb.isCompact_iff.2
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hrange]
    exact hclosed.isCompact
  apply hcompact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hclosed.preimage hemb.continuous)
  intro x hx
  apply mem_iInter.2
  intro j
  have hdenom : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hheight : P.T j x / (n : ℝ) < 2 / 3 := by
    apply lt_of_not_ge
    intro hj
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (η.eq_zero _ hj))
  have hbound := (div_lt_iff₀ hdenom).mp hheight
  change P.c₀ - Real.log ((P.sectionNorm j).normSq (C.inclusion x)) < _ at hbound
  apply (Real.le_log_iff_exp_le (poincareChi_normSq_inclusion_pos P j x)).mp
  linarith

theorem poincareCutoff_monotone (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) :
    Monotone (P.cutoff η) := by
  intro left right hle x
  change (∏ j, η.eta (P.T j x / (left : ℝ))) ≤ ∏ j, η.eta (P.T j x / (right : ℝ))
  have hcast : (left : ℝ) ≤ (right : ℝ) := by
    exact_mod_cast (show (left : ℕ) ≤ (right : ℕ) from hle)
  apply Finset.prod_le_prod₀
  · intro j _
    exact (η.range_mem (poincareChi_rescaled_pos P j left x).le).1
  · intro j _
    apply η.antitone (poincareChi_rescaled_pos P j right x).le
      (poincareChi_rescaled_pos P j left x).le
    exact div_le_div_of_nonneg_left
      (zero_le_one.trans (P.height_ge_one j _ (poincareChi_inclusion_not_mem j x)))
      (by exact_mod_cast left.pos) hcast

theorem poincareChi_eventually_one_near (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ n : ℕ+ in atTop,
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ EqOn (P.cutoff η n) (fun _ ↦ 1) U := by
  have hcompact : IsCompact (⋃ j, P.T j '' K) := isCompact_iUnion fun j ↦
    hK.image (poincareChi_height_smooth P j).continuous
  obtain ⟨bound, hbound⟩ := hcompact.bddAbove
  obtain ⟨limit, hlimit⟩ := exists_nat_gt (2 * bound)
  let first : ℕ+ := ⟨limit + 1, Nat.succ_pos limit⟩
  filter_upwards [eventually_ge_atTop first] with n hn
  have hlarge : (limit : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show limit ≤ (n : ℕ) from (Nat.le_succ limit).trans hn)
  let U : Set M := ⋂ j, {x | P.T j x < (n : ℝ) / 2}
  refine ⟨U, isOpen_iInter_of_finite (fun j ↦
    isOpen_lt (poincareChi_height_smooth P j).continuous continuous_const), ?_, ?_⟩
  · intro x hx
    apply mem_iInter.2
    intro j
    have hle : P.T j x ≤ bound := hbound (mem_iUnion.2 ⟨j, mem_image_of_mem _ hx⟩)
    change P.T j x < (n : ℝ) / 2
    linarith
  · intro x hx
    unfold QPCompactification.PoincareKahlerInput.cutoff
    refine (Finset.prod_congr rfl fun j _ ↦ η.eq_one _ ⟨
      (poincareChi_rescaled_pos P j n x).le, ?_⟩).trans Finset.prod_const_one
    have hlt : P.T j x < (n : ℝ) / 2 := mem_iInter.1 hx j
    apply (div_le_iff₀ (show 0 < (n : ℝ) by exact_mod_cast n.pos)).2
    linarith

theorem poincareCutoff_tendsto_one (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) (x : M) :
    Tendsto (fun n : ℕ+ => P.cutoff η n x) atTop (nhds 1) := by
  have heq : (fun n : ℕ+ ↦ P.cutoff η n x) =ᶠ[atTop] (fun _ ↦ 1) := by
    filter_upwards [poincareChi_eventually_one_near P η (isCompact_singleton (x := x))] with n hn
    obtain ⟨U, _, hsub, hone⟩ := hn
    exact hone (hsub (mem_singleton x))
  exact (tendsto_congr' heq).2 tendsto_const_nhds

theorem poincareCutoff_differentialSupport_eventually_disjoint (P : C.PoincareKahlerInput N)
    (η : PoincareCutoffProfile) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ n : ℕ+ in atTop,
      Disjoint (poincareDifferentialSupport (E := E) (P.cutoff η n)) K := by
  filter_upwards [poincareChi_eventually_one_near P η hK] with n hn
  obtain ⟨U, hopen, hsub, hone⟩ := hn
  have hsupp : poincareDifferentialSupport (E := E) (P.cutoff η n) ⊆ Uᶜ := by
    apply closure_minimal _ hopen.isClosed_compl
    intro x hx hxU
    have hmem : ∀ᶠ y in nhds x, y ∈ U := hopen.mem_nhds hxU
    have heq : P.cutoff η n =ᶠ[nhds x] (fun _ ↦ 1) :=
      hmem.mono fun _ hy ↦ hone hy
    apply hx
    rw [heq.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  exact disjoint_left.2 fun _ hx hxK ↦ hsupp hx (hsub hxK)