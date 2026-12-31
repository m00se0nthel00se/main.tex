-- lemma_moduli_maximal: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_moduli_maximal_02b7fa5c) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open WeilPetersson TauCeti Manifold
open scoped Manifold ContDiff

section MmaxHelpers
open Set Filter Topology

/-- A crude growth bound for normalized univalent functions, from the square-root trick. -/
theorem mmax_growth {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hi : Set.InjOn F (Metric.ball 0 1)) (h0 : F 0 = 0) (h1 : deriv F 0 = 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1 / 20) : ‖F u‖ ≤ 20 := by
  classical
  set B : Set ℂ := Metric.ball (0 : ℂ) 1 with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  have h0B : (0 : ℂ) ∈ B := Metric.mem_ball_self one_pos
  have hUo : IsOpen (F '' B) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hBo hd hi
  let G : ℂ → ℂ := Function.invFunOn F B
  have hGd : DifferentiableOn ℂ G (F '' B) := DifferentiableOn.invFunOn hd hBo hi
  have hGF : ∀ v ∈ B, G (F v) = v := fun v hv => hi.leftInvOn_invFunOn hv
  have hGm : ∀ x ∈ F '' B, G x ∈ B := fun x hx => Function.invFunOn_mem hx
  have hFG : ∀ x ∈ F '' B, F (G x) = x := fun x hx => Function.invFunOn_eq hx
  have hG0 : G 0 = 0 := by have := hGF 0 h0B; rwa [h0] at this
  have h0U : (0 : ℂ) ∈ F '' B := ⟨0, h0B, h0⟩
  have hGd1 : deriv G 0 = 1 := by
    have a1 : HasDerivAt F 1 0 := by
      rw [← h1]; exact (hd.differentiableAt (hBo.mem_nhds h0B)).hasDerivAt
    have a2 : HasDerivAt G (deriv G 0) (F 0) := by
      rw [h0]; exact (hGd.differentiableAt (hUo.mem_nhds h0U)).hasDerivAt
    have a3 := a2.comp (0 : ℂ) a1
    have a4 : (G ∘ F) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [hBo.mem_nhds h0B] with v hv using hGF v hv
    have a5 := (a3.congr_of_eventuallyEq a4.symm).unique (hasDerivAt_id (0 : ℂ))
    simpa using a5
  have hrad : ∀ s : ℝ, 0 < s → Metric.ball (0 : ℂ) s ⊆ F '' B → s ≤ 1 := by
    intro s hs hsub
    have hm : MapsTo G (Metric.ball 0 s) (Metric.closedBall (G 0) 1) := by
      intro x hx
      rw [hG0]
      exact Metric.ball_subset_closedBall (hGm x (hsub hx))
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (hGd.mono hsub) hm hs
    rw [hGd1, norm_one, le_div_iff₀ hs, one_mul] at this
    exact this
  have hne : ((F '' B)ᶜ).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcon
    have := hrad 2 (by norm_num) (by rw [hcon]; exact subset_univ _)
    norm_num at this
  obtain ⟨a, haU, hadist⟩ := hUo.isClosed_compl.exists_infDist_eq_dist hne (0 : ℂ)
  have hball : Metric.ball (0 : ℂ) ‖a‖ ⊆ F '' B := by
    intro x hx
    by_contra hxU
    have h2 := Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) (show x ∈ (F '' B)ᶜ from hxU)
    rw [hadist, dist_zero_left, dist_zero_left] at h2
    rw [mem_ball_zero_iff] at hx
    linarith
  have ha0 : a ≠ 0 := fun h => haU (h ▸ h0U)
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have ha1 : ‖a‖ ≤ 1 := hrad _ hapos hball
  let H : ℂ → ℂ := fun v => 1 - F v / a
  have hHd : DifferentiableOn ℂ H B := (differentiableOn_const _).sub (hd.div_const a)
  have hH0 : (0 : ℂ) ∉ H '' B := by
    rintro ⟨v, hv, hv0⟩
    apply haU
    refine ⟨v, hv, ?_⟩
    have : F v / a = 1 := by simp only [H] at hv0; linear_combination -hv0
    field_simp at this
    exact this
  have hsc : IsSimplyConnected B :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, h0B⟩
  obtain ⟨φ₀, hφ₀d, hφ₀⟩ := (hsc.hasHolomorphicSquareRoots hBo).exists_differentiableOn_sq_eq hHd hH0
  have hφ₀0 : φ₀ 0 ^ 2 = 1 := by
    have := hφ₀ h0B
    simpa [H, h0] using this
  obtain ⟨φ, hφd, hφs, hφ0⟩ : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ B ∧ (∀ v ∈ B, φ v ^ 2 = H v) ∧
      φ 0 = 1 := by
    have hpm : φ₀ 0 = 1 ∨ φ₀ 0 = -1 := by
      have h' : (φ₀ 0 - 1) * (φ₀ 0 + 1) = 0 := by linear_combination hφ₀0
      rcases mul_eq_zero.mp h' with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hpm with h | h
    · exact ⟨φ₀, hφ₀d, fun v hv => hφ₀ hv, h⟩
    · exact ⟨fun v => -φ₀ v, hφ₀d.neg, fun v hv => by rw [neg_sq]; exact hφ₀ hv, by simp [h]⟩
  -- positivity of the real part on the largest disc
  have hrepos : ∀ x ∈ Metric.ball (0 : ℂ) ‖a‖, 0 < (φ (G x)).re := by
    have hcont : ContinuousOn (fun x => (φ (G x)).re) (Metric.ball (0 : ℂ) ‖a‖) :=
      Complex.continuous_re.comp_continuousOn
        (hφd.continuousOn.comp (hGd.continuousOn.mono hball) (fun x hx => hGm x (hball hx)))
    have hnz : ∀ x ∈ Metric.ball (0 : ℂ) ‖a‖, (φ (G x)).re ≠ 0 := by
      intro x hx hre
      have h3 := hφs _ (hGm x (hball hx))
      simp only [H, hFG x (hball hx)] at h3
      have h4 : (φ (G x) ^ 2).re ≤ 0 := by
        rw [sq, Complex.mul_re, hre]; nlinarith [mul_self_nonneg (φ (G x)).im]
      rw [h3] at h4
      have h5 : ‖x / a‖ < 1 := by
        rw [norm_div, div_lt_one hapos]; exact mem_ball_zero_iff.mp hx
      have h6 := Complex.re_le_norm (x / a)
      simp only [Complex.sub_re, Complex.one_re] at h4
      linarith
    intro x hx
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) ‖a‖) := (convex_ball _ _).isPreconnected
    by_contra hneg
    push Not at hneg
    have hmem : (0 : ℝ) ∈ (fun x => (φ (G x)).re) '' (Metric.ball (0 : ℂ) ‖a‖) := by
      refine hpre.intermediate_value hx (Metric.mem_ball_self hapos) hcont ⟨hneg, ?_⟩
      simp [hG0, hφ0]
    obtain ⟨y, hy, hy0⟩ := hmem
    exact hnz y hy hy0
  have homit : ∀ v ∈ B, 2 / 5 ≤ ‖φ v + 1‖ := by
    intro v hv
    by_contra hlt
    push Not at hlt
    have h3 : ‖1 - φ v ^ 2‖ < 1 := by
      have : (1 : ℂ) - φ v ^ 2 = (φ v + 1) * (2 - (φ v + 1)) := by ring
      rw [this, norm_mul]
      have h4 : ‖(2 : ℂ) - (φ v + 1)‖ ≤ 2 + ‖φ v + 1‖ := by
        refine (norm_sub_le _ _).trans ?_
        norm_num
      nlinarith [norm_nonneg (φ v + 1), norm_nonneg ((2 : ℂ) - (φ v + 1))]
    have h5 : F v = a * (1 - φ v ^ 2) := by
      rw [hφs v hv]; simp only [H]; field_simp; ring
    have h6 : F v ∈ Metric.ball (0 : ℂ) ‖a‖ := by
      rw [mem_ball_zero_iff, h5, norm_mul]
      nlinarith
    have h7 := hrepos _ h6
    rw [hGF v hv] at h7
    have h8 := Complex.re_le_norm (φ v + 1)
    have h9 : ‖φ v + 1‖ ≥ (φ v + 1).re := h8
    simp only [Complex.add_re, Complex.one_re] at h9
    linarith
  have hne1 : ∀ v ∈ B, φ v + 1 ≠ 0 := by
    intro v hv h
    have := homit v hv
    rw [h, norm_zero] at this
    norm_num at this
  let om : ℂ → ℂ := fun v => (φ v + 1)⁻¹
  have homd : DifferentiableOn ℂ om B := (hφd.add_const 1).inv hne1
  have hom0 : om 0 = 1 / 2 := by simp only [om, hφ0]; norm_num
  have homm : MapsTo om (Metric.ball 0 1) (Metric.closedBall (om 0) 4) := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm, hom0]
    have h3 : ‖om v‖ ≤ 5 / 2 := by
      simp only [om, norm_inv]
      rw [inv_le_comm₀ (by linarith [homit v hv]) (by norm_num)]
      have := homit v hv
      norm_num at this ⊢
      linarith
    calc ‖om v - 1 / 2‖ ≤ ‖om v‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 5 / 2 + 1 / 2 := by gcongr; norm_num
      _ ≤ 4 := by norm_num
  have huB : u ∈ B := by rw [hB, mem_ball_zero_iff]; linarith
  have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball homd homm huB
  rw [dist_eq_norm, dist_zero_right, hom0] at h3
  have h4 : 3 / 10 ≤ ‖om u‖ := by
    have h5 : ‖(1 / 2 : ℂ)‖ ≤ ‖om u‖ + ‖om u - 1 / 2‖ := by
      have : (1 / 2 : ℂ) = om u - (om u - 1 / 2) := by ring
      calc ‖(1 / 2 : ℂ)‖ = ‖om u - (om u - 1 / 2)‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h6] at h5
    linarith
  have h5 : ‖φ u + 1‖ ≤ 10 / 3 := by
    have h6 : ‖om u‖ = ‖φ u + 1‖⁻¹ := by simp only [om, norm_inv]
    rw [h6] at h4
    have h7 : 0 < ‖φ u + 1‖ := norm_pos_iff.mpr (hne1 u huB)
    rw [le_inv_comm₀ (by norm_num) h7] at h4
    norm_num at h4
    exact h4
  have h6 : ‖φ u‖ ≤ 13 / 3 := by
    calc ‖φ u‖ = ‖(φ u + 1) - 1‖ := by ring_nf
      _ ≤ ‖φ u + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 13 / 3 := by rw [norm_one]; linarith
  have h7 : F u = a * (1 - φ u ^ 2) := by
    rw [hφs u huB]; simp only [H]; field_simp; ring
  rw [h7, norm_mul]
  have h8 : ‖1 - φ u ^ 2‖ ≤ 20 := by
    calc ‖1 - φ u ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖φ u ^ 2‖ := norm_sub_le _ _
      _ ≤ 1 + (13 / 3) ^ 2 := by rw [norm_one, norm_pow]; gcongr
      _ ≤ 20 := by norm_num
  nlinarith [norm_nonneg (1 - φ u ^ 2)]

theorem mmax_schwarzian_bound {f : ℂ → ℂ} {w : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.ball w R)) (hi : Set.InjOn f (Metric.ball w R)) :
    ‖PaperLib.Complex.schwarzian f w‖ * R ^ 2 ≤ 400000000 := by
  have hwm : w ∈ Metric.ball w R := Metric.mem_ball_self hR
  have hd0 : deriv f w ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hd Metric.isOpen_ball hi hwm
  set d := deriv f w with hddef
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hmaps : ∀ u ∈ Metric.ball (0 : ℂ) 1, w + R * u ∈ Metric.ball w R := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  let F : ℂ → ℂ := fun u => (f (w + R * u) - f w) / (R * d)
  have hF1 : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    refine DifferentiableOn.div_const (DifferentiableOn.sub_const (hd.comp ?_ hmaps) _) _
    fun_prop
  have hF2 : InjOn F (Metric.ball 0 1) := by
    intro u hu v hv huv
    have h1 : f (w + R * u) = f (w + R * v) := by
      have := (div_left_inj₀ (mul_ne_zero hRc hd0)).mp huv
      simpa using this
    have h2 := hi (hmaps u hu) (hmaps v hv) h1
    have h3 : (R : ℂ) * u = R * v := by simpa using h2
    exact mul_left_cancel₀ hRc h3
  have hF3 : F 0 = 0 := by simp [F]
  have hF4 : deriv F 0 = 1 := by
    have h1 : HasDerivAt f d (w + R * (0 : ℂ)) := by
      rw [mul_zero, add_zero]
      exact (hd.differentiableAt (Metric.ball_mem_nhds w hR)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => w + R * u) (R : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)).const_add w
    have h3 := ((h1.comp (0 : ℂ) h2).sub_const (f w)).div_const (R * d)
    have h4 : deriv F 0 = d * R / (R * d) := h3.deriv
    rw [h4]; field_simp
  have hbd : ∀ x ∈ Metric.sphere w (R / 20), ‖f x - f w‖ ≤ 20 * R * ‖d‖ := by
    intro x hx
    let u : ℂ := (x - w) / R
    have hux : w + R * u = x := by simp only [u]; field_simp; ring
    have hun : ‖u‖ = 1 / 20 := by
      rw [Metric.mem_sphere, dist_eq_norm] at hx
      simp only [u, norm_div, hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      field_simp
    have h1 := mmax_growth hF1 hF2 hF3 hF4 hun.le
    have h2 : f x - f w = F u * (R * d) := by
      simp only [F, hux]; field_simp
    rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith [mul_nonneg hR.le (norm_nonneg d)]
  have hcl : Metric.closedBall w (R / 20) ⊆ Metric.ball w R :=
    Metric.closedBall_subset_ball (by linarith)
  have hdc : DiffContOnCl ℂ (fun x => f x - f w) (Metric.ball w (R / 20)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by positivity)]
    exact (hd.mono hcl).sub_const _
  have hit : ∀ n : ℕ, iteratedDeriv (n + 1) (fun x => f x - f w) w = iteratedDeriv (n + 1) f w := by
    intro n
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1
    funext x
    exact deriv_sub_const (f w)
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity) hdc hbd
  have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 (by positivity) hdc hbd
  rw [hit 1] at h2
  rw [hit 2] at h3
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  rw [PaperLib.Complex.schwarzian_eq_div_sub_sq]
  have e2 : ‖iteratedDeriv 2 f w / d‖ * R ≤ 16000 := by
    rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ hdpos]
    have : ((Nat.factorial 2 : ℕ) : ℝ) * (20 * R * ‖d‖) / (R / 20) ^ 2 * R = 16000 * ‖d‖ := by
      simp [Nat.factorial]; field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right h2 hR.le
  have e3 : ‖iteratedDeriv 3 f w / d‖ * R ^ 2 ≤ 960000 := by
    rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ hdpos]
    have : ((Nat.factorial 3 : ℕ) : ℝ) * (20 * R * ‖d‖) / (R / 20) ^ 3 * R ^ 2 = 960000 * ‖d‖ := by
      simp [Nat.factorial]; field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have e4 : ‖iteratedDeriv 3 f w / d - (3 / 2 : ℂ) * (iteratedDeriv 2 f w / d) ^ 2‖ ≤
      ‖iteratedDeriv 3 f w / d‖ + 3 / 2 * ‖iteratedDeriv 2 f w / d‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    norm_num
  have e5 : 0 ≤ ‖iteratedDeriv 2 f w / d‖ * R := by positivity
  nlinarith [mul_le_mul_of_nonneg_right e4 (sq_nonneg R), mul_self_le_mul_self e5 e2]

set_option maxHeartbeats 1600000 in
theorem mmax_key {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0})
    (hi : Set.InjOn f {z : ℂ | z.im < 0}) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε)
    {ζ w : ℂ} (hζ : ζ.im < 0) (hw : w.im < 0) :
    ‖f w - f ζ‖ ≤ 4 * ‖(starRingEnd ℂ ζ - ζ) * deriv f ζ - (f w - f ζ) *
        (1 - (starRingEnd ℂ ζ - ζ) * logDeriv (deriv f) ζ / 2)‖ := by
  classical
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hfa : AnalyticOnNhd ℂ f {z : ℂ | z.im < 0} := hf.analyticOnNhd hLo
  have hd0 : ∀ z : ℂ, z.im < 0 → deriv f z ≠ 0 := fun z hz =>
    TauCeti.deriv_ne_zero_of_injOn hf hLo hi hz
  set A : ℂ → ℂ := logDeriv (deriv f) with hA
  have hAa : ∀ z : ℂ, z.im < 0 → AnalyticAt ℂ A z := fun z hz =>
    ((hfa z hz).deriv.deriv).div (hfa z hz).deriv (hd0 z hz)
  have hAS : ∀ z : ℂ, z.im < 0 →
      deriv A z = PaperLib.Complex.schwarzian f z + A z ^ 2 / 2 := fun z hz => by
    rw [PaperLib.Complex.schwarzian_eq_deriv_logDeriv_deriv_sub (hfa z hz) (hd0 z hz)]; ring
  have hdd : ∀ z : ℂ, z.im < 0 → deriv (deriv f) z = A z * deriv f z := fun z hz => by
    rw [hA, logDeriv_apply, div_mul_cancel₀ _ (hd0 z hz)]
  set c : ℂ := starRingEnd ℂ ζ with hc
  have hcim : c.im = -ζ.im := by simp [hc]
  have hcre : c.re = ζ.re := by simp [hc]
  set δ : ℂ := c - ζ with hδ
  have hδ0 : δ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hδ, hcim] at this
    linarith
  have hδn : ‖δ‖ = 2 * -ζ.im := by
    have : δ = ((2 * -ζ.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hδ, hcre, hcim]; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  set D : ℂ := 1 - δ * A ζ / 2 with hD
  rcases eq_or_ne w ζ with rfl | hne
  · simp only [sub_self, norm_zero]; positivity
  have hwc : w - c ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hcim] at this
    linarith
  set u : ℂ := (w - ζ) / (w - c) with hu
  have hu0 : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hwc
  set ρ : ℝ := ‖u‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.mpr hu0
  have hρ1 : ρ < 1 := by
    rw [hρ, hu, norm_div, div_lt_one (norm_pos_iff.mpr hwc), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim]
    nlinarith
  -- the path in the half-plane
  let e : ℂ → ℂ := fun t => u * (1 - t * u)⁻¹
  let W : ℂ → ℂ := fun t => c - δ / u * e t
  let W' : ℂ → ℂ := fun t => -(δ / u) * e t ^ 2
  let p : ℂ → ℂ := fun t => deriv f (W t) * W' t
  let Q : ℂ → ℂ := fun t => δ * deriv f ζ - (f (W t) - f ζ) * D
  let q : ℂ → ℂ := fun t => (Q t)⁻¹
  let N : ℂ → ℂ := fun t => A (W t) * W' t + 2 * e t + 2 * D * (p t * q t)
  let y : ℂ → ℂ := fun t => -(δ * deriv f ζ) * (p t * q t ^ 2)
  let F : ℂ → ℂ := fun t => -(f (W t) - f ζ) * q t
  have htρ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ρ := fun t ht => by nlinarith [ht.1, ht.2]
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℂ) - (t : ℂ) * u ≠ 0 := by
    intro t ht h
    have h1 : (t : ℂ) * u = 1 := (sub_eq_zero.mp h).symm
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_one] at h2
    have := htρ t ht
    linarith
  have hWq : ∀ t ∈ Icc (0 : ℝ) 1, W t = (ζ - c * (t * u)) / (1 - t * u) := by
    intro t ht
    have h1 := hden t ht
    have h2 : (1 - (t : ℂ) * u) * (1 - (t : ℂ) * u)⁻¹ = 1 := mul_inv_cancel₀ h1
    have h3 : (c - ζ) / u * (u * (1 - (t : ℂ) * u)⁻¹) = (c - ζ) * (1 - (t : ℂ) * u)⁻¹ := by
      field_simp
    rw [eq_div_iff h1]
    simp only [W, e, hδ]
    rw [h3]
    linear_combination (-(c - ζ)) * h2
  have hWim : ∀ t ∈ Icc (0 : ℝ) 1, (W t).im = ζ.im * (1 - (t * ρ) ^ 2) / Complex.normSq (1 - (t : ℂ) * u) := by
    intro t ht
    have h2 : ρ ^ 2 = u.re * u.re + u.im * u.im := by
      rw [hρ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h3 : (t * ρ) ^ 2 = t ^ 2 * (u.re * u.re + u.im * u.im) := by rw [mul_pow, h2]
    rw [hWq t ht]
    simp only [Complex.div_im, h3]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hcre, hcim, Complex.one_re, Complex.one_im]
    ring
  have hnsq : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Complex.normSq (1 - (t : ℂ) * u) := fun t ht =>
    Complex.normSq_pos.mpr (hden t ht)
  have htρ2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - (t * ρ) ^ 2 := fun t ht => by
    have h1 := htρ t ht
    have h2 : 0 ≤ t * ρ := mul_nonneg ht.1 hρ0.le
    nlinarith
  have hWneg : ∀ t ∈ Icc (0 : ℝ) 1, (W t).im < 0 := fun t ht => by
    rw [hWim t ht]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hζ (htρ2 t ht)) (hnsq t ht)
  have he0 : ∀ t ∈ Icc (0 : ℝ) 1, e t ≠ 0 := fun t ht => mul_ne_zero hu0 (inv_ne_zero (hden t ht))
  have hW'ne : ∀ t ∈ Icc (0 : ℝ) 1, W' t ≠ 0 := fun t ht =>
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hδ0 hu0)) (pow_ne_zero _ (he0 t ht))
  have hSW : ∀ t ∈ Icc (0 : ℝ) 1, ‖PaperLib.Complex.schwarzian f (W t) * W' t ^ 2‖ ≤
      ρ ^ 2 / (4 * (1 - t * ρ) ^ 2) := by
    intro t ht
    have h1 : ‖W' t‖ = 2 * ρ * |(W t).im| / (1 - (t * ρ) ^ 2) := by
      rw [hWim t ht, abs_div, abs_mul, abs_of_neg hζ, abs_of_pos (htρ2 t ht), abs_of_pos (hnsq t ht)]
      simp only [W', e, norm_div, norm_mul, norm_neg, norm_pow, norm_inv]
      rw [hδn, Complex.normSq_eq_norm_sq, ← hρ]
      have h4 := (htρ2 t ht).ne'
      rw [eq_div_iff h4]
      have h5 := hρ0.ne'
      field_simp
    have h2 := hS (W t) (hWneg t ht)
    rw [norm_mul, norm_pow, h1, div_pow, mul_pow, sq_abs]
    have h3 := htρ2 t ht
    have h4 := htρ t ht
    have h5 : (1 - t * ρ) ^ 2 ≤ (1 - (t * ρ) ^ 2) ^ 2 := by
      have h6 : 0 ≤ t * ρ := mul_nonneg ht.1 hρ0.le
      have h7 : 1 - t * ρ ≤ 1 - (t * ρ) ^ 2 := by nlinarith
      exact pow_le_pow_left₀ h4.le h7 2
    calc ‖PaperLib.Complex.schwarzian f (W t)‖ * ((2 * ρ) ^ 2 * (W t).im ^ 2 / (1 - (t * ρ) ^ 2) ^ 2)
        = (‖PaperLib.Complex.schwarzian f (W t)‖ * (W t).im ^ 2) * (4 * ρ ^ 2 / (1 - (t * ρ) ^ 2) ^ 2) := by
          ring
      _ ≤ (1 / 16) * (4 * ρ ^ 2 / (1 - (t * ρ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right (h2.trans hε) (by positivity)
      _ = ρ ^ 2 / 4 / (1 - (t * ρ) ^ 2) ^ 2 := by ring
      _ ≤ ρ ^ 2 / 4 / (1 - t * ρ) ^ 2 := by gcongr
      _ = _ := by rw [div_div]
  -- derivatives along the path
  have de : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt e (e t ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℂ => 1 - s * u) (-u) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const u).const_sub 1
    have h2 : HasDerivAt e _ (t : ℂ) := (h1.fun_inv (hden t ht)).const_mul u
    refine h2.congr_deriv ?_
    simp only [e]
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  have dW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt W (W' t) t := by
    intro t ht
    have h2 : HasDerivAt W _ (t : ℂ) := ((de t ht).const_mul (δ / u)).const_sub c
    refine h2.congr_deriv ?_
    simp only [W']; ring
  have dW' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt W' (2 * e t * W' t) t := by
    intro t ht
    have h2 : HasDerivAt W' _ (t : ℂ) := ((de t ht).fun_pow 2).const_mul (-(δ / u))
    refine h2.congr_deriv ?_
    simp only [W']; push_cast; ring
  have dfW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => f (W s)) (p t) t :=
    fun t ht => HasDerivAt.comp (h₂ := f) (h := W) (t : ℂ)
      ((hfa _ (hWneg t ht)).differentiableAt.hasDerivAt) (dW t ht)
  have dp : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p ((A (W t) * W' t + 2 * e t) * p t) t := fun t ht => by
    have h1 := HasDerivAt.comp (h₂ := deriv f) (h := W) (t : ℂ)
      ((hfa _ (hWneg t ht)).deriv.differentiableAt.hasDerivAt) (dW t ht)
    rw [hdd _ (hWneg t ht)] at h1
    have h2 : HasDerivAt p _ (t : ℂ) := h1.fun_mul (dW' t ht)
    refine h2.congr_deriv ?_
    simp only [p, Function.comp]; ring
  have dAW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => A (W s))
      ((PaperLib.Complex.schwarzian f (W t) + A (W t) ^ 2 / 2) * W' t) t := fun t ht => by
    have h1 := HasDerivAt.comp (h₂ := A) (h := W) (t : ℂ)
      ((hAa _ (hWneg t ht)).differentiableAt.hasDerivAt) (dW t ht)
    rw [hAS _ (hWneg t ht)] at h1
    exact h1
  have dQ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (-(p t * D)) t := fun t ht =>
    (((dfW t ht).sub_const (f ζ)).mul_const D).const_sub (δ * deriv f ζ)
  have dq : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≠ 0 → HasDerivAt q (D * p t * q t ^ 2) t := fun t ht hq => by
    have h2 : HasDerivAt q _ (t : ℂ) := (dQ t ht).fun_inv hq
    refine h2.congr_deriv ?_
    simp only [q]; ring
  have dN : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≠ 0 → HasDerivAt N
      (PaperLib.Complex.schwarzian f (W t) * W' t ^ 2 + N t ^ 2 / 2) t := by
    intro t ht hq
    have h2 : HasDerivAt N _ (t : ℂ) := (((dAW t ht).fun_mul (dW' t ht)).fun_add
      ((de t ht).const_mul 2)).fun_add (((dp t ht).fun_mul (dq t ht hq)).const_mul (2 * D))
    refine h2.congr_deriv ?_
    simp only [N]; ring
  have dy : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≠ 0 → HasDerivAt y (N t * y t) t := by
    intro t ht hq
    have h2 : HasDerivAt y _ (t : ℂ) := ((dp t ht).fun_mul ((dq t ht hq).fun_pow 2)).const_mul
      (-(δ * deriv f ζ))
    refine h2.congr_deriv ?_
    simp only [N, y]; push_cast; ring
  have dF : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≠ 0 → HasDerivAt F (y t) t := by
    intro t ht hq
    have h2 : HasDerivAt F _ (t : ℂ) := (((dfW t ht).sub_const (f ζ)).fun_neg).fun_mul (dq t ht hq)
    refine h2.congr_deriv ?_
    have h3 : Q t * q t = 1 := mul_inv_cancel₀ hq
    have h4 : δ * deriv f ζ = Q t + (f (W t) - f ζ) * D := by simp only [Q]; ring
    simp only [y]
    rw [h4]
    linear_combination (p t * q t) * h3
  -- values at the start
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e00 : e 0 = u := by simp [e]
  have W00 : W 0 = ζ := by simp only [W, e00, div_mul_cancel₀ _ hu0, hδ]; ring
  have Q00 : Q 0 = δ * deriv f ζ := by simp only [Q, W00, sub_self, zero_mul, sub_zero]
  have hdζ : deriv f ζ ≠ 0 := hd0 ζ hζ
  have Q0ne : Q 0 ≠ 0 := by rw [Q00]; exact mul_ne_zero hδ0 hdζ
  have W'00 : W' 0 = -(δ * u) := by simp only [W', e00]; field_simp
  have pq00 : p 0 * q 0 = -u := by
    simp only [p, q, W00, W'00, Q00]; field_simp
  have N00 : N 0 = 0 := by
    simp only [N, pq00, W00, W'00, e00, hD]; ring
  have y00 : y 0 = u := by
    have h1 : p 0 * q 0 ^ 2 = -u * (δ * deriv f ζ)⁻¹ := by
      rw [sq, ← mul_assoc, pq00]; simp only [q, Q00]
    simp only [y, h1]; field_simp
  have F00 : F 0 = 0 := by simp only [F, W00, sub_self, neg_zero, zero_mul]
  -- the Riccati bound
  have bN : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) b, Q t ≠ 0) →
      ∀ t ∈ Icc (0 : ℝ) b, ‖N t‖ ≤ ρ / (2 * (1 - t * ρ)) := by
    intro b hb hQb
    have hsub : ∀ t ∈ Icc (0 : ℝ) b, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hb.2⟩
    have dB : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt (fun s : ℝ => ρ / (2 * (1 - s * ρ)))
        (ρ ^ 2 / (2 * (1 - t * ρ) ^ 2)) t := by
      intro t ht
      have h0 := (htρ t (hsub t ht)).ne'
      have h1 : HasDerivAt (fun s : ℝ => 2 * (1 - s * ρ)) (2 * -ρ) t := by
        simpa using (((hasDerivAt_id t).mul_const ρ).const_sub 1).const_mul 2
      refine ((hasDerivAt_const t ρ).fun_div h1 (by positivity)).congr_deriv ?_
      field_simp
      ring
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun t : ℝ => N t)
      (f' := fun t : ℝ => PaperLib.Complex.schwarzian f (W t) * W' t ^ 2 + N t ^ 2 / 2)
      (B' := fun t => ρ ^ 2 / (2 * (1 - t * ρ) ^ 2)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun t ht => (dN t (hsub t ht) (hQb t ht)).comp_ofReal.continuousAt.continuousWithinAt
    · exact fun t ht => (dN t (hsub t (Ico_subset_Icc_self ht))
        (hQb t (Ico_subset_Icc_self ht))).comp_ofReal.hasDerivWithinAt
    · simp only [Complex.ofReal_zero, N00, norm_zero, zero_mul, sub_zero, mul_one]; positivity
    · exact fun t ht => (dB t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dB t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht heq
      have ht' := hsub t (Ico_subset_Icc_self ht)
      have h0 := htρ t ht'
      refine (norm_add_le _ _).trans_lt ?_
      have h1 := hSW t ht'
      have h2 : ‖N t ^ 2 / 2‖ = ρ ^ 2 / (8 * (1 - t * ρ) ^ 2) := by
        rw [norm_div, norm_pow, heq, div_pow, Complex.norm_ofNat]; field_simp; ring
      rw [h2]
      refine (add_le_add_left h1 _).trans_lt ?_
      have h3 : 0 < ρ ^ 2 / (1 - t * ρ) ^ 2 := by positivity
      have h4 : ρ ^ 2 / (4 * (1 - t * ρ) ^ 2) = (1 / 4) * (ρ ^ 2 / (1 - t * ρ) ^ 2) := by
        field_simp
      have h5 : ρ ^ 2 / (8 * (1 - t * ρ) ^ 2) = (1 / 8) * (ρ ^ 2 / (1 - t * ρ) ^ 2) := by
        field_simp
      have h6 : ρ ^ 2 / (2 * (1 - t * ρ) ^ 2) = (1 / 2) * (ρ ^ 2 / (1 - t * ρ) ^ 2) := by
        field_simp
      rw [h4, h5, h6]
      linarith
  have dP : ∀ (a : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (1 - s * ρ) ^ a)
      (-ρ * a * (1 - t * ρ) ^ (a - 1)) t := by
    intro a t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 - s * ρ) (-ρ) t := by
      simpa using ((hasDerivAt_id t).mul_const ρ).const_sub 1
    exact h1.rpow_const (Or.inl (htρ t ht).ne')
  have by' : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) b, Q t ≠ 0) →
      ∀ t ∈ Icc (0 : ℝ) b, ‖y t‖ ≤ ρ * (1 - t * ρ) ^ (-(3 / 4) : ℝ) := by
    intro b hb hQb
    have hsub : ∀ t ∈ Icc (0 : ℝ) b, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hb.2⟩
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun t : ℝ => y t)
      (f' := fun t : ℝ => N t * y t)
      (B' := fun t => ρ * (-ρ * (-(3 / 4)) * (1 - t * ρ) ^ (-(3 / 4) - 1 : ℝ))) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun t ht => (dy t (hsub t ht) (hQb t ht)).comp_ofReal.continuousAt.continuousWithinAt
    · exact fun t ht => (dy t (hsub t (Ico_subset_Icc_self ht))
        (hQb t (Ico_subset_Icc_self ht))).comp_ofReal.hasDerivWithinAt
    · simp [y00, hρ]
    · exact fun t ht => ((dP _ t (hsub t ht)).const_mul ρ).continuousAt.continuousWithinAt
    · exact fun t ht => ((dP _ t (hsub t (Ico_subset_Icc_self ht))).const_mul ρ).hasDerivWithinAt
    · intro t ht heq
      have ht' := hsub t (Ico_subset_Icc_self ht)
      have h0 := htρ t ht'
      have h1 := bN b hb hQb t (Ico_subset_Icc_self ht)
      rw [norm_mul, heq, Real.rpow_sub_one h0.ne']
      have h2 : 0 < (1 - t * ρ) ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos h0 _
      calc ‖N t‖ * (ρ * (1 - t * ρ) ^ (-(3 / 4) : ℝ))
          ≤ ρ / (2 * (1 - t * ρ)) * (ρ * (1 - t * ρ) ^ (-(3 / 4) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2) * (ρ ^ 2 * (1 - t * ρ) ^ (-(3 / 4) : ℝ) / (1 - t * ρ)) := by
            field_simp
        _ < (3 / 4) * (ρ ^ 2 * (1 - t * ρ) ^ (-(3 / 4) : ℝ) / (1 - t * ρ)) := by
            have : 0 < ρ ^ 2 * (1 - t * ρ) ^ (-(3 / 4) : ℝ) / (1 - t * ρ) := by positivity
            linarith
        _ = _ := by ring
  -- no zero of the denominator
  have hQne : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let Z : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun t : ℝ => Q t) ⁻¹' {0}
    have hQc : ContinuousOn (fun t : ℝ => Q t) (Icc (0 : ℝ) 1) := fun t ht =>
      (dQ t ht).comp_ofReal.continuousAt.continuousWithinAt
    have hZc : IsClosed Z := hQc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hZn : Z.Nonempty := by obtain ⟨t, ht, h⟩ := hcon; exact ⟨t, ht, h⟩
    have hZb : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
    let b := sInf Z
    have hbZ : b ∈ Z := hZc.csInf_mem hZn hZb
    have hb1 : b ∈ Icc (0 : ℝ) 1 := hbZ.1
    have hQb0 : Q b = 0 := hbZ.2
    have hbpos : 0 < b := by
      rcases hb1.1.eq_or_lt with h | h
      · exfalso; rw [← h] at hQb0; exact Q0ne (by simpa using hQb0)
      · exact h
    have hlt : ∀ t ∈ Ico (0 : ℝ) b, Q t ≠ 0 := by
      intro t ht h
      have : b ≤ t := csInf_le hZb ⟨⟨ht.1, ht.2.le.trans hb1.2⟩, h⟩
      exact absurd ht.2 (not_lt.mpr this)
    have hineq : ∀ t ∈ Ico (0 : ℝ) b,
        ‖δ * deriv f ζ * p t‖ ≤ ρ * (1 - t * ρ) ^ (-(3 / 4) : ℝ) * ‖Q t‖ ^ 2 := by
      intro t ht
      have h1 := by' t ⟨ht.1, ht.2.le.trans hb1.2⟩
        (fun s hs => hlt s ⟨hs.1, hs.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩
      have h2 : 0 < ‖Q t‖ := norm_pos_iff.mpr (hlt t ht)
      have h3 : ‖y t‖ = ‖δ * deriv f ζ * p t‖ / ‖Q t‖ ^ 2 := by
        simp only [y, q, norm_mul, norm_neg, norm_pow, norm_inv]; ring
      rwa [h3, div_le_iff₀ (by positivity)] at h1
    have hclos : b ∈ closure (Ico (0 : ℝ) b) := by
      rw [closure_Ico hbpos.ne]; exact ⟨hbpos.le, le_rfl⟩
    have hfin := ContinuousWithinAt.closure_le hclos
      (f := fun t : ℝ => ‖δ * deriv f ζ * p t‖)
      (g := fun t : ℝ => ρ * (1 - t * ρ) ^ (-(3 / 4) : ℝ) * ‖Q t‖ ^ 2)
      ((((dp b hb1).const_mul (δ * deriv f ζ)).comp_ofReal.continuousAt.norm).continuousWithinAt)
      ((((dP _ b hb1).const_mul ρ).continuousAt.mul
        ((dQ b hb1).comp_ofReal.continuousAt.norm.pow 2)).continuousWithinAt) hineq
    simp only [hQb0, norm_zero] at hfin
    have h4 : 0 < ‖δ * deriv f ζ * p b‖ := norm_pos_iff.mpr
      (mul_ne_zero (mul_ne_zero hδ0 hdζ) (mul_ne_zero (hd0 _ (hWneg b hb1)) (hW'ne b hb1)))
    rw [zero_pow two_ne_zero, mul_zero] at hfin
    linarith
  -- final integration
  have hF := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t : ℝ => F t)
      (f' := fun t : ℝ => y t) (a := 0) (b := 1)
      (B := fun t => 4 - 4 * (1 - t * ρ) ^ (1 / 4 : ℝ))
      (B' := fun t => ρ * (1 - t * ρ) ^ (-(3 / 4) : ℝ))
      (fun t ht => (dF t ht (hQne t ht)).comp_ofReal.continuousAt.continuousWithinAt)
      (fun t ht => (dF t (Ico_subset_Icc_self ht)
        (hQne t (Ico_subset_Icc_self ht))).comp_ofReal.hasDerivWithinAt)
      (by simp [F00])
      (fun t ht => (((dP _ t ht).const_mul 4).const_sub 4).continuousAt.continuousWithinAt)
      (fun t ht => by
        refine ((((dP (1 / 4) t (Ico_subset_Icc_self ht)).const_mul 4).const_sub 4).congr_deriv ?_).hasDerivWithinAt
        have : (1 / 4 - 1 : ℝ) = -(3 / 4) := by norm_num
        rw [this]; ring)
      (fun t ht => by' 1 ⟨zero_le_one, le_rfl⟩ hQne t (Ico_subset_Icc_self ht))
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hW1 : W (1 : ℝ) = w := by
    rw [hWq 1 h11]
    have h1 := hden 1 h11
    rw [div_eq_iff h1]
    have h2 : u * (w - c) = w - ζ := div_mul_cancel₀ _ hwc
    push_cast
    linear_combination h2
  have hF4 : ‖F (1 : ℝ)‖ ≤ 4 := by
    refine hF.trans ?_
    have : 0 ≤ (1 - 1 * ρ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (htρ 1 h11).le _
    linarith
  have hQ1 : Q (1 : ℝ) = δ * deriv f ζ - (f w - f ζ) * D := by simp only [Q, hW1]
  rw [← hQ1]
  have hQ1ne := hQne 1 h11
  have h5 : f w - f ζ = -(F (1 : ℝ) * Q (1 : ℝ)) := by
    simp only [F, q, hW1]
    field_simp
  rw [h5, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_right hF4 (norm_nonneg _)

/-- The denominator of the Ahlfors–Weill extension. -/
def mmaxDen (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 - (z - starRingEnd ℂ z) * logDeriv (deriv f) (starRingEnd ℂ z) / 2

/-- The Ahlfors–Weill extension of a univalent function on the lower half-plane. -/
def mmaxExt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (starRingEnd ℂ z) + (z - starRingEnd ℂ z) * deriv f (starRingEnd ℂ z) / mmaxDen f z

section

theorem mmax_key_closed {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0}) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε)
    {ζ w : ℂ} (hζ : ζ.im < 0) (hw : w.im ≤ 0) :
    ‖f w - f ζ‖ ≤ 4 * ‖(starRingEnd ℂ ζ - ζ) * deriv f ζ - (f w - f ζ) *
        (1 - (starRingEnd ℂ ζ - ζ) * logDeriv (deriv f) ζ / 2)‖ := by
  have hcl : w ∈ closure {z : ℂ | z.im < 0} := by
    rw [Complex.closure_setOf_im_lt]; exact hw
  have hc := f.continuous
  refine ContinuousWithinAt.closure_le hcl (f := fun x => ‖f x - f ζ‖) (g := fun x =>
    4 * ‖(starRingEnd ℂ ζ - ζ) * deriv f ζ - (f x - f ζ) *
        (1 - (starRingEnd ℂ ζ - ζ) * logDeriv (deriv f) ζ / 2)‖) ?_ ?_
    (fun x hx => mmax_key hf f.injective.injOn hε hS hζ hx)
  · exact ((hc.sub continuous_const).norm).continuousAt.continuousWithinAt
  · exact (continuous_const.mul ((continuous_const.sub
      ((hc.sub continuous_const).mul continuous_const)).norm)).continuousAt.continuousWithinAt

theorem mmaxDen_ne {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0}) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε)
    {z : ℂ} (hz : 0 < z.im) : mmaxDen f z ≠ 0 := by
  intro h0
  have hζ : (starRingEnd ℂ z).im < 0 := by simpa using hz
  set M : ℝ := 4 * ‖(z - starRingEnd ℂ z) * deriv f (starRingEnd ℂ z)‖ with hM
  have hb : ∀ w : ℂ, w.im < 0 → f w ∈ Metric.closedBall (f (starRingEnd ℂ z)) M := by
    intro w hw
    have h1 := mmax_key hf f.injective.injOn hε hS hζ hw
    rw [Complex.conj_conj] at h1
    unfold mmaxDen at h0
    rw [h0, mul_zero, sub_zero] at h1
    rwa [Metric.mem_closedBall, dist_eq_norm]
  have hcomp : IsCompact (f.symm '' Metric.closedBall (f (starRingEnd ℂ z)) M) :=
    (isCompact_closedBall _ _).image f.symm.continuous
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  have h2 : ∀ w : ℂ, w.im < 0 → ‖w‖ ≤ R := fun w hw =>
    hR w ⟨f w, hb w hw, f.symm_apply_apply w⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (h2 (-Complex.I) (by simp))
  have h3 := h2 (-((R + 1 : ℝ) : ℂ) * Complex.I) (by simp; linarith)
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h3
  linarith

theorem mmaxExt_ne {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0}) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε)
    {z w : ℂ} (hz : 0 < z.im) (hw : w.im ≤ 0) : f w ≠ mmaxExt f z := by
  intro h0
  have hζ : (starRingEnd ℂ z).im < 0 := by simpa using hz
  have hD := mmaxDen_ne hf hε hS hz
  have h1 := mmax_key_closed hf hε hS hζ hw
  rw [Complex.conj_conj] at h1
  have h2 : f w - f (starRingEnd ℂ z) =
      (z - starRingEnd ℂ z) * deriv f (starRingEnd ℂ z) / mmaxDen f z := by
    rw [h0, mmaxExt]; ring
  have h3 : (z - starRingEnd ℂ z) * deriv f (starRingEnd ℂ z) - (f w - f (starRingEnd ℂ z)) *
        (1 - (z - starRingEnd ℂ z) * logDeriv (deriv f) (starRingEnd ℂ z) / 2) = 0 := by
    change _ - _ * mmaxDen f z = 0
    rw [h2, div_mul_cancel₀ _ hD, sub_self]
  rw [h3, norm_zero, mul_zero] at h1
  have h4 : (z - starRingEnd ℂ z) * deriv f (starRingEnd ℂ z) = 0 := by
    have h5 : f w - f (starRingEnd ℂ z) = 0 := norm_le_zero_iff.mp h1
    rw [h5, zero_mul, sub_zero] at h3
    exact h3
  rcases mul_eq_zero.mp h4 with h | h
  · have := congrArg Complex.im h
    simp at this
    linarith
  · exact TauCeti.deriv_ne_zero_of_injOn hf (isOpen_lt Complex.continuous_im continuous_const)
      f.injective.injOn hζ h

theorem mmaxExt_mem {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0}) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε)
    {z : ℂ} (hz : 0 < z.im) : mmaxExt f z ∈ f '' {w : ℂ | 0 < w.im} := by
  refine ⟨f.symm (mmaxExt f z), ?_, f.apply_symm_apply _⟩
  by_contra h
  exact mmaxExt_ne hf hε hS hz (not_lt.mp h) (f.apply_symm_apply _)

/-- The real differential of the Ahlfors–Weill extension. -/
theorem mmaxExt_hasFDerivAt {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0}) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε)
    {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (𝕜 := ℝ) (mmaxExt f)
      ((deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2) • (ContinuousLinearMap.id ℝ ℂ) +
        (deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * ((z - starRingEnd ℂ z) ^ 2 / 2 *
          PaperLib.Complex.schwarzian f (starRingEnd ℂ z))) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hζ : (starRingEnd ℂ z) ∈ {z : ℂ | z.im < 0} := by simpa using hz
  have hD := mmaxDen_ne hf hε hS hz
  have hfa : AnalyticAt ℂ f (starRingEnd ℂ z) := hf.analyticOnNhd hLo _ hζ
  have hd0 : deriv f (starRingEnd ℂ z) ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf hLo f.injective.injOn hζ
  have hAa : AnalyticAt ℂ (logDeriv (deriv f)) (starRingEnd ℂ z) :=
    (hfa.deriv.deriv).div hfa.deriv hd0
  have hAS : deriv (logDeriv (deriv f)) (starRingEnd ℂ z) =
      PaperLib.Complex.schwarzian f (starRingEnd ℂ z) +
        logDeriv (deriv f) (starRingEnd ℂ z) ^ 2 / 2 := by
    rw [PaperLib.Complex.schwarzian_eq_deriv_logDeriv_deriv_sub hfa hd0]; ring
  have hdd : deriv (deriv f) (starRingEnd ℂ z) =
      logDeriv (deriv f) (starRingEnd ℂ z) * deriv f (starRingEnd ℂ z) := by
    rw [logDeriv_apply, div_mul_cancel₀ _ hd0]
  have hconj : HasFDerivAt (𝕜 := ℝ) (fun x : ℂ => starRingEnd ℂ x) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have hcomp : ∀ {G : ℂ → ℂ} {G' : ℂ}, HasDerivAt G G' (starRingEnd ℂ z) →
      HasFDerivAt (𝕜 := ℝ) (fun x : ℂ => G (starRingEnd ℂ x))
        (G' • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    intro G G' hG
    have h1 := (hG.hasFDerivAt.restrictScalars ℝ).comp z hconj
    refine h1.congr_fderiv ?_
    ext v <;> simp [mul_comm]
  have h1 := hcomp hfa.differentiableAt.hasDerivAt
  have h2 := hcomp hfa.deriv.differentiableAt.hasDerivAt
  have h3 := hcomp hAa.differentiableAt.hasDerivAt
  rw [hdd] at h2
  rw [hAS] at h3
  have h4 : HasFDerivAt (𝕜 := ℝ) (fun x : ℂ => x - starRingEnd ℂ x)
    (ContinuousLinearMap.id ℝ ℂ - (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := (hasFDerivAt_id z).sub hconj
  have h5 : HasFDerivAt (𝕜 := ℝ) (mmaxDen f) _ z := ((h4.mul h3).mul_const (2 : ℂ)⁻¹).const_sub 1
  have h5' := ((hasDerivAt_inv hD).hasFDerivAt.restrictScalars ℝ).comp z h5
  have h6 : HasFDerivAt (𝕜 := ℝ) (mmaxExt f) _ z := h1.add ((h4.mul h2).mul h5')
  refine h6.congr_fderiv ?_
  have hDe : mmaxDen f z = 1 - (z - starRingEnd ℂ z) * logDeriv (deriv f) (starRingEnd ℂ z) / 2 := rfl
  have key : ∀ v : ℂ, deriv f (starRingEnd ℂ z) * starRingEnd ℂ v +
      ((z - starRingEnd ℂ z) * deriv f (starRingEnd ℂ z) *
        (-(mmaxDen f z ^ 2)⁻¹ * -(((z - starRingEnd ℂ z) *
          ((PaperLib.Complex.schwarzian f (starRingEnd ℂ z) +
            logDeriv (deriv f) (starRingEnd ℂ z) ^ 2 / 2) * starRingEnd ℂ v) +
          logDeriv (deriv f) (starRingEnd ℂ z) * (v - starRingEnd ℂ v)) * 2⁻¹)) +
        (mmaxDen f z)⁻¹ * ((z - starRingEnd ℂ z) * (logDeriv (deriv f) (starRingEnd ℂ z) *
          deriv f (starRingEnd ℂ z) * starRingEnd ℂ v) +
          deriv f (starRingEnd ℂ z) * (v - starRingEnd ℂ v))) =
      deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * v +
        deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * ((z - starRingEnd ℂ z) ^ 2 / 2 *
          PaperLib.Complex.schwarzian f (starRingEnd ℂ z)) * starRingEnd ℂ v := by
    intro v
    field_simp
    rw [hDe]
    ring
  refine ContinuousLinearMap.ext fun v => ?_
  rw [show (((deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2) • (ContinuousLinearMap.id ℝ ℂ) +
        (deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * ((z - starRingEnd ℂ z) ^ 2 / 2 *
          PaperLib.Complex.schwarzian f (starRingEnd ℂ z))) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ) v =
      deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * v +
        deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * ((z - starRingEnd ℂ z) ^ 2 / 2 *
          PaperLib.Complex.schwarzian f (starRingEnd ℂ z)) * starRingEnd ℂ v from rfl, ← key v]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Function.comp]
  ring
end

theorem mmax_alg1 {X m : ℂ} (hm : m ≠ 0) : X = X * (1 / m ^ 2) * m ^ 2 := by field_simp

theorem mmax_alg2 {Y f1 f2 m n c γ : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hf : f1 ≠ 0)
    (h : Y * (1 / m ^ 2) = (f2 * m ^ 2 + f1 * (((2 : ℕ) : ℂ) * m ^ (2 - 1) * c)) * (n ^ 2)⁻¹ +
      f1 * m ^ 2 * (-(((2 : ℕ) : ℂ) * n ^ (2 - 1) * (γ * f1)) / (n ^ 2) ^ 2)) :
    Y / (f1 * m ^ 2 * (n ^ 2)⁻¹) = m ^ 2 * (f2 / f1 + 2 * c / m - 2 * γ * f1 / n) := by
  rw [mmax_alg1 (X := Y) hm, h]
  push_cast
  field_simp
  ring

theorem mmax_alg3 {z ζ c A γ f1 n m k : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (hmk : m - k = c * (z - ζ)) :
    1 - (z - ζ) / (m * k) * (k ^ 2 * (A + 2 * c / k - 2 * γ * f1 / n)) / 2 =
      k / m * (n * (1 - (z - ζ) * A / 2) + γ * (z - ζ) * f1) / n := by
  field_simp
  linear_combination (2 * n) * hmk

theorem mmax_alg4 {x f1 k m n P DD : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hP : P ≠ 0)
    (hD : DD ≠ 0) :
    x / (m * k) * (f1 * k ^ 2 * (n ^ 2)⁻¹) / (k / m * (DD * P) / n) = x * f1 / DD / (n * P) := by
  field_simp

theorem mmax_alg5 {α β γ η u v : ℂ} (hdet' : α * η - β * γ = 1) (hu : γ * u + η ≠ 0)
    (hv : γ * v + η ≠ 0) :
    (α * u + β) / (γ * u + η) + (v - u) / ((γ * u + η) * (γ * v + η)) =
      (α * v + β) / (γ * v + η) := by
  rw [div_add_div _ _ hu (mul_ne_zero hu hv), div_eq_div_iff (mul_ne_zero hu (mul_ne_zero hu hv)) hv]
  linear_combination (-(v - u) * (γ * u + η) * (γ * v + η)) * hdet'

set_option maxHeartbeats 1600000 in
/-- The Ahlfors–Weill extension intertwines the Moebius actions. -/
theorem mmaxExt_equivariant {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0})
    (hi : InjOn f {z : ℂ | z.im < 0}) {a b c d : ℝ} (hdet : a * d - b * c = 1)
    {α β γ η : ℂ} (hdet' : α * η - β * γ = 1)
    (hrel : ∀ ζ : ℂ, ζ.im < 0 → γ * f ζ + η ≠ 0 ∧
      f ((a * ζ + b) / (c * ζ + d)) = (α * f ζ + β) / (γ * f ζ + η))
    {z : ℂ} (hz : 0 < z.im) (hD : mmaxDen f z ≠ 0) (hE : γ * mmaxExt f z + η ≠ 0) :
    mmaxExt f ((a * z + b) / (c * z + d)) = (α * mmaxExt f z + β) / (γ * mmaxExt f z + η) := by
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hfa : AnalyticOnNhd ℂ f {z : ℂ | z.im < 0} := hf.analyticOnNhd hLo
  have hd0 : ∀ z : ℂ, z.im < 0 → deriv f z ≠ 0 := fun z hz =>
    TauCeti.deriv_ne_zero_of_injOn hf hLo hi hz
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have hcd : ∀ w : ℂ, w.im ≠ 0 → (c : ℂ) * w + d ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.im h
    simp at h1
    rcases h1 with h1 | h1
    · have h2 := congrArg Complex.re h
      simp [h1] at h2
      rw [h1, h2] at hdet
      norm_num at hdet
    · exact hw h1
  have hSim : ∀ w : ℂ, w.im ≠ 0 → (((a : ℂ) * w + b) / (c * w + d)).im =
      w.im / Complex.normSq (c * w + d) := by
    intro w hw
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination w.im * hdet
  have hSneg : ∀ w : ℂ, w.im < 0 → (((a : ℂ) * w + b) / (c * w + d)).im < 0 := by
    intro w hw
    rw [hSim w hw.ne]
    exact div_neg_of_neg_of_pos hw (Complex.normSq_pos.mpr (hcd w hw.ne))
  have dS : ∀ w : ℂ, w.im < 0 → HasDerivAt (fun w : ℂ => ((a : ℂ) * w + b) / (c * w + d))
      (1 / (c * w + d) ^ 2) w := by
    intro w hw
    have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id w).const_mul (a : ℂ)).add_const (b : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) c w := by
      simpa using ((hasDerivAt_id w).const_mul (c : ℂ)).add_const (d : ℂ)
    have h3 := h1.fun_div h2 (hcd w hw.ne)
    have h4 : (a : ℂ) * (c * w + d) - (a * w + b) * c = 1 := by linear_combination hdetC
    rw [h4] at h3
    exact h3
  -- first derivative relation
  have r1 : ∀ w : ℂ, w.im < 0 → deriv f (((a : ℂ) * w + b) / (c * w + d)) =
      deriv f w * (c * w + d) ^ 2 * ((γ * f w + η) ^ 2)⁻¹ := by
    intro w hw
    have h1 := HasDerivAt.comp (h₂ := f) (h := fun w : ℂ => ((a : ℂ) * w + b) / (c * w + d)) w
      ((hfa _ (hSneg w hw)).differentiableAt.hasDerivAt) (dS w hw)
    have h2 := (hfa w hw).differentiableAt.hasDerivAt
    have h3 := ((h2.const_mul α).add_const β).fun_div ((h2.const_mul γ).add_const η) (hrel w hw).1
    have h4 : (f ∘ fun w : ℂ => ((a : ℂ) * w + b) / (c * w + d)) =ᶠ[𝓝 w]
        fun w => (α * f w + β) / (γ * f w + η) := by
      have h10 : {z : ℂ | z.im < 0} ∈ 𝓝 w := hLo.mem_nhds (show w ∈ {z : ℂ | z.im < 0} from hw)
      apply Filter.eventuallyEq_of_mem h10
      intro x hx
      change f (((a : ℂ) * x + b) / (c * x + d)) = (α * f x + β) / (γ * f x + η)
      exact (hrel x hx).2
    have h5 := h1.unique (h3.congr_of_eventuallyEq h4)
    have h6 := hcd w hw.ne
    have hnum : α * deriv f w * (γ * f w + η) - (α * f w + β) * (γ * deriv f w) = deriv f w := by
      linear_combination (deriv f w) * hdet'
    rw [hnum] at h5
    rw [mmax_alg1 (X := deriv f (((a : ℂ) * w + b) / (c * w + d))) h6, h5]
    ring
  have r2 : ∀ w : ℂ, w.im < 0 → logDeriv (deriv f) (((a : ℂ) * w + b) / (c * w + d)) =
      (c * w + d) ^ 2 * (logDeriv (deriv f) w + 2 * c / (c * w + d) -
        2 * γ * deriv f w / (γ * f w + η)) := by
    intro w hw
    have h1 := HasDerivAt.comp (h₂ := deriv f) (h := fun w : ℂ => ((a : ℂ) * w + b) / (c * w + d)) w
      ((hfa _ (hSneg w hw)).deriv.differentiableAt.hasDerivAt) (dS w hw)
    have h2 := (hfa w hw).differentiableAt.hasDerivAt
    have h2' := (hfa w hw).deriv.differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) c w := by
      simpa using ((hasDerivAt_id w).const_mul (c : ℂ)).add_const (d : ℂ)
    have h7 := (hrel w hw).1
    have h3 := (h2'.fun_mul (hl.fun_pow 2)).fun_mul
      ((((h2.const_mul γ).add_const η).fun_pow 2).fun_inv (pow_ne_zero 2 h7))
    have h4 : (deriv f ∘ fun w : ℂ => ((a : ℂ) * w + b) / (c * w + d)) =ᶠ[𝓝 w]
        fun w => deriv f w * (c * w + d) ^ 2 * ((γ * f w + η) ^ 2)⁻¹ := by
      have h10 : {z : ℂ | z.im < 0} ∈ 𝓝 w := hLo.mem_nhds (show w ∈ {z : ℂ | z.im < 0} from hw)
      apply Filter.eventuallyEq_of_mem h10
      intro x hx
      change deriv f (((a : ℂ) * x + b) / (c * x + d)) =
        deriv f x * (c * x + d) ^ 2 * ((γ * f x + η) ^ 2)⁻¹
      exact r1 x hx
    have h5 := h1.unique (h3.congr_of_eventuallyEq h4)
    have h6 := hcd w hw.ne
    have h9 := hd0 w hw
    rw [logDeriv_apply, logDeriv_apply, r1 w hw]
    exact mmax_alg2 h6 h7 h9 h5
  -- now the algebra
  have hζ : (starRingEnd ℂ z).im < 0 := by simpa using hz
  have hconj : starRingEnd ℂ (((a : ℂ) * z + b) / (c * z + d)) =
      ((a : ℂ) * starRingEnd ℂ z + b) / (c * starRingEnd ℂ z + d) := by
    simp [map_div₀]
  have h1 := (hrel _ hζ).1
  have h2 := (hrel _ hζ).2
  have h3 := r1 _ hζ
  have h4 := r2 _ hζ
  have h5 := hcd z hz.ne'
  have h6 := hcd _ hζ.ne
  set ζ := starRingEnd ℂ z with hζd
  have e1 : ((a : ℂ) * z + b) / (c * z + d) - (a * ζ + b) / (c * ζ + d) =
      (z - ζ) / ((c * z + d) * (c * ζ + d)) := by
    rw [div_sub_div _ _ h5 h6]
    congr 1
    linear_combination (z - ζ) * hdetC
  have e2 : mmaxExt f z - f ζ = (z - ζ) * deriv f ζ / mmaxDen f z := by
    simp only [mmaxExt, ← hζd]; ring
  have e3 : mmaxDen f (((a : ℂ) * z + b) / (c * z + d)) =
      (c * ζ + d) / (c * z + d) * (mmaxDen f z * (γ * mmaxExt f z + η)) / (γ * f ζ + η) := by
    have e4 : mmaxDen f z * (γ * mmaxExt f z + η) =
        (γ * f ζ + η) * mmaxDen f z + γ * (z - ζ) * deriv f ζ := by
      have : mmaxExt f z = f ζ + (z - ζ) * deriv f ζ / mmaxDen f z := by rw [← e2]; ring
      rw [this]; field_simp; ring
    rw [e4]
    have e5 : mmaxDen f z = 1 - (z - ζ) * logDeriv (deriv f) ζ / 2 := rfl
    have e6 : mmaxDen f (((a : ℂ) * z + b) / (c * z + d)) =
        1 - (((a : ℂ) * z + b) / (c * z + d) - (a * ζ + b) / (c * ζ + d)) *
          logDeriv (deriv f) ((a * ζ + b) / (c * ζ + d)) / 2 := by
      simp only [mmaxDen, hconj]
    rw [e6, e1, h4, e5]
    exact mmax_alg3 h5 h1 h6 (by ring)
  have e7 : mmaxExt f (((a : ℂ) * z + b) / (c * z + d)) =
      f ((a * ζ + b) / (c * ζ + d)) + (((a : ℂ) * z + b) / (c * z + d) - (a * ζ + b) / (c * ζ + d)) *
        deriv f ((a * ζ + b) / (c * ζ + d)) / mmaxDen f (((a : ℂ) * z + b) / (c * z + d)) := by
    simp only [mmaxExt, hconj]
  rw [e7, e3, e1, h2, h3]
  have e8 : (z - ζ) / ((↑c * z + ↑d) * (↑c * ζ + ↑d)) * (deriv f ζ * (↑c * ζ + ↑d) ^ 2 *
      ((γ * f ζ + η) ^ 2)⁻¹) / ((↑c * ζ + ↑d) / (↑c * z + ↑d) * (mmaxDen f z *
      (γ * mmaxExt f z + η)) / (γ * f ζ + η)) =
      (mmaxExt f z - f ζ) / ((γ * f ζ + η) * (γ * mmaxExt f z + η)) := by
    rw [e2]
    exact mmax_alg4 h5 h1 h6 hE hD
  rw [e8]
  exact mmax_alg5 hdet' h1 hE

section
open UpperHalfPlane WeilPetersson
open scoped MatrixGroups

theorem mmax_psl_matrix (σ : PSL(2, ℝ)) : ∃ a b c d : ℝ, a * d - b * c = 1 ∧
    ∀ z : ℍ, ((σ • z : ℍ) : ℂ) = (a * z + b) / (c * z + d) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective σ
  refine ⟨M 0 0, M 0 1, M 1 0, M 1 1, ?_, fun z => ?_⟩
  · have := M.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  · have h1 : (QuotientGroup.mk M : PSL(2, ℝ)) • z = M • z := rfl
    rw [h1, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp

/-- A real-linear map `v ↦ a v + b conj v` with `|b| < |a|` is invertible. -/
theorem mmax_linear_equiv {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) =
      a • (ContinuousLinearMap.id ℝ ℂ) + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  set M : ℂ →L[ℝ] ℂ := a • (ContinuousLinearMap.id ℝ ℂ) + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hM
  have hMv : ∀ v : ℂ, M v = a * v + b * starRingEnd ℂ v := fun v => rfl
  have hinj : Function.Injective (M : ℂ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h1 : a * v + b * starRingEnd ℂ v = 0 := hv
    have h2 : ‖a‖ * ‖v‖ = ‖b‖ * ‖v‖ := by
      have h3 : a * v = -(b * starRingEnd ℂ v) := eq_neg_of_add_eq_zero_left h1
      have h4 := congrArg norm h3
      rwa [norm_neg, norm_mul, norm_mul, RCLike.norm_conj] at h4
    by_contra hv0
    have h5 : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    nlinarith
  refine ⟨(LinearEquiv.ofInjectiveEndo (M : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv, ?_⟩
  ext v <;> rfl

theorem mmaxExt_contDiffOn {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0})
    (hD : ∀ z : ℂ, 0 < z.im → mmaxDen f z ≠ 0) :
    ContDiffOn ℝ 1 (mmaxExt f) {z : ℂ | 0 < z.im} := by
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hfa : AnalyticOnNhd ℂ f {z : ℂ | z.im < 0} := hf.analyticOnNhd hLo
  have hd0 : ∀ z : ℂ, z.im < 0 → deriv f z ≠ 0 := fun z hz =>
    TauCeti.deriv_ne_zero_of_injOn hf hLo f.injective.injOn hz
  have hconj : ContDiff ℝ 1 (fun z : ℂ => starRingEnd ℂ z) := Complex.conjCLE.contDiff
  have hcomp : ∀ {G : ℂ → ℂ}, AnalyticOnNhd ℂ G {z : ℂ | z.im < 0} →
      ContDiffOn ℝ 1 (fun z : ℂ => G (starRingEnd ℂ z)) {z : ℂ | 0 < z.im} := by
    intro G hG
    have h1 : ContDiffOn ℝ 1 G {z : ℂ | z.im < 0} :=
      ((hG.contDiffOn hLo.uniqueDiffOn).restrict_scalars ℝ)
    exact h1.comp hconj.contDiffOn (fun z hz => by
      have : 0 < z.im := hz
      simpa using this)
  have hA : AnalyticOnNhd ℂ (logDeriv (deriv f)) {z : ℂ | z.im < 0} := fun z hz =>
    ((hfa z hz).deriv.deriv).div (hfa z hz).deriv (hd0 z hz)
  have h1 := hcomp hfa
  have h2 := hcomp hfa.deriv
  have h3 := hcomp hA
  have h4 : ContDiffOn ℝ 1 (fun z : ℂ => z - starRingEnd ℂ z) {z : ℂ | 0 < z.im} :=
    (contDiff_id.sub hconj).contDiffOn
  have h5 : ContDiffOn ℝ 1 (mmaxDen f) {z : ℂ | 0 < z.im} :=
    contDiffOn_const.sub ((h4.mul h3).div_const 2)
  have h6 := h1.add ((h4.mul h2).mul (h5.inv (fun z hz => hD z hz)))
  exact h6.congr (fun z _ => by simp only [mmaxExt, div_eq_mul_inv]; rfl)

/-- The Ahlfors–Weill theorem in the form needed here: a small Bers Schwarzian gives an
equivariant quasiconformal map with small dilatation. -/
theorem mmax_teichmullerEDist_le {g : ℕ} (S T : MarkedClosedSurface g) {q : ℂ → ℂ}
    (hq : IsTeichmullerBersSchwarzian S T q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16)
    (hb : ∀ w : ℂ, w.im < 0 → ‖q w‖ * w.im ^ 2 ≤ ε) :
    teichmullerEDist (mkTeichmuller S) (mkTeichmuller T) ≤ ENNReal.ofReal (4 * ε) := by
  classical
  obtain ⟨f, h, -, hfd, hhd, hhi, him, hA, hSq⟩ := hq
  have hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0} := hfd
  have hS : ∀ w : ℂ, w.im < 0 → ‖PaperLib.Complex.schwarzian f w‖ * w.im ^ 2 ≤ ε := fun w hw => by
    rw [← hSq w hw]; exact hb w hw
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hD : ∀ z : ℂ, 0 < z.im → mmaxDen f z ≠ 0 := fun z hz => mmaxDen_ne hf hε hS hz
  have hEm : ∀ z ∈ U, mmaxExt f z ∈ h '' U := fun z hz => by
    rw [him]; exact mmaxExt_mem hf hε hS hz
  have hVo : IsOpen (h '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo hhd hhi
  let k : ℂ → ℂ := Function.invFunOn h U
  have hkd : DifferentiableOn ℂ k (h '' U) := DifferentiableOn.invFunOn hhd hUo hhi
  have hkm : ∀ x ∈ h '' U, k x ∈ U := fun x hx => Function.invFunOn_mem hx
  have hhk : ∀ x ∈ h '' U, h (k x) = x := fun x hx => Function.invFunOn_eq hx
  have hkh : ∀ v ∈ U, k (h v) = v := fun v hv => hhi.leftInvOn_invFunOn hv
  let G : ℂ → ℂ := fun z => k (mmaxExt f z)
  have hGm : ∀ z ∈ U, G z ∈ U := fun z hz => hkm _ (hEm z hz)
  have hhG : ∀ z ∈ U, h (G z) = mmaxExt f z := fun z hz => hhk _ (hEm z hz)
  -- smoothness
  have hGc : ContDiffOn ℝ 1 G U := by
    have h1 : ContDiffOn ℝ 1 k (h '' U) :=
      ((hkd.analyticOnNhd hVo).contDiffOn hVo.uniqueDiffOn).restrict_scalars ℝ
    exact h1.comp (mmaxExt_contDiffOn hf hD) hEm
  -- the differential
  have hκ : ∀ z ∈ U, deriv k (mmaxExt f z) ≠ 0 := by
    intro z hz h0
    have h1 := (hkd.differentiableAt (hVo.mem_nhds (hEm z hz))).hasDerivAt
    have h2 := (hhd.differentiableAt (hUo.mem_nhds (hGm z hz))).hasDerivAt
    have h3 := HasDerivAt.comp (h₂ := h) (h := k) (mmaxExt f z) h2 h1
    have h4 : (h ∘ k) =ᶠ[𝓝 (mmaxExt f z)] id :=
      Filter.eventuallyEq_of_mem (hVo.mem_nhds (hEm z hz)) (fun x hx => hhk x hx)
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id _)
    rw [h0, mul_zero] at h5
    exact zero_ne_one h5
  let α : ℂ → ℂ := fun z => deriv k (mmaxExt f z) *
    (deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2)
  let β : ℂ → ℂ := fun z => deriv k (mmaxExt f z) *
    (deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * ((z - starRingEnd ℂ z) ^ 2 / 2 *
      PaperLib.Complex.schwarzian f (starRingEnd ℂ z)))
  have hGd : ∀ z ∈ U, HasFDerivAt (𝕜 := ℝ) G (α z • (ContinuousLinearMap.id ℝ ℂ) +
      β z • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    intro z hz
    have h1 := (hkd.differentiableAt (hVo.mem_nhds (hEm z hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 := HasFDerivAt.comp (g := k) (f := mmaxExt f) z h1 (mmaxExt_hasFDerivAt hf hε hS hz)
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change (deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * v +
        deriv f (starRingEnd ℂ z) / mmaxDen f z ^ 2 * ((z - starRingEnd ℂ z) ^ 2 / 2 *
          PaperLib.Complex.schwarzian f (starRingEnd ℂ z)) * starRingEnd ℂ v) *
          deriv k (mmaxExt f z) = α z * v + β z * starRingEnd ℂ v
    simp only [α, β]; ring
  have hα : ∀ z ∈ U, 0 < ‖α z‖ := fun z hz => norm_pos_iff.mpr (mul_ne_zero (hκ z hz)
    (div_ne_zero (TauCeti.deriv_ne_zero_of_injOn hf
      (isOpen_lt Complex.continuous_im continuous_const) f.injective.injOn
      (show starRingEnd ℂ z ∈ {z : ℂ | z.im < 0} by
        have : 0 < z.im := hz
        simpa using this)) (pow_ne_zero 2 (hD z hz))))
  have hβ : ∀ z ∈ U, ‖β z‖ ≤ 2 * ε * ‖α z‖ := by
    intro z hz
    have hz' : 0 < z.im := hz
    have h1 := hS (starRingEnd ℂ z) (by simpa using hz')
    have h2 : β z = α z * ((z - starRingEnd ℂ z) ^ 2 / 2 *
      PaperLib.Complex.schwarzian f (starRingEnd ℂ z)) := by simp only [α, β]; ring
    have h3 : ‖(z - starRingEnd ℂ z) ^ 2 / 2 * PaperLib.Complex.schwarzian f (starRingEnd ℂ z)‖ =
        2 * (‖PaperLib.Complex.schwarzian f (starRingEnd ℂ z)‖ * (starRingEnd ℂ z).im ^ 2) := by
      have h4 : z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
        rw [Complex.sub_conj]
      rw [h4, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, mul_one, sq_abs, Complex.conj_im, Complex.norm_ofNat]
      ring
    rw [h2, norm_mul, h3]
    nlinarith [norm_nonneg (α z)]
  have hαβ : ∀ z ∈ U, ‖β z‖ < ‖α z‖ := fun z hz => by
    have h1 := hα z hz
    have h2 := hβ z hz
    nlinarith
  -- the map on the half-plane
  let Φ : ℍ → ℍ := fun z => ⟨G z, hGm z z.im_pos⟩
  have hΦ : ∀ z : ℍ, ((Φ z : ℍ) : ℂ) = G z := fun z => rfl
  have hΦc : Continuous Φ := by
    refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_
    exact hGc.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  have hloc : IsLocalHomeomorph Φ := by
    have h1 : IsLocalHomeomorph (UpperHalfPlane.coe : ℍ → ℂ) :=
      UpperHalfPlane.isOpenEmbedding_coe.isLocalHomeomorph
    refine IsLocalHomeomorph.of_comp (g := (UpperHalfPlane.coe : ℍ → ℂ)) ?_ h1 hΦc
    have h2 : IsLocalHomeomorphOn G U := by
      refine IsLocalHomeomorphOn.mk G U (fun z hz => ?_)
      obtain ⟨L, hL⟩ := mmax_linear_equiv (hαβ z hz)
      have h3 : HasStrictFDerivAt G (L : ℂ →L[ℝ] ℂ) z := by
        rw [hL]
        exact (hGc.contDiffAt (hUo.mem_nhds hz)).hasStrictFDerivAt' (hGd z hz) one_ne_zero
      exact ⟨h3.toOpenPartialHomeomorph G, h3.mem_toOpenPartialHomeomorph_source, fun _ _ => rfl⟩
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact h2.comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp h1) (fun z _ => z.im_pos)
  -- equivariance
  have heq : ∀ (x : TauCeti.SurfaceGroup.Orientable g 0) (z : ℍ),
      Φ ((S.marking x : PSL(2, ℝ)) • z) = (T.marking x : PSL(2, ℝ)) • Φ z := by
    intro x z
    obtain ⟨A, hA1, hA2⟩ := hA x
    obtain ⟨a, b, c, d, hdet, hσ⟩ := mmax_psl_matrix (S.marking x : PSL(2, ℝ))
    have hdet' : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
      have := A.det_coe
      rwa [Matrix.det_fin_two] at this
    have hrel : ∀ ζ : ℂ, ζ.im < 0 → A.val 1 0 * f ζ + A.val 1 1 ≠ 0 ∧
        f ((a * ζ + b) / (c * ζ + d)) = (A.val 0 0 * f ζ + A.val 0 1) / (A.val 1 0 * f ζ + A.val 1 1) := by
      intro ζ hζ
      let w : ℍ := ⟨starRingEnd ℂ ζ, by simpa using hζ⟩
      have h1 := hA1 w
      have h2 : star (w : ℂ) = ζ := by
        change starRingEnd ℂ (starRingEnd ℂ ζ) = ζ
        exact Complex.conj_conj ζ
      have h3 : star (((S.marking x : PSL(2, ℝ)) • w : ℍ) : ℂ) = (a * ζ + b) / (c * ζ + d) := by
        rw [hσ w]
        change starRingEnd ℂ ((a * starRingEnd ℂ ζ + b) / (c * starRingEnd ℂ ζ + d)) = _
        simp [map_div₀]
      rw [h2, h3] at h1
      exact h1
    have h1 := hhG z z.im_pos
    have h2 := hA2 (Φ z)
    rw [hΦ z, h1] at h2
    have h3 := mmaxExt_equivariant hf f.injective.injOn hdet hdet' hrel z.im_pos
      (hD z z.im_pos) h2.1
    apply UpperHalfPlane.ext
    have h4 : mmaxExt f (((S.marking x : PSL(2, ℝ)) • z : ℍ) : ℂ) =
        h (((T.marking x : PSL(2, ℝ)) • Φ z : ℍ) : ℂ) := by
      rw [hσ z, h3, h2.2]
    change k (mmaxExt f (((S.marking x : PSL(2, ℝ)) • z : ℍ) : ℂ)) = _
    rw [h4, hkh _ (UpperHalfPlane.im_pos _)]
  -- properness
  have hprop : ∀ K : Set ℍ, IsCompact K → IsCompact (Φ ⁻¹' K) := by
    intro K hK
    haveI := S.isClosed.discrete
    haveI := T.isClosed.discrete
    obtain ⟨K₀, hK₀, hcov⟩ := (TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact
      (G := S.group) (X := ℍ)).mp S.isClosed.compactQuotient
    have hfin : {t : T.group | ((t • ·) '' K ∩ Φ '' K₀).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK (hK₀.image hΦc)
    have hun : IsCompact (⋃ t ∈ {t : T.group | ((t • ·) '' K ∩ Φ '' K₀).Nonempty},
        (fun z : ℍ => (((S.marking (T.marking.symm t))⁻¹ : S.group) : PSL(2, ℝ)) • z) '' K₀) :=
      hfin.isCompact_biUnion (fun t _ => hK₀.image (continuous_const_smul _))
    refine hun.of_isClosed_subset (hK.isClosed.preimage hΦc) ?_
    intro z hz
    obtain ⟨s, hs⟩ := hcov z
    let x := S.marking.symm s
    have hx : S.marking x = s := S.marking.apply_symm_apply s
    refine mem_iUnion₂.mpr ⟨T.marking x, ?_, s • z, hs, ?_⟩
    · refine ⟨Φ (s • z), ⟨Φ z, hz, ?_⟩, s • z, hs, rfl⟩
      have := heq x z
      rw [hx] at this
      exact this.symm
    · rw [T.marking.symm_apply_apply, hx]
      change ((s⁻¹ : S.group)) • (s • z) = z
      exact inv_smul_smul s z
  have hhomeo : IsHomeomorph Φ :=
    TauCeti.UpperHalfPlane.isHomeomorph_of_isLocalHomeomorph_of_isCompact_preimage hloc hprop
  let Ψ : ℍ ≃ₜ ℍ := hhomeo.homeomorph
  have hΨ : ∀ z : ℍ, ((Ψ z : ℍ) : ℂ) = G z := fun z => rfl
  -- quasiconformality
  have hW1 : ∀ z ∈ U, Complex.planarWirtingerDeriv G z = α z := by
    intro z hz
    rw [Complex.planarWirtingerDeriv_eq_fderiv, (hGd z hz).fderiv]
    change (2 : ℂ)⁻¹ * ((α z * 1 + β z * starRingEnd ℂ 1) - Complex.I *
      (α z * Complex.I + β z * starRingEnd ℂ Complex.I)) = α z
    rw [map_one, Complex.conj_I]
    linear_combination (-(α z) / 2 + β z / 2) * Complex.I_mul_I
  have hW2 : ∀ z ∈ U, Complex.planarWirtingerDerivBar G z = β z := by
    intro z hz
    rw [Complex.planarWirtingerDerivBar_eq_fderiv, (hGd z hz).fderiv]
    change (2 : ℂ)⁻¹ * ((α z * 1 + β z * starRingEnd ℂ 1) + Complex.I *
      (α z * Complex.I + β z * starRingEnd ℂ Complex.I)) = β z
    rw [map_one, Complex.conj_I]
    linear_combination ((α z) / 2 - β z / 2) * Complex.I_mul_I
  have hqc : Complex.IsQuasiconformalHomeomorphOn (1 + 8 * ε) G {z : ℂ | 0 < z.im}
      {z : ℂ | 0 < z.im} := by
    refine ⟨by linarith, ?_, Complex.isACLOn_of_contDiffOn hGc, ?_, ?_, ?_, ?_⟩
    · have hinv : ∀ w : U, (((Ψ.symm ⟨w.1, w.2⟩ : ℍ) : ℂ)) ∈ U := fun w => UpperHalfPlane.im_pos _
      refine ⟨⟨⟨fun z => ⟨G z.1, hGm z.1 z.2⟩, fun w => ⟨_, hinv w⟩, ?_, ?_⟩, ?_, ?_⟩, fun z => rfl⟩
      · intro z
        apply Subtype.ext
        change ((Ψ.symm (Ψ ⟨z.1, z.2⟩) : ℍ) : ℂ) = z.1
        rw [Ψ.symm_apply_apply]
      · intro w
        apply Subtype.ext
        change ((Ψ (Ψ.symm ⟨w.1, w.2⟩) : ℍ) : ℂ) = w.1
        rw [Ψ.apply_symm_apply]
      · exact (hGc.continuousOn.domRestrict).subtype_mk _
      · refine Continuous.subtype_mk ?_ _
        refine UpperHalfPlane.continuous_coe.comp (Ψ.symm.continuous.comp ?_)
        exact UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr continuous_subtype_val
    · refine ContinuousOn.locallyIntegrableOn ?_ hUo.measurableSet
      exact ((hGc.continuousOn_fderiv_of_isOpen hUo le_rfl).norm).pow 2
    · exact MeasureTheory.ae_restrict_of_forall_mem hUo.measurableSet
        (fun z hz => (hGd z hz).differentiableAt)
    · refine MeasureTheory.ae_restrict_of_forall_mem hUo.measurableSet (fun z hz => ?_)
      rw [Complex.complexJacobian_apply, hW1 z hz, hW2 z hz]
      have h1 := hαβ z hz
      have h2 := norm_nonneg (β z)
      nlinarith
    · refine MeasureTheory.ae_restrict_of_forall_mem hUo.measurableSet (fun z hz => ?_)
      rw [hW1 z hz, hW2 z hz, Complex.beltramiEccentricity_def]
      refine (hβ z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have hle : teichmullerEDist (mkTeichmuller S) (mkTeichmuller T) ≤
      ENNReal.ofReal (Real.log (1 + 8 * ε) / 2) := by
    unfold teichmullerEDist
    refine sInf_le ?_
    exact ⟨S, T, 1 + 8 * ε, Ψ, G, rfl, rfl, hqc, fun z => (hΨ z).symm, heq, rfl⟩
  refine hle.trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 8 * ε by linarith)
  linarith

end

section
open UpperHalfPlane WeilPetersson
open scoped MatrixGroups

theorem mmax_moebius_sub {α β γ η x y : ℂ} (hdet : α * η - β * γ = 1) (hx : γ * x + η ≠ 0)
    (hy : γ * y + η ≠ 0) : (α * x + β) / (γ * x + η) - (α * y + β) / (γ * y + η) =
      (x - y) / ((γ * x + η) * (γ * y + η)) := by
  rw [div_sub_div _ _ hx hy]
  congr 1
  linear_combination (x - y) * hdet

/-- Boundary matching of the two conformal parametrizations with equal markings. -/
theorem mmax_boundary_tendsto {g : ℕ} (S : MarkedClosedSurface g) (f : ℂ ≃ₜ ℂ) {h : ℂ → ℂ}
    (hhd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hhi : InjOn h {z : ℂ | 0 < z.im})
    (him : h '' {z : ℂ | 0 < z.im} = f '' {z : ℂ | 0 < z.im})
    (hA : ∀ a : TauCeti.SurfaceGroup.Orientable g 0, ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (∀ z : ℍ, A.val 1 0 * f (star (↑z : ℂ)) + A.val 1 1 ≠ 0 ∧
        f (star (↑((S.marking a : PSL(2, ℝ)) • z) : ℂ)) =
          (A.val 0 0 * f (star (↑z : ℂ)) + A.val 0 1) / (A.val 1 0 * f (star (↑z : ℂ)) + A.val 1 1)) ∧
      (∀ z : ℍ, A.val 1 0 * h (↑z : ℂ) + A.val 1 1 ≠ 0 ∧
        h (↑((S.marking a : PSL(2, ℝ)) • z) : ℂ) =
          (A.val 0 0 * h (↑z : ℂ) + A.val 0 1) / (A.val 1 0 * h (↑z : ℂ) + A.val 1 1)))
    (x : ℝ) : Tendsto h (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (f x)) := by
  classical
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hVo : IsOpen (h '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo hhd hhi
  refine tendsto_iff_seq_tendsto.mpr fun u₀ hu₀ => ?_
  by_contra hcon
  rw [Metric.tendsto_atTop'] at hcon
  push Not at hcon
  obtain ⟨r, hr, hfreq⟩ := hcon
  have hu₀U : ∀ᶠ n in atTop, u₀ n ∈ U :=
    (tendsto_nhdsWithin_iff.mp hu₀).2
  have hu₀x : Tendsto u₀ atTop (𝓝 (x : ℂ)) := (tendsto_nhdsWithin_iff.mp hu₀).1
  have hfr : ∃ᶠ n in atTop, u₀ n ∈ U ∧ r ≤ dist (h (u₀ n)) (f x) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨N', hN'⟩ := (hu₀U.and (eventually_ge_atTop N)).exists_forall_of_atTop
    obtain ⟨n, hn, hn2⟩ := hfreq N'
    exact ⟨n, (hN' n hn.le).2, (hN' n hn.le).1, hn2⟩
  obtain ⟨φ, hφ, hφ2⟩ := Filter.extraction_of_frequently_atTop hfr
  let z : ℕ → ℍ := fun n => ⟨u₀ (φ n), (hφ2 n).1⟩
  have hz : Tendsto (fun n => ((z n : ℍ) : ℂ)) atTop (𝓝 (x : ℂ)) := hu₀x.comp hφ.tendsto_atTop
  have hzr : ∀ n, r ≤ dist (h (z n)) (f x) := fun n => (hφ2 n).2
  haveI := S.isClosed.discrete
  obtain ⟨K₀, hK₀, hcov⟩ := (TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact
      (G := S.group) (X := ℍ)).mp S.isClosed.compactQuotient
  choose s hs using fun n => hcov (z n)
  obtain ⟨w, -, ψ, hψ, hw⟩ := hK₀.tendsto_subseq hs
  -- the group elements carrying the compact set near the boundary point
  let σ : ℕ → S.group := fun n => (s (ψ n))⁻¹
  let y : ℕ → ℍ := fun n => s (ψ n) • z (ψ n)
  have hσy : ∀ n, ((σ n : S.group) : PSL(2, ℝ)) • y n = z (ψ n) := fun n =>
    inv_smul_smul (s (ψ n)) (z (ψ n))
  have hyw : Tendsto y atTop (𝓝 w) := hw
  have hz' : Tendsto (fun n => ((z (ψ n) : ℍ) : ℂ)) atTop (𝓝 (x : ℂ)) := hz.comp hψ.tendsto_atTop
  choose A hA1 hA2 using fun n => hA (S.marking.symm (σ n))
  simp only [MulEquiv.apply_symm_apply] at hA1 hA2
  have hdet : ∀ n, (A n).val 0 0 * (A n).val 1 1 - (A n).val 0 1 * (A n).val 1 0 = 1 := by
    intro n
    have := (A n).det_coe
    rwa [Matrix.det_fin_two] at this
  -- orbits of fixed points converge to the same boundary point
  have horb : ∀ om : ℍ, Tendsto (fun n => (((σ n : PSL(2, ℝ)) • om : ℍ) : ℂ)) atTop (𝓝 (x : ℂ)) := by
    intro om
    have h1 : Tendsto (fun n => dist om (y n)) atTop (𝓝 (dist om w)) := tendsto_const_nhds.dist hyw
    have h2 : Tendsto (fun n => (z (ψ n)).im * (Real.exp (dist om (y n)) - 1)) atTop
        (𝓝 (0 * (Real.exp (dist om w) - 1))) := by
      refine Tendsto.mul ?_ (((Real.continuous_exp.tendsto _).comp h1).sub_const 1)
      have h6 := (Complex.continuous_im.tendsto (x : ℂ)).comp hz'
      rw [Complex.ofReal_im] at h6
      exact h6
    rw [zero_mul] at h2
    have h3 : Tendsto (fun n => dist (((σ n : PSL(2, ℝ)) • om : ℍ) : ℂ) (z (ψ n) : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
      have h4 := UpperHalfPlane.dist_coe_le ((σ n : PSL(2, ℝ)) • om) (z (ψ n))
      have h5 : dist ((σ n : PSL(2, ℝ)) • om) (z (ψ n)) = dist om (y n) := by
        rw [← hσy n, dist_smul]
      rwa [h5] at h4
    exact (tendsto_iff_of_dist h3).mpr hz'
  have hforb : ∀ om : ℍ, Tendsto (fun n => f (star (((σ n : PSL(2, ℝ)) • om : ℍ) : ℂ))) atTop
      (𝓝 (f x)) := by
    intro om
    have h1 : Tendsto (fun n => star (((σ n : PSL(2, ℝ)) • om : ℍ) : ℂ)) atTop (𝓝 (star (x : ℂ))) :=
      (continuous_star.tendsto _).comp (horb om)
    have h2 : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [h2] at h1
    exact (f.continuous.tendsto _).comp h1
  let om₀ : ℍ := UpperHalfPlane.I
  let om₁ : ℍ := ⟨2 * Complex.I, by simp⟩
  let v₀ : ℂ := f (star (om₀ : ℂ))
  let v₁ : ℂ := f (star (om₁ : ℂ))
  have hv01 : v₀ - v₁ ≠ 0 := by
    intro h0
    have h1 := f.injective (sub_eq_zero.mp h0)
    have h2 := congrArg Complex.im (star_injective h1)
    simp [om₀, om₁] at h2
  have hv0c : v₀ - f x ≠ 0 := by
    intro h0
    have h1 := f.injective (sub_eq_zero.mp h0)
    have h2 := congrArg Complex.im h1
    simp [om₀] at h2
  let p : ℂ := h w
  have hp : Tendsto (fun n => h (y n)) atTop (𝓝 p) := by
    have h1 : ContinuousAt h (w : ℂ) := hhd.continuousOn.continuousAt (hUo.mem_nhds w.im_pos)
    exact h1.tendsto.comp ((UpperHalfPlane.continuous_coe.tendsto w).comp hyw)
  let V : ℕ → ℂ := fun n => f (star ((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀ : ℍ))
  let H : ℕ → ℂ := fun n => h (z (ψ n))
  let c₀ : ℕ → ℂ := fun n => f (star (((σ n : PSL(2, ℝ)) • om₀ : ℍ) : ℂ))
  let c₁ : ℕ → ℂ := fun n => f (star (((σ n : PSL(2, ℝ)) • om₁ : ℍ) : ℂ))
  have hc0 : Tendsto c₀ atTop (𝓝 (f x)) := hforb om₀
  have hc1 : Tendsto c₁ atTop (𝓝 (f x)) := hforb om₁
  -- cross-ratio identity
  have hcr : ∀ n, (V n - v₀) * (h (y n) - v₁) * ((v₀ - c₁ n) * (H n - c₀ n)) =
      (V n - v₁) * (h (y n) - v₀) * ((v₀ - c₀ n) * (H n - c₁ n)) := by
    intro n
    have a1 := hA1 n ((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀)
    have a2 := hA1 n om₀
    have a3 := hA1 n om₁
    have a4 := hA2 n (y n)
    have a5 : ((σ n : S.group) : PSL(2, ℝ)) • ((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀) = om₀ :=
      smul_inv_smul (σ n) om₀
    rw [a5] at a1
    rw [hσy n] at a4
    have e1 := mmax_moebius_sub (hdet n) a1.1 a3.1
    rw [← a1.2, ← a3.2] at e1
    have e2 := mmax_moebius_sub (hdet n) a4.1 a2.1
    rw [← a4.2, ← a2.2] at e2
    have e3 := mmax_moebius_sub (hdet n) a1.1 a2.1
    rw [← a1.2, ← a2.2] at e3
    have e4 := mmax_moebius_sub (hdet n) a4.1 a3.1
    rw [← a4.2, ← a3.2] at e4
    simp only [v₀, v₁, V, H, c₀, c₁]
    rw [e1, e2, e3, e4]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hHr : ∀ n, r ≤ ‖H n - f x‖ := fun n => by
    have := hzr (ψ n)
    rwa [dist_eq_norm] at this
  have hHc0 : ∀ᶠ n in atTop, r / 2 ≤ ‖H n - c₀ n‖ := by
    have h1 : ∀ᶠ n in atTop, dist (c₀ n) (f x) < r / 2 := hc0.eventually (Metric.ball_mem_nhds _ (half_pos hr))
    filter_upwards [h1] with n hn
    have h2 := hHr n
    have h3 : ‖H n - f x‖ ≤ ‖H n - c₀ n‖ + ‖c₀ n - f x‖ := by
      have : H n - f x = (H n - c₀ n) + (c₀ n - f x) := by ring
      rw [this]; exact norm_add_le _ _
    rw [dist_eq_norm] at hn
    linarith
  have hvc1 : ∀ᶠ n in atTop, v₀ - c₁ n ≠ 0 :=
    (tendsto_const_nhds.sub hc1).eventually_ne hv0c
  let τ : ℕ → ℂ := fun n => 1 + (1 + (c₀ n - v₀) / (H n - c₀ n)) * ((c₁ n - c₀ n) / (v₀ - c₁ n))
  have hτ : Tendsto τ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (c₁ n - c₀ n) / (v₀ - c₁ n)) atTop (𝓝 0) := by
      have := (hc1.sub hc0).div (tendsto_const_nhds.sub hc1) hv0c
      rwa [sub_self, zero_div] at this
    have h2 : ∀ᶠ n in atTop, ‖1 + (c₀ n - v₀) / (H n - c₀ n)‖ ≤
        1 + (‖f x - v₀‖ + 1) / (r / 2) := by
      have h3 : ∀ᶠ n in atTop, ‖c₀ n - v₀‖ < ‖f x - v₀‖ + 1 :=
        ((hc0.sub_const v₀).norm).eventually_lt_const (by linarith)
      filter_upwards [h3, hHc0] with n hn1 hn2
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div]
      gcongr
    have h4 := Filter.isBoundedUnder_le_mul_tendsto_zero
      (f := fun n => 1 + (c₀ n - v₀) / (H n - c₀ n))
      ⟨1 + (‖f x - v₀‖ + 1) / (r / 2), Filter.eventually_map.mpr h2⟩ h1
    have h5 := h4.const_add 1
    rwa [add_zero] at h5
  have hτe : ∀ᶠ n in atTop, (V n - v₀) * (h (y n) - v₁) = (V n - v₁) * (h (y n) - v₀) * τ n := by
    filter_upwards [hHc0, hvc1] with n hn1 hn2
    have h1 : H n - c₀ n ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn1
      linarith
    have h2 := hcr n
    have h3 : (v₀ - c₀ n) * (H n - c₁ n) = τ n * ((v₀ - c₁ n) * (H n - c₀ n)) := by
      simp only [τ]
      field_simp
      ring
    rw [h3] at h2
    have h4 : (v₀ - c₁ n) * (H n - c₀ n) ≠ 0 := mul_ne_zero hn2 h1
    refine mul_right_cancel₀ h4 ?_
    linear_combination h2
  have hB : Tendsto (fun n => (h (y n) - v₁) - τ n * (h (y n) - v₀)) atTop (𝓝 (v₀ - v₁)) := by
    have h1 := (hp.sub_const v₁).sub (hτ.mul (hp.sub_const v₀))
    have h2 : p - v₁ - 1 * (p - v₀) = v₀ - v₁ := by ring
    rwa [h2] at h1
  have hN : Tendsto (fun n => v₀ * (h (y n) - v₁) - τ n * v₁ * (h (y n) - v₀)) atTop
      (𝓝 (p * (v₀ - v₁))) := by
    have h1 := ((hp.sub_const v₁).const_mul v₀).sub ((hτ.mul_const v₁).mul (hp.sub_const v₀))
    have h2 : v₀ * (p - v₁) - 1 * v₁ * (p - v₀) = p * (v₀ - v₁) := by ring
    rwa [h2] at h1
  have hVp : Tendsto V atTop (𝓝 p) := by
    have h1 := hN.div hB hv01
    rw [mul_div_cancel_right₀ _ hv01] at h1
    refine h1.congr' ?_
    filter_upwards [hτe, hB.eventually_ne hv01] with n hn1 hn2
    change (v₀ * (h (y n) - v₁) - τ n * v₁ * (h (y n) - v₀)) /
      ((h (y n) - v₁) - τ n * (h (y n) - v₀)) = V n
    rw [div_eq_iff hn2]
    linear_combination -hn1
  obtain ⟨n, hn⟩ := (hVp.eventually (hVo.mem_nhds ⟨w, w.im_pos, rfl⟩)).exists
  have hn' : V n ∈ h '' U := hn
  rw [him] at hn'
  obtain ⟨v, hv, hvn⟩ := hn'
  have h1 := f.injective hvn
  have h2 : 0 < (star ((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀ : ℍ) : ℂ).im := by
    rw [← h1]; exact hv
  have h3 := UpperHalfPlane.im_pos ((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀)
  have h4 : (star ((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀ : ℍ) : ℂ).im =
      -((((σ n)⁻¹ : S.group) : PSL(2, ℝ)) • om₀ : ℍ).im := Complex.conj_im _
  rw [h4] at h2
  linarith

/-- The Bers Schwarzian of a marked surface relative to itself vanishes. -/
theorem mmax_bers_self {g : ℕ} (S : MarkedClosedSurface g) {q : ℂ → ℂ}
    (hq : IsTeichmullerBersSchwarzian S S q) {w : ℂ} (hw : w.im < 0) : q w = 0 := by
  classical
  obtain ⟨f, h, -, hfd, hhd, hhi, him, hA, hSq⟩ := hq
  have hf : DifferentiableOn ℂ f {z : ℂ | z.im < 0} := hfd
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hbt := mmax_boundary_tendsto S f hhd hhi him hA
  let F : ℂ → ℂ := fun z => if 0 < z.im then h z else f z
  have hFU : ∀ z ∈ U, F z = h z := fun z hz => if_pos hz
  have hFL : ∀ z ∉ U, F z = f z := fun z hz => if_neg hz
  have hFLn : ∀ z : ℂ, z.im < 0 → F =ᶠ[𝓝 z] f := fun z hz =>
    Filter.eventuallyEq_of_mem (hLo.mem_nhds hz) (fun x hx => hFL x
      (fun h' => absurd (show 0 < x.im from h') (not_lt.mpr (le_of_lt (show x.im < 0 from hx)))))
  have hFUn : ∀ z ∈ U, F =ᶠ[𝓝 z] h := fun z hz =>
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) hFU
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · exact f.continuous.continuousAt.congr (hFLn z hz).symm
    · have hzx : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz]
      have hzU : z ∉ U := fun h => absurd hz (ne_of_gt h)
      have h1 : Tendsto F (𝓝[U] z) (𝓝 (F z)) := by
        rw [hFL z hzU]
        have h2 := hbt z.re
        rw [← hzx] at h2
        exact h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => (hFU x hx).symm))
      have h3 : Tendsto F (𝓝[Uᶜ] z) (𝓝 (F z)) := by
        rw [hFL z hzU]
        exact ((f.continuous.tendsto z).mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => (hFL x hx).symm))
      have h4 := h1.sup h3
      rwa [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at h4
    · exact ((hhd.continuousOn.continuousAt (hUo.mem_nhds hz))).congr (hFUn z hz).symm
  have hFd : DifferentiableOn ℂ F univ := by
    refine TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero isOpen_univ
      hFc.continuousOn (fun z hz => ?_)
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz.2) with h1 | h1
    · exact ((hf.differentiableAt (hLo.mem_nhds h1)).congr_of_eventuallyEq
        (hFLn z h1)).differentiableWithinAt
    · exact ((hhd.differentiableAt (hUo.mem_nhds h1)).congr_of_eventuallyEq
        (hFUn z h1)).differentiableWithinAt
  have hFi : Function.Injective F := by
    have hmix : ∀ a b : ℂ, a ∈ U → b ∉ U → F a ≠ F b := by
      intro a b ha hb hab
      rw [hFU a ha, hFL b hb] at hab
      have h1 : h a ∈ f '' U := by rw [← him]; exact ⟨a, ha, rfl⟩
      obtain ⟨c, hc, hc2⟩ := h1
      exact hb ((f.injective (hc2.trans hab)) ▸ hc)
    intro a b hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · rw [hFU a ha, hFU b hb] at hab; exact hhi ha hb hab
    · exact absurd hab (hmix a b ha hb)
    · exact absurd hab.symm (hmix b a hb ha)
    · rw [hFL a ha, hFL b hb] at hab; exact f.injective hab
  have hbd : ∀ R : ℝ, 0 < R → ‖PaperLib.Complex.schwarzian F w‖ * R ^ 2 ≤ 400000000 := fun R hR =>
    mmax_schwarzian_bound hR (hFd.mono (subset_univ _)) hFi.injOn
  have h0 : PaperLib.Complex.schwarzian F w = 0 := by
    by_contra hne
    have hpos : 0 < ‖PaperLib.Complex.schwarzian F w‖ := norm_pos_iff.mpr hne
    set t := ‖PaperLib.Complex.schwarzian F w‖
    have h1 := hbd (20001 / Real.sqrt t) (by positivity)
    rw [div_pow, Real.sq_sqrt hpos.le] at h1
    rw [mul_div_cancel₀ _ hpos.ne'] at h1
    norm_num at h1
  rw [hSq w hw, ← PaperLib.Complex.schwarzian_congr_nhds (hFLn w hw), h0]
end

section
open UpperHalfPlane WeilPetersson
open scoped MatrixGroups

/-- A bounded holomorphic function on the punctured disk vanishing at a point is small nearby. -/
theorem mmax_schwarz_punctured {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1 \ {0}))
    {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ‖F z‖ ≤ M) {z z' : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0}) (hz' : z' ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0})
    (h0 : F z' = 0) : ‖F z‖ ≤ 4 * M * ‖z - z'‖ := by
  have hB : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ one_pos
  have hbdd : BddAbove (norm ∘ F '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hM x hx
  set G : ℂ → ℂ := Function.update F 0 (limUnder (𝓝[≠] (0 : ℂ)) F) with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hB hF hbdd
  have hGF : ∀ x : ℂ, x ≠ 0 → G x = F x := fun x hx => Function.update_of_ne hx _ _
  have hGM : ∀ x ∈ Metric.ball (0 : ℂ) 1, ‖G x‖ ≤ M := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · have h1 : Tendsto (fun y => ‖G y‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖G 0‖) :=
        ((hGd.continuousOn.continuousAt hB).norm.tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hB] with y hy hy1
      rw [hGF y hy]
      exact hM y ⟨hy1, hy⟩
    · rw [hGF x hx0]; exact hM x ⟨hx, hx0⟩
  have hz1 := mem_ball_zero_iff.mp hz.1
  have hz1' := mem_ball_zero_iff.mp hz'.1
  have hsub : Metric.ball z' (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - z') + z'‖ := by ring_nf
      _ ≤ ‖x - z'‖ + ‖z'‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hGz' : G z' = 0 := by rw [hGF z' hz'.2, h0]
  have hmaps : MapsTo G (Metric.ball z' (1 / 2)) (Metric.closedBall (G z') M) := by
    intro x hx
    rw [hGz', mem_closedBall_zero_iff]
    exact hGM x (hsub hx)
  have hzb : z ∈ Metric.ball z' (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hGd.mono hsub) hmaps hzb
  rw [hGz', dist_zero_right, hGF z hz.2, dist_eq_norm] at h2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z ⟨Metric.ball_subset_ball (by norm_num) hz.1, hz.2⟩)
  calc ‖F z‖ ≤ M / (1 / 2) * ‖z - z'‖ := h2
    _ = 2 * M * ‖z - z'‖ := by ring
    _ ≤ 4 * M * ‖z - z'‖ := by gcongr; norm_num

theorem mmax_metric_tri {α : Type*} (m : MetricSpace α) (x y z : α) :
    @edist α m.toPseudoMetricSpace.toEDist x z ≤ @edist α m.toPseudoMetricSpace.toEDist y x +
      @edist α m.toPseudoMetricSpace.toEDist y z := by
  letI := m
  calc edist x z ≤ edist x y + edist y z := edist_triangle x y z
    _ = edist y x + edist y z := by rw [edist_comm x y]

theorem mmax_metric_conv {α : Type*} (m : MetricSpace α)
    (hc : @CompleteSpace α m.toPseudoMetricSpace.toUniformSpace) (A : ℂ → α)
    (h : ∀ e : ENNReal, 0 < e → ∃ s : ℝ, 0 < s ∧ ∀ z ∈ Metric.ball (0 : ℂ) s \ {0},
      ∀ z' ∈ Metric.ball (0 : ℂ) s \ {0}, @edist α m.toPseudoMetricSpace.toEDist (A z') (A z) < e) :
    ∃ x, @Tendsto ℂ α A (𝓝[≠] (0 : ℂ))
      (@nhds α m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace x) := by
  letI := m
  have hcau : Cauchy (map A (𝓝[≠] (0 : ℂ))) := by
    refine EMetric.cauchy_iff.mpr ⟨(Filter.map_neBot (f := 𝓝[≠] (0 : ℂ))).ne, fun e he => ?_⟩
    obtain ⟨s, hs, hse⟩ := h e he
    refine ⟨A '' (Metric.ball (0 : ℂ) s \ {0}), Filter.image_mem_map
      (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hs)) self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨z', hz', rfl⟩ _ ⟨z, hz, rfl⟩
    exact hse z hz z' hz'
  exact CompleteSpace.complete hcau

/-- **Removable singularities for Teichmüller space**: a map of the punctured disk which is
holomorphic in every Bers chart converges at the puncture. -/
theorem mmax_teichmuller_removable {g : ℕ} (hg : 2 ≤ g) (A : ℂ → TeichmullerSpace g)
    (hhol : ∀ X : TeichmullerMarkedRiemannSpace g hg, DifferentiableOn ℂ
      (fun z => (teichmullerComplexStructure g hg).bersChart X
        ((teichmullerComplexStructure g hg).uniformization (A z))) (Metric.ball 0 1 \ {0})) :
    ∃ x : TeichmullerSpace g, Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
  classical
  obtain ⟨m, hme, hmt, hmc⟩ := teichmuller_complete_metric g hg
  set C := teichmullerComplexStructure g hg with hC
  -- the key estimate
  have key : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0}, ∀ z' ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0},
      4 * 400000000 * ‖z - z'‖ ≤ 1 / 16 →
      teichmullerEDist (A z') (A z) ≤ ENNReal.ofReal (16 * 400000000 * ‖z - z'‖) := by
    intro z hz z' hz' hsmall
    let X := C.uniformization (A z')
    obtain ⟨S, hSX, L, -, -, hL⟩ := C.bersChart_spec X
    have hrep : ∀ y : TeichmullerSpace g, ∃ T : MarkedClosedSurface g, mkTeichmuller T = y :=
      fun y => Quotient.exists_rep y
    choose R hR using hrep
    have hbs : ∀ y : TeichmullerSpace g, IsTeichmullerBersSchwarzian S (R y)
        (L (C.bersChart X (C.uniformization y))) := by
      intro y
      refine hL _ (R y) ?_
      have := C.uniformization_spec (R y)
      rwa [hR y] at this
    have hest : ∀ x ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0}, ∀ w : ℂ, w.im < 0 →
        ‖L (C.bersChart X (C.uniformization (A x))) w‖ * w.im ^ 2 ≤
          4 * 400000000 * ‖x - z'‖ := by
      intro x hx w hw
      have hw2 : 0 < w.im ^ 2 := by
        have := mul_pos_of_neg_of_neg hw hw
        rwa [← sq] at this
      let ℓ : TeichmullerComplexModel g →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap ((LinearMap.proj w : (ℂ → ℂ) →ₗ[ℂ] ℂ).comp L)
      have hF : DifferentiableOn ℂ (fun y => ℓ (C.bersChart X (C.uniformization (A y))))
          (Metric.ball 0 1 \ {0}) := ℓ.differentiable.comp_differentiableOn (hhol X)
      have hFb : ∀ y ∈ Metric.ball (0 : ℂ) 1 \ {0},
          ‖ℓ (C.bersChart X (C.uniformization (A y)))‖ ≤ 400000000 / w.im ^ 2 := by
        intro y _
        obtain ⟨f, h, -, hfd, -, -, -, -, hSq⟩ := hbs (A y)
        have hsub : Metric.ball w (-w.im) ⊆ {z : ℂ | z.im < 0} := by
          intro v hv
          rw [Metric.mem_ball, dist_eq_norm] at hv
          have h1 := (Complex.abs_im_le_norm (v - w)).trans_lt hv
          rw [Complex.sub_im, abs_lt] at h1
          change v.im < 0
          linarith [h1.2]
        have h1 := mmax_schwarzian_bound (f := f) (neg_pos.mpr hw)
          (DifferentiableOn.mono hfd hsub) f.injective.injOn
        rw [neg_sq, ← hSq w hw] at h1
        rw [le_div_iff₀ hw2]
        exact h1
      have hF0 : ℓ (C.bersChart X (C.uniformization (A z'))) = 0 :=
        mmax_bers_self S (hL X S hSX) hw
      have h2 := mmax_schwarz_punctured hF hFb hx hz' hF0
      have h3 : L (C.bersChart X (C.uniformization (A x))) w =
          ℓ (C.bersChart X (C.uniformization (A x))) := rfl
      rw [h3]
      calc ‖ℓ (C.bersChart X (C.uniformization (A x)))‖ * w.im ^ 2
          ≤ 4 * (400000000 / w.im ^ 2) * ‖x - z'‖ * w.im ^ 2 :=
            mul_le_mul_of_nonneg_right h2 hw2.le
        _ = 4 * 400000000 * ‖x - z'‖ * (w.im ^ 2 / w.im ^ 2) := by ring
        _ = 4 * 400000000 * ‖x - z'‖ := by rw [div_self hw2.ne', mul_one]
    have h1 := mmax_teichmullerEDist_le S (R (A z)) (hbs (A z)) (by positivity) hsmall (hest z hz)
    have h2 := mmax_teichmullerEDist_le S (R (A z')) (hbs (A z')) (ε := 0) le_rfl (by norm_num)
      (fun w hw => by have := hest z' hz' w hw; rwa [sub_self, norm_zero, mul_zero] at this)
    rw [hR] at h1 h2
    rw [mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h2
    rw [← hme] at h1 h2 ⊢
    refine (mmax_metric_tri m (A z') (mkTeichmuller S) (A z)).trans ?_
    rw [h2, zero_add]
    exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (z - z')]))
  -- convergence
  have hconv := mmax_metric_conv m hmc A (fun e he => by
    obtain ⟨r, hr, hre⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < e := by
      rcases eq_or_ne e ⊤ with rfl | hne
      · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
      · have he' : 0 < e.toReal := ENNReal.toReal_pos he.ne' hne
        refine ⟨e.toReal / 2, by positivity, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hne]
        linarith
    set s : ℝ := min (1 / 4) (min (1 / (128 * 400000000)) (r / (32 * 400000000))) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 / 4 := min_le_left _ _
    have hs2 : s ≤ 1 / (128 * 400000000) := (min_le_right _ _).trans (min_le_left _ _)
    have hs3 : s ≤ r / (32 * 400000000) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨s, hs0, fun z hz z' hz' => ?_⟩
    have hd : ‖z - z'‖ < 2 * s := by
      have h1 := mem_ball_zero_iff.mp hz.1
      have h2 := mem_ball_zero_iff.mp hz'.1
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hmono : ∀ x ∈ Metric.ball (0 : ℂ) s \ {0}, x ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0} :=
      fun x hx => ⟨Metric.ball_subset_ball hs1 hx.1, hx.2⟩
    have h3 := key z (hmono z hz) z' (hmono z' hz') (by
      rw [le_div_iff₀ (by norm_num)] at hs2
      linarith)
    rw [← hme] at h3
    refine (h3.trans (ENNReal.ofReal_le_ofReal ?_)).trans_lt hre
    rw [le_div_iff₀ (by norm_num)] at hs3
    linarith)
  obtain ⟨x, hx⟩ := hconv
  refine ⟨x, ?_⟩
  have hmt' : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceTeichmullerSpace g := hmt
  rw [← hmt']
  exact hx
end

section

theorem mmax_lift_of_trivial {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G)
    (f : C(LocalMonodromyDisc 1, MulAction.orbitRel.Quotient G M))
    (h1 : localMeridianClass zero_lt_one f = 1) :
    ∃ A : C(LocalMonodromyDisc 1, M), ∀ z, Quotient.mk (MulAction.orbitRel G M) (A z) = f z := by
  classical
  have hopen : IsOpen {w : ℂ | w.re < Real.log 1} := isOpen_lt Complex.continuous_re continuous_const
  have hconv : Convex ℝ {w : ℂ | w.re < Real.log 1} := convex_halfSpace_re_lt _
  haveI : SimplyConnectedSpace (LocalMonodromyHalfPlane 1) :=
    (hconv.isSimplyConnected ⟨(localMonodromyLogPoint 1 zero_lt_one).1,
      (localMonodromyLogPoint 1 zero_lt_one).2⟩).simplyConnectedSpace
  haveI : LocallyPathConnectedSpace (LocalMonodromyHalfPlane 1) := hopen.locallyPathConnectedSpace
  obtain ⟨m₀, hm₀⟩ := Quotient.exists_rep (f (localMeridianPoint 1 zero_lt_one))
  have hExp : localMonodromyExp 1 zero_lt_one (localMonodromyLogPoint 1 zero_lt_one) =
      localMeridianPoint 1 zero_lt_one := by
    apply Subtype.ext
    change Complex.exp ((Real.log (1 / 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (f.comp (localMonodromyExp 1 zero_lt_one)) (localMonodromyLogPoint 1 zero_lt_one) m₀
    (by rw [ContinuousMap.comp_apply, hExp]; exact hm₀)
  have hmon : localMonodromy hp zero_lt_one f ⟨m₀, hm₀⟩ = 1 := by
    rw [localMonodromy_eq_unop, h1, map_one]
    rfl
  have hshift := (localMonodromy_eq_iff_shift hp zero_lt_one f ⟨m₀, hm₀⟩ F hF hF0 1).mp hmon
  have hnat : ∀ (n : ℕ) (w w' : LocalMonodromyHalfPlane 1),
      w.val = w'.val + n * (2 * (Real.pi : ℂ) * Complex.I) → F w = F w' := by
    intro n
    induction n with
    | zero =>
      intro w w' h
      have : w = w' := Subtype.ext (by simpa using h)
      rw [this]
    | succ n ih =>
      intro w w' h
      let w'' : LocalMonodromyHalfPlane 1 := ⟨w'.val + n * (2 * (Real.pi : ℂ) * Complex.I), by
        have := w'.2
        simpa [Complex.add_re, Complex.mul_re] using this⟩
      have h2 : w = localMonodromyShift w'' := by
        apply Subtype.ext
        change w.val = (w'.val + n * (2 * (Real.pi : ℂ) * Complex.I)) + 2 * (Real.pi : ℂ) * Complex.I
        rw [h]; push_cast; ring
      rw [h2, hshift, one_smul]
      exact ih w'' w' rfl
  have hfac : Function.FactorsThrough F (localMonodromyExp 1 zero_lt_one) := by
    intro w w' h
    have h2 : Complex.exp w.val = Complex.exp w'.val := congrArg Subtype.val h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    rcases Int.le_total 0 n with h0 | h0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact hnat k w w' (by simpa using hn)
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0)
      refine (hnat k w' w ?_).symm
      have h3 : (n : ℂ) = -(k : ℂ) := by
        have : n = -(k : ℤ) := by omega
        rw [this]; push_cast; ring
      rw [hn, h3]; ring
  have hcexp : IsOpenMap Complex.exp := isOpenMap_iff_nhds_le.mpr fun z =>
    ((Complex.hasStrictDerivAt_exp z).map_nhds_eq (Complex.exp_ne_zero z)).ge
  have hdiscO : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hopenexp : IsOpenMap (localMonodromyExp 1 zero_lt_one) := by
    intro V hV
    have h2 : localMonodromyExp 1 zero_lt_one '' V =
        Subtype.val ⁻¹' (Complex.exp '' (Subtype.val '' V)) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.val, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h3⟩
        exact ⟨w, hw, Subtype.ext h3⟩
    rw [h2]
    exact (hcexp _ (hopen.isOpenMap_subtype_val V hV)).preimage continuous_subtype_val
  have hsurj : Function.Surjective (localMonodromyExp 1 zero_lt_one) := by
    intro z
    have hz0 : z.val ≠ 0 := z.2.2
    have hz1 : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.2.1
    refine ⟨⟨Complex.log z.val, ?_⟩, Subtype.ext (Complex.exp_log hz0)⟩
    rw [Complex.log_re, Real.log_one]
    exact Real.log_neg (norm_pos_iff.mpr hz0) hz1
  have hq : IsQuotientMap (localMonodromyExp 1 zero_lt_one) :=
    hopenexp.isQuotientMap (localMonodromyExp 1 zero_lt_one).continuous hsurj
  refine ⟨hq.lift F hfac, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := hsurj z
  have h2 : hq.lift F hfac (localMonodromyExp 1 zero_lt_one w) = F w :=
    DFunLike.congr_fun (hq.lift_comp F hfac) w
  rw [h2]
  exact congrFun hF w

theorem mmax_lift_holomorphic {E T M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ⊤ T]
    [TopologicalSpace M] [ChartedSpace E M] {p : T → M}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) {f : puncturedUnitDiskOpen → M}
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f) {A : puncturedUnitDiskOpen → T} (hA : Continuous A)
    (hpA : ∀ z, p (A z) = f z) (e : OpenPartialHomeomorph T E) (he : e ∈ atlas E T)
    (hes : e.source = univ) (B : ℂ → T) (hB : ∀ z : puncturedUnitDiskOpen, B z.val = A z) :
    DifferentiableOn ℂ (fun z => e (B z)) (Metric.ball (0 : ℂ) 1 \ {0}) := by
  intro z hz
  let z₀ : puncturedUnitDiskOpen := ⟨z, hz⟩
  have h1 := hp (A z₀)
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) A z₀ := by
    have h3 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) h1.localInverse (f z₀) := by
      rw [← hpA z₀]
      exact h1.mdifferentiableAt_localInverse (by simp)
    have h4 := h3.comp z₀ (hf z₀)
    refine h4.congr_of_eventuallyEq ?_
    have h5 := (hA.tendsto z₀).eventually h1.localInverse_eventuallyEq_left
    filter_upwards [h5] with y hy
    change A y = h1.localInverse (f y)
    rw [← hpA y]
    exact hy.symm
  have h6 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (B ∘ (Subtype.val : puncturedUnitDiskOpen → ℂ)) z₀ := by
    have : B ∘ (Subtype.val : puncturedUnitDiskOpen → ℂ) = A := funext hB
    rw [this]; exact h2
  have h7 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) B z :=
    IsLocalDiffeomorphAt.mdifferentiableAt_comp_iff (n := ⊤) (p := (Subtype.val : puncturedUnitDiskOpen → ℂ))
      (x := z₀) (TauCeti.isLocalDiffeomorph_subtype_val z₀) (by simp) |>.mp h6
  haveI : IsManifold 𝓘(ℂ, E) 1 T := IsManifold.of_le le_top
  have h8 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (B z) :=
    mdifferentiableAt_atlas he (by rw [hes]; exact mem_univ _)
  exact (mdifferentiableAt_iff_differentiableAt.mp (h8.comp z h7)).differentiableWithinAt

/-- **Trivial monodromy excludes boundary disks**: a boundary disk of a moduli cover has a
nontrivial meridian class. -/
theorem mmax_meridian_ne_one {g : ℕ} (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := @teichmullerSubgroupChartedSpace g _
    letI := @teichmullerSubgroupIsManifold g _
    letI := @teichmullerSubgroupConnectedSpace g _
    ∀ (H : Subgroup (MappingClassGroup g)) [IsMulTorsionFree H]
      (S : SmoothQuasiProjectiveStructure (TeichmullerComplexModel g) (teichmullerSubgroupQuotient H))
      (C : QPCompactification S) (a : AnalyticBoundaryDisk C),
      localMeridianClass zero_lt_one a.restriction ≠ 1 := by
  classical
  letI : Fact (2 ≤ g) := ⟨hg⟩
  letI := @teichmullerSubgroupChartedSpace g _
  letI := @teichmullerSubgroupIsManifold g _
  letI := @teichmullerSubgroupConnectedSpace g _
  intro H _ S C a h1
  obtain ⟨A, hA⟩ := mmax_lift_of_trivial (teichmullerSubgroupCovering H) a.restriction h1
  letI := teichmullerChartedSpace g hg
  letI := teichmullerIsManifold g hg
  let B : ℂ → TeichmullerSpace g := fun z =>
    if h : z ∈ Metric.ball (0 : ℂ) 1 \ {0} then A ⟨z, h⟩ else A (localMeridianPoint 1 zero_lt_one)
  have hB : ∀ z : LocalMonodromyDisc 1, B z.val = A z := fun z => dif_pos z.2
  obtain ⟨x, hx⟩ := mmax_teichmuller_removable hg B (fun X => by
    let Cx := teichmullerComplexStructure g hg
    let e : OpenPartialHomeomorph (TeichmullerSpace g) (TeichmullerComplexModel g) :=
      letI := Cx.markedTopology
      Cx.uniformization.toOpenPartialHomeomorph.trans (Cx.bersChart X)
    have he : e ∈ atlas (TeichmullerComplexModel g) (TeichmullerSpace g) := by
      change e ∈ Cx.chartedSpace.atlas
      rw [Cx.transportedAtlas]
      exact ⟨X, rfl⟩
    have hes : e.source = univ := by
      letI := Cx.markedTopology
      change (Cx.uniformization.toOpenPartialHomeomorph.trans (Cx.bersChart X)).source = univ
      rw [OpenPartialHomeomorph.trans_source, Cx.bersChart_source X]
      simp
    exact mmax_lift_holomorphic (teichmullerSubgroupProjection_isLocalDiffeomorph H)
      (f := a.punctured) a.holomorphic (A := A) A.continuous hA e he hes B hB)
  -- compare the two limits along a sequence
  have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    intro n
    have h2 : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, h2, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h3, div_lt_one h3]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · rw [mem_singleton_iff, h2]
      exact div_ne_zero one_ne_zero (by exact_mod_cast h3.ne')
  let z : ℕ → LocalMonodromyDisc 1 := fun n => ⟨1 / ((n : ℂ) + 2), hmem n⟩
  have hz0 : Tendsto (fun n => (z n).val) atTop (𝓝 (0 : ℂ)) := by
    have h2 : Tendsto (fun n : ℕ => (((1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [Complex.ofReal_zero] at h2
    refine h2.congr (fun n => ?_)
    change _ = 1 / ((n : ℂ) + 2)
    push_cast
    ring
  have hzt : Tendsto (fun n => (z n).val) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz0, Filter.Eventually.of_forall (fun n => (hmem n).2)⟩
  have hq : Continuous (Quotient.mk (MulAction.orbitRel H (TeichmullerSpace g))) := continuous_quot_mk
  have hlim1 : Tendsto (fun n => C.inclusion (Quotient.mk (MulAction.orbitRel H (TeichmullerSpace g))
      (B (z n).val))) atTop (𝓝 (C.inclusion (Quotient.mk (MulAction.orbitRel H (TeichmullerSpace g)) x))) :=
    (((maxproper_inclusion_isEmbedding C).continuous.comp hq).tendsto x).comp (hx.comp hzt)
  have hdc : Continuous a.disk := continuous_induced_rng.mpr a.disk_holomorphic.continuous
  have hpt : Tendsto (fun n => puncturedUnitDiskPoint (z n)) atTop (𝓝 maximalityDiskCenter) :=
    tendsto_subtype_rng.mpr hz0
  have hlim2 : Tendsto (fun n => a.disk (puncturedUnitDiskPoint (z n))) atTop
      (𝓝 (a.disk maximalityDiskCenter)) := (hdc.tendsto _).comp hpt
  have heq : ∀ n, C.inclusion (Quotient.mk (MulAction.orbitRel H (TeichmullerSpace g)) (B (z n).val)) =
      a.disk (puncturedUnitDiskPoint (z n)) := by
    intro n
    rw [hB (z n), hA (z n)]
    exact a.agrees (z n)
  have hfin := tendsto_nhds_unique (hlim1.congr heq) hlim2
  exact a.center_outside ⟨_, hfin⟩
end

end MmaxHelpers

/-- The identity representation of the deck group of a torsion-free finite moduli
cover is maximal, relative to the chosen projective compactification. -/
theorem moduliCover_isMaximal (g : ℕ) (hg : 2 ≤ g) :
    letI : Fact (2 ≤ g) := ⟨hg⟩
    letI := @teichmullerSubgroupChartedSpace g _
    letI := @teichmullerSubgroupIsManifold g _
    letI := @teichmullerSubgroupConnectedSpace g _
    letI : SimplyConnectedSpace (TeichmullerSpace g) := by
      letI := (Classical.choice (teichmuller_contractible g hg)).contractibleSpace
      exact SimplyConnectedSpace.ofContractible (TeichmullerSpace g)
    let Q := Classical.choose (exists_compatible_moduliQuasiProjectiveStructures g hg)
    ∀ (H : Subgroup (MappingClassGroup g)) [H.FiniteIndex] [IsMulTorsionFree H]
        (C : QPCompactification (Q H)),
          ∀ (x₀ : teichmullerSubgroupQuotient H)
            (e₀ : (teichmullerSubgroupProjection H) ⁻¹' {x₀}),
            C.IsMaximal ((MonoidHom.id H).comp
              (((teichmullerSubgroupCovering H).fundamentalGroupEquiv e₀).trans
                (MulEquiv.inv' H).symm).toMonoidHom) := by
  intro Q H _ _ C x₀ e₀ a δ hone
  letI : Fact (2 ≤ g) := ⟨hg⟩
  letI := @teichmullerSubgroupChartedSpace g _
  letI := @teichmullerSubgroupIsManifold g _
  letI := @teichmullerSubgroupConnectedSpace g _
  letI : SimplyConnectedSpace (TeichmullerSpace g) := by
    letI := (Classical.choice (teichmuller_contractible g hg)).contractibleSpace
    exact SimplyConnectedSpace.ofContractible (TeichmullerSpace g)
  -- the deck representation is an isomorphism, so the transported meridian is trivial
  have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (localMeridianClass zero_lt_one a.restriction) = 1 :=
    (((teichmullerSubgroupCovering H).fundamentalGroupEquiv e₀).trans
      (MulEquiv.inv' H).symm).map_eq_one_iff.mp hone
  have h3 : localMeridianClass zero_lt_one a.restriction = 1 :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).map_eq_one_iff.mp h2
  exact mmax_meridian_ne_one hg H (Q H) C a h3