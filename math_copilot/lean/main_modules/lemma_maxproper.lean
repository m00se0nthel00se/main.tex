-- lemma_maxproper: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_maxproper_ac089da5) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open scoped Manifold
open MulAction

section MaxproperCovering

/-- A lifted path whose projection stays in an evenly covered neighbourhood and is a loop
is itself a loop. -/
theorem maxproper_lift_closed {Yt Y : Type*} [TopologicalSpace Yt] [TopologicalSpace Y]
    {q : Yt → Y} (hq : IsCoveringMap q) (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ c : C(unitInterval, Yt),
      (∀ s, q (c s) ∈ U) → q (c 0) = q (c 1) → c 0 = c 1 := by
  obtain ⟨hdisc, U, hyU, hUo, -, Hh, hH⟩ := hq y
  refine ⟨U, hUo, hyU, fun c hc h01 => ?_⟩
  let c' : unitInterval → q ⁻¹' U := fun s => ⟨c s, hc s⟩
  have hc' : Continuous c' := Continuous.subtype_mk c.continuous _
  have hsnd : Continuous fun s => (Hh (c' s)).2 := (Hh.continuous.comp hc').snd
  have h2 : (Hh (c' 0)).2 = (Hh (c' 1)).2 :=
    hsnd.isConst_of_preconnectedSpace 0 1
  have h1 : (Hh (c' 0)).1 = (Hh (c' 1)).1 := by
    apply Subtype.ext
    rw [hH, hH]
    exact h01
  have h3 : Hh (c' 0) = Hh (c' 1) := Prod.ext h1 h2
  have h4 : c' 0 = c' 1 := Hh.injective h3
  exact congrArg Subtype.val h4

end MaxproperCovering

section MaxproperAntiholo

open scoped ComplexConjugate

/-- A real-linear map `ℂ → E'` commuting with `I` is complex-linear. -/
theorem maxproper_real_linear_complex {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (T : ℂ →L[ℝ] E') (hT : ∀ v : ℂ, T (Complex.I • v) = Complex.I • T v) :
    ((ContinuousLinearMap.toSpanSingleton ℂ (T 1)).restrictScalars ℝ) = T := by
  ext v
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • (Complex.I • (1 : ℂ)) := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hT]
  conv_lhs => rw [← Complex.re_add_im v]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- Precomposing with complex conjugation turns the composite of a holomorphic curve with an
antiholomorphic map into a holomorphic curve. -/
theorem maxproper_antiholo_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    {F : M → N} {φ : ℂ → M} {z : ℂ}
    (hF : Complex.IsAntiholomorphicAt E M E' N F (φ (conj z)))
    (hφ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ (conj z)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E') (fun u => F (φ (conj u))) z := by
  obtain ⟨hFd, hFanti⟩ := hF
  have hFd' := hFd
  rw [mdifferentiableAt_iff] at hφ hFd ⊢
  obtain ⟨hφc, hφd⟩ := hφ
  obtain ⟨hFc, hFdd⟩ := hFd
  have hconj : ContinuousAt (fun u : ℂ => conj u) z := Complex.continuous_conj.continuousAt
  have hcomp : ContinuousAt (fun u => φ (conj u)) z :=
    ContinuousAt.comp (f := fun u : ℂ => conj u) (g := φ) hφc hconj
  have hcont : ContinuousAt (fun u => F (φ (conj u))) z :=
    ContinuousAt.comp (f := fun u : ℂ => φ (conj u)) (g := F) hFc hcomp
  refine ⟨hcont, ?_⟩
  -- chart expressions
  set x := φ (conj z) with hx
  set A : E → E' := fun e => chartAt E' (F x) (F ((chartAt E x).symm e)) with hA
  set B : ℂ → E := fun u => chartAt E x (φ u) with hB
  have hAd : DifferentiableAt ℝ A (chartAt E x x) := by
    have := hFdd
    simp only [mfld_simps] at this
    exact differentiableWithinAt_univ.mp this
  have hBd : DifferentiableAt ℂ B (conj z) := by
    have := hφd
    simp only [mfld_simps] at this
    exact differentiableWithinAt_univ.mp this
  have hanti : ∀ e : E, fderiv ℝ A (chartAt E x x) (Complex.I • e) =
      -(Complex.I • fderiv ℝ A (chartAt E x x) e) := by
    intro e
    have h := hFanti ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm e)
    rw [hFd'.mfderiv] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, mfld_simps, fderivWithin_univ] at h
    exact h
  simp only [mfld_simps]
  rw [differentiableWithinAt_univ]
  have hev : (fun u => chartAt E' (F x) (F (φ (conj u)))) =ᶠ[𝓝 z] fun u => A (B (conj u)) := by
    have hsrc : ∀ᶠ u in 𝓝 z, φ (conj u) ∈ (chartAt E x).source :=
      hcomp.preimage_mem_nhds ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    filter_upwards [hsrc] with u hu
    simp only [hA, hB]
    rw [(chartAt E x).left_inv hu]
  have hAd' : HasFDerivAt A (fderiv ℝ A (chartAt E x x)) (B (conj z)) := hAd.hasFDerivAt
  have hBd' : HasFDerivAt B ((fderiv ℂ B (conj z)).restrictScalars ℝ) (conj z) :=
    hBd.hasFDerivAt.restrictScalars ℝ
  have hcd : HasFDerivAt (fun u : ℂ => conj u) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have hT := (hAd'.comp (conj z) hBd').comp z hcd
  set T : ℂ →L[ℝ] E' := ((fderiv ℝ A (chartAt E x x)).comp
    ((fderiv ℂ B (conj z)).restrictScalars ℝ)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hTdef
  have hTI : ∀ v : ℂ, T (Complex.I • v) = Complex.I • T v := by
    intro v
    simp only [hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [smul_eq_mul, map_mul, Complex.conj_I, neg_mul, ← smul_eq_mul, map_neg, map_smul, map_neg,
      hanti, neg_neg]
  have hfinal : HasFDerivAt (fun u => A (B (conj u)))
      (ContinuousLinearMap.toSpanSingleton ℂ (T 1)) z :=
    hasFDerivAt_of_restrictScalars ℝ hT (maxproper_real_linear_complex T hTI)
  exact (hfinal.differentiableAt).congr_of_eventuallyEq hev

end MaxproperAntiholo

section MaxproperKobayashi

open scoped ComplexConjugate

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {Xt X Yt Y : Type*} [TopologicalSpace Xt] [ChartedSpace E Xt]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Yt] [ChartedSpace E' Yt] [TopologicalSpace Y] [ChartedSpace E' Y]

/-- A surjective local biholomorphism has holomorphic local sections. -/
theorem maxproper_local_section {p : Xt → X}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) (hps : Function.Surjective p) (x : X) :
    ∃ s : X → Xt, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) s x ∧ ∀ᶠ x' in 𝓝 x, p (s x') = x' := by
  obtain ⟨xt, rfl⟩ := hps x
  obtain ⟨Ψ, hxΨ, hΨ⟩ := hp xt
  have hmem : p xt ∈ Ψ.target := by rw [hΨ hxΨ]; exact Ψ.map_source hxΨ
  refine ⟨Ψ.symm, Ψ.symm.mdifferentiableAt (by simp) hmem, ?_⟩
  filter_upwards [Ψ.open_target.mem_nhds hmem] with x' hx'
  show p (Ψ.toPartialEquiv.symm x') = x'
  exact (hΨ (Ψ.map_target hx')).trans (Ψ.right_inv hx')

theorem maxproper_comp_disc_holo {p : Xt → X} {q : Yt → Y} {F : Xt → Yt} {f : X → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) (hps : Function.Surjective p)
    (hq : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E') q)
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F) (hDesc : q ∘ F = f ∘ p)
    {Φ : ℂ → X} (hΦ : Φ ∈ Complex.holomorphicDiscs E X) :
    (fun u => f (Φ u)) ∈ Complex.holomorphicDiscs E' Y := by
  intro u hu
  have hΦu : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) Φ u :=
    hΦ.mdifferentiableAt (Metric.isOpen_ball.mem_nhds hu)
  obtain ⟨s, hs, hsp⟩ := maxproper_local_section hp hps (Φ u)
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E') (fun v => q (F (s (Φ v)))) u :=
    (hq _).comp u ((hF _).comp u (hs.comp u hΦu))
  have hev : (fun v => f (Φ v)) =ᶠ[𝓝 u] fun v => q (F (s (Φ v))) := by
    filter_upwards [hΦu.continuousAt.eventually hsp] with v hv
    have := congrFun hDesc (s (Φ v))
    simp only [Function.comp_apply] at this
    rw [this, hv]
  exact (h1.congr_of_eventuallyEq hev).mdifferentiableWithinAt

theorem maxproper_comp_disc_antiholo {p : Xt → X} {q : Yt → Y} {F : Xt → Yt} {f : X → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) (hps : Function.Surjective p)
    (hq : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E') q)
    (hF : Complex.IsAntiholomorphic E Xt E' Yt F) (hDesc : q ∘ F = f ∘ p)
    {Φ : ℂ → X} (hΦ : Φ ∈ Complex.holomorphicDiscs E X) :
    (fun u => f (Φ (conj u))) ∈ Complex.holomorphicDiscs E' Y := by
  intro z hz
  have hcz : conj z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [RCLike.norm_conj]
  have hΦu : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) Φ (conj z) :=
    hΦ.mdifferentiableAt (Metric.isOpen_ball.mem_nhds hcz)
  obtain ⟨s, hs, hsp⟩ := maxproper_local_section hp hps (Φ (conj z))
  have hφ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun v => s (Φ v)) (conj z) := hs.comp _ hΦu
  have h0 := maxproper_antiholo_comp (F := F) (φ := fun v => s (Φ v)) (z := z) (hF _) hφ
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E') (fun v => q (F (s (Φ (conj v))))) z :=
    (hq _).comp z h0
  have hev : (fun v => f (Φ (conj v))) =ᶠ[𝓝 z] fun v => q (F (s (Φ (conj v)))) := by
    have hc : ContinuousAt (fun v : ℂ => Φ (conj v)) z :=
      ContinuousAt.comp (f := fun v : ℂ => conj v) (g := Φ) hΦu.continuousAt
        Complex.continuous_conj.continuousAt
    filter_upwards [hc.eventually hsp] with v hv
    have := congrFun hDesc (s (Φ (conj v)))
    simp only [Function.comp_apply] at this
    rw [this, hv]
  exact (h1.congr_of_eventuallyEq hev).mdifferentiableWithinAt

/-- The Kobayashi distance contraction along a holomorphic disc, valid for descents of
holomorphic or antiholomorphic lifts. -/
theorem maxproper_kobayashi_le {p : Xt → X} {q : Yt → Y} {F : Xt → Yt} {f : X → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) (hps : Function.Surjective p)
    (hq : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E') q)
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F ∨ Complex.IsAntiholomorphic E Xt E' Yt F)
    (hDesc : q ∘ F = f ∘ p)
    {Φ : ℂ → X} (hΦ : Φ ∈ Complex.holomorphicDiscs E X) {s : ℝ} (hs : |s| < 1) :
    Complex.kobayashiManifoldDist E' Y (f (Φ 0)) (f (Φ (s : ℂ))) ≤
      ENNReal.ofReal (Real.artanh |s|) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hsb : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have hd : TauCeti.hyperbolicDist 0 (s : ℂ) = Real.artanh |s| := by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, Complex.norm_real,
      Real.norm_eq_abs]
  rcases hF with hF | hF
  · have hdisc := maxproper_comp_disc_holo hp hps hq hF hDesc hΦ
    have := Complex.lempertFun_le hdisc h0 hsb
    rw [hd] at this
    exact (Complex.kobayashiManifoldDist_le_lempertFun _ _).trans this
  · have hdisc := maxproper_comp_disc_antiholo hp hps hq hF hDesc hΦ
    have := Complex.lempertFun_le hdisc h0 hsb
    simp only [map_zero, Complex.conj_ofReal] at this
    rw [hd] at this
    exact (Complex.kobayashiManifoldDist_le_lempertFun _ _).trans this

end MaxproperKobayashi

section MaxproperBoundary

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

theorem maxproper_inclusion_isEmbedding (C : QPCompactification S) :
    Topology.IsEmbedding C.inclusion := C.interior_embedding

theorem maxproper_inclusion_injective (C : QPCompactification S) :
    Function.Injective C.inclusion := C.interior_embedding.injective

/-- In an SNC chart, the boundary is the union of the coordinate hyperplanes of the
incident components. -/
theorem maxproper_chart_boundary_iff {C : QPCompactification S} (B : C.SNCBoundary)
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart B.component pt) {y : C.analyticSpace}
    (hy : y ∈ ch.chart.source) :
    y ∈ C.boundary ↔
      ∃ j : {j : Fin B.numComponents // pt ∈ B.component j}, ch.chart y (ch.coordinate j) = 0 := by
  rw [B.boundary_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hpt : pt ∈ B.component j
    · exact ⟨⟨j, hpt⟩, (ch.component_eq ⟨j, hpt⟩ y).mp fun _ => hj⟩
    · exact absurd hy (Set.disjoint_left.mp (ch.absent j hpt) hj)
  · rintro ⟨j, hj⟩
    exact ⟨j.1, (ch.component_eq j y).mpr hj hy⟩

/-- The slice of an SNC chart in the coordinate direction `k₀` through the point with
coordinates `w`. -/
def maxproperSlice {C : QPCompactification S} {m : ℕ} {D : Fin m → Set C.analyticSpace}
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart D pt) (k₀ : Fin ch.reference.dim)
    (w : Fin ch.reference.dim → ℂ) (ζ : ℂ) : C.analyticSpace :=
  ch.chart.symm (Function.update w k₀ ζ)

/-- The interior point corresponding to a point of the slice. -/
def maxproperSliceInt {C : QPCompactification S} {m : ℕ} {D : Fin m → Set C.analyticSpace}
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart D pt) (k₀ : Fin ch.reference.dim)
    (w : Fin ch.reference.dim → ℂ) (ζ : ℂ) : M :=
  Function.invFun C.inclusion (maxproperSlice ch k₀ w ζ)

theorem maxproper_update_mem_ball {d : ℕ} {w : Fin d → ℂ} {ε : ℝ} (k₀ : Fin d)
    (hw : ‖w‖ < ε) {ζ : ℂ} (hζ : ‖ζ‖ < ε) :
    Function.update w k₀ ζ ∈ Metric.ball (0 : Fin d → ℂ) ε := by
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) hζ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
  intro i
  by_cases hi : i = k₀
  · subst hi; simpa using hζ
  · rw [Function.update_of_ne hi]
    exact lt_of_le_of_lt (norm_le_pi_norm w i) hw

theorem maxproper_slice_mem_source {C : QPCompactification S} {m : ℕ}
    {D : Fin m → Set C.analyticSpace}
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart D pt) (k₀ : Fin ch.reference.dim)
    {w : Fin ch.reference.dim → ℂ} {ε : ℝ} (hε : Metric.ball (0 : Fin ch.reference.dim → ℂ) ε ⊆ ch.chart.target)
    (hw : ‖w‖ < ε) {ζ : ℂ} (hζ : ‖ζ‖ < ε) :
    maxproperSlice ch k₀ w ζ ∈ ch.chart.source ∧
      ch.chart (maxproperSlice ch k₀ w ζ) = Function.update w k₀ ζ :=
  ⟨ch.chart.map_target (hε (maxproper_update_mem_ball k₀ hw hζ)),
    ch.chart.right_inv (hε (maxproper_update_mem_ball k₀ hw hζ))⟩

theorem maxproper_slice_mem_range {C : QPCompactification S} (B : C.SNCBoundary)
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart B.component pt) (k₀ : Fin ch.reference.dim)
    {w : Fin ch.reference.dim → ℂ} {ε : ℝ}
    (hε : Metric.ball (0 : Fin ch.reference.dim → ℂ) ε ⊆ ch.chart.target)
    (hw : ‖w‖ < ε)
    (hw0 : ∀ j : {j : Fin B.numComponents // pt ∈ B.component j}, w (ch.coordinate j) ≠ 0)
    {ζ : ℂ} (hζ : ‖ζ‖ < ε) (hζ0 : ζ ≠ 0) :
    maxproperSlice ch k₀ w ζ ∈ Set.range C.inclusion := by
  obtain ⟨hsrc, hval⟩ := maxproper_slice_mem_source ch k₀ hε hw hζ
  by_contra hcon
  have hb : maxproperSlice ch k₀ w ζ ∈ C.boundary := hcon
  obtain ⟨j, hj⟩ := (maxproper_chart_boundary_iff B ch hsrc).mp hb
  rw [hval] at hj
  by_cases hjk : ch.coordinate j = k₀
  · rw [hjk, Function.update_self] at hj
    exact hζ0 hj
  · rw [Function.update_of_ne hjk] at hj
    exact hw0 j hj

theorem maxproper_slice_zero_mem_boundary {C : QPCompactification S} (B : C.SNCBoundary)
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart B.component pt)
    (j₀ : {j : Fin B.numComponents // pt ∈ B.component j})
    {w : Fin ch.reference.dim → ℂ} {ε : ℝ}
    (hε : Metric.ball (0 : Fin ch.reference.dim → ℂ) ε ⊆ ch.chart.target)
    (hw : ‖w‖ < ε) :
    maxproperSlice ch (ch.coordinate j₀) w 0 ∉ Set.range C.inclusion := by
  have hε0 : 0 < ε := lt_of_le_of_lt (norm_nonneg _) hw
  obtain ⟨hsrc, hval⟩ := maxproper_slice_mem_source ch (ch.coordinate j₀) hε hw
    (ζ := 0) (by simpa using hε0)
  have hb : maxproperSlice ch (ch.coordinate j₀) w 0 ∈ C.boundary :=
    (maxproper_chart_boundary_iff B ch hsrc).mpr ⟨j₀, by rw [hval, Function.update_self]⟩
  exact hb

theorem maxproper_sliceInt_inclusion {C : QPCompactification S} {m : ℕ}
    {D : Fin m → Set C.analyticSpace}
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart D pt) (k₀ : Fin ch.reference.dim)
    (w : Fin ch.reference.dim → ℂ) {ζ : ℂ}
    (h : maxproperSlice ch k₀ w ζ ∈ Set.range C.inclusion) :
    C.inclusion (maxproperSliceInt ch k₀ w ζ) = maxproperSlice ch k₀ w ζ :=
  Function.invFun_eq h

theorem maxproper_sliceInt_self {C : QPCompactification S} {m : ℕ}
    {D : Fin m → Set C.analyticSpace}
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart D pt) (k₀ : Fin ch.reference.dim)
    {x : M} (hx : C.inclusion x ∈ ch.chart.source) :
    maxproperSliceInt ch k₀ (ch.chart (C.inclusion x)) (ch.chart (C.inclusion x) k₀) = x := by
  unfold maxproperSliceInt maxproperSlice
  rw [Function.update_eq_self, ch.chart.left_inv hx]
  exact Function.leftInverse_invFun (maxproper_inclusion_injective C) x

end MaxproperBoundary

section MaxproperBoundaryHolo

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

theorem maxproper_update_differentiableAt {d : ℕ} (w : Fin d → ℂ) (k₀ : Fin d) (ζ : ℂ) :
    DifferentiableAt ℂ (fun ζ' : ℂ => Function.update w k₀ ζ') ζ := by
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = k₀
  · subst hi; simp
  · simp [Function.update_of_ne hi]

/-- The slice is holomorphic as a map to the ambient projective space. -/
theorem maxproper_slice_ambient_mdifferentiableAt {C : QPCompactification S} {m : ℕ}
    {D : Fin m → Set C.analyticSpace} {pt : C.analyticSpace} (ch : C.SNCBoundaryChart D pt)
    (k₀ : Fin ch.reference.dim) (w : Fin ch.reference.dim → ℂ) {ζ : ℂ}
    (hζ : Function.update w k₀ ζ ∈ ch.chart.target) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin C.N → ℂ)
      (fun ζ' => (maxproperSlice ch k₀ w ζ').val) ζ := by
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin ch.reference.dim → ℂ) 𝓘(ℂ, Fin C.N → ℂ)
      (C.ambientMap ∘ ch.chart.symm) (Function.update w k₀ ζ) :=
    (ch.inverse_holomorphic _ hζ).mdifferentiableAt (ch.chart.open_target.mem_nhds hζ)
  have h2 := maxproper_update_differentiableAt w k₀ ζ
  exact h1.comp ζ h2.mdifferentiableAt

/-- The interior slice is holomorphic on the punctured disc. -/
theorem maxproper_sliceInt_mdifferentiableAt {C : QPCompactification S} (B : C.SNCBoundary)
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart B.component pt) (k₀ : Fin ch.reference.dim)
    {w : Fin ch.reference.dim → ℂ} {ε : ℝ}
    (hε : Metric.ball (0 : Fin ch.reference.dim → ℂ) ε ⊆ ch.chart.target)
    (hw : ‖w‖ < ε)
    (hw0 : ∀ j : {j : Fin B.numComponents // pt ∈ B.component j}, w (ch.coordinate j) ≠ 0)
    {ζ : ℂ} (hζ : ‖ζ‖ < ε) (hζ0 : ζ ≠ 0) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (maxproperSliceInt ch k₀ w) ζ := by
  let U : TopologicalSpace.Opens ℂ :=
    ⟨Metric.ball (0 : ℂ) ε \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hU : ∀ z : U, ‖z.val‖ < ε ∧ z.val ≠ 0 := fun z => ⟨mem_ball_zero_iff.mp z.2.1, z.2.2⟩
  let b : U → M := fun z => maxproperSliceInt ch k₀ w z.val
  have hb : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) b := by
    rw [C.interior_test_holomorphic b]
    intro z
    have hz := hU z
    have heq : (fun y : U => (C.inclusion (b y)).val) =
        (fun ζ' => (maxproperSlice ch k₀ w ζ').val) ∘ (Subtype.val : U → ℂ) := by
      funext y
      have hy := hU y
      simp only [b, Function.comp_apply]
      rw [maxproper_sliceInt_inclusion ch k₀ w
        (maxproper_slice_mem_range B ch k₀ hε hw hw0 hy.1 hy.2)]
    show MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin C.N → ℂ) (fun y : U => (C.inclusion (b y)).val) z
    rw [heq, TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff]
    exact maxproper_slice_ambient_mdifferentiableAt ch k₀ w
      (hε (maxproper_update_mem_ball k₀ hw hz.1))
  have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
      ((maxproperSliceInt ch k₀ w) ∘ (Subtype.val : U → ℂ))
      ⟨ζ, mem_ball_zero_iff.mpr hζ, hζ0⟩ := hb _
  exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mp h3

end MaxproperBoundaryHolo

section MaxproperBoundaryDisk

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The boundary disc through a point near the boundary. -/
theorem maxproper_exists_boundaryDisk {C : QPCompactification S} (B : C.SNCBoundary)
    {pt : C.analyticSpace} (ch : C.SNCBoundaryChart B.component pt)
    (j₀ : {j : Fin B.numComponents // pt ∈ B.component j})
    {w : Fin ch.reference.dim → ℂ} {ε : ℝ}
    (hε : Metric.ball (0 : Fin ch.reference.dim → ℂ) ε ⊆ ch.chart.target)
    (hw : ‖w‖ < ε / 2)
    (hw0 : ∀ j : {j : Fin B.numComponents // pt ∈ B.component j}, w (ch.coordinate j) ≠ 0) :
    ∃ a : AnalyticBoundaryDisk C, ∀ z : LocalMonodromyDisc 1,
      a.restriction z =
        maxproperSliceInt ch (ch.coordinate j₀) w (2 * w (ch.coordinate j₀) * z.val) := by
  set k₀ := ch.coordinate j₀ with hk₀
  have hε0 : 0 < ε := by linarith [norm_nonneg w]
  have hwε : ‖w‖ < ε := by linarith [norm_nonneg w]
  have hk : ‖w k₀‖ < ε / 2 := lt_of_le_of_lt (norm_le_pi_norm w k₀) hw
  have hk0 : w k₀ ≠ 0 := hw0 j₀
  have hscale : ∀ z : ℂ, ‖z‖ < 1 → ‖2 * w k₀ * z‖ < ε := by
    intro z hz
    rw [norm_mul, norm_mul, Complex.norm_two]
    nlinarith [norm_nonneg (w k₀), norm_nonneg z]
  have hscale0 : ∀ z : ℂ, z ≠ 0 → 2 * w k₀ * z ≠ 0 := fun z hz =>
    mul_ne_zero (mul_ne_zero two_ne_zero hk0) hz
  have hd : ∀ z : ℂ, DifferentiableAt ℂ (fun ζ : ℂ => 2 * w k₀ * ζ) z := fun z => by fun_prop
  refine ⟨{ disk := fun z => maxproperSlice ch k₀ w (2 * w k₀ * z.val)
            disk_holomorphic := ?_
            punctured := fun z => maxproperSliceInt ch k₀ w (2 * w k₀ * z.val)
            holomorphic := ?_
            agrees := ?_
            center_outside := ?_ }, fun z => rfl⟩
  · refine fun z => ?_
    have hz : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.2
    have h1 := maxproper_slice_ambient_mdifferentiableAt ch k₀ w
      (hε (maxproper_update_mem_ball k₀ hwε (hscale z.val hz)))
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin C.N → ℂ)
        (fun ζ : ℂ => (maxproperSlice ch k₀ w (2 * w k₀ * ζ)).val) z.val :=
      h1.comp z.val (hd z.val).mdifferentiableAt
    exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mpr h3
  · refine fun z => ?_
    have hz : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.2.1
    have hz0 : z.val ≠ 0 := z.2.2
    have h1 := maxproper_sliceInt_mdifferentiableAt B ch k₀ hε hwε hw0 (hscale z.val hz)
      (hscale0 z.val hz0)
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
        (fun ζ : ℂ => maxproperSliceInt ch k₀ w (2 * w k₀ * ζ)) z.val :=
      h1.comp z.val (hd z.val).mdifferentiableAt
    exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.mpr h3
  · intro z
    have hz : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.2.1
    have hz0 : z.val ≠ 0 := z.2.2
    exact maxproper_sliceInt_inclusion ch k₀ w
      (maxproper_slice_mem_range B ch k₀ hε hwε hw0 (hscale z.val hz) (hscale0 z.val hz0))
  · have h0 : (2 * w k₀ * (maximalityDiskCenter : unitDiskOpen).val) = 0 := by
      simp [maximalityDiskCenter]
    show maxproperSlice ch k₀ w (2 * w k₀ * (maximalityDiskCenter : unitDiskOpen).val) ∉ _
    rw [h0]
    exact maxproper_slice_zero_mem_boundary B ch j₀ hε hwε

end MaxproperBoundaryDisk

section MaxproperBoundaryNhd

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- Near a boundary point of an SNC compactification, every interior point lies on the
meridian of a boundary disc, and that meridian is the image of a short real segment under a
holomorphic disc of the interior. -/
theorem maxproper_boundary_disc {C : QPCompactification S} (B : C.SNCBoundary)
    {pt : C.analyticSpace} (hpt : pt ∈ C.boundary) {R : ℝ} (hR : 0 < R) :
    ∃ N ∈ 𝓝 pt, ∀ x : M, C.inclusion x ∈ N →
      ∃ (a : AnalyticBoundaryDisk C) (Φ : ℂ → M), Φ ∈ Complex.holomorphicDiscs E M ∧
        a.restriction (localMeridianPoint 1 zero_lt_one) = x ∧ Φ 0 = x ∧
        ∀ t : unitInterval, a.restriction (localPositiveMeridian 1 zero_lt_one t) =
          Φ (((2 * Real.pi * (t : ℝ) / R : ℝ) : ℂ)) := by
  obtain ⟨ch⟩ := B.localChart pt hpt
  have hptU : pt ∈ ⋃ j, B.component j := B.boundary_eq ▸ hpt
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hptU
  let j₀ : {j : Fin B.numComponents // pt ∈ B.component j} := ⟨j, hj⟩
  set k₀ := ch.coordinate j₀ with hk₀
  have h0t : (0 : Fin ch.reference.dim → ℂ) ∈ ch.chart.target :=
    ch.center_zero ▸ ch.chart.map_source ch.center_mem
  obtain ⟨ε, hε0, hε⟩ := Metric.isOpen_iff.mp ch.chart.open_target 0 h0t
  set r₁ := ε * Real.exp (-R) / 2 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hexp1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr₁ε : r₁ ≤ ε / 2 := by
    rw [hr₁]; nlinarith
  refine ⟨ch.chart.source ∩ ch.chart ⁻¹' Metric.ball 0 r₁, ?_, ?_⟩
  · refine Filter.inter_mem (ch.chart.open_source.mem_nhds ch.center_mem) ?_
    have := (ch.chart.continuousAt ch.center_mem).preimage_mem_nhds
      (Metric.ball_mem_nhds (ch.chart pt) hr₁0)
    rwa [ch.center_zero] at this
  · intro x hx
    obtain ⟨hxs, hxb⟩ := hx
    set w := ch.chart (C.inclusion x) with hw
    have hwr : ‖w‖ < r₁ := mem_ball_zero_iff.mp hxb
    have hw2 : ‖w‖ < ε / 2 := lt_of_lt_of_le hwr hr₁ε
    have hwε : ‖w‖ < ε := by linarith
    have hw0 : ∀ j : {j : Fin B.numComponents // pt ∈ B.component j},
        w (ch.coordinate j) ≠ 0 := by
      intro j hj0
      have : C.inclusion x ∈ C.boundary :=
        (maxproper_chart_boundary_iff B ch hxs).mpr ⟨j, hj0⟩
      exact this ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := maxproper_exists_boundaryDisk B ch j₀ hε hw2 hw0
    have hself : maxproperSliceInt ch k₀ w (w k₀) = x := maxproper_sliceInt_self ch k₀ hxs
    refine ⟨a, fun u => maxproperSliceInt ch k₀ w (w k₀ * Complex.exp (Complex.I * R * u)),
      ?_, ?_, ?_, ?_⟩
    · intro u hu
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      have hk : ‖w k₀‖ < r₁ := lt_of_le_of_lt (norm_le_pi_norm w k₀) hwr
      have hnorm : ‖w k₀ * Complex.exp (Complex.I * R * u)‖ < ε := by
        rw [norm_mul, Complex.norm_exp]
        have hre : (Complex.I * R * u).re ≤ R := by
          have h1 : (Complex.I * R * u).re = -(R * u.im) := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [h1]
          have him : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
          nlinarith [abs_le.mp him]
        have hexp : Real.exp (Complex.I * R * u).re ≤ Real.exp R := Real.exp_le_exp.mpr hre
        have hexpR : 0 < Real.exp R := Real.exp_pos R
        calc ‖w k₀‖ * Real.exp (Complex.I * R * u).re ≤ ‖w k₀‖ * Real.exp R := by gcongr
          _ < r₁ * Real.exp R := by gcongr
          _ = ε / 2 := by
            rw [hr₁, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]; simp
          _ < ε := by linarith
      have hne : w k₀ * Complex.exp (Complex.I * R * u) ≠ 0 :=
        mul_ne_zero (hw0 j₀) (Complex.exp_ne_zero _)
      have h1 := maxproper_sliceInt_mdifferentiableAt B ch k₀ hε hwε hw0 hnorm hne
      have h2 : DifferentiableAt ℂ (fun u : ℂ => w k₀ * Complex.exp (Complex.I * R * u)) u := by
        fun_prop
      exact (h1.comp u h2.mdifferentiableAt).mdifferentiableWithinAt
    · rw [ha]
      have h2 : (2 * w k₀ * (localMeridianPoint 1 zero_lt_one).val) = w k₀ := by
        have : (localMeridianPoint 1 zero_lt_one).val = ((1 / 2 : ℝ) : ℂ) := rfl
        rw [this]; push_cast; ring
      rw [h2]; exact hself
    · simp only [mul_zero, Complex.exp_zero, mul_one]; exact hself
    · intro t
      rw [ha]
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have e1 : Complex.I * (R : ℂ) * (((2 * Real.pi * (t : ℝ) / R : ℝ)) : ℂ) =
          ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp
      have e2 : (localPositiveMeridian 1 zero_lt_one t).val = ((1 / 2 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := rfl
      show maxproperSliceInt ch k₀ w _ = maxproperSliceInt ch k₀ w _
      rw [e1, e2]
      congr 1
      push_cast; ring

end MaxproperBoundaryNhd


/-- An equivariant holomorphic or antiholomorphic map of universal covers induces
 a proper map if the source representation is maximal for the chosen projective
 compactification and the target is Kobayashi hyperbolic.

 The deck homomorphism represents the fundamental-group homomorphism via the
 universal-cover monodromy equivalences to the opposite deck groups (and inversion).
 The library's `PaperLib.Topology.CoveringOrbitConfigurationSpace.liftDeckHom` and its
 equivariance and uniqueness lemmas only apply to configuration-space targets,
 not to arbitrary hyperbolic manifolds.

 In the antiholomorphic case, conjugating the disk parameter gives the distance
 comparison at the level of `Complex.lempertFun_def`, which extends to the
 Kobayashi distance by `Complex.le_kobayashiManifoldDist_of_le_lempertFun`. -/
theorem isProperMap_of_maximal_equivariant_lift
    {E Xtilde G : Type} {E' Ytilde H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace Xtilde] [ChartedSpace E Xtilde]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Xtilde]
    [T2Space Xtilde] [SimplyConnectedSpace Xtilde]
    [TopologicalSpace Ytilde] [ChartedSpace E' Ytilde]
    [IsManifold (modelWithCornersSelf ℂ E') ⊤ Ytilde]
    [T2Space Ytilde] [SimplyConnectedSpace Ytilde]
    [Group G] [Group H] [MulAction G Xtilde] [MulAction H Ytilde]
    [ChartedSpace E (orbitRel.Quotient G Xtilde)]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ (orbitRel.Quotient G Xtilde)]
    [T2Space (orbitRel.Quotient G Xtilde)] [ConnectedSpace (orbitRel.Quotient G Xtilde)]
    [ChartedSpace E' (orbitRel.Quotient H Ytilde)]
    [IsManifold (modelWithCornersSelf ℂ E') ⊤ (orbitRel.Quotient H Ytilde)]
    [T2Space (orbitRel.Quotient H Ytilde)] [ConnectedSpace (orbitRel.Quotient H Ytilde)]
    (hp : IsQuotientCoveringMap (Quotient.mk (orbitRel G Xtilde)) G)
    (hq : IsQuotientCoveringMap (Quotient.mk (orbitRel H Ytilde)) H)
    (hpHol : IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) ⊤
      (Quotient.mk (orbitRel G Xtilde)))
    (hqHol : IsLocalDiffeomorph (modelWithCornersSelf ℂ E') (modelWithCornersSelf ℂ E') ⊤
      (Quotient.mk (orbitRel H Ytilde)))
    {S : SmoothQuasiProjectiveStructure E (orbitRel.Quotient G Xtilde)}
    (C : QPCompactification S) (ρ : G →* H) (x₀ : Xtilde)
    (hMax : C.IsMaximal (x₀ := Quotient.mk (orbitRel G Xtilde) x₀)
      (ρ.comp ((hp.fundamentalGroupEquiv ⟨x₀, rfl⟩).trans
        (MulEquiv.inv' G).symm).toMonoidHom))
    (hY : Complex.IsKobayashiHyperbolic E' (orbitRel.Quotient H Ytilde))
    (F : Xtilde → Ytilde) (f : orbitRel.Quotient G Xtilde → orbitRel.Quotient H Ytilde)
    (hF : MDifferentiable (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E') F ∨
      Complex.IsAntiholomorphic E Xtilde E' Ytilde F)
    (hEquiv : ∀ (g : G) (x : Xtilde), F (g • x) = ρ g • F x)
    (hDesc : Quotient.mk (orbitRel H Ytilde) ∘ F = f ∘ Quotient.mk (orbitRel G Xtilde)) :
    IsProperMap f := by
  classical
  have hps : Function.Surjective (Quotient.mk (orbitRel G Xtilde)) := fun x => Quotient.exists_rep x
  have hFcont : Continuous F := by
    rcases hF with hF | hF
    · exact hF.continuous
    · exact continuous_iff_continuousAt.mpr fun x => (hF x).1.continuousAt
  have hfcont : Continuous f := by
    rw [hp.toIsQuotientMap.continuous_iff, ← hDesc]
    exact hq.continuous.comp hFcont
  obtain ⟨C', -, ⟨B⟩⟩ := S.exists_smooth_snc_compactification
  have hMax' := QPCompactification.isMaximal_independent C C' _ hMax
  have hdeck := (isMaximalForAnalyticInclusion_deck_iff C' hp _ ⟨x₀, rfl⟩).mp hMax'
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hfcont, fun 𝒰 y h𝒰 => ?_⟩
  have hpt : Filter.map C'.inclusion (𝒰 : Filter _) ≤ 𝓝 (𝒰.map C'.inclusion).lim :=
    (𝒰.map C'.inclusion).le_nhds_lim
  set pt := (𝒰.map C'.inclusion).lim with hptdef
  by_cases hmem : pt ∈ Set.range C'.inclusion
  · obtain ⟨x, hx⟩ := hmem
    have h𝒰x : (𝒰 : Filter _) ≤ 𝓝 x := by
      rw [(maxproper_inclusion_isEmbedding C').isInducing.nhds_eq_comap, hx]
      exact Filter.map_le_iff_le_comap.mp hpt
    exact ⟨x, tendsto_nhds_unique ((hfcont.tendsto x).mono_left h𝒰x) h𝒰, h𝒰x⟩
  · exfalso
    have hptb : pt ∈ C'.boundary := hmem
    obtain ⟨U, hUo, hyU, hU⟩ := maxproper_lift_closed hq.isCoveringMap y
    obtain ⟨δ, hδ0, hδ⟩ := (kobayashiManifoldDist_nhds_hasBasis E' _ hY y).mem_iff.mp
      (hUo.mem_nhds hyU)
    have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ0.ne'
    obtain ⟨η, hη0, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < δ / 2 := by
      obtain ⟨r, hr0, hrδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ2
      refine ⟨r, by exact_mod_cast hr0, ?_⟩
      simpa using hrδ
    have hτ0 : 0 < Real.tanh η := by
      have := Real.tanh_strictMono hη0
      rwa [Real.tanh_zero] at this
    have hτ1 : Real.tanh η < 1 := Real.tanh_lt_one η
    set τ := Real.tanh η with hτ
    have hR : 0 < 2 * Real.pi / τ := by positivity
    obtain ⟨N, hN, hNprop⟩ := maxproper_boundary_disc B hptb hR
    have hev1 : ∀ᶠ x in (𝒰 : Filter _), C'.inclusion x ∈ N := hpt hN
    have hev2 : ∀ᶠ x in (𝒰 : Filter _),
        Complex.kobayashiManifoldDist E' _ y (f x) < δ / 2 :=
      h𝒰 ((kobayashiManifoldDist_nhds_hasBasis E' _ hY y).mem_of_mem hδ2)
    obtain ⟨x, hxN, hxδ⟩ := (hev1.and hev2).exists
    obtain ⟨a, Φ, hΦ, hax, hΦ0, hΦt⟩ := hNprop x hxN
    obtain ⟨xt, hxt⟩ := hps x
    let e : {m : Xtilde // Quotient.mk (orbitRel G Xtilde) m =
        a.restriction (localMeridianPoint 1 zero_lt_one)} := ⟨xt, hxt.trans hax.symm⟩
    have hρg : ρ (localMonodromy hp zero_lt_one a.restriction e) ≠ 1 := by
      have := hdeck a e
      simpa [maximalityDeckRepresentation] using this
    apply hρg
    have hΓ1 : localMonodromy hp zero_lt_one a.restriction e • xt =
        localMeridianLift hp zero_lt_one a.restriction e 1 :=
      localMonodromy_smul_eq_endpoint hp zero_lt_one a.restriction e
    set g := localMonodromy hp zero_lt_one a.restriction e with hg
    set Γ := localMeridianLift hp zero_lt_one a.restriction e with hΓ
    have hΓlift : ∀ s, Quotient.mk (orbitRel G Xtilde) (Γ s) =
        a.restriction (localPositiveMeridian 1 zero_lt_one s) := by
      intro s
      have := hp.isCoveringMap.liftPath_lifts
        ((localPositiveMeridian 1 zero_lt_one).map a.restriction.continuous) e
        (((localPositiveMeridian 1 zero_lt_one).map a.restriction.continuous).source.trans
          e.property.symm)
      exact congrFun this s
    have hΓ0 : Γ 0 = xt := hp.isCoveringMap.liftPath_zero
      ((localPositiveMeridian 1 zero_lt_one).map a.restriction.continuous) e
      (((localPositiveMeridian 1 zero_lt_one).map a.restriction.continuous).source.trans
        e.property.symm)
    let c : C(unitInterval, Ytilde) := ⟨fun s => F (Γ s), hFcont.comp Γ.continuous⟩
    have hqc : ∀ s, Quotient.mk (orbitRel H Ytilde) (c s) =
        f (a.restriction (localPositiveMeridian 1 zero_lt_one s)) := by
      intro s
      have := congrFun hDesc (Γ s)
      simp only [Function.comp_apply] at this
      rw [← hΓlift s]; exact this
    have hcU : ∀ s, Quotient.mk (orbitRel H Ytilde) (c s) ∈ U := by
      intro s
      rw [hqc s, hΦt s]
      apply hδ
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have hval : 2 * Real.pi * (s : ℝ) / (2 * Real.pi / τ) = (s : ℝ) * τ := by
        field_simp
      have habs : |2 * Real.pi * (s : ℝ) / (2 * Real.pi / τ)| = (s : ℝ) * τ := by
        rw [hval, abs_of_nonneg (mul_nonneg hs0 hτ0.le)]
      have hle : (s : ℝ) * τ ≤ τ := by nlinarith
      have hlt : |2 * Real.pi * (s : ℝ) / (2 * Real.pi / τ)| < 1 := by
        rw [habs]; linarith
      have hk := maxproper_kobayashi_le hpHol hps (hqHol.mdifferentiable (by simp)) hF hDesc hΦ hlt
      rw [hΦ0, habs] at hk
      have hart : Real.artanh ((s : ℝ) * τ) ≤ η := by
        have := Real.artanh_le_artanh (x := (s : ℝ) * τ) (y := τ)
          (by nlinarith) hτ1 hle
        rwa [hτ, Real.artanh_tanh] at this
      show Complex.kobayashiManifoldDist E' _ y (f (Φ _)) < δ
      calc Complex.kobayashiManifoldDist E' _ y
              (f (Φ ((2 * Real.pi * (s : ℝ) / (2 * Real.pi / τ) : ℝ) : ℂ)))
          ≤ Complex.kobayashiManifoldDist E' _ y (f x) +
            Complex.kobayashiManifoldDist E' _ (f x)
              (f (Φ ((2 * Real.pi * (s : ℝ) / (2 * Real.pi / τ) : ℝ) : ℂ))) :=
            Complex.kobayashiManifoldDist_triangle _ _ _
        _ < δ / 2 + δ / 2 :=
            ENNReal.add_lt_add hxδ
              (lt_of_le_of_lt (hk.trans (ENNReal.ofReal_le_ofReal hart)) hηδ)
        _ = δ := ENNReal.add_halves δ
    have h01 : Quotient.mk (orbitRel H Ytilde) (c 0) = Quotient.mk (orbitRel H Ytilde) (c 1) := by
      rw [hqc 0, hqc 1, Path.source, Path.target]
    have hc01 : c 0 = c 1 := hU c hcU h01
    have h3 : F xt = ρ g • F xt := by
      have h4 : F (Γ 0) = F (Γ 1) := hc01
      rw [hΓ0, ← hΓ1, hEquiv] at h4
      exact h4
    have hcancel := hq.isCancelSMul
    exact IsCancelSMul.right_cancel (ρ g) 1 (F xt) (by rw [one_smul]; exact h3.symm)