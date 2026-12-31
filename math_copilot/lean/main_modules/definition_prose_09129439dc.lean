-- definition_prose_09129439dc: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_09129439dc_4874bd20) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open AlgebraicGeometry TopologicalSpace MeasureTheory TauCeti Manifold
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}
  {P : C.PoincareKahlerInput N}

/-- Scalars from the height constant, normal derivative normalization, and squared
frame length in product coordinates. -/
structure PoincareTubeScalars where
  c₀ : ℝ
  a₀ : ℂ → ℂ
  weight : ℂ × ℂ → ℝ

/-- The reciprocal of the squared length of the local frame. -/
noncomputable def PoincareTubeScalars.b (D : PoincareTubeScalars) (p : ℂ × ℂ) : ℝ :=
  (D.weight p)⁻¹

noncomputable def PoincareTubeScalars.logBaseB (D : PoincareTubeScalars) (u : ℂ) : ℝ :=
  Real.log (D.b (u, 0))

/-- The mixed coordinate derivative in complex dimension one. -/
noncomputable def PoincareTubeScalars.kappa (D : PoincareTubeScalars) (u : ℂ) : ℝ :=
  (leviForm D.logBaseB u 1 1).re

noncomputable def PoincareTubeScalars.A (D : PoincareTubeScalars) (u : ℂ) : ℝ :=
  D.c₀ + Real.log (Complex.normSq (D.a₀ u)) + D.logBaseB u

noncomputable def PoincareTubeScalars.ell (D : PoincareTubeScalars) (u : ℂ) (t : ℝ) : ℝ :=
  2 * t + D.A u

theorem PoincareTubeScalars.ell_eq (D : PoincareTubeScalars)
    (u : ℂ) (t : ℝ) : D.ell u t = 2 * t + D.A u := rfl

theorem PoincareTubeScalars.kappa_eq (D : PoincareTubeScalars)
    (u : ℂ) : D.kappa u = (leviForm (fun z => Real.log (D.b (z, 0))) u 1 1).re := rfl

/-- A relatively compact product patch and a local holomorphic frame of the
actual divisor line used in the height. The closure of the base avoids the crossing
points, but it need not avoid the sources of the crossing bidisk charts. -/
structure PoincareTubeCoordinates (K : C.PoincareKahler P) (j : Fin B.numComponents)
    (Ω : Set ℂ) where
  isOpen_base : IsOpen Ω
  compact_base : IsCompact (closure Ω)
  center : B.component j
  chart : OpenPartialHomeomorph (B.component j) ℂ
  holo : letI := N.componentCharts j
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart chart.source
  holo_inv : letI := N.componentCharts j
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart.symm chart.target
  base_target : closure Ω ⊆ chart.target
  base_tube : letI := N.ambientCharts; letI := N.componentCharts j
    chart.symm '' closure Ω ⊆ ((N.tube j).base center : Set (B.component j))
  base_smooth : ∀ u ∈ Ω, chart.symm u ∈ B.smoothComponent j
  closure_base_smooth : chart.symm '' closure Ω ⊆ (B.smoothComponent j : Set (B.component j))
  frameIndex : letI := N.ambientCharts
    (P.sectionNorm j).line.Index
  patchRadius : ℝ
  patchRadius_pos : 0 < patchRadius
  patchRadius_lt_one : patchRadius < 1
  frame_covers : letI := N.ambientCharts; letI := N.componentCharts j
    (fun p : ℂ × ℂ => (N.tube j).productChart center (chart.symm p.1, p.2)) ''
      (closure Ω ×ˢ Metric.closedBall (0 : ℂ) patchRadius) ⊆
      (P.sectionNorm j).line.domain frameIndex
  lambda : ℂ → ℝ
  metric_eq : letI := N.componentCharts j; letI := N.componentComplex j
    ∀ (u : ℂ) (_hu : u ∈ Ω) (x : B.smoothComponent j), x.1 = chart.symm u →
      0 < lambda u ∧ ∀ v w : ℂ,
        let d (v : ℂ) : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => chart.symm z) u v
        (K.curvePair j).metric.inner x (d v) (d w) = lambda u * (star v * w).re

variable {K : C.PoincareKahler P} {j : Fin B.numComponents} {Ω : Set ℂ}

/-- The product map in the two complex coordinates. -/
noncomputable def PoincareTubeCoordinates.point (D : PoincareTubeCoordinates K j Ω)
    (p : ℂ × ℂ) : C.analyticSpace :=
  letI := N.ambientCharts
  letI := N.componentCharts j
  (N.tube j).productChart D.center (D.chart.symm p.1, p.2)

/-- The coefficient of the defining section in the chosen frame, pulled back
by the product chart. -/
noncomputable def PoincareTubeCoordinates.zetaInCoordinates (D : PoincareTubeCoordinates K j Ω)
    (p : ℂ × ℂ) : ℂ :=
  letI := N.ambientCharts
  (P.sectionNorm j).equation D.frameIndex (D.point p)

/-- The reciprocal of the first normal Taylor coefficient. -/
noncomputable def PoincareTubeCoordinates.a₀ (D : PoincareTubeCoordinates K j Ω)
    (u : ℂ) : ℂ :=
  (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) D.zetaInCoordinates (u, 0) (0, 1))⁻¹

/-- Relative remainder off the divisor, extended by zero on the zero section. -/
noncomputable def PoincareTubeCoordinates.ε (D : PoincareTubeCoordinates K j Ω)
    (p : ℂ × ℂ) : ℂ :=
  if p.2 = 0 then 0 else D.a₀ p.1 * D.zetaInCoordinates p / p.2 - 1

/-- The scalar data of the actual product patch, in its chosen frame. -/
noncomputable def PoincareTubeCoordinates.scalars (D : PoincareTubeCoordinates K j Ω) :
    PoincareTubeScalars :=
  letI := N.ambientCharts
  { c₀ := P.c₀
    a₀ := D.a₀
    weight := (P.sectionNorm j).weight D.frameIndex ∘ D.point }

noncomputable abbrev PoincareTubeCoordinates.b (D : PoincareTubeCoordinates K j Ω) := D.scalars.b
noncomputable abbrev PoincareTubeCoordinates.logBaseB (D : PoincareTubeCoordinates K j Ω) :=
  D.scalars.logBaseB
noncomputable abbrev PoincareTubeCoordinates.kappa (D : PoincareTubeCoordinates K j Ω) :=
  D.scalars.kappa
noncomputable abbrev PoincareTubeCoordinates.A (D : PoincareTubeCoordinates K j Ω) := D.scalars.A
noncomputable abbrev PoincareTubeCoordinates.ell (D : PoincareTubeCoordinates K j Ω) := D.scalars.ell

open Set Filter

theorem tubeSmallClosedBall_09129439dc {V : Set ℂ} (hV : IsOpen V) {u : ℂ} (hu : u ∈ V)
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ r < η ∧ Metric.closedBall u r ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV u hu
  refine ⟨min δ η / 2, by positivity, ?_, ?_⟩
  · linarith [min_le_right δ η]
  · exact (Metric.closedBall_subset_ball (by linarith [min_le_left δ η])).trans hball

theorem tubeHermitianBilinear_09129439dc (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (d : ℂ →L[ℝ] ℂ)
    (hsymm : ∀ v w : ℂ, g v w = g w v)
    (hinv : ∀ v w : ℂ, g (Complex.I • v) (Complex.I • w) = g v w)
    (hd : d Complex.I = Complex.I • d 1) (v w : ℂ) :
    g (d v) (d w) = g (d 1) (d 1) * (star v * w).re := by
  have hdiag : g (d Complex.I) (d Complex.I) = g (d 1) (d 1) := by
    rw [hd, hinv]
  have hcross : g (d 1) (d Complex.I) = 0 := by
    have h := hinv (d 1) (d Complex.I)
    have hneg : Complex.I • d Complex.I = -d 1 := by
      rw [hd, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [← hd, hneg, map_neg, hsymm (d Complex.I) (d 1)] at h
    linarith
  have hcross' : g (d Complex.I) (d 1) = 0 := (hsymm ..).trans hcross
  have hexpand (z : ℂ) : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  calc
    g (d v) (d w) = g (d (v.re • 1 + v.im • Complex.I)) (d (w.re • 1 + w.im • Complex.I)) :=
      congrArg₂ (fun a b ↦ g (d a) (d b)) (hexpand v).symm (hexpand w).symm
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        hdiag, hcross, hcross', smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring

/-- On a prescribed base patch contained at radius zero in a single frame domain,
shrink only the normal radius to obtain product coordinates for the Poincaré data. -/
theorem PoincareTubeCoordinates.exists_of_base (K : C.PoincareKahler P)
    (j : Fin B.numComponents) (Ω : Set ℂ) (center : B.component j)
    (chart : OpenPartialHomeomorph (B.component j) ℂ)
    (_hopen : IsOpen Ω) (_hcompact : IsCompact (closure Ω))
    (_hholo : letI := N.componentCharts j
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart chart.source)
    (_hinv : letI := N.componentCharts j
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart.symm chart.target)
    (_htarget : closure Ω ⊆ chart.target)
    (_htube : letI := N.ambientCharts; letI := N.componentCharts j
      chart.symm '' closure Ω ⊆ ((N.tube j).base center : Set (B.component j)))
    (_hsmooth : chart.symm '' closure Ω ⊆ (B.smoothComponent j : Set (B.component j)))
    (i : letI := N.ambientCharts; (P.sectionNorm j).line.Index)
    (_hframe : letI := N.ambientCharts
      (fun u : ℂ => (chart.symm u : C.analyticSpace)) '' closure Ω ⊆
        (P.sectionNorm j).line.domain i) :
    ∃ D : PoincareTubeCoordinates K j Ω,
      D.center = center ∧ D.chart = chart ∧ D.frameIndex = i := by
  classical
  let ambientCharts := N.ambientCharts
  let componentCharts := N.componentCharts j
  let componentComplex := N.componentComplex j
  let tube := N.tube j
  let line := (P.sectionNorm j).line
  let baseDomain := chart.target ∩ chart.symm ⁻¹' (tube.base center : Set (B.component j))
  let coordDomain := baseDomain ×ˢ Metric.ball (0 : ℂ) 1
  let coord : ℂ × ℂ → B.component j × ℂ := fun p ↦ (chart.symm p.1, p.2)
  let point : ℂ × ℂ → C.analyticSpace := tube.productChart center ∘ coord
  have hopen : IsOpen coordDomain :=
    (chart.symm.isOpen_inter_preimage (tube.base center).isOpen).prod Metric.isOpen_ball
  have hcoord : ContinuousOn coord coordDomain := by
    have hfst : MapsTo Prod.fst coordDomain chart.target := fun _ hp ↦ hp.1.1
    exact (chart.symm.continuousOn.comp continuous_fst.continuousOn hfst).prodMk
      continuous_snd.continuousOn
  have hmaps : MapsTo coord coordDomain (tube.productChart center).source := by
    rw [tube.source_eq]
    exact fun _ hp ↦ ⟨hp.1.2, hp.2⟩
  have hpoint : ContinuousOn point coordDomain :=
    (tube.productChart center).continuousOn.comp hcoord hmaps
  let V := coordDomain ∩ point ⁻¹' line.domain i
  have hV : IsOpen V := hpoint.isOpen_inter_preimage hopen (line.isOpen_domain i)
  have hzero : closure Ω ×ˢ ({0} : Set ℂ) ⊆ V := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    have hb := _htube ⟨u, hu, rfl⟩
    have hz' : z = 0 := hz
    subst z
    refine ⟨⟨⟨_htarget hu, hb⟩, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
    change tube.productChart center (chart.symm u, 0) ∈ line.domain i
    rw [tube.zero_section _ _ hb]
    exact _hframe ⟨u, hu, rfl⟩
  obtain ⟨U, W, _, hW, hU, h0W, hUW⟩ := generalized_tube_lemma _hcompact isCompact_singleton hV hzero
  obtain ⟨r, hr, hrone, hrW⟩ := tubeSmallClosedBall_09129439dc hW (h0W rfl) zero_lt_one
  let pair := K.curvePair j
  let d (u : ℂ) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chart.symm u
  let scale (u : ℂ) : ℝ := if h : chart.symm u ∈ B.smoothComponent j then
    pair.metric.inner ⟨chart.symm u, h⟩ (d u 1) (d u 1) else 0
  refine ⟨{ isOpen_base := _hopen, compact_base := _hcompact, center := center, chart := chart
            holo := _hholo, holo_inv := _hinv, base_target := _htarget, base_tube := _htube
            base_smooth := fun u hu ↦ _hsmooth ⟨u, subset_closure hu, rfl⟩
            closure_base_smooth := _hsmooth, frameIndex := i, patchRadius := r
            patchRadius_pos := hr, patchRadius_lt_one := hrone
            frame_covers := ?_, lambda := scale, metric_eq := ?_ }, rfl, rfl, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hUW ⟨hU hp.1, hrW hp.2⟩).2
  · intro u hu x hx
    have hu' := _htarget (subset_closure hu)
    have hds := _hinv.mdifferentiableAt (chart.open_target.mem_nhds hu')
    have hdc := _hholo.mdifferentiableAt (chart.open_source.mem_nhds (chart.map_target hu'))
    have hlocal : (chart ∘ chart.symm) =ᶠ[𝓝 u] id := by
      filter_upwards [chart.open_target.mem_nhds hu'] with v hv
      exact chart.right_inv hv
    have hchain := hlocal.mfderiv_eq (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ))
    rw [mfderiv_comp _ hdc hds, mfderiv_id] at hchain
    have hd₁ : d u 1 ≠ 0 := by
      intro heq
      let forwardDeriv : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart (chart.symm u)
      have h := DFunLike.congr_fun hchain (1 : ℂ)
      change forwardDeriv (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart.symm u (1 : ℂ)) = 1 at h
      have hdz := poincareRealDerivative hds (1 : ℂ)
      change d u 1 = _ at hdz
      exact zero_ne_one <| calc
        (0 : ℂ) = forwardDeriv 0 := forwardDeriv.map_zero.symm
        _ = forwardDeriv (d u 1) := congrArg forwardDeriv heq.symm
        _ = 1 := (congrArg forwardDeriv hdz).trans h
    have hdI : d u Complex.I = Complex.I • d u 1 := by
      have h := poincareDerivativeRotate hds (1 : ℂ)
      change d u (Complex.I * 1) = Complex.I • d u 1 at h
      simpa only [mul_one] using h
    have hxs : chart.symm u ∈ B.smoothComponent j := hx ▸ x.2
    have hxeq : (⟨chart.symm u, hxs⟩ : B.smoothComponent j) = x := Subtype.ext hx.symm
    have hlambda : scale u = pair.metric.inner x (d u 1) (d u 1) := by
      dsimp only [scale]
      rw [dite_eq_left hxs, hxeq]
    have hinv (v w : ℂ) : pair.metric.inner x (Complex.I • v) (Complex.I • w) =
        pair.metric.inner x v w := by
      rw [pair.metric_eq, pair.metric_eq]
      have h := pair.isKahler.compatible.invariant.apply x v (Complex.I • w)
      simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply, poincareTwoFormValue,
        SmoothBundleForm.eval₂] using h
    rw [hlambda]
    exact ⟨pair.metric.pos _ _ hd₁,
      tubeHermitianBilinear_09129439dc (pair.metric.inner x) (d u) (pair.metric.symm x) hinv hdI⟩

/-- Local availability in the given base chart and tube trivialization. The disks
can be taken arbitrarily small, so patches not contained in one frame domain can
be refined without excising any crossing chart sources. -/
theorem PoincareTubeCoordinates.exists_on_small_disks (K : C.PoincareKahler P)
    (j : Fin B.numComponents) (center : B.component j)
    (chart : OpenPartialHomeomorph (B.component j) ℂ)
    (_hholo : letI := N.componentCharts j
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart chart.source)
    (_hinv : letI := N.componentCharts j
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart.symm chart.target)
    (u : ℂ) (_hu : u ∈ chart.target)
    (_htube : letI := N.ambientCharts; letI := N.componentCharts j
      chart.symm u ∈ (N.tube j).base center)
    (_hsmooth : chart.symm u ∈ B.smoothComponent j) (η : ℝ) (_hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ s < η ∧
      ∃ D : PoincareTubeCoordinates K j (Metric.ball u s),
        D.center = center ∧ D.chart = chart := by
  let ambientCharts := N.ambientCharts
  let componentCharts := N.componentCharts j
  let line := (P.sectionNorm j).line
  obtain ⟨i, hi⟩ := line.covers (chart.symm u : C.analyticSpace)
  let W : Set (B.component j) := (N.tube j).base center ∩
    ((B.smoothComponent j : Set (B.component j)) ∩ Subtype.val ⁻¹' line.domain i)
  have hW : IsOpen W := (N.tube j).base center |>.isOpen.inter
    ((B.smoothComponent j).isOpen.inter ((line.isOpen_domain i).preimage continuous_subtype_val))
  obtain ⟨s, hs, hsη, hball⟩ := tubeSmallClosedBall_09129439dc
    (chart.symm.isOpen_inter_preimage hW) (show u ∈ chart.target ∩ chart.symm ⁻¹' W from
      ⟨_hu, _htube, _hsmooth, hi⟩) _hη
  have hclosure := Metric.closure_ball_subset_closedBall.trans hball
  obtain ⟨D, hcenter, hchart, _⟩ := PoincareTubeCoordinates.exists_of_base K j (Metric.ball u s)
    center chart Metric.isOpen_ball Metric.isCompact_closure_ball _hholo _hinv
    (fun _ hv ↦ (hclosure hv).1)
    (by rintro _ ⟨v, hv, rfl⟩; exact (hclosure hv).2.1)
    (by rintro _ ⟨v, hv, rfl⟩; exact (hclosure hv).2.2.1)
    i (by rintro _ ⟨v, hv, rfl⟩; exact (hclosure hv).2.2.2)
  exact ⟨s, hs, hsη, D, hcenter, hchart⟩

set_option maxHeartbeats 1500000 in
theorem PoincareTubeCoordinates.patch_regular_09129439dc (D : PoincareTubeCoordinates K j Ω) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧
      closure Ω ×ˢ Metric.closedBall (0 : ℂ) D.patchRadius ⊆ U ∧
      ContDiffOn ℝ ∞ D.zetaInCoordinates U ∧ ContDiffOn ℝ ∞ D.scalars.weight U ∧
      (∀ p ∈ U, 0 < D.scalars.weight p) ∧
      ∀ u : ℂ, (u, (0 : ℂ)) ∈ U →
        D.zetaInCoordinates (u, 0) = 0 ∧
        fderiv ℝ D.zetaInCoordinates (u, 0) (0, 1) ≠ 0 ∧
        ∀ v : ℂ × ℂ, fderiv ℝ D.zetaInCoordinates (u, 0) v =
          fderiv ℝ D.zetaInCoordinates (u, 0) (0, 1) * v.2 := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI := N.componentReal j
  let tube := N.tube j
  let T := tube.productChart D.center
  let H := P.sectionNorm j
  let frameDom := H.line.domain D.frameIndex
  let eqn := H.equation D.frameIndex
  let wt := H.weight D.frameIndex
  let f := D.zetaInCoordinates
  have hred : IsReducedHypersurfaceEquation (B.component j) frameDom eqn := H.reduced _
  obtain ⟨hdom, heqn, hzero, hnonzero⟩ := hred
  let V := D.chart.target ∩ D.chart.symm ⁻¹' (tube.base D.center : Set (B.component j))
  have hV : IsOpen V := D.chart.symm.continuousOn.isOpen_inter_preimage
    D.chart.open_target (tube.base D.center).isOpen
  let U₀ := V ×ˢ Metric.ball (0 : ℂ) 1
  have hU₀ : IsOpen U₀ := hV.prod Metric.isOpen_ball
  let baseCoord : ℂ × ℂ → B.component j × ℂ := fun p => (D.chart.symm p.1, p.2)
  have hbaseC : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ D.chart.symm D.chart.target :=
    D.holo_inv.contMDiffOn D.chart.open_target
  have hbaseR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ D.chart.symm D.chart.target := by
    simpa only [modelWithCornersSelf_restrictScalars] using hbaseC.restrictScalars ℝ
  have hcoord : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ baseCoord U₀ := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hfst : MapsTo Prod.fst U₀ D.chart.target := fun _ hp => hp.1.1
    exact (hbaseR.comp contMDiff_fst.contMDiffOn hfst).prodMk contMDiff_snd.contMDiffOn
  have hT : MapsTo baseCoord U₀ T.source := by
    intro p hp
    rw [tube.source_eq]
    exact ⟨hp.1.2, hp.2⟩
  have hpoint : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ D.point U₀ :=
    (tube.smooth_product D.center).comp hcoord hT
  let U := U₀ ∩ D.point ⁻¹' frameDom
  have hU : IsOpen U := hpoint.continuousOn.isOpen_inter_preimage hU₀ hdom
  have hsub : closure Ω ×ˢ Metric.closedBall (0 : ℂ) D.patchRadius ⊆ U := by
    intro p hp
    refine ⟨⟨⟨D.base_target hp.1, D.base_tube ⟨p.1, hp.1, rfl⟩⟩, ?_⟩,
      D.frame_covers ⟨p, hp, rfl⟩⟩
    exact Metric.closedBall_subset_ball D.patchRadius_lt_one hp.2
  have hpointU := hpoint.mono (inter_subset_left (s := U₀) (t := D.point ⁻¹' frameDom))
  have heqnR : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ eqn frameDom := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (heqn.contMDiffOn (n := ∞) hdom).restrictScalars ℝ
  have hf : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.mp
    (heqnR.comp hpointU fun _ hp => hp.2)
  have hwt : ContDiffOn ℝ ∞ D.scalars.weight U := contMDiffOn_iff_contDiffOn.mp
    ((H.weight_smooth D.frameIndex).comp hpointU fun _ hp => hp.2)
  refine ⟨U, hU, hsub, hf, hwt, (fun p hp => H.weight_pos _ _ hp.2), ?_⟩
  intro u hu
  let b := D.chart.symm u
  have hb : b ∈ tube.base D.center := hu.1.1.2
  have hbpoint : D.point (u, 0) = (b : C.analyticSpace) := tube.zero_section _ _ hb
  have hbdom : (b : C.analyticSpace) ∈ frameDom := hbpoint ▸ hu.2
  have hfb : f (u, 0) = 0 := by
    change eqn (D.point (u, 0)) = 0
    rw [hbpoint]
    exact (hzero _ hbdom).2 b.2
  let val : B.component j → C.analyticSpace := Subtype.val
  have hval : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) val b := N.component_holo j b
  have hder : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) eqn (val b) :=
    heqn.mdifferentiableAt (hdom.mem_nhds hbdom)
  let A : (ℂ × ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) eqn (val b)
  let tangent : Submodule ℂ (ℂ × ℂ) :=
    LinearMap.range (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) val b).toLinearMap
  have hcompZero : eqn ∘ val =ᶠ[𝓝 b] fun _ => (0 : ℂ) := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hdom.mem_nhds hbdom)] with c hc
    exact (hzero _ hc).2 c.2
  have hker : tangent ≤ LinearMap.ker A.toLinearMap := by
    rintro _ ⟨w, rfl⟩
    change mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) eqn (val b)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) val b w) = 0
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp b hder hval, hcompZero.mfderiv_eq]
    simp
  let Q := tangent.liftQ A.toLinearMap hker
  let line : ℂ →ₗ[ℂ] ℂ := Q.comp (tube.frame D.center ⟨b, hb⟩).toLinearMap
  have hline (z : ℂ) : line z = line 1 * z := by
    calc
      line z = line (z • (1 : ℂ)) := by simp
      _ = line 1 * z := by rw [map_smul, smul_eq_mul, mul_comm]
  have hlineNZ : line 1 ≠ 0 := by
    intro hz
    have hA : A ≠ 0 := hnonzero _ ⟨hbdom, b.2⟩
    apply hA
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨z, hz'⟩ := (tube.frame D.center ⟨b, hb⟩).surjective (tangent.mkQ v)
    change Q (tangent.mkQ v) = 0
    rw [← hz']
    change line z = 0
    rw [hline, hz, zero_mul]
  have hfd := hf.differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hu)
  have hslice (z : ℂ) : fderiv ℝ f (u, 0) (0, z) = line z := by
    have hTV : (b, (0 : ℂ)) ∈ T.source := hT hu.1
    have hTd := (tube.smooth_product D.center).contMDiffAt (T.open_source.mem_nhds hTV)
      |>.mdifferentiableAt (by simp)
    let slice : ℂ → B.component j × ℂ := fun w => (b, w)
    have hsliceD : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) slice 0
        ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) b (0 : ℂ)).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (0 : ℂ))
    have hder' : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) eqn (T (slice 0)) := by
      rw [show T (slice 0) = val b from hbpoint]
      exact hder
    have hchain := (hder'.restrictScalars ℝ).hasMFDerivAt.comp 0
      (hTd.hasMFDerivAt.comp 0 hsliceD)
    have hvertical : HasFDerivAt (fun w : ℂ => f (u, w))
        ((fderiv ℝ f (u, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 := by
      have h := hfd.hasFDerivAt.comp (0 : ℂ)
        ((hasFDerivAt_const u (0 : ℂ) (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)))
      exact h
    have hh := hchain.mfderiv
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => f (u, w)) 0 = _ at hh
    rw [mfderiv_eq_fderiv, hvertical.fderiv] at hh
    have heq : fderiv ℝ f (u, 0) (0, z) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) eqn (val b)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) T (b, 0) (0, z)) := by
      rw [← show (T (slice 0)) = val b from hbpoint]
      exact DFunLike.congr_fun hh z
    rw [heq]
    have hrestrict := DFunLike.congr_fun (hder.mfderiv_restrictScalars ℝ)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) T (b, 0) (0, z))
    refine hrestrict.trans ?_
    change Q (tangent.mkQ (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      T (b, 0) (0, z))) = Q (tube.frame D.center ⟨b, hb⟩ z)
    rw [tube.frame_eq_derivative]
    rfl
  have hhorizontal (w : ℂ) : fderiv ℝ f (u, 0) (w, 0) = 0 := by
    have hsmooth : HasFDerivAt (fun v : ℂ => f (v, 0))
        ((fderiv ℝ f (u, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) u := by
      exact hfd.hasFDerivAt.comp u
        ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (0 : ℂ) u (𝕜 := ℝ)))
    have hloc : (fun v : ℂ => f (v, 0)) =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hu)] with v hv
      have he := tube.zero_section D.center (D.chart.symm v) hv.1.1.2
      change D.point (v, 0) = (D.chart.symm v : C.analyticSpace) at he
      exact (hzero _ hv.2).2 (he.symm ▸ (D.chart.symm v).2)
    simpa using DFunLike.congr_fun (hsmooth.fderiv.symm.trans
      (hloc.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := u) (c := (0 : ℂ))))) w
  refine ⟨hfb, by rwa [hslice], ?_⟩
  intro v
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  conv_lhs => rw [hv, map_add, hhorizontal, zero_add, hslice, hline]
  rw [hslice]

theorem tubeCompactBound_09129439dc {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) {g : X → ℝ} (hg : ContinuousOn g S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ S, g p ≤ L := by
  obtain ⟨L, hL⟩ := (hS.image_of_continuousOn hg).bddAbove
  exact ⟨max 0 L, le_max_left _ _, fun p hp => (hL ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩

theorem tubeVerticalBound_09129439dc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℂ} (hS : IsCompact S) {R : ℝ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hsub : S ×ˢ Metric.closedBall (0 : ℂ) R ⊆ U) {g : ℂ × ℂ → F}
    (hg : ContDiffOn ℝ ∞ g U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖g (u, z) - g (u, w)‖ ≤ L * ‖z - w‖ := by
  obtain ⟨L, hL, hbound⟩ := tubeCompactBound_09129439dc
    (hS.prod (isCompact_closedBall (0 : ℂ) R))
    ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).norm.mono hsub)
  refine ⟨L, hL, fun u hu z hz w hw => ?_⟩
  let fiber := {u} ×ˢ Metric.closedBall (0 : ℂ) R
  have hconv : Convex ℝ fiber := (convex_singleton u).prod (convex_closedBall _ _)
  have hfib : fiber ⊆ S ×ˢ Metric.closedBall (0 : ℂ) R :=
    prod_mono (singleton_subset_iff.mpr hu) Subset.rfl
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsub (hfib hp))))
    (fun p hp => hbound p (hfib hp)) hconv
    (show (u, w) ∈ fiber from ⟨rfl, hw⟩) (show (u, z) ∈ fiber from ⟨rfl, hz⟩)
  simpa [Prod.norm_def] using h

noncomputable def PoincareTubeCoordinates.normalSlope_09129439dc
    (D : PoincareTubeCoordinates K j Ω) (u : ℂ) : ℂ :=
  fderiv ℝ D.zetaInCoordinates (u, 0) (0, 1)

theorem PoincareTubeCoordinates.a₀_eq_09129439dc (D : PoincareTubeCoordinates K j Ω) (u : ℂ) :
    D.a₀ u = (D.normalSlope_09129439dc u)⁻¹ := by
  rw [PoincareTubeCoordinates.a₀, mfderiv_eq_fderiv]
  rfl

theorem PoincareTubeCoordinates.taylor_control_09129439dc (D : PoincareTubeCoordinates K j Ω) :
    (∃ W : Set ℂ, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ ∞ D.a₀ W ∧
      ContinuousOn D.A W) ∧
    ∃ m L : ℝ, 0 < m ∧ 0 ≤ L ∧
      (∀ u ∈ closure Ω, m ≤ ‖D.normalSlope_09129439dc u‖ ∧
        D.zetaInCoordinates (u, 0) = 0 ∧
        ∀ v : ℂ × ℂ, fderiv ℝ D.zetaInCoordinates (u, 0) v =
          D.normalSlope_09129439dc u * v.2) ∧
      ∀ u ∈ closure Ω, ∀ z ∈ Metric.closedBall (0 : ℂ) D.patchRadius,
        ‖fderiv ℝ D.zetaInCoordinates (u, z) - fderiv ℝ D.zetaInCoordinates (u, 0)‖ ≤ L * ‖z‖ ∧
        ‖D.zetaInCoordinates (u, z) - D.normalSlope_09129439dc u * z‖ ≤ L * ‖z‖ ^ 2 := by
  obtain ⟨U, hU, hsub, hf, hw, hwpos, hzero⟩ := D.patch_regular_09129439dc
  have hz : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) D.patchRadius :=
    Metric.mem_closedBall_self D.patchRadius_pos.le
  let W := (fun u : ℂ => (u, (0 : ℂ))) ⁻¹' U
  have hW : IsOpen W := hU.preimage (continuous_id.prodMk continuous_const)
  have hWsub : closure Ω ⊆ W := fun u hu => hsub ⟨hu, hz⟩
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ D.zetaInCoordinates) U := hf.fderiv_of_isOpen hU (by simp)
  have hsl : ContDiffOn ℝ ∞ D.normalSlope_09129439dc W :=
    (hdf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp => hp)).clm_apply
      contDiff_const.contDiffOn
  have hslNZ : ∀ u ∈ W, D.normalSlope_09129439dc u ≠ 0 := fun u hu => (hzero u hu).2.1
  have ha : ContDiffOn ℝ ∞ D.a₀ W := by
    rw [show D.a₀ = fun u => (D.normalSlope_09129439dc u)⁻¹ from funext D.a₀_eq_09129439dc]
    exact hsl.inv hslNZ
  have haNZ : ∀ u ∈ W, D.a₀ u ≠ 0 := fun u hu => by
    rw [D.a₀_eq_09129439dc]
    exact inv_ne_zero (hslNZ u hu)
  have hw₀ : ContinuousOn (fun u : ℂ => D.scalars.weight (u, 0)) W :=
    hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => hp)
  have hA : ContinuousOn D.A W := by
    change ContinuousOn (fun u : ℂ => P.c₀ + Real.log (Complex.normSq (D.a₀ u)) +
      Real.log ((D.scalars.weight (u, 0))⁻¹)) W
    exact (continuousOn_const.add ((Complex.continuous_normSq.comp_continuousOn ha.continuousOn).log
      (fun u hu => (Complex.normSq_pos.mpr (haNZ u hu)).ne'))).add
        ((hw₀.inv₀ (fun u hu => (hwpos (u, 0) hu).ne')).log
          (fun u hu => inv_ne_zero (hwpos (u, 0) hu).ne'))
  refine ⟨⟨W, hW, hWsub, ha, hA⟩, ?_⟩
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ closure Ω, m ≤ ‖D.normalSlope_09129439dc u‖ := by
    by_cases hne : (closure Ω).Nonempty
    · obtain ⟨u, hu, hmin⟩ := D.compact_base.exists_isMinOn hne (hsl.continuousOn.norm.mono hWsub)
      exact ⟨_, norm_pos_iff.mpr (hslNZ u (hWsub hu)), fun v hv => hmin hv⟩
    · exact ⟨1, zero_lt_one, fun u hu => (hne ⟨u, hu⟩).elim⟩
  obtain ⟨m, hmpos, hm⟩ := hm
  obtain ⟨L, hL, hgrad⟩ := tubeVerticalBound_09129439dc D.compact_base hU hsub hdf
  refine ⟨m, L, hmpos, hL, fun u hu => ⟨hm u hu, (hzero u (hWsub hu)).1,
    (hzero u (hWsub hu)).2.2⟩, ?_⟩
  intro u hu z hz'
  let p : ℂ × ℂ := (u, z)
  let q : ℂ × ℂ := (u, 0)
  let g := D.zetaInCoordinates
  have hnorm : ‖p - q‖ = ‖z‖ := by simp [p, q, Prod.norm_def]
  refine ⟨by simpa using hgrad u hu z hz' 0 hz, ?_⟩
  have hseg : segment ℝ q p ⊆ {u} ×ˢ Metric.closedBall (0 : ℂ) D.patchRadius :=
    ((convex_singleton u).prod (convex_closedBall _ _)).segment_subset ⟨rfl, hz⟩ ⟨rfl, hz'⟩
  let rem : ℂ × ℂ → ℂ := fun v => g v - fderiv ℝ g q v
  have hder (v : ℂ × ℂ) (hv : v ∈ segment ℝ q p) :
      HasFDerivAt rem (fderiv ℝ g v - fderiv ℝ g q) v :=
    ((hf.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsub ⟨(mem_singleton_iff.mp (hseg hv).1).symm ▸ hu, (hseg hv).2⟩)))
      |>.hasFDerivAt.sub (fderiv ℝ g q).hasFDerivAt
  have hbound (v : ℂ × ℂ) (hv : v ∈ segment ℝ q p) :
      ‖fderiv ℝ g v - fderiv ℝ g q‖ ≤ L * ‖z‖ := by
    obtain ⟨hv₁, hv₂⟩ := hseg hv
    have hveq : v.1 = u := mem_singleton_iff.mp hv₁
    have heq : v = (u, v.2) := Prod.ext hveq rfl
    have hd : ‖v.2‖ ≤ ‖z‖ := by
      have h := norm_sub_le_of_mem_segment hv
      have hq : ‖v - q‖ = ‖v.2‖ := by
        change max ‖v.1 - u‖ ‖v.2 - 0‖ = ‖v.2‖
        simp [hveq]
      rwa [hnorm, hq] at h
    calc
      ‖fderiv ℝ g v - fderiv ℝ g q‖ ≤ L * ‖v.2‖ := by
        have h := hgrad u hu v.2 hv₂ 0 hz
        simpa [show (u, v.2) = v from heq.symm, q, g] using h
      _ ≤ L * ‖z‖ := mul_le_mul_of_nonneg_left hd hL
  have h := (convex_segment q p).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (hder v hv).hasFDerivWithinAt) hbound
    (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  have hrem : rem p - rem q = g p - D.normalSlope_09129439dc u * z := by
    change g p - fderiv ℝ D.zetaInCoordinates (u, 0) p -
      (D.zetaInCoordinates (u, 0) - fderiv ℝ D.zetaInCoordinates (u, 0) q) = _
    rw [(hzero u (hWsub hu)).2.2 p, (hzero u (hWsub hu)).2.2 q, (hzero u (hWsub hu)).1]
    simp [p, q, PoincareTubeCoordinates.normalSlope_09129439dc]
  rw [hrem, hnorm, mul_assoc, ← pow_two] at h
  exact h

/-- First-order expansion of the reduced equation, using its complex-linear
normal differential at the zero section. -/
theorem PoincareTubeCoordinates.expansion (D : PoincareTubeCoordinates K j Ω) :
    (∃ W : Set ℂ, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ ∞ D.a₀ W) ∧
    (∀ u ∈ closure Ω, D.a₀ u ≠ 0) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ Ω ×ˢ Metric.ball (0 : ℂ) D.patchRadius,
      D.zetaInCoordinates p = p.2 * (1 + D.ε p) / D.a₀ p.1 ∧
      ‖D.ε p‖ ≤ L * ‖p.2‖ := by
  obtain ⟨⟨W, hW, hsub, ha, _⟩, m, L, hm, hL, hcoeff, hTaylor⟩ := D.taylor_control_09129439dc
  have hslope (u : ℂ) (hu : u ∈ closure Ω) : D.normalSlope_09129439dc u ≠ 0 :=
    norm_pos_iff.mp (hm.trans_le (hcoeff u hu).1)
  have hanonzero (u : ℂ) (hu : u ∈ closure Ω) : D.a₀ u ≠ 0 := by
    rw [D.a₀_eq_09129439dc]
    exact inv_ne_zero (hslope u hu)
  refine ⟨⟨W, hW, hsub, ha⟩, hanonzero, L / m, div_nonneg hL hm.le, ?_⟩
  rintro ⟨u, z⟩ ⟨hu, hz⟩
  have hu' := subset_closure hu
  have hT := (hTaylor u hu' z (Metric.ball_subset_closedBall hz)).2
  by_cases hn : z = 0
  · subst z
    simpa [PoincareTubeCoordinates.ε] using (hcoeff u hu').2.1
  · have hr : D.ε (u, z) = (D.zetaInCoordinates (u, z) -
        D.normalSlope_09129439dc u * z) / (D.normalSlope_09129439dc u * z) := by
      simp only [PoincareTubeCoordinates.ε, hn, ite_false, D.a₀_eq_09129439dc]
      field_simp [hslope u hu', hn]
    constructor
    · rw [hr, D.a₀_eq_09129439dc]
      field_simp [hslope u hu', hn]
      ring
    · rw [hr, norm_div, norm_mul]
      apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr (hslope u hu')) (norm_pos_iff.mpr hn))).2
      refine hT.trans ?_
      calc
        L * ‖z‖ ^ 2 = L / m * ‖z‖ * (m * ‖z‖) := by field_simp
        _ ≤ L / m * ‖z‖ * (‖D.normalSlope_09129439dc u‖ * ‖z‖) := by
          gcongr
          exact (hcoeff u hu').1

theorem tubeSmallRadius_09129439dc {R m L : ℝ} (hR : 0 < R) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r → L * ρ ≤ m / 2 := by
  have hp : 0 < 2 * (L + 1) := by positivity
  refine ⟨min R (m / (2 * (L + 1))), lt_min hR (div_pos hm hp), min_le_left _ _, ?_⟩
  intro ρ hρ hr
  have h := (le_div_iff₀ hp).mp (hr.trans (min_le_right R _))
  linarith

theorem tubeRealLinearCoeffs_09129439dc (G : (ℂ × ℂ) →L[ℝ] ℂ) (L : ℝ)
    (hG : ∀ v, ‖G v‖ ≤ L * ‖v‖) :
    ∃ a b d e : ℂ, ‖a‖ ≤ L ∧ ‖b‖ ≤ L ∧ ‖d‖ ≤ L ∧ ‖e‖ ≤ L ∧
      ∀ v : ℂ × ℂ, G v = a * v.1 + b * star v.1 + d * v.2 + e * star v.2 := by
  let A := G (1, 0)
  let B := G (Complex.I, 0)
  let D := G (0, 1)
  let E := G (0, Complex.I)
  have hA : ‖A‖ ≤ L := by simpa [A, Prod.norm_def] using hG (1, 0)
  have hB : ‖B‖ ≤ L := by simpa [B, Prod.norm_def] using hG (Complex.I, 0)
  have hD : ‖D‖ ≤ L := by simpa [D, Prod.norm_def] using hG (0, 1)
  have hE : ‖E‖ ≤ L := by simpa [E, Prod.norm_def] using hG (0, Complex.I)
  have hplus (a b : ℂ) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) : ‖(a + Complex.I * b) / 2‖ ≤ L := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h := norm_add_le a (Complex.I * b)
    rw [norm_mul, Complex.norm_I, one_mul] at h
    linarith
  have hminus (a b : ℂ) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) : ‖(a - Complex.I * b) / 2‖ ≤ L := by
    simpa [sub_eq_add_neg] using hplus a (-b) ha (by simpa using hb)
  refine ⟨(A - Complex.I * B) / 2, (A + Complex.I * B) / 2,
    (D - Complex.I * E) / 2, (D + Complex.I * E) / 2,
    hminus A B hA hB, hplus A B hA hB, hminus D E hD hE, hplus D E hD hE, ?_⟩
  intro v
  have hv : v = v.1.re • ((1, 0) : ℂ × ℂ) + v.1.im • (Complex.I, 0) +
      v.2.re • (0, 1) + v.2.im • (0, Complex.I) := by
    apply Prod.ext
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
  have hmap : G v = (v.1.re : ℂ) * A + (v.1.im : ℂ) * B +
      (v.2.re : ℂ) * D + (v.2.im : ℂ) * E := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, Complex.real_smul, A, B, D, E]
  have hstar (z : ℂ) : star z = (z.re : ℂ) - z.im * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hcombine (a b z : ℂ) :
      (a - Complex.I * b) / 2 * z + (a + Complex.I * b) / 2 * star z =
        (z.re : ℂ) * a + (z.im : ℂ) * b := by
    rw [hstar z]
    conv_lhs => arg 1; arg 2; rw [← Complex.re_add_im z]
    linear_combination (-(z.im : ℂ) * b) * Complex.I_mul_I
  rw [hmap]
  linear_combination -(hcombine A B v.1) - (hcombine D E v.2)

/-- The difference of logarithmic differentials has bounded coefficients
in the real product frame near the divisor. -/
theorem PoincareTubeCoordinates.logDeriv_bounded (D : PoincareTubeCoordinates K j Ω) :
    ∃ R L : ℝ, 0 < R ∧ R ≤ D.patchRadius ∧ 0 ≤ L ∧
      ∀ p ∈ Ω ×ˢ Metric.ball (0 : ℂ) R, p.2 ≠ 0 →
        let f := D.zetaInCoordinates
        ∃ a b d e : ℂ, ‖a‖ ≤ L ∧ ‖b‖ ≤ L ∧ ‖d‖ ≤ L ∧ ‖e‖ ≤ L ∧
          ∀ v : ℂ × ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) f p v) / f p - v.2 / p.2 =
            a * v.1 + b * star v.1 + d * v.2 + e * star v.2 := by
  obtain ⟨_, m, L, hm, hL, hcoeff, hTaylor⟩ := D.taylor_control_09129439dc
  obtain ⟨R, hR, hRle, hsmall⟩ := tubeSmallRadius_09129439dc D.patchRadius_pos hm hL
  refine ⟨R, 4 * L / m, hR, hRle, by positivity, ?_⟩
  intro p hp hz
  dsimp only
  let f := D.zetaInCoordinates
  let q : ℂ × ℂ := (p.1, 0)
  let slope := D.normalSlope_09129439dc p.1
  let r : ℝ := ‖p.2‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hrR : r < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
  have hu := subset_closure hp.1
  have hpatch : p.2 ∈ Metric.closedBall (0 : ℂ) D.patchRadius := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hrR.le.trans hRle
  have ⟨hgrad, hrem⟩ := hTaylor p.1 hu p.2 hpatch
  have hlower : m / 2 * r ≤ ‖f p‖ := by
    have hh : ‖slope * p.2‖ ≤ ‖f p‖ + ‖f p - slope * p.2‖ := by
      simpa [norm_sub_rev, add_comm] using norm_sub_le (f p) (f p - slope * p.2)
    rw [norm_mul] at hh
    have h₁ := mul_le_mul_of_nonneg_right (hcoeff p.1 hu).1 hr.le
    have h₂ := mul_le_mul_of_nonneg_right (hsmall r hr.le hrR.le) hr.le
    change ‖f p - slope * p.2‖ ≤ L * r ^ 2 at hrem
    change m * r ≤ ‖slope‖ * r at h₁
    change ‖slope‖ * r ≤ ‖f p‖ + ‖f p - slope * p.2‖ at hh
    rw [mul_assoc, ← pow_two] at h₂
    linarith
  have hfpos : 0 < ‖f p‖ := (mul_pos (by positivity) hr).trans_le hlower
  have hfne := norm_pos_iff.mp hfpos
  let G : (ℂ × ℂ) →L[ℝ] ℂ := (f p)⁻¹ • fderiv ℝ f p - (p.2)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℂ
  have hG (v : ℂ × ℂ) : G v = fderiv ℝ f p v / f p - v.2 / p.2 := by
    simp [G, div_eq_mul_inv, mul_comm]
  have hsplit (v : ℂ × ℂ) : G v =
      ((fderiv ℝ f p - fderiv ℝ f q) v + (slope * p.2 - f p) / p.2 * v.2) / f p := by
    rw [hG, sub_apply, (hcoeff p.1 hu).2.2 v]
    field_simp [hfne, hz]
    ring
  have hbound (v : ℂ × ℂ) : ‖G v‖ ≤ (4 * L / m) * ‖v‖ := by
    rw [hsplit, norm_div]
    apply (div_le_iff₀ hfpos).2
    have hterm : ‖(slope * p.2 - f p) / p.2 * v.2‖ ≤ L * r * ‖v‖ := by
      rw [norm_mul, norm_div, norm_sub_rev]
      refine mul_le_mul ?_ (norm_snd_le v) (norm_nonneg _) (by positivity)
      apply (div_le_iff₀ hr).2
      simpa [pow_two, mul_assoc] using hrem
    calc
      ‖(fderiv ℝ f p - fderiv ℝ f q) v + (slope * p.2 - f p) / p.2 * v.2‖ ≤
          (L * r) * ‖v‖ + (L * r) * ‖v‖ := (norm_add_le _ _).trans
        (add_le_add (((fderiv ℝ f p - fderiv ℝ f q).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))) hterm)
      _ = (4 * L / m) * ‖v‖ * (m / 2 * r) := by field_simp; ring
      _ ≤ (4 * L / m) * ‖v‖ * ‖f p‖ := mul_le_mul_of_nonneg_left hlower (by positivity)
  obtain ⟨a, b, d, e, ha, hb, hd, he, heq⟩ := tubeRealLinearCoeffs_09129439dc G _ hbound
  refine ⟨a, b, d, e, ha, hb, hd, he, fun v => ?_⟩
  rw [mfderiv_eq_fderiv]
  exact (hG v).symm.trans (heq v)

/-- In punctured product coordinates the logarithmic coordinate is `log (1/r)`. -/
noncomputable def poincareTubeLogRadius (z : ℂ) : ℝ := Real.log (1 / ‖z‖)

/-- The ordered frame on the logarithmic covering: `r ∂r = -∂t`. -/
noncomputable def poincareTubeFrame (i : Fin 4) : NormalTubeCylinder :=
  EuclideanSpace.single i (if i = 2 then -1 else 1)

/-- The coordinate product measure `dA dt dθ` lifted to the cylinder patch. -/
noncomputable def poincareTubeReferenceMeasure (Ω : Set ℂ) : Measure NormalTubeCylinder :=
  volume.restrict (normalTubeCylinderDomain Ω)

/-- `(i/2) ∂∂̄ log b` on the zero section is `κ dx ∧ dy`. -/
theorem PoincareTubeCoordinates.levi_logBaseB (D : PoincareTubeCoordinates K j Ω)
    (u : ℂ) (_hu : u ∈ Ω) (v w : ℂ) :
    poincareLeviTwoFormValue D.logBaseB u v w = D.kappa u * (v.re * w.im - v.im * w.re) := by
  unfold poincareLeviTwoFormValue
  rw [manifoldLeviForm_eq_leviForm]
  let form := leviForm D.logBaseB u
  change (form v w).im = (form 1 1).re * (v.re * w.im - v.im * w.re)
  have hform : form v w = (star v * w) * form 1 1 := by
    calc
      form v w = form (v • (1 : ℂ)) (w • (1 : ℂ)) := by simp
      _ = (star v * w) * form 1 1 := by
        have hfirst : form (v • (1 : ℂ)) = star v • form 1 := form.map_smulₛₗ v 1
        rw [hfirst, LinearMap.smul_apply, map_smul]
        simp only [smul_eq_mul, mul_assoc]
  have hreal : (form 1 1).im = 0 := by
    obtain ⟨U, hU, hsub, _, hw, hwpos, _⟩ := D.patch_regular_09129439dc
    let W := (fun v : ℂ => (v, (0 : ℂ))) ⁻¹' U
    have hW : IsOpen W := hU.preimage (continuous_id.prodMk continuous_const)
    have huW : u ∈ W := hsub ⟨subset_closure _hu, Metric.mem_closedBall_self D.patchRadius_pos.le⟩
    have hweight : ContDiffOn ℝ ∞ (fun v : ℂ => D.scalars.weight (v, 0)) W :=
      hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hp => hp
    have hlog : ContDiffOn ℝ ∞ D.logBaseB W := by
      change ContDiffOn ℝ ∞ (fun v : ℂ => Real.log ((D.scalars.weight (v, 0))⁻¹)) W
      exact (hweight.inv (fun v hv => (hwpos (v, 0) hv).ne')).log
        (fun v hv => inv_ne_zero (hwpos (v, 0) hv).ne')
    have hc : ContDiffAt ℝ 2 D.logBaseB u := (hlog.contDiffAt (hW.mem_nhds huW)).of_le (by simp)
    dsimp only [form]
    rw [leviForm_apply_self hc]
    exact Complex.ofReal_im _
  rw [hform, Complex.mul_im, hreal, mul_zero, zero_add, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem tubeLogBound_09129439dc {y : ℝ} (hy : (1 / 2 : ℝ) ≤ y) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.log) (f' := fun v : ℝ => v⁻¹) (C := 2)
    (fun v hv => by
      have hv' : (1 / 2 : ℝ) ≤ v := hv
      exact (Real.hasDerivAt_log (by linarith)).hasDerivWithinAt)
    (fun v hv => by
      have hv' : (1 / 2 : ℝ) ≤ v := hv
      have hp : 0 < v := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_eq_one_div, div_le_iff₀ hp]
      linarith)
    (convex_Ici (1 / 2 : ℝ)) (show (1 : ℝ) ∈ Ici (1 / 2 : ℝ) by norm_num) hy
  simpa [Real.norm_eq_abs] using h

/-- The height expansion, uniformly over the base patch, at sufficiently small positive radius. -/
theorem PoincareTubeCoordinates.height_expansion (D : PoincareTubeCoordinates K j Ω) :
    ∃ R L : ℝ, 0 < R ∧ R ≤ D.patchRadius ∧ 0 ≤ L ∧
      ∀ (x : M) (u : ℂ) (z : ℂ), u ∈ Ω → 0 < ‖z‖ → ‖z‖ < R →
        D.point (u, z) = C.inclusion x →
        |P.T j x - D.ell u (poincareTubeLogRadius z)| ≤ L * ‖z‖ := by
  obtain ⟨_, hanz, L, hL, hexp⟩ := D.expansion
  obtain ⟨U, hU, hsub, _, hw, hwpos, _⟩ := D.patch_regular_09129439dc
  let wt := D.scalars.weight
  have hlogw : ContDiffOn ℝ ∞ (fun p => Real.log (wt p)) U :=
    hw.log (fun p hp => (hwpos p hp).ne')
  obtain ⟨Lw, hLw, hlog⟩ := tubeVerticalBound_09129439dc D.compact_base hU hsub hlogw
  obtain ⟨R, hR, hRp, hsmall⟩ := tubeSmallRadius_09129439dc D.patchRadius_pos zero_lt_one hL
  refine ⟨R, 4 * L + Lw, hR, hRp, by positivity, ?_⟩
  intro x u z hu hz hzr hx
  have hu' := subset_closure hu
  have hzball : z ∈ Metric.ball (0 : ℂ) D.patchRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hzr.trans_le hRp
  have hzclosed := Metric.ball_subset_closedBall hzball
  have hz₀ := Metric.mem_closedBall_self (x := (0 : ℂ)) D.patchRadius_pos.le
  obtain ⟨heq, herr⟩ := hexp (u, z) ⟨hu, hzball⟩
  let eps := D.ε (u, z)
  let a := D.a₀ u
  have ha : a ≠ 0 := hanz u hu'
  have her : ‖eps‖ ≤ L * ‖z‖ := herr
  have hehalf : ‖eps‖ ≤ 1 / 2 := her.trans (hsmall _ hz.le hzr.le)
  have hnorm : |‖1 + eps‖ - 1| ≤ ‖eps‖ := by
    simpa using abs_norm_sub_norm_le (1 + eps) (1 : ℂ)
  have hhalf : (1 / 2 : ℝ) ≤ ‖1 + eps‖ := by
    have h := (abs_le.mp hnorm).1
    linarith
  have heps : 1 + eps ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlogeps : |Real.log ‖1 + eps‖| ≤ 2 * (L * ‖z‖) :=
    (tubeLogBound_09129439dc hhalf).trans (mul_le_mul_of_nonneg_left (hnorm.trans her) (by norm_num))
  letI := N.ambientCharts
  let H := P.sectionNorm j
  have hframe : D.point (u, z) ∈ H.line.domain D.frameIndex := D.frame_covers ⟨(u, z), ⟨hu', hzclosed⟩, rfl⟩
  have hwt : 0 < wt (u, z) := hwpos _ (hsub ⟨hu', hzclosed⟩)
  have hT : P.T j x = P.c₀ - Real.log (Complex.normSq (z * (1 + eps) / a) * wt (u, z)) := by
    unfold QPCompactification.PoincareKahlerInput.T poincareLogHeight
    rw [← hx, H.normSq_eq D.frameIndex _ hframe]
    change P.c₀ - Real.log (Complex.normSq (D.zetaInCoordinates (u, z)) * wt (u, z)) = _
    rw [heq]
  have hnormz : (Complex.normSq z) ≠ 0 := (Complex.normSq_pos.mpr (norm_pos_iff.mp hz)).ne'
  have hnorme : (Complex.normSq (1 + eps)) ≠ 0 := (Complex.normSq_pos.mpr heps).ne'
  have hnorma : (Complex.normSq a) ≠ 0 := (Complex.normSq_pos.mpr ha).ne'
  have hform : P.T j x - D.ell u (poincareTubeLogRadius z) =
      -(2 * Real.log ‖1 + eps‖) - (Real.log (wt (u, z)) - Real.log (wt (u, 0))) := by
    rw [hT, Complex.normSq_div, Complex.normSq_mul, Real.log_mul (div_ne_zero (mul_ne_zero hnormz hnorme) hnorma) hwt.ne',
      Real.log_div (mul_ne_zero hnormz hnorme) hnorma, Real.log_mul hnormz hnorme,
      Complex.normSq_eq_norm_sq z, Complex.normSq_eq_norm_sq (1 + eps), Real.log_pow, Real.log_pow]
    change _ - (2 * Real.log (1 / ‖z‖) +
      (P.c₀ + Real.log (Complex.normSq a) + Real.log (wt (u, 0))⁻¹)) = _
    rw [one_div, Real.log_inv, Real.log_inv]
    push_cast
    ring
  have hwtlog : |Real.log (wt (u, z)) - Real.log (wt (u, 0))| ≤ Lw * ‖z‖ := by
    simpa [wt, Real.norm_eq_abs] using hlog u hu' z hzclosed 0 hz₀
  rw [hform]
  calc
    |-(2 * Real.log ‖1 + eps‖) - (Real.log (wt (u, z)) - Real.log (wt (u, 0)))| ≤
        2 * |Real.log ‖1 + eps‖| + |Real.log (wt (u, z)) - Real.log (wt (u, 0))| := by
      simpa only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        using norm_sub_le (-(2 * Real.log ‖1 + eps‖))
          (Real.log (wt (u, z)) - Real.log (wt (u, 0)))
    _ ≤ (4 * L + Lw) * ‖z‖ := by linarith

/-- On the relatively compact base the shifted height is uniformly comparable to `t`. -/
theorem PoincareTubeCoordinates.ell_bounds (D : PoincareTubeCoordinates K j Ω) :
    ∃ t₀ : ℝ, ∀ u ∈ Ω, ∀ t ≥ t₀, t ≤ D.ell u t ∧ D.ell u t ≤ 3 * t := by
  obtain ⟨⟨W, _, hsub, _, hA⟩, _⟩ := D.taylor_control_09129439dc
  obtain ⟨L, _, hL⟩ := tubeCompactBound_09129439dc D.compact_base (hA.abs.mono hsub)
  refine ⟨L, fun u hu t ht => ?_⟩
  have hb := abs_le.mp (hL u (subset_closure hu))
  change t ≤ 2 * t + D.A u ∧ 2 * t + D.A u ≤ 3 * t
  constructor <;> linarith