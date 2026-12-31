import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.MetricSpace.CATZero
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_pullback_d283db9d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_pullback_props_67714040
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_7443efc657_d10edff4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_harmonic_npc_dba07206
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_naturality_eaed255e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lines_b749bfcb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_section_energy_5f5076e0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_finite_energy_db1df66b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_normal_tubes_afd98934
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_685e20bc70_56933aba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_e81e27b157_20b3c592
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_conformal_b076a6b3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_b95425835d_21236958
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_divisor_line_bundle_00477cd7
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_0c7308b8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_poincare_kahler_b93ef452
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_965a96a31d_5c97dd12
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_72f392f8cd_9e21b279
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_96d5db74ae_d78fae4e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_smooth_density_22bacfa8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_d66fe329bb_15dc22d3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_crossing_2ee1ebef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_surface_existence_d5a242c7
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_442f69e0ad_c08cf641
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_crossings_9cd68959 : String := "31a65073538f485fb9ae93f068019ae1"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Bundle Manifold MeasureTheory TauCeti

open scoped Manifold ENNReal TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

noncomputable def crossingLogRadiusMeasure : Measure ℝ :=
  volume.restrict (Set.Ici (Real.log 4))

noncomputable def crossingAngleMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 (2 * Real.pi))

noncomputable def crossingCylinderMeasure : Measure (ℝ × ℝ) :=
  crossingLogRadiusMeasure.prod crossingAngleMeasure

/-- The circle excess, with the selected direction in the first argument of `e`. -/
noncomputable def crossingCircleDefect (e : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (circle : ℝ) (s : ℝ) (y : ℝ × ℝ) : ℝ :=
  (∫ θ, e (s, θ) y ∂crossingAngleMeasure) - circle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
  {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

/-- The KS form of the harmonic lift in the complex crossing coordinates, evaluated
on the logarithmic sheet at `(s₁, θ₁), (s₂, θ₂)`. -/
noncomputable def crossingSectionForm {c : B.crossings}
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (x y : ℝ × ℝ) : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  let w := H.liftPoint (⟨x.1, x.2⟩, ⟨y.1, y.2⟩)
  let d := (show E →L[ℝ] (ℂ × ℂ) from
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) w).inverse
  let t := (ksPullbackTensor 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy).form w
  t.compl₁₂ d.toLinearMap d.toLinearMap

theorem cw_tau {μ θ : Measure ℝ} [SFinite μ] [SFinite θ] {ν : Measure (ℝ × ℝ)} [SFinite ν] :
    MeasurePreserving (fun w : (ℝ × (ℝ × ℝ)) × ℝ => ((w.1.1, w.2), w.1.2))
      ((μ.prod ν).prod θ) ((μ.prod θ).prod ν) :=
  ((measurePreserving_prodAssoc μ θ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ ν θ))

theorem cw_tau2 {μ θ : Measure ℝ} [SFinite μ] [SFinite θ] {ν : Measure (ℝ × ℝ)} [SFinite ν] :
    MeasurePreserving (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (w.1.1, (w.1.2, w.2)))
      ((ν.prod μ).prod θ) (ν.prod (μ.prod θ)) :=
  measurePreserving_prodAssoc ν μ θ

theorem cw_fub1 {μ θ : Measure ℝ} [SFinite μ] [SFinite θ] {ν : Measure (ℝ × ℝ)} [SFinite ν]
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hf : AEMeasurable f ((μ.prod θ).prod ν)) :
    ∫⁻ q, f q ∂((μ.prod θ).prod ν) =
      ∫⁻ q, ∫⁻ t, f ((q.1, t), q.2) ∂θ ∂(μ.prod ν) := by
  have hm := cw_tau (μ := μ) (θ := θ) (ν := ν)
  rw [← hm.map_eq] at hf ⊢
  rw [lintegral_map' hf hm.measurable.aemeasurable]
  exact lintegral_prod _ (hf.comp_measurable hm.measurable)

theorem cw_fub2 {μ θ : Measure ℝ} [SFinite μ] [SFinite θ] {ν : Measure (ℝ × ℝ)} [SFinite ν]
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hf : AEMeasurable f (ν.prod (μ.prod θ))) :
    ∫⁻ q, f q ∂(ν.prod (μ.prod θ)) =
      ∫⁻ q, ∫⁻ t, f (q.1, (q.2, t)) ∂θ ∂(ν.prod μ) := by
  have hm := cw_tau2 (μ := μ) (θ := θ) (ν := ν)
  rw [← hm.map_eq] at hf ⊢
  rw [lintegral_map' hf hm.measurable.aemeasurable]
  exact lintegral_prod _ (hf.comp_measurable hm.measurable)

theorem cw_split {α : Type*} [MeasurableSpace α] {μ : Measure α} {a G : α → ℝ≥0∞} {e : ℝ≥0∞}
    (ha : Measurable a) (h : ∀ᵐ q ∂μ, e ≤ G q) :
    ∫⁻ q, a q * G q ∂μ = ∫⁻ q, a q * e ∂μ + ∫⁻ q, a q * (G q - e) ∂μ := by
  rw [← lintegral_add_left (ha.mul_const e)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with q hq
  rw [← mul_add, add_tsub_cancel_of_le hq]

theorem cw_excess {μ θ : Measure ℝ} [SFinite μ] [SFinite θ]
    {e1 e2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞}
    (h1 : AEMeasurable e1 ((μ.prod θ).prod (μ.prod θ)))
    (h2 : AEMeasurable e2 ((μ.prod θ).prod (μ.prod θ)))
    {a1 : ℝ × (ℝ × ℝ) → ℝ≥0∞} (m1 : Measurable a1) {a2 : (ℝ × ℝ) × ℝ → ℝ≥0∞} (m2 : Measurable a2)
    {E1 E2 C : ℝ≥0∞}
    (c1 : ∀ᵐ q ∂μ.prod (μ.prod θ), E1 ≤ ∫⁻ t, e1 ((q.1, t), q.2) ∂θ)
    (c2 : ∀ᵐ q ∂(μ.prod θ).prod μ, E2 ≤ ∫⁻ t, e2 (q.1, (q.2, t)) ∂θ)
    (f1 : ∫⁻ q, a1 q * E1 ∂μ.prod (μ.prod θ) ≠ ⊤)
    (f2 : ∫⁻ q, a2 q * E2 ∂(μ.prod θ).prod μ ≠ ⊤)
    (H : ∫⁻ q, (a1 (q.1.1, q.2) * e1 q + a2 (q.1, q.2.1) * e2 q) ∂(μ.prod θ).prod (μ.prod θ) ≤
      ∫⁻ q, a1 q * E1 ∂μ.prod (μ.prod θ) + ∫⁻ q, a2 q * E2 ∂(μ.prod θ).prod μ + C) :
    ∫⁻ q, a1 q * ((∫⁻ t, e1 ((q.1, t), q.2) ∂θ) - E1) ∂μ.prod (μ.prod θ) +
      ∫⁻ q, a2 q * ((∫⁻ t, e2 (q.1, (q.2, t)) ∂θ) - E2) ∂(μ.prod θ).prod μ ≤ C := by
  have k1 : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => a1 (q.1.1, q.2) * e1 q)
      ((μ.prod θ).prod (μ.prod θ)) :=
    (m1.comp (by fun_prop)).aemeasurable.mul h1
  have k2 : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => a2 (q.1, q.2.1) * e2 q)
      ((μ.prod θ).prod (μ.prod θ)) :=
    (m2.comp (by fun_prop)).aemeasurable.mul h2
  have s1 : ∀ᵐ q ∂μ.prod (μ.prod θ), AEMeasurable (fun t => e1 ((q.1, t), q.2)) θ :=
    (h1.comp_quasiMeasurePreserving cw_tau.quasiMeasurePreserving).prodMk_left
  have s2 : ∀ᵐ q ∂(μ.prod θ).prod μ, AEMeasurable (fun t => e2 (q.1, (q.2, t))) θ :=
    (h2.comp_quasiMeasurePreserving cw_tau2.quasiMeasurePreserving).prodMk_left
  rw [lintegral_add_left' k1, cw_fub1 k1, cw_fub2 k2] at H
  have t1 : ∫⁻ q, ∫⁻ t, a1 (q.1, q.2) * e1 ((q.1, t), q.2) ∂θ ∂(μ.prod (μ.prod θ)) =
      ∫⁻ q, a1 q * (∫⁻ t, e1 ((q.1, t), q.2) ∂θ) ∂(μ.prod (μ.prod θ)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [s1] with q hq
    rw [lintegral_const_mul'' _ hq]
  have t2 : ∫⁻ q, ∫⁻ t, a2 (q.1, q.2) * e2 (q.1, (q.2, t)) ∂θ ∂((μ.prod θ).prod μ) =
      ∫⁻ q, a2 q * (∫⁻ t, e2 (q.1, (q.2, t)) ∂θ) ∂((μ.prod θ).prod μ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [s2] with q hq
    rw [lintegral_const_mul'' _ hq]
  simp only at H
  rw [t1, t2, cw_split m1 c1, cw_split m2 c2, add_add_add_comm] at H
  exact (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.2 ⟨f1, f2⟩)).1 H

theorem cw_log4 : 0 < Real.log 4 := Real.log_pos (by norm_num)

instance cw_sf1 : SFinite crossingLogRadiusMeasure := by unfold crossingLogRadiusMeasure; infer_instance
instance cw_sf2 : IsFiniteMeasure crossingAngleMeasure := by
  unfold crossingAngleMeasure; infer_instance
instance cw_sf3 : SFinite crossingCylinderMeasure := by unfold crossingCylinderMeasure; infer_instance

theorem cw_final {r g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {E₀ : ℝ} (hE : 0 ≤ E₀)
    (hr : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => r q.1 q.2)
      (crossingCylinderMeasure.prod crossingCylinderMeasure))
    (hg : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => g q.1 q.2)
      (crossingCylinderMeasure.prod crossingCylinderMeasure))
    (hr0 : ∀ᵐ q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure), 0 ≤ r q.1 q.2)
    (hg0 : ∀ᵐ q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure), 0 ≤ g q.1 q.2)
    (hc : ∀ᵐ q ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure),
      ENNReal.ofReal E₀ ≤ ∫⁻ t, ENNReal.ofReal (g (q.1, t) q.2) ∂crossingAngleMeasure)
    (hfin : ∫⁻ q, ENNReal.ofReal (1 / q.2.1 ^ 2) *
      ((∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure) -
        ENNReal.ofReal E₀) ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure) < ⊤) :
    let f := fun q : ℝ × (ℝ × ℝ) =>
      crossingCircleDefect (fun x y => r x y + g x y) E₀ q.1 q.2 / q.2.1 ^ 2
    let radial := fun q : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (r q.1 q.2 / q.2.1 ^ 2)
    Integrable f (crossingLogRadiusMeasure.prod crossingCylinderMeasure) ∧
      (∫ q, f q ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure)) =
        (∫ s, (∫ y, f (s, y) ∂crossingCylinderMeasure) ∂crossingLogRadiusMeasure) ∧
      (∫⁻ q, radial q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure)) =
        (∫⁻ x, (∫⁻ y, radial (x, y) ∂crossingCylinderMeasure) ∂crossingCylinderMeasure) ∧
      (∫⁻ q, radial q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure)) < ⊤ := by
  intro f radial
  have hτ : MeasurePreserving (fun w : (ℝ × (ℝ × ℝ)) × ℝ => ((w.1.1, w.2), w.1.2))
      ((crossingLogRadiusMeasure.prod crossingCylinderMeasure).prod crossingAngleMeasure)
      (crossingCylinderMeasure.prod crossingCylinderMeasure) :=
    cw_tau (μ := crossingLogRadiusMeasure) (θ := crossingAngleMeasure) (ν := crossingCylinderMeasure)
  have hr' := hr.comp_quasiMeasurePreserving hτ.quasiMeasurePreserving
  have hg' := hg.comp_quasiMeasurePreserving hτ.quasiMeasurePreserving
  have sr := hr'.prodMk_left
  have sg := hg'.prodMk_left
  have r0 := Measure.ae_ae_of_ae_prod (hτ.quasiMeasurePreserving.ae hr0)
  have g0 := Measure.ae_ae_of_ae_prod (hτ.quasiMeasurePreserving.ae hg0)
  have hpos : ∀ᵐ q ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure), 0 < q.2.1 := by
    have h1 : ∀ᵐ s ∂crossingLogRadiusMeasure, 0 < s := by
      unfold crossingLogRadiusMeasure
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact cw_log4.trans_le hs
    have h2 : ∀ᵐ y ∂crossingCylinderMeasure, 0 < y.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := crossingLogRadiusMeasure)
        (ν := crossingAngleMeasure)).ae h1
    exact (Measure.quasiMeasurePreserving_snd (μ := crossingLogRadiusMeasure)
        (ν := crossingCylinderMeasure)).ae h2
  have hGm : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (1 / q.2.1 ^ 2) *
      ((∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure) -
        ENNReal.ofReal E₀)) (crossingLogRadiusMeasure.prod crossingCylinderMeasure) := by
    refine AEMeasurable.mul (by fun_prop) (AEMeasurable.sub ?_ aemeasurable_const)
    exact ((hr'.add hg').ennreal_ofReal).lintegral_prod_right'
  have hlt := ae_lt_top' hGm hfin.ne
  have key : ∀ᵐ q ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure),
      ‖f q‖ₑ = ENNReal.ofReal (1 / q.2.1 ^ 2) *
      ((∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure) -
        ENNReal.ofReal E₀) ∧
      ENNReal.ofReal (1 / q.2.1 ^ 2) *
        (∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2) ∂crossingAngleMeasure) ≤
        ENNReal.ofReal (1 / q.2.1 ^ 2) *
      ((∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure) -
        ENNReal.ofReal E₀) := by
    filter_upwards [sr, sg, r0, g0, hpos, hlt, hc] with q h1 h2 h3 h4 h5 h6 h7
    change AEMeasurable (fun t => r (q.1, t) q.2) crossingAngleMeasure at h1
    have hw : ENNReal.ofReal (1 / q.2.1 ^ 2) ≠ 0 := by
      simpa using h5.ne'
    have hsum : ∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure =
        ∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2) ∂crossingAngleMeasure +
        ∫⁻ t, ENNReal.ofReal (g (q.1, t) q.2) ∂crossingAngleMeasure := by
      rw [← lintegral_add_left' (AEMeasurable.ennreal_ofReal h1)]
      refine lintegral_congr_ae ?_
      filter_upwards [h3, h4] with t a b
      exact ENNReal.ofReal_add a b
    set G := ∫⁻ t, ENNReal.ofReal (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure
    have hG : G ≠ ⊤ := by
      intro h
      rw [h, ENNReal.top_sub ENNReal.ofReal_ne_top, ENNReal.mul_top hw] at h6
      exact lt_irrefl _ h6
    have hEG : ENNReal.ofReal E₀ ≤ G := by
      rw [hsum]; exact h7.trans le_add_self
    constructor
    · have hi : ∫ t, (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure = G.toReal := by
        refine integral_eq_lintegral_of_nonneg_ae ?_ (AEMeasurable.add h1 h2).aestronglyMeasurable
        filter_upwards [h3, h4] with t a b
        exact add_nonneg a b
      have hge : E₀ ≤ G.toReal := (ENNReal.ofReal_le_iff_le_toReal hG).1 hEG
      have hf : f q = 1 / q.2.1 ^ 2 * (G.toReal - E₀) := by
        change ((∫ t, (r (q.1, t) q.2 + g (q.1, t) q.2) ∂crossingAngleMeasure) - E₀) / q.2.1 ^ 2 = _
        rw [hi]; ring
      rw [hf, Real.enorm_eq_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 hge)),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sub _ hE, ENNReal.ofReal_toReal hG]
    · gcongr
      rw [hsum]
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (by gcongr)
  have hfm : AEStronglyMeasurable f (crossingLogRadiusMeasure.prod crossingCylinderMeasure) := by
    have h1 := (hr'.add hg').aestronglyMeasurable.integral_prod_right'
    have h2 := h1.aemeasurable.sub_const E₀
    have h3 : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => q.2.1 ^ 2)
      (crossingLogRadiusMeasure.prod crossingCylinderMeasure) := by fun_prop
    exact (h2.div h3).aestronglyMeasurable
  have hfi : Integrable f (crossingLogRadiusMeasure.prod crossingCylinderMeasure) := by
    refine ⟨hfm, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_congr_ae (key.mono fun q h => h.1)]
    exact hfin
  have hrad : AEMeasurable radial (crossingCylinderMeasure.prod crossingCylinderMeasure) :=
    (hr.div (by fun_prop)).ennreal_ofReal
  refine ⟨hfi, integral_prod _ hfi, lintegral_prod _ hrad, ?_⟩
  have h1 : ∫⁻ q, radial q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure) =
      ∫⁻ q, ∫⁻ t, radial ((q.1, t), q.2) ∂crossingAngleMeasure
        ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure) :=
    cw_fub1 (μ := crossingLogRadiusMeasure) (θ := crossingAngleMeasure)
      (ν := crossingCylinderMeasure) hrad
  rw [h1]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [key, sr] with q h2 h3
  change AEMeasurable (fun t => r (q.1, t) q.2) crossingAngleMeasure at h3
  refine le_trans (le_of_eq ?_) h2.2
  rw [← lintegral_const_mul'' _ (AEMeasurable.ennreal_ofReal h3)]
  refine lintegral_congr fun t => ?_
  change ENNReal.ofReal (r (q.1, t) q.2 / q.2.1 ^ 2) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The Jacobian of a parametrization from the four-dimensional cylinder. -/
noncomputable def cwJ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (Ψ : NormalTubeCylinder → X) (q : NormalTubeCylinder) : ℝ :=
  smoothDensity_jacobian E (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis Ψ q

section CwImage
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

theorem cw_volume_image (hfin : Module.finrank ℝ E = 4) {Ψ : NormalTubeCylinder → X}
    {V : Set NormalTubeCylinder} (hV : MeasurableSet V) (hinj : Set.InjOn Ψ V)
    (hd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q) :
    riemannianVolume 𝓘(ℝ, E) X (Ψ '' V) = ∫⁻ q in V, ENNReal.ofReal (cwJ E Ψ q) := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have h := smoothDensity_volume_image_basis (V := E) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (finCongr hfin) hV hinj hd
  rw [OrthonormalBasis.addHaar_eq_volume] at h
  exact h

theorem cw_lintegral_image (hfin : Module.finrank ℝ E = 4) {Ψ : NormalTubeCylinder → X}
    {V : Set NormalTubeCylinder} (hV : MeasurableSet V) (hinj : Set.InjOn Ψ V)
    (hd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q)
    (hJ : AEMeasurable (cwJ E Ψ) (volume.restrict V)) {h : X → ℝ≥0∞}
    (hh : AEMeasurable h (riemannianVolume 𝓘(ℝ, E) X)) :
    ∫⁻ q in V, ENNReal.ofReal (cwJ E Ψ q) * h (Ψ q) =
      ∫⁻ x in Ψ '' V, h x ∂riemannianVolume 𝓘(ℝ, E) X := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  have hc : ContinuousOn Ψ V := fun q hq => (hd q hq).continuousAt.continuousWithinAt
  set Φ : NormalTubeCylinder → X := V.piecewise Ψ (fun _ => Ψ q₀)
  have hΦ : Measurable Φ := hc.measurable_piecewise continuousOn_const hV
  have hΦe : ∀ q ∈ V, Φ q = Ψ q := fun q hq => Set.piecewise_eq_of_mem _ _ _ hq
  have hmap : ((volume.restrict V).withDensity (fun q => ENNReal.ofReal (cwJ E Ψ q))).map Φ =
      (riemannianVolume 𝓘(ℝ, E) X).restrict (Ψ '' V) := by
    ext T hT
    have hm : MeasurableSet (Φ ⁻¹' T ∩ V) := (hΦ hT).inter hV
    rw [Measure.map_apply hΦ hT, withDensity_apply _ (hΦ hT), Measure.restrict_restrict (hΦ hT),
      ← cw_volume_image hfin hm (hinj.mono Set.inter_subset_right) (fun q hq => hd q hq.2),
      Measure.restrict_apply hT]
    congr 1
    ext x
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨by have := h1; rwa [Set.mem_preimage, hΦe q h2] at this, q, h2, rfl⟩
    · rintro ⟨h1, q, h2, rfl⟩
      exact ⟨q, ⟨by rwa [Set.mem_preimage, hΦe q h2], h2⟩, rfl⟩
  have hh' : AEMeasurable h
      (((volume.restrict V).withDensity (fun q => ENNReal.ofReal (cwJ E Ψ q))).map Φ) := by
    rw [hmap]; exact hh.restrict
  rw [← hmap, lintegral_map' hh' hΦ.aemeasurable]
  refine Eq.trans ?_
    (lintegral_withDensity_eq_lintegral_mul₀' hJ.ennreal_ofReal (hh'.comp_measurable hΦ)).symm
  refine setLIntegral_congr_fun hV fun q hq => ?_
  simp only [Pi.mul_apply, Function.comp_apply, hΦe q hq]

theorem cw_ae_comp (hfin : Module.finrank ℝ E = 4) {Ψ : NormalTubeCylinder → X}
    {V : Set NormalTubeCylinder} (hV : MeasurableSet V) (hinj : Set.InjOn Ψ V)
    (hd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q)
    (hJ : AEMeasurable (cwJ E Ψ) (volume.restrict V)) (hpos : ∀ q ∈ V, 0 < cwJ E Ψ q)
    {p : X → Prop} (hp : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) X, p x) :
    ∀ᵐ q ∂(volume.restrict V : Measure NormalTubeCylinder), p (Ψ q) := by
  classical
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h := cw_lintegral_image hfin hV hinj hd hJ
    (h := T.indicator 1) (measurable_one.indicator hTm).aemeasurable
  have h0 : ∫⁻ x in Ψ '' V, T.indicator (1 : X → ℝ≥0∞) x ∂riemannianVolume 𝓘(ℝ, E) X = 0 := by
    refine le_antisymm (le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) ?_) zero_le
    rw [lintegral_indicator_one hTm, hT0]
  rw [h0] at h
  have hc : ContinuousOn Ψ V := fun q hq => (hd q hq).continuousAt.continuousWithinAt
  have hmT : MeasurableSet (V ∩ Ψ ⁻¹' T) := by
    have : V ∩ Ψ ⁻¹' T = V ∩ (V.piecewise Ψ (fun _ => Ψ (Classical.arbitrary _))) ⁻¹' T := by
      ext q
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ h1]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ h1] at h2⟩
    rw [this]
    exact hV.inter ((hc.measurable_piecewise continuousOn_const hV) hTm)
  have hm2 : AEMeasurable (fun q => ENNReal.ofReal (cwJ E Ψ q) * T.indicator 1 (Ψ q))
      (volume.restrict V) := by
    refine hJ.ennreal_ofReal.mul ?_
    have : (fun q => T.indicator (1 : X → ℝ≥0∞) (Ψ q)) =ᵐ[volume.restrict V]
        (V ∩ Ψ ⁻¹' T).indicator 1 := by
      filter_upwards [ae_restrict_mem hV] with q hq
      by_cases hqT : Ψ q ∈ T <;> simp [Set.indicator, hq, hqT]
    exact ((measurable_one.indicator hmT).aemeasurable).congr this.symm
  have h1 := (lintegral_eq_zero_iff' hm2).1 h
  filter_upwards [h1, ae_restrict_mem hV] with q hq hqV
  by_contra hn
  have hqT : Ψ q ∈ T := hT hn
  simp [Set.indicator, hqT, (hpos q hqV)] at hq
  exact absurd (hpos q hqV) (not_lt.2 hq)

end CwImage

theorem cw_lift_smooth {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {proj : X → M} (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {W : Set NormalTubeCylinder} {Ψ : NormalTubeCylinder → X} (hc : ContinuousOn Ψ W)
    (h : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 (fun q => proj (Ψ q)) W) :
    ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ W := by
  intro q hq
  obtain ⟨Φ, hx, he⟩ := hsmooth (Ψ q)
  have h1 : ∀ᶠ q' in 𝓝[W] q, Ψ q' ∈ Φ.source :=
    (hc q hq).preimage_mem_nhdsWithin (Φ.open_source.mem_nhds hx)
  have hy : proj (Ψ q) ∈ Φ.target := by rw [he hx]; exact Φ.map_source hx
  have h2 : ContMDiffWithinAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1
      (Φ.invFun ∘ fun q => proj (Ψ q)) W q :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).comp_contMDiffWithinAt q (h q hq)
  refine h2.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [h1] with q' hq'
    change _ = Φ.invFun (proj (Ψ q'))
    rw [he hq']; exact (Φ.left_inv hq').symm
  · change _ = Φ.invFun (proj (Ψ q))
    rw [he hx]; exact (Φ.left_inv hx).symm

/-- Logarithmic crossing coordinates, the selected pair being the last two. -/
noncomputable def cwPt (a : Bool) (β : ℝ) (q : NormalTubeCylinder) : ℂ × ℂ :=
  if a then ((⟨q 0, q 1⟩ : ℂ), (⟨q 2 + β, q 3⟩ : ℂ)) else ((⟨q 2 + β, q 3⟩ : ℂ), (⟨q 0, q 1⟩ : ℂ))

noncomputable def cwZ (w : ℂ × ℂ) : ℂ × ℂ :=
  (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im)

def cwW (β : ℝ) : Set NormalTubeCylinder := normalTubeCylinderDomain {p : ℂ | β < p.re}

theorem cw_mem_W {β : ℝ} {q : NormalTubeCylinder} : q ∈ cwW β ↔ β < q 0 ∧ 0 < q 2 := Iff.rfl

theorem cw_isOpen_W (β : ℝ) : IsOpen (cwW β) :=
  lsuB2_domain_open (isOpen_lt continuous_const Complex.continuous_re)

noncomputable def cwLc (i k : Fin 4) (ζ : ℂ) : NormalTubeCylinder →L[ℝ] ℂ :=
  ζ • (-(smoothDensity_complexCoordinate i) + Complex.I • smoothDensity_complexCoordinate k)

theorem cwLc_apply (i k : Fin 4) (ζ : ℂ) (v : NormalTubeCylinder) :
    cwLc i k ζ v = ζ * (-(v i : ℂ) + Complex.I * (v k : ℂ)) := rfl

noncomputable def cwL (a : Bool) (z : ℂ × ℂ) : NormalTubeCylinder →L[ℝ] ℂ × ℂ :=
  if a then (cwLc 0 1 z.1).prod (cwLc 2 3 z.2) else (cwLc 2 3 z.1).prod (cwLc 0 1 z.2)

theorem cw_norm_polar (s θ : ℝ) : ‖ksLogPolarPoint s θ‖ = Real.exp (-s) := by
  unfold ksLogPolarPoint
  rw [Complex.norm_exp]
  simp

theorem cw_polar_ne (s θ : ℝ) : ksLogPolarPoint s θ ≠ 0 := Complex.exp_ne_zero _

theorem cw_comp_smooth {n : WithTop ℕ∞} (i k : Fin 4) (b : ℝ) :
    ContDiff ℝ n (fun q : NormalTubeCylinder => ksLogPolarPoint (q i + b) (q k)) := by
  have h1 := (smoothDensity_complexCoordinate i).contDiff (n := n)
  have h2 := (smoothDensity_complexCoordinate k).contDiff (n := n)
  have h : ContDiff ℝ n (fun q : NormalTubeCylinder => Complex.exp
      (-(smoothDensity_complexCoordinate i q + (b : ℂ)) +
        smoothDensity_complexCoordinate k q * Complex.I)) :=
    ((h1.add contDiff_const).neg.add (h2.mul contDiff_const)).cexp
  convert h using 2 with q
  simp [ksLogPolarPoint, smoothDensity_complexCoordinate]

theorem cw_comp_deriv (i k : Fin 4) (b : ℝ) (q : NormalTubeCylinder) :
    HasFDerivAt (fun q : NormalTubeCylinder => ksLogPolarPoint (q i + b) (q k))
      (cwLc i k (ksLogPolarPoint (q i + b) (q k))) q := by
  have h1 := (smoothDensity_complexCoordinate i).hasFDerivAt (x := q)
  have h2 := (smoothDensity_complexCoordinate k).hasFDerivAt (x := q)
  have h := ((h1.add_const (b : ℂ)).neg.add (h2.const_smul Complex.I)).cexp
  have e : (fun q : NormalTubeCylinder => ksLogPolarPoint (q i + b) (q k)) =
      fun q => Complex.exp (-(smoothDensity_complexCoordinate i q + (b : ℂ)) +
        Complex.I • smoothDensity_complexCoordinate k q) := by
    funext q
    simp [ksLogPolarPoint, smoothDensity_complexCoordinate, mul_comm]
  rw [e]
  convert h using 1
  exact congrArg (cwLc i k) (congrFun e q)

theorem cw_Z_smooth {n : WithTop ℕ∞} (a : Bool) (β : ℝ) :
    ContDiff ℝ n (fun q => cwZ (cwPt a β q)) := by
  have h1 := cw_comp_smooth (n := n) 0 1 0
  have h2 := cw_comp_smooth (n := n) 2 3 β
  simp only [add_zero] at h1
  cases a
  · exact h2.prodMk h1
  · exact h1.prodMk h2

theorem cw_Z_deriv (a : Bool) (β : ℝ) (q : NormalTubeCylinder) :
    HasFDerivAt (fun q => cwZ (cwPt a β q)) (cwL a (cwZ (cwPt a β q))) q := by
  have h1 := cw_comp_deriv 0 1 0 q
  have h2 := cw_comp_deriv 2 3 β q
  simp only [add_zero] at h1
  cases a
  · exact h2.prodMk h1
  · exact h1.prodMk h2

theorem cwLc_ker {i k : Fin 4} {ζ : ℂ} (hζ : ζ ≠ 0) {v : NormalTubeCylinder}
    (h : cwLc i k ζ v = 0) : v i = 0 ∧ v k = 0 := by
  rw [cwLc_apply, mul_eq_zero, or_iff_right hζ] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

theorem cwL_injective (a : Bool) {z : ℂ × ℂ} (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) :
    Function.Injective (cwL a z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have key : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
    cases a
    · have e1 := cwLc_ker h1 (congrArg Prod.fst hv)
      have e2 := cwLc_ker h2 (congrArg Prod.snd hv)
      exact ⟨e2.1, e2.2, e1.1, e1.2⟩
    · have e1 := cwLc_ker h1 (congrArg Prod.fst hv)
      have e2 := cwLc_ker h2 (congrArg Prod.snd hv)
      exact ⟨e1.1, e1.2, e2.1, e2.2⟩
  ext i
  fin_cases i
  exacts [key.1, key.2.1, key.2.2.1, key.2.2.2]

/-- Position of the selected frame vectors in the cylinder frame. -/
def cwσ (a : Bool) : Fin 4 ≃ Fin 4 := if a then Equiv.refl _ else Equiv.addRight 2

def cwε : Fin 4 → ℝ := ![-1, 1, -1, 1]

theorem cw_frame (a : Bool) (z : ℂ × ℂ) (i : Fin 4) :
    cwL a z (cwε i • EuclideanSpace.single (cwσ a i) (1 : ℝ)) = crossingLogPolarFrame z i := by
  have hs : ∀ j k : Fin 4, (EuclideanSpace.single j (1 : ℝ) : NormalTubeCylinder) k =
      if k = j then 1 else 0 := by
    intro j k
    simp [EuclideanSpace.single, Pi.single_apply]
  cases a <;> fin_cases i <;>
    refine Prod.ext ?_ ?_ <;>
    simp [cwL, cwLc_apply, cwσ, cwε, crossingLogPolarFrame, hs, mul_comm]

/-- A continuous lift of the crossing coordinates to the covering. -/
def CwLift (N : C.NormalTubes B) (c : B.crossings) (proj : X → M) (a : Bool) (β : ℝ)
    (Ψ : NormalTubeCylinder → X) : Prop :=
  letI := N.ambientCharts
  diskLogRadius (N.crossingChart c).firstRadius ≤ β ∧
  diskLogRadius (N.crossingChart c).secondRadius ≤ β ∧ ContinuousOn Ψ (cwW β) ∧
  ∀ q ∈ cwW β, C.inclusion (proj (Ψ q)) = (N.crossingChart c).chart.symm (cwZ (cwPt a β q))

theorem cw_exp_lt {r β s : ℝ} (hr : 0 < r) (h : diskLogRadius r ≤ β) (hs : β < s) :
    Real.exp (-s) < r := by
  have h1 : -s < Real.log r := by
    unfold diskLogRadius at h
    rw [one_div, Real.log_inv] at h
    linarith
  calc Real.exp (-s) < Real.exp (Real.log r) := Real.exp_lt_exp.2 h1
    _ = r := Real.exp_log hr

theorem cw_pt_re {a : Bool} {β : ℝ} {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    β < (cwPt a β q).1.re ∧ β < (cwPt a β q).2.re := by
  obtain ⟨h1, h2⟩ := cw_mem_W.1 hq
  cases a
  · exact ⟨by change β < q 2 + β; linarith, h1⟩
  · exact ⟨h1, by change β < q 2 + β; linarith⟩

theorem cw_model_lift {c : B.crossings}
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c) {a : Bool} {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β) :
    CwLift N c proj a β (fun q => H.liftPoint (cwPt a β q)) := by
  letI := N.ambientCharts
  refine ⟨h1, h2, ?_, ?_⟩
  · refine H.continuous_lift.comp (Continuous.continuousOn ?_) ?_
    · have e0 : Continuous (fun q : NormalTubeCylinder => (⟨q 0, q 1⟩ : ℂ)) := by
        have : (fun q : NormalTubeCylinder => (⟨q 0, q 1⟩ : ℂ)) =
            fun q => Complex.equivRealProdCLM.symm (q 0, q 1) := rfl
        rw [this]; fun_prop
      have e1 : Continuous (fun q : NormalTubeCylinder => (⟨q 2 + β, q 3⟩ : ℂ)) := by
        have : (fun q : NormalTubeCylinder => (⟨q 2 + β, q 3⟩ : ℂ)) =
            fun q => Complex.equivRealProdCLM.symm (q 2 + β, q 3) := rfl
        rw [this]; fun_prop
      cases a
      · exact e1.prodMk e0
      · exact e0.prodMk e1
    · intro q hq
      have := cw_pt_re (a := a) hq
      exact ⟨h1.trans_lt this.1, h2.trans_lt this.2⟩
  · intro q hq
    have := cw_pt_re (a := a) hq
    exact H.projection_eq _ (h1.trans_lt this.1) (h2.trans_lt this.2)

theorem cw_lift_smul {c : B.crossings} (hproj : IsQuotientCoveringMap proj G) {a : Bool} {β : ℝ}
    {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ) (g : G) :
    CwLift N c proj a β (fun q => g • Ψ q) := by
  haveI := hproj.toContinuousConstSMul
  exact ⟨h.1, h.2.1, h.2.2.1.const_smul g, fun q hq => by rw [hproj.map_smul]; exact h.2.2.2 q hq⟩

theorem cw_Z_target {c : B.crossings} {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X}
    (h : CwLift N c proj a β Ψ) {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    letI := N.ambientCharts
    cwZ (cwPt a β q) ∈ (N.crossingChart c).chart.target := by
  letI := N.ambientCharts
  rw [(N.crossingChart c).target_eq]
  have := cw_pt_re (a := a) hq
  constructor
  · rw [mem_ball_zero_iff]
    exact (cw_norm_polar _ _).trans_lt (cw_exp_lt (N.crossingChart c).firstRadius_pos h.1 this.1)
  · rw [mem_ball_zero_iff]
    exact (cw_norm_polar _ _).trans_lt (cw_exp_lt (N.crossingChart c).secondRadius_pos h.2.1 this.2)

theorem cw_coord {c : B.crossings} {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X}
    (h : CwLift N c proj a β Ψ) {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    letI := N.ambientCharts
    C.inclusion (proj (Ψ q)) ∈ (N.crossingChart c).chart.source ∧
      crossingCoordinate N c (proj (Ψ q)) = cwZ (cwPt a β q) := by
  letI := N.ambientCharts
  have ht := cw_Z_target h hq
  have he := h.2.2.2 q hq
  refine ⟨by rw [he]; exact (N.crossingChart c).chart.map_target ht, ?_⟩
  change (N.crossingChart c).chart (C.inclusion (proj (Ψ q))) = _
  rw [he, (N.crossingChart c).chart.right_inv ht]

theorem cw_phi_smooth {c : B.crossings} {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X}
    (h : CwLift N c proj a β Ψ) :
    ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (⊤ : ℕ∞) (fun q => proj (Ψ q)) (cwW β) := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  have hs := lsuD_symm_smooth (N.crossingChart c).chart (N.crossingChart c).holo_inv
  have h1 : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ) (⊤ : ℕ∞)
      (fun q => (N.crossingChart c).chart.symm (cwZ (cwPt a β q))) (cwW β) :=
    hs.comp (cw_Z_smooth a β).contMDiff.contMDiffOn (fun q hq => cw_Z_target h hq)
  have h2 := (smoothDensity_inverseInterior_smooth (N := N)).comp h1
    (fun q hq => ⟨proj (Ψ q), h.2.2.2 q hq⟩)
  refine h2.congr fun q hq => ?_
  change _ = Function.invFun C.inclusion ((N.crossingChart c).chart.symm (cwZ (cwPt a β q)))
  rw [← h.2.2.2 q hq]
  exact (Function.leftInverse_invFun (f := C.inclusion) C.interior_embedding.injective _).symm

theorem cw_Psi_smooth {c : B.crossings} (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ) :
    ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (cwW β) :=
  cw_lift_smooth hsmooth h.2.2.1 ((cw_phi_smooth h).of_le (by exact_mod_cast le_top))

theorem cw_Psi_diff {c : B.crossings} (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q :=
  ((cw_Psi_smooth hsmooth h).contMDiffAt ((cw_isOpen_W β).mem_nhds hq)).mdifferentiableAt
    one_ne_zero

theorem cw_coord_diff (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj) {c : B.crossings}
    {x : X} (hx : letI := N.ambientCharts
      C.inclusion (proj x) ∈ (N.crossingChart c).chart.source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) x := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  have h1 : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) 1 C.inclusion := (poincareInclusionHolomorphic N).contMDiff
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion (proj x) :=
    (h1.restrictScalars ℝ).mdifferentiableAt one_ne_zero
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (N.crossingChart c).chart
      (C.inclusion (proj x)) :=
    ((lsuD_chart_smooth (N.crossingChart c).chart (N.crossingChart c).holo).contMDiffAt
      ((N.crossingChart c).chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) proj x :=
    (hsmooth x).contMDiffAt.mdifferentiableAt one_ne_zero
  exact (h3.comp (proj x) h2).comp x h4

theorem cw_deriv {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    let D : NormalTubeCylinder →L[ℝ] E := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q
    let Q : E →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) (Ψ q)
    Function.Bijective D ∧ ∀ v, Q.inverse (cwL a (cwZ (cwPt a β q)) v) = D v := by
  intro D Q
  have hQ := cw_coord_diff hsmooth (cw_coord h hq).1
  have hΨ := cw_Psi_diff hsmooth h hq
  have ev : ((crossingCoordinate N c ∘ proj) ∘ Ψ) =ᶠ[𝓝 q] fun q => cwZ (cwPt a β q) := by
    filter_upwards [(cw_isOpen_W β).mem_nhds hq] with q' hq'
    exact (cw_coord h hq').2
  have h1 : Q.comp D = cwL a (cwZ (cwPt a β q)) := by
    have := mfderiv_comp q hQ hΨ
    rw [ev.mfderiv_eq, mfderiv_eq_fderiv, (cw_Z_deriv a β q).fderiv] at this
    exact this.symm
  have hQD : ∀ v, Q (D v) = cwL a (cwZ (cwPt a β q)) v := fun v => DFunLike.congr_fun h1 v
  have hLi := cwL_injective a (z := cwZ (cwPt a β q)) (cw_polar_ne _ _) (cw_polar_ne _ _)
  have hDi : Function.Injective D := by
    intro v w hvw
    apply hLi
    rw [← hQD, ← hQD, hvw]
  have hDs : Function.Surjective D := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [hfin]; simp)).1 hDi
    exact this
  have hQi : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨v, rfl⟩ := hDs x
    rw [hQD] at hx
    rw [hLi (hx.trans (map_zero _).symm), map_zero]
  have hQs : Function.Surjective Q := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Q.toLinearMap)
      (by rw [hfin, Module.finrank_prod, Complex.finrank_real_complex])).1 hQi
    exact this
  refine ⟨⟨hDi, hDs⟩, fun v => ?_⟩
  let e : E ≃L[ℝ] ℂ × ℂ := (LinearEquiv.ofBijective Q.toLinearMap ⟨hQi, hQs⟩).toContinuousLinearEquiv
  have he : Q = (e : E →L[ℝ] ℂ × ℂ) := by ext x <;> rfl
  rw [← hQD, he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply (D v)

theorem cw_inverse_frame {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) (i : Fin 4) :
    let D : NormalTubeCylinder →L[ℝ] E := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q
    let Q : E →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) (Ψ q)
    Q.inverse (crossingLogPolarFrame (cwZ (cwPt a β q)) i) =
      cwε i • D (EuclideanSpace.single (cwσ a i) 1) := by
  intro D Q
  rw [← cw_frame a, (cw_deriv hfin hsmooth h hq).2]
  exact D.map_smul _ _

theorem cw_eps_sq (i : Fin 4) : cwε i * cwε i = 1 := by
  fin_cases i <;> simp [cwε]

theorem cw_form {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) (i : Fin 4) (t : LinearMap.BilinForm ℝ E) :
    let D : NormalTubeCylinder →L[ℝ] E := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q
    let Q : E →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) (Ψ q)
    let f := crossingLogPolarFrame (cwZ (cwPt a β q)) i
    (t.compl₁₂ Q.inverse.toLinearMap Q.inverse.toLinearMap) f f =
      t (D (EuclideanSpace.single (cwσ a i) 1)) (D (EuclideanSpace.single (cwσ a i) 1)) := by
  intro D Q f
  change t (Q.inverse f) (Q.inverse f) = _
  rw [cw_inverse_frame hfin hsmooth h hq i, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    cw_eps_sq, one_smul]

theorem cw_gram {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    let d := (show E →L[ℝ] (ℂ × ℂ) from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) (Ψ q)).inverse
    let w : Fin 4 → TangentSpace 𝓘(ℝ, E) (Ψ q) :=
      fun i => d (crossingLogPolarFrame (cwZ (cwPt a β q)) i)
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (w i) (w j)
    Real.sqrt gram.det = cwJ E Ψ q := by
  intro d w gram
  let D := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q
  let g₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.gram ℝ (fun i => D ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i))
  have hw : ∀ i, w i = cwε i • D (EuclideanSpace.single (cwσ a i) 1) :=
    fun i => cw_inverse_frame hfin hsmooth h hq i
  have hg : gram = Matrix.diagonal cwε * g₀.submatrix (cwσ a) (cwσ a) * Matrix.diagonal cwε := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change inner ℝ (w i) (w j) = _
    rw [hw i, hw j, real_inner_smul_left, real_inner_smul_right]
    simp only [g₀, Matrix.submatrix_apply, Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    ring
  have hdet : gram.det = g₀.det := by
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_diagonal]
    have : (∏ i, cwε i) = 1 := by simp [Fin.prod_univ_four, cwε]
    rw [this]; ring
  rw [hdet]
  rfl

theorem cw_J_pos {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) : 0 < cwJ E Ψ q := by
  refine Real.sqrt_pos.2 (Matrix.PosDef.det_pos ?_)
  refine Matrix.posDef_gram_of_linearIndependent ?_
  have hD := (cw_deriv hfin hsmooth h hq).1.1
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.map'
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q).toLinearMap (LinearMap.ker_eq_bot.2 hD)

theorem cw_J_cont {K : C.PoincareKahler P} {c : B.crossings}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ) :
    ContinuousOn (cwJ E Ψ) (cwW β) := by
  have h1 := fun v w => (smoothDensity_pullbackMetric_smooth K.openData.pair.metric
    (cw_isOpen_W β) (cw_phi_smooth h) v w).continuousOn
  let G : NormalTubeCylinder → Matrix (Fin 4) (Fin 4) ℝ := fun q i j =>
    K.openData.pair.metric.inner (proj (Ψ q))
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => proj (Ψ q)) q
        (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => proj (Ψ q)) q
        (EuclideanSpace.single j 1))
  have hG : ContinuousOn G (cwW β) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h1 _ _
  have h2 : ContinuousOn (fun q => Real.sqrt (G q).det) (cwW β) :=
    (Real.continuous_sqrt.comp continuous_id.matrix_det).comp_continuousOn hG
  refine h2.congr fun q hq => ?_
  change Real.sqrt (Matrix.gram ℝ _).det = _
  congr 2
  ext i j
  have hp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) proj (Ψ q) :=
    (hsmooth (Ψ q)).contMDiffAt.mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp q hp (cw_Psi_diff hsmooth h hq)
  change inner ℝ (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q _)
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q _) = _
  rw [hmetric]
  simp only [G, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change _ = K.openData.pair.metric.inner (proj (Ψ q))
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (proj ∘ Ψ) q _)
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (proj ∘ Ψ) q _)
  rw [hc]
  rfl

theorem cw_inner {K : C.PoincareKahler P} {c : B.crossings}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) (v w : NormalTubeCylinder) :
    inner ℝ (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w) =
    K.openData.pair.metric.inner (proj (Ψ q))
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => proj (Ψ q)) q v)
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => proj (Ψ q)) q w) := by
  have hp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) proj (Ψ q) :=
    (hsmooth (Ψ q)).contMDiffAt.mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp q hp (cw_Psi_diff hsmooth h hq)
  rw [hmetric]
  change _ = K.openData.pair.metric.inner (proj (Ψ q))
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (proj ∘ Ψ) q _)
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (proj ∘ Ψ) q _)
  rw [hc]
  rfl

theorem cw_lip_of_speed {V : Set NormalTubeCylinder} (hV : IsOpen V) (hc : Convex ℝ V)
    {Ψ : NormalTubeCylinder → X} (hs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ V)
    {L : NNReal} (hL : ∀ q ∈ V, ∀ v : NormalTubeCylinder,
      ‖mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v‖ ≤ L * ‖v‖) :
    LipschitzOnWith L Ψ V := by
  intro x hx y hy
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (Ψ x) (Ψ y)]
  let l : ℝ → NormalTubeCylinder := fun t => x + t • (y - x)
  have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, l t ∈ V := fun t ht => hc.add_smul_sub_mem hx hy ht
  have hld : ∀ t, HasFDerivAt l ((1 : ℝ →L[ℝ] ℝ).smulRight (y - x)) t := by
    intro t
    exact ((hasDerivAt_id t).smul_const (y - x)).hasFDerivAt.const_add x |>.congr_fderiv (by
      ext; simp)
  have hls : ContDiff ℝ 1 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (Ψ ∘ l) (Set.Icc 0 1) :=
    hs.comp hls.contMDiff.contMDiffOn hl
  refine (Manifold.riemannianEDist_le_pathELength h1 (by simp [l]) (by simp [l]) zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Ψ ∘ l) t (1 : ℝ)‖ₑ ≤ L * edist x y := by
    intro t ht
    have hd := (hs.contMDiffAt (hV.mem_nhds (hl t ht))).mdifferentiableAt one_ne_zero
    have hc := mfderiv_comp t hd (hld t).differentiableAt.mdifferentiableAt
    rw [hc]
    have h3 := hL (l t) (hl t ht) (y - x)
    have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, NormalTubeCylinder) l t (1 : ℝ) : NormalTubeCylinder) = y - x := by
      rw [mfderiv_eq_fderiv, (hld t).fderiv]
      change (1 : ℝ) • (y - x) = y - x
      exact one_smul _ _
    change ‖mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ (l t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, NormalTubeCylinder) l t (1 : ℝ))‖ₑ ≤ _
    rw [h4, edist_comm, edist_eq_enorm_sub, ← ofReal_norm, ← ofReal_norm (y - x),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)]
    exact ENNReal.ofReal_le_ofReal h3
  refine (setLIntegral_mono measurable_const h2).trans ?_
  simp

theorem cw_Psi_lip {K : C.PoincareKahler P} {c : B.crossings}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {q : NormalTubeCylinder} (hq : q ∈ cwW β) :
    ∃ (r : ℝ) (L : NNReal), 0 < r ∧ ∀ s ≤ r, LipschitzOnWith L Ψ (Metric.ball q s) := by
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((cw_isOpen_W β).mem_nhds hq)
  have h1 := fun v w => (smoothDensity_pullbackMetric_smooth K.openData.pair.metric
    (cw_isOpen_W β) (cw_phi_smooth h) v w).continuousOn
  have h2 : ∀ i : Fin 4, ∃ b : ℝ, 0 ≤ b ∧ ∀ q' ∈ Metric.closedBall q r,
      ‖mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q' (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ ≤ b := by
    intro i
    obtain ⟨b, hb⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
      ((h1 (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ i)).mono hrW)
    refine ⟨Real.sqrt b, Real.sqrt_nonneg _, fun q' hq' => ?_⟩
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, cw_inner hsmooth hmetric h (hrW hq')]
    exact (le_abs_self _).trans (hb q' hq')
  choose b hb0 hb using h2
  refine ⟨r, Real.toNNReal (∑ i, b i), hr, fun s hs => ?_⟩
  refine cw_lip_of_speed Metric.isOpen_ball (convex_ball q s)
    ((cw_Psi_smooth hsmooth h).mono (((Metric.ball_subset_ball hs).trans
      Metric.ball_subset_closedBall).trans hrW)) fun q' hq' v => ?_
  have hq'' : q' ∈ Metric.closedBall q r :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hs hq')
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => hb0 i)]
  let D := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q'
  have hv : D v = ∑ i, v i • D (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    have e : v = ∑ i, v i • EuclideanSpace.basisFun (Fin 4) ℝ i :=
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v).symm
    let D' : NormalTubeCylinder →L[ℝ] E := D
    have h' : D' v = ∑ i, v i • D' (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
      conv_lhs => rw [e]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => D'.map_smul _ _
    exact h'
  change ‖D v‖ ≤ _
  rw [hv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul (hb i q' hq'') (PiLp.norm_apply_le v i) (norm_nonneg _) (hb0 i)

theorem cw_comp_energy {K : C.PoincareKahler P} {c : B.crossings}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {f : X → Z} (hf : IsKSHarmonicOn 𝓘(ℝ, E) Set.univ f) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (cwW β) (fun q => f (Ψ q)) := by
  refine hasLocallyFiniteKSEnergy_of_locallyLipschitzOn _ (cw_isOpen_W β) fun q hq => ?_
  obtain ⟨r, L, hr, hL⟩ := cw_Psi_lip hsmooth hmetric h hq
  obtain ⟨V, L', hV, hqV, -, hL'⟩ := hf.locallyLipschitzOn _ (Ψ q) (Set.mem_univ _)
  have hc := (h.2.2.1.continuousAt ((cw_isOpen_W β).mem_nhds hq))
  obtain ⟨s, hs, hsV⟩ := Metric.nhds_basis_ball.mem_iff.1
    (Filter.inter_mem (hc (hV.mem_nhds hqV)) ((cw_isOpen_W β).mem_nhds hq))
  refine ⟨Metric.ball q (min r s), L' * L, Metric.isOpen_ball, Metric.mem_ball_self (lt_min hr hs),
    fun q' hq' => (hsV (Metric.ball_subset_ball (min_le_right _ _) hq')).2, ?_⟩
  exact hL'.comp (hL _ (min_le_left _ _))
    fun q' hq' => (hsV (Metric.ball_subset_ball (min_le_right _ _) hq')).1

theorem cw_pull {K : C.PoincareKahler P} {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    {f : X → Z} (hf : IsKSHarmonicOn 𝓘(ℝ, E) Set.univ f)
    {g₀ : NormalTubeCylinder → Z}
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (cwW β) g₀)
    (hgf : ∀ q, g₀ q = f (Ψ q)) :
    ∀ᵐ q ∂(volume.restrict (cwW β) : Measure NormalTubeCylinder), ∀ v w : NormalTubeCylinder,
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q v w =
        (ksPullbackTensor 𝓘(ℝ, E) (hf.hasLocallyFiniteKSEnergy 𝓘(ℝ, E))).form (Ψ q)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w) :=
  lsu_tensor_transfer (hf.hasLocallyFiniteKSEnergy 𝓘(ℝ, E))
    (fun x => by
      obtain ⟨V, L', hV, hqV, -, hL'⟩ := hf.locallyLipschitzOn _ x (Set.mem_univ _)
      exact ⟨V, L', hV, hqV, hL'⟩)
    (cw_isOpen_W β) (cw_Psi_smooth hsmooth h) (fun q hq => (cw_deriv hfin hsmooth h hq).1) hg
    (fun q _ => hgf q)

theorem cw_trace_eq {T₀ T₁ T₂ : Type*} [NormedAddCommGroup T₁] [InnerProductSpace ℝ T₁]
    [FiniteDimensional ℝ T₁] [NormedAddCommGroup T₂] [InnerProductSpace ℝ T₂]
    [FiniteDimensional ℝ T₂] [AddCommGroup T₀] [Module ℝ T₀]
    (D₁ : T₀ →ₗ[ℝ] T₁) (D₂ : T₀ →ₗ[ℝ] T₂) (h₁ : Function.Bijective D₁) (h₂ : Function.Bijective D₂)
    (hi : ∀ v w, inner ℝ (D₁ v) (D₁ w) = inner ℝ (D₂ v) (D₂ w))
    (b₁ : LinearMap.BilinForm ℝ T₁) (b₂ : LinearMap.BilinForm ℝ T₂)
    (hb : ∀ v w, b₁ (D₁ v) (D₁ w) = b₂ (D₂ v) (D₂ w)) :
    TauCeti.bilinFormTrace b₁ = TauCeti.bilinFormTrace b₂ := by
  let φ : T₁ ≃ₗ[ℝ] T₂ := (LinearEquiv.ofBijective D₁ h₁).symm.trans (LinearEquiv.ofBijective D₂ h₂)
  have hφ : ∀ v, φ (D₁ v) = D₂ v := by
    intro v
    change D₂ ((LinearEquiv.ofBijective D₁ h₁).symm (LinearEquiv.ofBijective D₁ h₁ v)) = D₂ v
    rw [LinearEquiv.symm_apply_apply]
  have h := lsuB1_trace φ 0 (fun u w => by
    obtain ⟨u, rfl⟩ := h₁.2 u
    obtain ⟨w, rfl⟩ := h₁.2 w
    rw [hφ, hφ, hi]; simp) b₁ b₂ (fun u w => by
    obtain ⟨u, rfl⟩ := h₁.2 u
    obtain ⟨w, rfl⟩ := h₁.2 w
    rw [hφ, hφ, hb])
  simp only [map_zero, LinearMap.zero_apply, inner_zero_left, add_zero, one_mul] at h
  linarith

theorem cw_deck {K : C.PoincareKahler P} {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (g : G) :
    ∀ᵐ q ∂(volume.restrict (cwW β) : Measure NormalTubeCylinder),
      cwJ E (fun q => g • Ψ q) q = cwJ E Ψ q ∧
      ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (g • Ψ q) =
        ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (Ψ q) := by
  have h' := cw_lift_smul hproj h g
  have hg0 := cw_comp_energy hsmooth hmetric h hu
  obtain ⟨hi, hform⟩ := ksPullbackTensor_comp_target_isometry _ hg0 (ρ g)
  have hform' := (smoothDensity_cylinder_volume_ac.restrict (cwW β)).ae_le hform
  have e1 := cw_pull hfin hsmooth hmetric h hu hg0 (fun _ => rfl)
  have e2 := cw_pull hfin hsmooth hmetric h' hu hi (fun q => (u.map_smul' g (Ψ q)).symm)
  have hpe : (fun q => proj (g • Ψ q)) = fun q => proj (Ψ q) := by
    funext q; exact hproj.map_smul g
  filter_upwards [hform', e1, e2, ae_restrict_mem (cw_isOpen_W β).measurableSet]
    with q h1 h2 h3 hq
  have hin : ∀ v w : NormalTubeCylinder,
      inner ℝ (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => g • Ψ q) q v)
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => g • Ψ q) q w) =
      inner ℝ (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w) := by
    intro v w
    rw [cw_inner hsmooth hmetric h hq, cw_inner hsmooth hmetric h' hq]
    have key : ∀ φ₁ φ₂ : NormalTubeCylinder → M, φ₁ = φ₂ →
        (K.openData.pair.metric.inner (φ₁ q)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) φ₁ q v)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) φ₁ q w) : ℝ) =
        K.openData.pair.metric.inner (φ₂ q)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) φ₂ q v)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) φ₂ q w) := by
      rintro φ₁ _ rfl; rfl
    exact key _ _ hpe
  constructor
  · change Real.sqrt (Matrix.gram ℝ _).det = Real.sqrt (Matrix.gram ℝ _).det
    congr 2
    ext i j
    exact hin _ _
  · refine cw_trace_eq
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) (fun q => g • Ψ q) q).toLinearMap
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q).toLinearMap
      (cw_deriv hfin hsmooth h' hq).1 (cw_deriv hfin hsmooth h hq).1 hin _ _ fun v w => ?_
    refine (h3 v w).symm.trans (Eq.trans ?_ (h2 v w))
    rw [h1]

theorem cw_polar_inj {s s' θ θ' : ℝ} (h : ksLogPolarPoint s θ = ksLogPolarPoint s' θ')
    (h1 : θ ∈ Set.Ioo 0 (2 * Real.pi)) (h2 : θ' ∈ Set.Ioo 0 (2 * Real.pi)) : s = s' ∧ θ = θ' := by
  have hn := congrArg norm h
  rw [cw_norm_polar, cw_norm_polar] at hn
  have hs := Real.exp_injective hn
  refine ⟨by linarith, ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp at him
  have hp := Real.pi_pos
  have h3 : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : (-1 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h3
    have a2 : -1 < n := by exact_mod_cast h4
    omega
  rw [him, h5]; simp

def cwAng : Set NormalTubeCylinder :=
  {q | q 1 ∈ Set.Ioo 0 (2 * Real.pi) ∧ q 3 ∈ Set.Ioo 0 (2 * Real.pi)}

theorem cw_inj {c : B.crossings} {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X}
    (h : CwLift N c proj a β Ψ) {V : Set NormalTubeCylinder} (hV : V ⊆ cwW β) (hA : V ⊆ cwAng) :
    Set.InjOn (fun q => proj (Ψ q)) V := by
  intro q hq q' hq' he
  have h1 : cwZ (cwPt a β q) = cwZ (cwPt a β q') := by
    rw [← (cw_coord h (hV hq)).2, ← (cw_coord h (hV hq')).2]
    exact congrArg _ he
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  obtain ⟨a1, a3⟩ := hA hq
  obtain ⟨b1, b3⟩ := hA hq'
  have key : q 0 = q' 0 ∧ q 1 = q' 1 ∧ q 2 = q' 2 ∧ q 3 = q' 3 := by
    cases a
    · have e1 := cw_polar_inj h2 a3 b3
      have e2 := cw_polar_inj h3 a1 b1
      exact ⟨e2.1, e2.2, add_right_cancel e1.1, e1.2⟩
    · have e1 := cw_polar_inj h2 a1 b1
      have e2 := cw_polar_inj h3 a3 b3
      exact ⟨e1.1, e1.2, add_right_cancel e2.1, e2.2⟩
  ext i
  fin_cases i
  exacts [key.1, key.2.1, key.2.2.1, key.2.2.2]

theorem cw_meas_inter {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Ψ : NormalTubeCylinder → Y} {V : Set NormalTubeCylinder}
    (hc : ContinuousOn Ψ V) (hV : MeasurableSet V) {T : Set Y} (hT : MeasurableSet T) :
    MeasurableSet (V ∩ Ψ ⁻¹' T) := by
  classical
  have : V ∩ Ψ ⁻¹' T = V ∩ (V.piecewise Ψ (fun _ => Ψ 0)) ⁻¹' T := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ h1]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ h1] at h2⟩
  rw [this]
  exact hV.inter ((hc.measurable_piecewise continuousOn_const hV) hT)

theorem cw_energy_le {K : C.PoincareKahler P} {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    {a : Bool} {β : ℝ} {Ψ : NormalTubeCylinder → X} (h : CwLift N c proj a β Ψ)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {V : Set NormalTubeCylinder} (hVm : MeasurableSet V) (hV : V ⊆ cwW β) (hA : V ⊆ cwAng)
    {T : Set M} (hT : ∀ q ∈ V, proj (Ψ q) ∈ T) :
    ∫⁻ q in V, ENNReal.ofReal (cwJ E Ψ q) *
        ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (Ψ q)) ≤
      ksEnergy 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (proj ⁻¹' T ∩ F) := by
  haveI : Countable G := ksDescent_countableGroup hproj (Ψ 0)
  haveI := hproj.isCancelSMul
  have hJ : ∀ g : G, AEMeasurable (cwJ E (fun q => g • Ψ q)) (volume.restrict V) := fun g =>
    ((cw_J_cont hsmooth hmetric (cw_lift_smul hproj h g)).mono hV).aemeasurable hVm
  have hinj := cw_inj h hV hA
  have hinjg : ∀ g : G, Set.InjOn (fun q => g • Ψ q) V := fun g =>
    fun q hq q' hq' he => hinj hq hq' (by
      have := congrArg proj he
      simpa only [hproj.map_smul] using this)
  have hd : ∀ g : G, ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E)
      (fun q => g • Ψ q) q := fun g q hq =>
    cw_Psi_diff hsmooth (cw_lift_smul hproj h g) (hV hq)
  have hJp : ∀ g : G, ∀ q ∈ V, 0 < cwJ E (fun q => g • Ψ q) q := fun g q hq =>
    cw_J_pos hfin hsmooth (cw_lift_smul hproj h g) (hV hq)
  obtain ⟨F', hF'F, hF'm, hF'e⟩ := hF.nullMeasurableSet.exists_measurable_subset_ae_eq
  have hcov : ∀ᵐ q ∂(volume.restrict V : Measure NormalTubeCylinder), ∃ g : G, g • Ψ q ∈ F' := by
    have h1 := cw_ae_comp hfin hVm (hinjg 1) (hd 1) (hJ 1) (hJp 1) hF.ae_covers
    have h2 : ∀ᵐ q ∂(volume.restrict V : Measure NormalTubeCylinder),
        ∀ g : G, (g • Ψ q ∈ F' ↔ g • Ψ q ∈ F) :=
      ae_all_iff.2 fun g => cw_ae_comp hfin hVm (hinjg g) (hd g) (hJ g) (hJp g)
        (hF'e.mem_iff)
    filter_upwards [h1, h2] with q ⟨g, hg⟩ h3
    rw [one_smul] at hg
    exact ⟨g, (h3 g).2 hg⟩
  let Vg : G → Set NormalTubeCylinder := fun g => V ∩ (fun q => g • Ψ q) ⁻¹' F'
  have hcg : ∀ g : G, ContinuousOn (fun q => g • Ψ q) V := fun g =>
    (cw_lift_smul hproj h g).2.2.1.mono hV
  have hVgm : ∀ g, MeasurableSet (Vg g) := fun g => cw_meas_inter (hcg g) hVm hF'm
  let e : X → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy x)
  have he : AEMeasurable e (riemannianVolume 𝓘(ℝ, E) X) := by
    have := lsuB1_trace_aemeasurable hu.hasLocallyFiniteKSEnergy
    rw [Measure.restrict_univ] at this
    exact this.ennreal_ofReal
  have hle : V ≤ᵐ[volume] ⋃ g, Vg g := by
    have := (ae_restrict_iff' hVm).1 hcov
    filter_upwards [this] with q hq hqV
    obtain ⟨g, hg⟩ := hq hqV
    exact Set.mem_iUnion.2 ⟨g, hqV, hg⟩
  have hterm : ∀ g, ∫⁻ q in Vg g, ENNReal.ofReal (cwJ E Ψ q) * e (Ψ q) =
      ∫⁻ x in (fun q => g • Ψ q) '' Vg g, e x ∂riemannianVolume 𝓘(ℝ, E) X := by
    intro g
    have hs : Vg g ⊆ V := Set.inter_subset_left
    rw [← cw_lintegral_image hfin (hVgm g) ((hinjg g).mono hs) (fun q hq => hd g q (hs hq))
      ((hJ g).mono_measure (Measure.restrict_mono hs le_rfl)) he]
    refine lintegral_congr_ae ?_
    have hk := cw_deck hfin hproj hsmooth hmetric h u hu g
    filter_upwards [ae_mono (Measure.restrict_mono (hs.trans hV) le_rfl) hk] with q hq
    simp only [e]
    rw [hq.1, hq.2]
  have hdisj : Pairwise fun g g' => Disjoint ((fun q => g • Ψ q) '' Vg g)
      ((fun q => g' • Ψ q) '' Vg g') := by
    intro g g' hgg
    rw [Set.disjoint_left]
    rintro x ⟨q, hq, rfl⟩ ⟨q', hq', he'⟩
    apply hgg
    have h1 := congrArg proj he'
    simp only [hproj.map_smul] at h1
    have h2 := hinj hq'.1 hq.1 h1
    subst h2
    exact (IsCancelSMul.right_cancel _ _ _ he').symm
  have him : ∀ g, MeasurableSet ((fun q => g • Ψ q) '' Vg g) := fun g =>
    (hVgm g).image_of_continuousOn_injOn ((hcg g).mono Set.inter_subset_left)
      ((hinjg g).mono Set.inter_subset_left)
  calc ∫⁻ q in V, ENNReal.ofReal (cwJ E Ψ q) * e (Ψ q)
      ≤ ∫⁻ q in ⋃ g, Vg g, ENNReal.ofReal (cwJ E Ψ q) * e (Ψ q) := lintegral_mono_set' hle
    _ ≤ ∑' g, ∫⁻ q in Vg g, ENNReal.ofReal (cwJ E Ψ q) * e (Ψ q) := lintegral_iUnion_le _ _
    _ = ∑' g, ∫⁻ x in (fun q => g • Ψ q) '' Vg g, e x ∂riemannianVolume 𝓘(ℝ, E) X :=
        tsum_congr hterm
    _ = ∫⁻ x in ⋃ g, (fun q => g • Ψ q) '' Vg g, e x ∂riemannianVolume 𝓘(ℝ, E) X :=
        (lintegral_iUnion him hdisj _).symm
    _ ≤ ∫⁻ x in proj ⁻¹' T ∩ F, e x ∂riemannianVolume 𝓘(ℝ, E) X := by
        refine lintegral_mono_set (Set.iUnion_subset fun g => ?_)
        rintro x ⟨q, hq, rfl⟩
        exact ⟨by change proj (g • Ψ q) ∈ T; rw [hproj.map_smul]; exact hT q hq.1, hF'F hq.2⟩

theorem cw_vol : riemannianVolume 𝓘(ℝ, NormalTubeCylinder) NormalTubeCylinder =
    (volume : Measure NormalTubeCylinder) := by
  ext s hs
  have h := smoothDensity_volume_image_basis (V := NormalTubeCylinder) (X := NormalTubeCylinder)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (finCongr (by simp)) (f := id) hs
    (Set.injOn_id s) (fun q _ => mdifferentiableAt_id)
  rw [OrthonormalBasis.addHaar_eq_volume, Set.image_id] at h
  rw [h]
  have hj : ∀ q : NormalTubeCylinder, smoothDensity_jacobian NormalTubeCylinder
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (id : NormalTubeCylinder → NormalTubeCylinder) q
        = 1 := by
    intro q
    have hg : Matrix.gram ℝ (fun i => mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, NormalTubeCylinder)
        (id : NormalTubeCylinder → NormalTubeCylinder) q
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) = 1 := by
      ext i j
      rw [mfderiv_id]
      change inner ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i : NormalTubeCylinder)
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j) = _
      rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
    unfold smoothDensity_jacobian
    rw [hg]; simp
  simp [hj]

/-- Selected and complementary logarithmic coordinates as a cylinder point. -/
noncomputable def cwK (β : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : NormalTubeCylinder :=
  normalTubeCylinderPoint ⟨x.2.1, x.2.2⟩ (x.1.1 - β) x.1.2

theorem cwK_pt (a : Bool) (β : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    cwPt a β (cwK β x) = if a then ((⟨x.2.1, x.2.2⟩ : ℂ), (⟨x.1.1, x.1.2⟩ : ℂ))
      else ((⟨x.1.1, x.1.2⟩ : ℂ), (⟨x.2.1, x.2.2⟩ : ℂ)) := by
  have h : (cwK β x) 2 + β = x.1.1 := sub_add_cancel _ _
  unfold cwPt
  rw [h]
  rfl

theorem cw_cplx_mp : MeasurePreserving (fun y : ℝ × ℝ => (⟨y.1, y.2⟩ : ℂ)) volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd

theorem cw_eta_mp (β : ℝ) :
    MeasurePreserving (fun w : ℝ × (ℝ × ℝ) => ((⟨w.2.1, w.2.2⟩ : ℂ), w.1 - β)) volume volume := by
  have h1 : MeasurePreserving (Prod.swap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact (cw_cplx_mp.prod (measurePreserving_sub_right volume β)).comp h1

theorem cw_K_mp (β : ℝ) : MeasurePreserving (cwK β) volume volume := by
  have h1 : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) volume volume :=
    Measure.measurePreserving_swap
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : (ℝ × ℝ) × (ℝ × ℝ) →
      ((ℝ × ℝ) × ℝ) × ℝ) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
      (volume : Measure ℝ)).symm _
  have h3 := ((cw_cplx_mp.prod (measurePreserving_sub_right (volume : Measure ℝ) β)).prod
    (MeasurePreserving.id (volume : Measure ℝ)))
  exact lsuB3_coord_mp.comp (h3.comp (h2.comp h1))

theorem cw_circle (s θ : ℝ) : circleMap 0 (Real.exp (-s)) θ = ksLogPolarPoint s θ := by
  unfold circleMap ksLogPolarPoint
  rw [zero_add, Complex.exp_add]
  simp

/-- The crossing coordinates of the pair (selected, complementary). -/
noncomputable def cwz (a : Bool) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ × ℂ :=
  if a then crossingPolarPoint (Real.exp (-x.2.1)) x.2.2 (Real.exp (-x.1.1)) x.1.2
  else crossingPolarPoint (Real.exp (-x.1.1)) x.1.2 (Real.exp (-x.2.1)) x.2.2

theorem cwz_eq (a : Bool) (β : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : cwz a x = cwZ (cwPt a β (cwK β x)) := by
  rw [cwK_pt]
  cases a <;> simp only [cwz, crossingPolarPoint, cw_circle, cwZ] <;> rfl

noncomputable def cwForm {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  if a then crossingSectionForm H u hu x.2 x.1 else crossingSectionForm H u hu x.1 x.2

/-- Squared radial and angular speeds in the selected coordinate. -/
noncomputable def cwr {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ksDirectionalEnergy (cwForm H u hu a x) (if a then (0, (cwz a x).2) else ((cwz a x).1, 0))

noncomputable def cwg {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ksDirectionalEnergy (cwForm H u hu a x)
    (if a then (0, Complex.I * (cwz a x).2) else (Complex.I * (cwz a x).1, 0))

theorem cw_form_eq {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) (β : ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let w := H.liftPoint (cwPt a β (cwK β x))
    let d := (show E →L[ℝ] (ℂ × ℂ) from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N c ∘ proj) w).inverse
    cwForm H u hu a x =
      ((ksPullbackTensor 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy).form w).compl₁₂
        d.toLinearMap d.toLinearMap := by
  rw [cwK_pt]
  cases a <;> rfl

/-- The section in the selected cylinder coordinates. -/
noncomputable def cwSec {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (a : Bool) (β : ℝ)
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β) :
    NormalTubeCylinderSection {p : ℂ | β < p.re} Z where
  lift q := u (H.liftPoint (cwPt a β q))
  monodromy := ρ (if a then H.meridian₂ else H.meridian₁)
  twist p hp t ht θ := by
    have hq : normalTubeCylinderPoint p t θ ∈ cwW β := lsuB2_point_mem hp ht θ
    have hre := cw_pt_re (a := a) hq
    have hs := H.shifts _ (h1.trans_lt hre.1) (h2.trans_lt hre.2)
    have hadd : (⟨t + β, θ + 2 * Real.pi⟩ : ℂ) = ⟨t + β, θ⟩ + ⟨0, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp
    cases a
    · have e : cwPt false β (normalTubeCylinderPoint p t (θ + 2 * Real.pi)) =
          ((cwPt false β (normalTubeCylinderPoint p t θ)).1 + ⟨0, 2 * Real.pi⟩,
            (cwPt false β (normalTubeCylinderPoint p t θ)).2) :=
        Prod.ext hadd rfl
      rw [e, hs.1]
      exact u.map_smul' _ _
    · have e : cwPt true β (normalTubeCylinderPoint p t (θ + 2 * Real.pi)) =
          ((cwPt true β (normalTubeCylinderPoint p t θ)).1,
            (cwPt true β (normalTubeCylinderPoint p t θ)).2 + ⟨0, 2 * Real.pi⟩) :=
        Prod.ext rfl hadd
      rw [e, hs.2]
      exact u.map_smul' _ _

theorem cw_rg_eq {c : B.crossings} (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β)
    {x : (ℝ × ℝ) × (ℝ × ℝ)} (hx : cwK β x ∈ cwW β) :
    let Ψ := fun q => H.liftPoint (cwPt a β q)
    let q := cwK β x
    let D : NormalTubeCylinder →L[ℝ] E := mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q
    let t : LinearMap.BilinForm ℝ E :=
      (ksPullbackTensor 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy).form (Ψ q)
    cwr H u hu a x = t (D (EuclideanSpace.single 2 1)) (D (EuclideanSpace.single 2 1)) ∧
    cwg H u hu a x = t (D (EuclideanSpace.single 3 1)) (D (EuclideanSpace.single 3 1)) := by
  intro Ψ q D t
  have h := cw_model_lift H (a := a) h1 h2
  have hf := fun i => cw_form hfin hsmooth h hx i t
  unfold cwr cwg
  rw [cw_form_eq H u hu a β x, cwz_eq a β x]
  cases a
  · exact ⟨hf 0, hf 1⟩
  · exact ⟨hf 2, hf 3⟩

noncomputable def cwm (β : ℝ) : Measure ℝ := volume.restrict (Set.Ioi β)
noncomputable def cwθ : Measure ℝ := volume.restrict (Set.Ioo 0 (2 * Real.pi))
noncomputable def cwν (β : ℝ) : Measure (ℝ × ℝ) := (cwm β).prod cwθ

instance (β : ℝ) : SFinite (cwm β) := by unfold cwm; infer_instance
instance : IsFiniteMeasure cwθ := by unfold cwθ; infer_instance
instance (β : ℝ) : SFinite (cwν β) := by unfold cwν; infer_instance

theorem cwP_eq (β : ℝ) : (cwν β).prod (cwν β) =
    volume.restrict ((Set.Ioi β ×ˢ Set.Ioo 0 (2 * Real.pi)) ×ˢ
      (Set.Ioi β ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
  unfold cwν cwm cwθ
  rw [Measure.prod_restrict, Measure.prod_restrict]
  rfl

theorem cwK_mem {β : ℝ} {x : (ℝ × ℝ) × (ℝ × ℝ)} : cwK β x ∈ cwW β ↔ β < x.2.1 ∧ β < x.1.1 := by
  rw [cw_mem_W]
  change β < x.2.1 ∧ 0 < x.1.1 - β ↔ _
  rw [sub_pos]

theorem cwP_le (β : ℝ) : (cwν β).prod (cwν β) ≤ volume.restrict (cwK β ⁻¹' cwW β) := by
  rw [cwP_eq]
  refine Measure.restrict_mono ?_ le_rfl
  rintro x ⟨h1, h2⟩
  exact cwK_mem.2 ⟨h2.1, h1.1⟩

theorem cwK_mp' (β : ℝ) : MeasurePreserving (cwK β) (volume.restrict (cwK β ⁻¹' cwW β))
    (volume.restrict (cwW β)) :=
  (cw_K_mp β).restrict_preimage (cw_isOpen_W β).measurableSet

theorem cwP_ae {β : ℝ} {p : NormalTubeCylinder → Prop}
    (h : ∀ᵐ q ∂(volume.restrict (cwW β) : Measure NormalTubeCylinder), p q) :
    ∀ᵐ x ∂(cwν β).prod (cwν β), p (cwK β x) :=
  ae_mono (cwP_le β) ((cwK_mp' β).quasiMeasurePreserving.ae h)

theorem cwP_aemeas {β : ℝ} {f : NormalTubeCylinder → ℝ}
    (h : AEMeasurable f (volume.restrict (cwW β))) :
    AEMeasurable (fun x => f (cwK β x)) ((cwν β).prod (cwν β)) :=
  (h.comp_quasiMeasurePreserving (cwK_mp' β).quasiMeasurePreserving).mono_measure (cwP_le β)

section CwFacts
variable {K : C.PoincareKahler P} {c : B.crossings}

theorem cw_facts (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β) :
    ∃ hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
        (normalTubeCylinderDomain {p : ℂ | β < p.re}) (cwSec H u a β h1 h2).lift,
      ∀ᵐ x ∂(cwν β).prod (cwν β),
        cwr H u hu a x = normalTubeDirectionalEnergy (f := cwSec H u a β h1 h2) hg 2 (cwK β x) ∧
        cwg H u hu a x = normalTubeDirectionalEnergy (f := cwSec H u a β h1 h2) hg 3 (cwK β x) := by
  have h := cw_model_lift H (a := a) h1 h2
  have hg := cw_comp_energy hsmooth hmetric h hu
  refine ⟨hg, ?_⟩
  have hp := cw_pull hfin hsmooth hmetric h hu hg (fun _ => rfl)
  filter_upwards [cwP_ae hp, cwP_ae (ae_restrict_mem (cw_isOpen_W β).measurableSet)] with x hx hm
  have := cw_rg_eq hfin hsmooth H u hu a h1 h2 hm
  exact ⟨this.1.trans (hx _ _).symm, this.2.trans (hx _ _).symm⟩

theorem cw_meas (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β) :
    AEMeasurable (cwr H u hu a) ((cwν β).prod (cwν β)) ∧
    AEMeasurable (cwg H u hu a) ((cwν β).prod (cwν β)) ∧
    ∀ᵐ x ∂(cwν β).prod (cwν β), 0 ≤ cwr H u hu a x ∧ 0 ≤ cwg H u hu a x := by
  obtain ⟨hg, he⟩ := cw_facts hfin hsmooth hmetric H u hu a h1 h2
  refine ⟨(cwP_aemeas (lsuB3_energy_aemeasurable hg 2)).congr (he.mono fun x h => h.1.symm),
    (cwP_aemeas (lsuB3_energy_aemeasurable hg 3)).congr (he.mono fun x h => h.2.symm), ?_⟩
  filter_upwards [he, cwP_ae (lsuB3_energy_nonneg hg)] with x h3 h4
  rw [h3.1, h3.2]
  exact ⟨h4 2, h4 3⟩

theorem cw_circle_bound (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β) :
    ∀ᵐ q ∂(cwm β).prod (cwν β),
      ENNReal.ofReal (circleEnergy (ρ (if a then H.meridian₂ else H.meridian₁))) ≤
        ∫⁻ t, ENNReal.ofReal (cwg H u hu a ((q.1, t), q.2)) ∂cwθ := by
  obtain ⟨hg, he⟩ := cw_facts hfin hsmooth hmetric H u hu a h1 h2
  have h := cw_model_lift H (a := a) h1 h2
  have hΩ : IsOpen {p : ℂ | β < p.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousOn (cwSec H u a β h1 h2).lift
      (normalTubeCylinderDomain {p : ℂ | β < p.re}) := hu.1.comp_continuousOn h.2.2.1
  have hb := lsuB3_circle_ae hΩ hg hcont
  have hmp := (cw_eta_mp β).restrict_preimage (hΩ.prod (isOpen_Ioi (a := (0 : ℝ)))).measurableSet
  have hb' := hmp.quasiMeasurePreserving.ae hb
  have hle : (cwm β).prod (cwν β) ≤ volume.restrict
      ((fun w : ℝ × (ℝ × ℝ) => ((⟨w.2.1, w.2.2⟩ : ℂ), w.1 - β)) ⁻¹'
        ({p : ℂ | β < p.re} ×ˢ Set.Ioi 0)) := by
    unfold cwν cwm cwθ
    rw [Measure.prod_restrict, Measure.prod_restrict]
    refine Measure.restrict_mono ?_ le_rfl
    rintro w ⟨a1, a2⟩
    exact ⟨a2.1, (sub_pos.2 a1 : 0 < w.1 - β)⟩
  have hτ : MeasurePreserving (fun w : (ℝ × (ℝ × ℝ)) × ℝ => ((w.1.1, w.2), w.1.2))
      (((cwm β).prod (cwν β)).prod cwθ) ((cwν β).prod (cwν β)) :=
    cw_tau (μ := cwm β) (θ := cwθ) (ν := cwν β)
  have he' := Measure.ae_ae_of_ae_prod (hτ.quasiMeasurePreserving.ae he)
  filter_upwards [ae_mono hle hb', he'] with q h3 h4
  refine h3.trans (le_of_eq ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [h4] with t ht
  exact congrArg ENNReal.ofReal ht.2.symm

theorem cwK_cont (β : ℝ) : Continuous (cwK β) := by
  have : cwK β = fun x => lsuB3_coord
      ((Complex.equivRealProdCLM.symm (x.2.1, x.2.2), x.1.1 - β), x.1.2) := rfl
  rw [this]
  fun_prop

theorem cw_box_finite (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β)
    {s₀ : ℝ} (hs₀ : β < s₀) (T : ℝ) :
    ∫⁻ x in {x : (ℝ × ℝ) × (ℝ × ℝ) | (s₀ ≤ x.1.1 ∧ x.1.1 ≤ T) ∧ s₀ ≤ x.2.1 ∧ x.2.1 ≤ T},
      ENNReal.ofReal (cwr H u hu a x + cwg H u hu a x) ∂(cwν β).prod (cwν β) < ⊤ := by
  obtain ⟨hg, he⟩ := cw_facts hfin hsmooth hmetric H u hu a h1 h2
  let f := cwSec H u a β h1 h2
  let Q : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Set.Icc s₀ T ×ˢ Set.Icc 0 (2 * Real.pi)) ×ˢ
    (Set.Icc s₀ T ×ˢ Set.Icc 0 (2 * Real.pi))
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hKc := hQ.image (cwK_cont β)
  have hsub : cwK β '' Q ⊆ normalTubeCylinderDomain {p : ℂ | β < p.re} := by
    rintro _ ⟨x, hx, rfl⟩
    exact cwK_mem.2 ⟨hs₀.trans_le hx.2.1.1, hs₀.trans_le hx.1.1.1⟩
  have hi := fun i : Fin 4 => ksPullbackTensor_integrableOn_compact 𝓘(ℝ, NormalTubeCylinder) hg
    (fun _ => EuclideanSpace.single i 1) (fun _ => EuclideanSpace.single i 1)
    (lsuB3_constField _ _) (lsuB3_constField _ _) hKc hsub
  simp only [cw_vol] at hi
  let g : NormalTubeCylinder → ℝ := fun q =>
    normalTubeDirectionalEnergy (f := f) hg 2 q + normalTubeDirectionalEnergy (f := f) hg 3 q
  have hgi : IntegrableOn g (cwK β '' Q) := (hi 2).add (hi 3)
  have hfinite := hgi.lintegral_lt_top
  have hmp := (cw_K_mp β).restrict_preimage hKc.measurableSet
  have hcomp : ∫⁻ x in cwK β ⁻¹' (cwK β '' Q), ENNReal.ofReal (g (cwK β x)) =
      ∫⁻ q in cwK β '' Q, ENNReal.ofReal (g q) := by
    have hm : AEMeasurable (fun q => ENNReal.ofReal (g q)) (volume.restrict (cwK β '' Q)) :=
      hgi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← hmp.map_eq] at hm ⊢
    exact (lintegral_map' hm hmp.measurable.aemeasurable).symm
  rw [← hcomp] at hfinite
  refine lt_of_le_of_lt ?_ hfinite
  have hms : MeasurableSet {x : (ℝ × ℝ) × (ℝ × ℝ) |
      (s₀ ≤ x.1.1 ∧ x.1.1 ≤ T) ∧ s₀ ≤ x.2.1 ∧ x.2.1 ≤ T} := by
    have hf : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.2.1)) := by fun_prop
    exact hf ((measurableSet_Icc (a := s₀) (b := T)).prod (measurableSet_Icc (a := s₀) (b := T)))
  have e1 : ∫⁻ x in {x : (ℝ × ℝ) × (ℝ × ℝ) |
      (s₀ ≤ x.1.1 ∧ x.1.1 ≤ T) ∧ s₀ ≤ x.2.1 ∧ x.2.1 ≤ T},
      ENNReal.ofReal (cwr H u hu a x + cwg H u hu a x) ∂(cwν β).prod (cwν β) =
      ∫⁻ x in {x : (ℝ × ℝ) × (ℝ × ℝ) | (s₀ ≤ x.1.1 ∧ x.1.1 ≤ T) ∧ s₀ ≤ x.2.1 ∧ x.2.1 ≤ T},
      ENNReal.ofReal (g (cwK β x)) ∂(cwν β).prod (cwν β) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he] with x hx
    rw [hx.1, hx.2]
  rw [e1, cwP_eq, Measure.restrict_restrict hms]
  refine lintegral_mono_set ?_
  rintro x ⟨⟨a1, a2⟩, b1, b2⟩
  exact ⟨x, ⟨⟨a1, Set.Ioo_subset_Icc_self b1.2⟩, ⟨a2, Set.Ioo_subset_Icc_self b2.2⟩⟩, rfl⟩

noncomputable def cwQ (w : ℂ) : ℂ := ksLogPolarPoint w.re w.im

noncomputable def cwQ' (w : ℂ) : ℂ →L[ℝ] ℂ :=
  cwQ w • (-(Complex.ofRealCLM.comp Complex.reCLM) +
    Complex.I • Complex.ofRealCLM.comp Complex.imCLM)

theorem cwQ_deriv (w : ℂ) : HasFDerivAt cwQ (cwQ' w) w := by
  have h1 := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt (x := w)
  have h2 := (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := w)
  have h := (h1.neg.add (h2.const_smul Complex.I)).cexp
  have e : cwQ = fun w => Complex.exp (-(Complex.ofRealCLM.comp Complex.reCLM) w +
        Complex.I • (Complex.ofRealCLM.comp Complex.imCLM) w) := by
    funext w
    simp [cwQ, ksLogPolarPoint, mul_comm]
  have e' : cwQ' w = Complex.exp (-(Complex.ofRealCLM.comp Complex.reCLM) w +
        Complex.I • (Complex.ofRealCLM.comp Complex.imCLM) w) •
      (-(Complex.ofRealCLM.comp Complex.reCLM) +
        Complex.I • Complex.ofRealCLM.comp Complex.imCLM) := by
    unfold cwQ'
    rw [congrFun e w]
  rw [e', e]
  exact h

theorem cwQ_det (w : ℂ) : |(cwQ' w).det| = ‖cwQ w‖ ^ 2 := by
  have h : (cwQ' w).det = -(Complex.normSq (cwQ w)) := by
    change LinearMap.det (cwQ' w).toLinearMap = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have a1 : cwQ' w 1 = -cwQ w := by
      change cwQ w * (-((1 : ℂ).re : ℂ) + Complex.I * ((1 : ℂ).im : ℂ)) = _
      simp
    have a2 : cwQ' w Complex.I = cwQ w * Complex.I := by
      change cwQ w * (-((Complex.I : ℂ).re : ℂ) + Complex.I * ((Complex.I : ℂ).im : ℂ)) = _
      simp
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one, ContinuousLinearMap.coe_coe, a1, a2, Complex.coe_basisOneI_repr]
    simp [Complex.normSq_apply]
    ring
  rw [h, abs_neg, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]

def cwStrip : Set ℂ := {w | w.im ∈ Set.Ioo 0 (2 * Real.pi)}

theorem cwStrip_meas : MeasurableSet cwStrip := Complex.measurable_im measurableSet_Ioo

theorem cwQ_inj : Set.InjOn cwQ cwStrip := by
  intro w hw w' hw' h
  have := cw_polar_inj h hw hw'
  exact Complex.ext this.1 this.2

theorem cwQ_surj {z : ℂ} (hz : z.im ≠ 0) : ∃ w ∈ cwStrip, cwQ w = z := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz rfl
  have hp := Real.pi_pos
  have key : ∀ n : ℤ, cwQ ⟨-Real.log ‖z‖, z.arg + n * (2 * Real.pi)⟩ = z := by
    intro n
    unfold cwQ ksLogPolarPoint
    have e : (-((-Real.log ‖z‖ : ℝ) : ℂ) + ((z.arg + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        Complex.log z + n * (2 * Real.pi * Complex.I) := by
      unfold Complex.log
      push_cast; ring
    change Complex.exp (-((-Real.log ‖z‖ : ℝ) : ℂ) +
      ((z.arg + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = z
    rw [e, Complex.exp_add, Complex.exp_log hz0, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have h0 : z.arg ≠ 0 := by
    intro h
    exact hz (Complex.arg_eq_zero_iff.1 h).2
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨_, ?_, key 1⟩
    change z.arg + (1 : ℤ) * (2 * Real.pi) ∈ Set.Ioo 0 (2 * Real.pi)
    push_cast
    constructor <;> linarith
  · refine ⟨_, ?_, key 0⟩
    change z.arg + (0 : ℤ) * (2 * Real.pi) ∈ Set.Ioo 0 (2 * Real.pi)
    push_cast
    constructor <;> linarith

theorem cw_real_null : volume {z : ℂ | z.im = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure ℂ)
    (LinearMap.ker (Complex.imCLM : ℂ →L[ℝ] ℝ).toLinearMap) (by
      intro h
      have : Complex.I ∈ LinearMap.ker (Complex.imCLM : ℂ →L[ℝ] ℝ).toLinearMap := by
        rw [h]; trivial
      have h2 : Complex.I.im = 0 := this
      simp at h2)
  exact h

theorem cwQ_mp : MeasurePreserving cwQ (volume.restrict cwStrip) crossingLogPolarMeasure := by
  have hm : Measurable cwQ :=
    (continuous_iff_continuousAt.2 fun w => (cwQ_deriv w).continuousAt).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  have hs' : MeasurableSet (cwStrip ∩ cwQ ⁻¹' s) := cwStrip_meas.inter (hm hs)
  have hae : s =ᵐ[volume] cwQ '' (cwStrip ∩ cwQ ⁻¹' s) := by
    have h0 : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using cw_real_null
    filter_upwards [h0] with z hz
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := cwQ_surj hz
      exact ⟨w, ⟨hw, h⟩, rfl⟩
    · rintro ⟨w, ⟨-, h⟩, rfl⟩
      exact h
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), crossingLogPolarMeasure,
    withDensity_apply _ hs, setLIntegral_congr hae,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs'
      (fun w _ => (cwQ_deriv w).hasFDerivWithinAt) (cwQ_inj.mono Set.inter_subset_left)]
  have : ∀ w, ENNReal.ofReal |(cwQ' w).det| * ENNReal.ofReal ((‖cwQ w‖ ^ 2)⁻¹) = 1 := by
    intro w
    have h : 0 < ‖cwQ w‖ ^ 2 := by
      have := norm_pos_iff.2 (cw_polar_ne w.re w.im)
      exact pow_pos this 2
    rw [cwQ_det, ← ENNReal.ofReal_mul h.le, mul_inv_cancel₀ h.ne', ENNReal.ofReal_one]
  simp only [this]
  rw [setLIntegral_one, Set.inter_comm]

noncomputable def cwP (x : ℝ × ℝ) : ℂ := ksLogPolarPoint x.1 x.2

theorem cwP_mp : MeasurePreserving cwP
    (volume.restrict (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi))) crossingLogPolarMeasure := by
  have h := cwQ_mp.comp (cw_cplx_mp.restrict_preimage cwStrip_meas)
  have e : (fun y : ℝ × ℝ => (⟨y.1, y.2⟩ : ℂ)) ⁻¹' cwStrip =
      Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi) := by
    ext y
    simp [cwStrip]
  rw [e] at h
  exact h

theorem cw_annulus_iff {R : ℝ} (hR : 0 < R) (T : ℝ) (x : ℝ × ℝ) :
    cwP x ∈ complexAnnulus (Real.exp (-T)) R ↔ diskLogRadius R < x.1 ∧ x.1 < T := by
  change Real.exp (-T) < ‖ksLogPolarPoint x.1 x.2‖ ∧ ‖ksLogPolarPoint x.1 x.2‖ < R ↔ _
  rw [cw_norm_polar, Real.exp_lt_exp, neg_lt_neg_iff, ← Real.lt_log_iff_exp_lt hR]
  unfold diskLogRadius
  rw [one_div, Real.log_inv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩

def cwD (S T : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | x.1.1 < T ∧ x.2.1 < T ∧ ¬ (x.1.1 < S ∧ x.2.1 < S)}

theorem cwD_meas (S T : ℝ) : MeasurableSet (cwD S T) := by
  have hf : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.2.1)) := by fun_prop
  have h : MeasurableSet ((Set.Iio T ×ˢ Set.Iio T) \ (Set.Iio S ×ˢ Set.Iio S)) :=
    (measurableSet_Iio.prod measurableSet_Iio).diff (measurableSet_Iio.prod measurableSet_Iio)
  have h2 := hf h
  convert h2 using 1
  ext x
  simp [cwD, and_assoc]

theorem cw_shell_iff {R : ℝ} (hR : 0 < R) (S T : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (cwP x.1, cwP x.2) ∈ crossingShell R (Real.exp (-T)) (Real.exp (-S)) ↔
      (diskLogRadius R < x.1.1 ∧ diskLogRadius R < x.2.1) ∧ x ∈ cwD S T := by
  change ((cwP x.1 ∈ complexAnnulus (Real.exp (-T)) R ∧ cwP x.2 ∈ complexAnnulus (Real.exp (-T)) R) ∧
    ¬ (cwP x.1 ∈ complexAnnulus (Real.exp (-S)) R ∧ cwP x.2 ∈ complexAnnulus (Real.exp (-S)) R)) ↔ _
  rw [cw_annulus_iff hR, cw_annulus_iff hR, cw_annulus_iff hR, cw_annulus_iff hR]
  change _ ↔ _ ∧ _ ∧ _ ∧ _
  tauto

theorem cw_model {R : ℝ}
    (A : CrossingAxisParametrizations N c R) {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y)
    (S T : ℝ) :
    A.modelMeasure K gi gj (crossingShell R (Real.exp (-T)) (Real.exp (-S))) =
      ∫⁻ x in cwD S T, (ENNReal.ofReal (circleEnergy gj) * A.density₁ K (cwP x.1) +
        ENNReal.ofReal (circleEnergy gi) * A.density₂ K (cwP x.2)) / ENNReal.ofReal (2 * Real.pi)
        ∂(cwν (diskLogRadius R)).prod (cwν (diskLogRadius R)) := by
  haveI := lsuD_logPolar_sfinite
  obtain ⟨m1, m2, -⟩ := lsu_axis_density K A
  have hmp := cwP_mp.prod cwP_mp
  have hs := lsuD_shell_measurable R (Real.exp (-T)) (Real.exp (-S))
  have hw : Measurable (fun z : ℂ × ℂ => (ENNReal.ofReal (circleEnergy gj) * A.density₁ K z.1 +
        ENNReal.ofReal (circleEnergy gi) * A.density₂ K z.2) / ENNReal.ofReal (2 * Real.pi)) :=
    (((m1.comp measurable_fst).const_mul _).add ((m2.comp measurable_snd).const_mul _)).div_const _
  have h1 := crossingModelMeasure_eq gi gj (A.density₁ K) (A.density₂ K) _ hs
  refine h1.trans ?_
  refine (hmp.setLIntegral_comp_preimage hs hw).symm.trans ?_
  have hpm : MeasurableSet (Prod.map cwP cwP ⁻¹'
      crossingShell R (Real.exp (-T)) (Real.exp (-S))) := hmp.measurable hs
  rw [cwP_eq, Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_restrict hpm,
    Measure.restrict_restrict (cwD_meas S T)]
  have e : Prod.map cwP cwP ⁻¹' crossingShell R (Real.exp (-T)) (Real.exp (-S)) ∩
      (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi)) ×ˢ (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi)) =
      cwD S T ∩ (Set.Ioi (diskLogRadius R) ×ˢ Set.Ioo 0 (2 * Real.pi)) ×ˢ
        (Set.Ioi (diskLogRadius R) ×ˢ Set.Ioo 0 (2 * Real.pi)) := by
    ext x
    have := cw_shell_iff A.radius_pos S T x
    constructor
    · rintro ⟨a1, ⟨-, a2⟩, ⟨-, a3⟩⟩
      have b := this.1 a1
      exact ⟨b.2, ⟨b.1.1, a2⟩, ⟨b.1.2, a3⟩⟩
    · rintro ⟨a1, ⟨b1, a2⟩, ⟨b2, a3⟩⟩
      exact ⟨this.2 ⟨⟨b1, b2⟩, a1⟩, ⟨trivial, a2⟩, ⟨trivial, a3⟩⟩
  rw [e]
  rfl

theorem cw_elem {R R₁ c₀ : ℝ} (hRR : R < R₁) {k : ℂ → ℝ} (hk : ContinuousOn k (Metric.ball 0 R₁))
    (hh : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R₁ → 1 ≤ c₀ - Real.log (Complex.normSq z))
    (hp : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R₁ →
      0 < 1 / (c₀ - Real.log (Complex.normSq z)) ^ 2 + ‖z‖ ^ 2 * k z) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      κ / (1 + Real.log ‖z‖ ^ 2) ≤
        1 / (c₀ - Real.log (Complex.normSq z)) ^ 2 + ‖z‖ ^ 2 * k z := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hk.mono (Metric.closedBall_subset_ball hRR))
  let A : ℝ := 2 * c₀ ^ 2 + 8
  have hA : 0 < A := by positivity
  let ψ : ℝ → ℝ := fun x => |M| * (x ^ 2 + (x * Real.log x) ^ 2)
  have hψ : Continuous ψ := by
    have := Real.continuous_mul_log
    fun_prop
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ψ x < 1 / (2 * A) := by
    have := hψ.continuousAt.eventually_lt (continuousAt_const (y := 1 / (2 * A)))
      (x₀ := (0 : ℝ)) (by rw [hψ0]; positivity)
    exact this
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  have hlog : ∀ z : ℂ, 0 < ‖z‖ → Real.log (Complex.normSq z) = 2 * Real.log ‖z‖ := by
    intro z hz
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; norm_num
  let G : ℂ → ℝ := fun z => 1 / (c₀ - Real.log (Complex.normSq z)) ^ 2 + ‖z‖ ^ 2 * k z
  let Q : Set ℂ := Metric.closedBall 0 R ∩ {z | r ≤ ‖z‖}
  have hQ : IsCompact Q := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hQs : ∀ z ∈ Q, 0 < ‖z‖ ∧ ‖z‖ < R₁ := fun z hz =>
    ⟨hr.trans_le hz.2, (mem_closedBall_zero_iff.1 hz.1).trans_lt hRR⟩
  have hGc : ContinuousOn G Q := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.div ((continuousOn_const.sub ?_).pow 2) ?_
      · exact Complex.continuous_normSq.continuousOn.log fun z hz =>
          (Complex.normSq_pos.2 (norm_pos_iff.1 (hQs z hz).1)).ne'
      · intro z hz
        have := hh z (hQs z hz).1 (hQs z hz).2
        exact pow_ne_zero 2 (zero_lt_one.trans_le this).ne'
    · exact (continuous_norm.pow 2).continuousOn.mul (hk.mono fun z hz =>
        mem_ball_zero_iff.2 (hQs z hz).2)
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Q, m ≤ G z := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hQ.exists_isMinOn h hGc
      exact ⟨G z₀, hp z₀ (hQs z₀ hz₀).1 (hQs z₀ hz₀).2, fun z hz => hmin hz⟩
  obtain ⟨m, hm, hmG⟩ := hm
  refine ⟨min (1 / (2 * A)) m, by positivity, fun z hz hzR => ?_⟩
  have h1 : 1 ≤ 1 + Real.log ‖z‖ ^ 2 := by nlinarith [sq_nonneg (Real.log ‖z‖)]
  rw [div_le_iff₀ (by linarith)]
  change _ ≤ G z * _
  by_cases hzr : r ≤ ‖z‖
  · have h2 := hmG z ⟨mem_closedBall_zero_iff.2 hzR.le, hzr⟩
    calc min (1 / (2 * A)) m ≤ m := min_le_right _ _
      _ ≤ G z := h2
      _ ≤ G z * (1 + Real.log ‖z‖ ^ 2) := le_mul_of_one_le_right (hm.le.trans h2) h1
  · push Not at hzr
    have h2 := hrb (y := ‖z‖) (by simpa using hzr)
    have h3 := hh z hz (hzR.trans hRR)
    rw [hlog z hz] at h3
    have h4 : (c₀ - 2 * Real.log ‖z‖) ^ 2 ≤ A * (1 + Real.log ‖z‖ ^ 2) := by
      simp only [A]
      nlinarith [sq_nonneg (c₀ + 2 * Real.log ‖z‖), sq_nonneg (Real.log ‖z‖), sq_nonneg c₀,
        mul_nonneg (sq_nonneg c₀) (sq_nonneg (Real.log ‖z‖))]
    have h5 : 1 / A ≤ 1 / (c₀ - 2 * Real.log ‖z‖) ^ 2 * (1 + Real.log ‖z‖ ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hA (by positivity)]
      linarith
    have h6 := hM z (mem_closedBall_zero_iff.2 hzR.le)
    have h7 : -|M| ≤ k z := by
      have := neg_abs_le (k z)
      rw [Real.norm_eq_abs] at h6
      linarith [le_abs_self M]
    have h8 : -ψ ‖z‖ ≤ ‖z‖ ^ 2 * k z * (1 + Real.log ‖z‖ ^ 2) := by
      have h9 : ψ ‖z‖ = |M| * (‖z‖ ^ 2 * (1 + Real.log ‖z‖ ^ 2)) := by simp only [ψ]; ring
      rw [h9]
      have h10 : 0 ≤ ‖z‖ ^ 2 * (1 + Real.log ‖z‖ ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h7 h10]
    have h11 : 1 / A = 1 / (2 * A) + 1 / (2 * A) := by field_simp; norm_num
    calc min (1 / (2 * A)) m ≤ 1 / (2 * A) := min_le_left _ _
      _ ≤ G z * (1 + Real.log ‖z‖ ^ 2) := by
        simp only [G]
        rw [hlog z hz, add_mul]
        linarith

theorem cw_levi_log {c₀ : ℝ} {z : ℂ} (hz : z ≠ 0) (hh : 1 ≤ c₀ - Real.log (Complex.normSq z)) :
    -poincareLeviTwoFormValue (fun w : ℂ => Real.log (c₀ - Real.log (Complex.normSq w))) z 1
      Complex.I = 1 / (‖z‖ ^ 2 * (c₀ - Real.log (Complex.normSq z)) ^ 2) := by
  let h : ℂ → ℝ := fun w => c₀ - Real.log (Complex.normSq w)
  have hn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (fun w : ℂ => Real.log (Complex.normSq w)) z :=
    poincareLogNormSmoothAt (F := ℂ) (equation := fun w : ℂ => w) contMDiffAt_id hz
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 h z :=
    (contMDiffAt_const (c := c₀)).sub hn
  have h1 := smoothDensity_logLevi (V := ℂ) hs (zero_lt_one.trans_le hh) (1 : ℂ) (1 : ℂ)
  have hl : poincareLeviTwoFormValue h z 1 (Complex.I • (1 : ℂ)) = 0 := by
    unfold poincareLeviTwoFormValue
    rw [poincareLeviConstSub hn, poincareLeviLogNorm (F := ℂ) (equation := fun w : ℂ => w)
      contMDiffAt_id hz]
    simp
  have hd : HasFDerivAt h (-((2 : ℝ) • (Complex.reCLM.comp
      ((z⁻¹ : ℂ) • ContinuousLinearMap.id ℝ ℂ)))) z := (smoothDensity_dlogNorm hz).const_sub c₀
  have hv : smoothDensity_heightVector (V := ℂ) h z 1 = z⁻¹ := by
    unfold smoothDensity_heightVector
    let d : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h z
    have e : ∀ v : ℂ, d v = -(2 * (z⁻¹ * v).re) := by
      intro v
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h z) v = _
      rw [mfderiv_eq_fderiv, hd.fderiv]
      rfl
    apply Complex.ext
    · change -(d (1 : ℂ)) / 2 = _
      rw [e, mul_one]; ring
    · change d (Complex.I • (1 : ℂ)) / 2 = _
      rw [e, smul_eq_mul, mul_one, Complex.mul_I_re]; ring
  rw [hl, hv, zero_div, sub_zero, smul_eq_mul, mul_one] at h1
  refine h1.trans ?_
  have h2 : smoothDensity_complexDot z⁻¹ z⁻¹ = 1 / ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, one_div, ← Complex.normSq_inv, Complex.normSq_apply]
    rfl
  rw [h2, div_div]

theorem cw_holo_smooth {V' A' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] [TopologicalSpace A'] [ChartedSpace V' A']
    [IsManifold 𝓘(ℂ, V') ⊤ A'] {F : ℂ → A'} {W : Set ℂ} (hW : IsOpen W)
    (hF : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, V') F W) {z : ℂ} (hz : z ∈ W) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, V') (⊤ : ℕ∞) F z := by
  let O : TopologicalSpace.Opens ℂ := ⟨W, hW⟩
  have h1 : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, V') (fun x : O => F x) := by
    intro x
    exact (hF.mdifferentiableAt (hW.mem_nhds x.2)).comp x
      ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1)).mdifferentiableAt one_ne_zero)
  have h2 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, V') (⊤ : ℕ∞) (fun x : O => F x) := h1.contMDiff
  exact contMDiffAt_subtype_iff.1 (h2 (⟨z, hz⟩ : O))

theorem cw_two_le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact h

theorem cw_levi_re {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    poincareLeviTwoFormValue φ z 1 Complex.I = (leviForm φ z 1 1).re := by
  have h := lsuC_kappa_chart (D := ℂ) (u := φ) (f := id) (z := z) contMDiffAt_id
    hφ.contMDiffAt
  let d : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (id : ℂ → ℂ) z
  have h1 : d 1 = 1 := by
    change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (id : ℂ → ℂ) z) (1 : ℂ) = (1 : ℂ)
    rw [mfderiv_id]; rfl
  change _ = Complex.normSq (d 1) * _ at h
  have n1 : Complex.normSq (1 : ℂ) = 1 := map_one Complex.normSq
  rw [h1, n1, one_mul] at h
  change (leviForm φ z 1 1).re = (manifoldLeviForm ℂ φ z 1 1).re at h
  rw [h]
  unfold poincareLeviTwoFormValue
  have h2 : manifoldLeviForm ℂ φ z 1 Complex.I = Complex.I * manifoldLeviForm ℂ φ z 1 1 := by
    have := (manifoldLeviForm ℂ φ z 1).map_smul Complex.I (1 : ℂ)
    simpa using this
  rw [h2]
  simp

/-- The other components stay away from a coordinate axis of a crossing chart. -/
theorem cw_other {j i l : Fin B.numComponents} (hij : i ≠ j) (hj : c.1 ∈ B.component j)
    (hi : c.1 ∈ B.component i) (hlj : l ≠ j) (hli : l ≠ i) {y : C.analyticSpace}
    (hy : letI := N.ambientCharts; y ∈ (N.crossingChart c).chart.source) : y ∉ B.component l := by
  letI := N.ambientCharts
  have hcl : c.1 ∉ B.component l := by
    intro hl
    have e : ∀ {p q : {m : Fin B.numComponents // c.1 ∈ B.component m}}, p.1 ≠ q.1 →
        (N.crossingChart c).axis p ≠ (N.crossingChart c).axis q :=
      fun h he => h (congrArg Subtype.val ((N.crossingChart c).axis.injective he))
    have e1 := e (p := ⟨i, hi⟩) (q := ⟨j, hj⟩) hij
    have e2 := e (p := ⟨l, hl⟩) (q := ⟨j, hj⟩) hlj
    have e3 := e (p := ⟨l, hl⟩) (q := ⟨i, hi⟩) hli
    revert e1 e2 e3
    generalize (N.crossingChart c).axis ⟨i, hi⟩ = b1
    generalize (N.crossingChart c).axis ⟨j, hj⟩ = b2
    generalize (N.crossingChart c).axis ⟨l, hl⟩ = b3
    cases b1 <;> cases b2 <;> cases b3 <;> simp
  exact fun h => Set.disjoint_left.1 ((N.crossingChart c).absent l hcl) h hy

set_option maxHeartbeats 1600000 in
theorem cw_axis_lower {R R₁ : ℝ} (hRR : R < R₁)
    {j i : Fin B.numComponents} (hij : i ≠ j) (hj : c.1 ∈ B.component j)
    (hi : c.1 ∈ B.component i) (a : crossingPuncturedDisk R → B.smoothComponent j)
    (L : ℂ →L[ℂ] ℂ × ℂ) (hL : Function.Injective L)
    (hLt : letI := N.ambientCharts
      ∀ z : ℂ, ‖z‖ < R₁ → L z ∈ (N.crossingChart c).chart.target)
    (ha : letI := N.ambientCharts
      ∀ z : crossingPuncturedDisk R,
        B.smoothComponentInclusion j (a z) = (N.crossingChart c).chart.symm (L z.1))
    (hLj : letI := N.ambientCharts
      ∀ z : ℂ, (if (N.crossingChart c).axis ⟨j, hj⟩ then (L z).2 else (L z).1) = 0)
    (hLi : letI := N.ambientCharts
      ∀ z : ℂ, (if (N.crossingChart c).axis ⟨i, hi⟩ then (L z).2 else (L z).1) = z) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      κ / (1 + Real.log ‖z‖ ^ 2) ≤ (crossingComponentDensity K j a z).toReal := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI := N.componentReal j
  let ch := (N.crossingChart c).chart
  let F : ℂ → C.analyticSpace := fun z => ch.symm (L z)
  let W : Set ℂ := Metric.ball 0 R₁
  have hW : IsOpen W := Metric.isOpen_ball
  have hWt : ∀ z ∈ W, L z ∈ ch.target := fun z hz => hLt z (mem_ball_zero_iff.1 hz)
  have hFs : ∀ z ∈ W, F z ∈ ch.source := fun z hz => ch.map_target (hWt z hz)
  have hcF : ∀ z ∈ W, ch (F z) = L z := fun z hz => ch.right_inv (hWt z hz)
  have hFh : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) F W :=
    (N.crossingChart c).holo_inv.comp L.differentiable.mdifferentiable.mdifferentiableOn hWt
  have hFc : ∀ z ∈ W, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (⊤ : ℕ∞) F z :=
    fun z hz => cw_holo_smooth hW hFh hz
  have hFr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (⊤ : ℕ∞) F W :=
    fun z hz => ((hFc z hz).restrictScalars ℝ).contMDiffWithinAt
  have hFj : ∀ z ∈ W, F z ∈ B.component j := by
    intro z hz
    rw [(N.crossingChart c).component_eq ⟨j, hj⟩ ⟨F z, hFs z hz⟩]
    change (if _ then (ch (F z)).2 else (ch (F z)).1) = 0
    rw [hcF z hz]
    exact hLj z
  have hFi : ∀ z ∈ W, z ≠ 0 → F z ∉ B.component i := by
    intro z hz hz0
    rw [(N.crossingChart c).component_eq ⟨i, hi⟩ ⟨F z, hFs z hz⟩]
    change ¬ (if _ then (ch (F z)).2 else (ch (F z)).1) = 0
    rw [hcF z hz]
    exact fun h => hz0 ((hLi z).symm.trans h)
  have hFl : ∀ l : Fin B.numComponents, l ≠ j → l ≠ i → ∀ z ∈ W, F z ∉ B.component l :=
    fun l h1 h2 z hz => cw_other hij hj hi h1 h2 (hFs z hz)
  -- the punctured disk and the lifted map
  let W' : Set ℂ := (crossingPuncturedDisk R₁ : Set ℂ)
  have hW' : IsOpen W' := (crossingPuncturedDisk R₁).2
  have hW'W : W' ⊆ W := fun z hz => mem_ball_zero_iff.2 hz.2
  have hW'0 : ∀ z ∈ W', z ≠ 0 := fun z hz => norm_pos_iff.1 hz.1
  have hsm : ∀ (z : ℂ) (hz : z ∈ W'), (⟨F z, hFj z (hW'W hz)⟩ : B.component j) ∈
      B.smoothComponent j := by
    intro z hz hmem
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hmem
    by_cases hli : l.1 = i
    · exact hFi z (hW'W hz) (hW'0 z hz) (hli ▸ hl)
    · exact hFl l.1 l.2 hli z (hW'W hz) hl
  rcases W'.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · refine ⟨1, one_pos, fun z h1 h2 => ?_⟩
    have : z ∈ W' := ⟨h1, h2.trans hRR⟩
    rw [hemp] at this
    exact this.elim
  let f : ℂ → B.smoothComponent j := fun z =>
    if h : z ∈ W' then ⟨⟨F z, hFj z (hW'W h)⟩, hsm z h⟩
    else ⟨⟨F z₀, hFj z₀ (hW'W hz₀)⟩, hsm z₀ hz₀⟩
  let g : ℂ → B.component j := fun z => (f z).1
  let k := B.smoothComponentInclusion j
  have hgF : ∀ z ∈ W', ((g z : B.component j) : C.analyticSpace) = F z := by
    intro z hz
    simp only [g, f, dif_pos hz]
  have haf : ∀ w : crossingPuncturedDisk R, g w.1 = (a w).1 := by
    intro w
    apply Subtype.ext
    rw [hgF w.1 ⟨w.2.1, lt_trans w.2.2 hRR⟩]
    exact (ha w).symm
  have hinj : ∀ z ∈ W', Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z) := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ch.symm (L z) :=
      ((lsuD_symm_smooth ch (N.crossingChart c).holo_inv).contMDiffAt
        (ch.open_target.mem_nhds (hWt z (hW'W hz)))).mdifferentiableAt (by simp)
    have h2 : HasFDerivAt (fun z => L z) (L.restrictScalars ℝ) z :=
      (L.restrictScalars ℝ).hasFDerivAt
    have h3 := mfderiv_comp z h1 h2.differentiableAt.mdifferentiableAt
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (ch.symm ∘ fun z => L z) z)
    rw [h3]
    refine (lsuD_symm_injective ch (N.crossingChart c).holo (N.crossingChart c).holo_inv
      (hWt z (hW'W hz))).comp ?_
    rw [mfderiv_eq_fderiv, h2.fderiv]
    exact hL
  obtain ⟨-, hgI, hg0⟩ := lsuD_component_deriv N j (g := g) hW' (fun z _ => (f z).2) (F := F) hgF
    (hFh.mono hW'W) hinj
  have hfd : ∀ z ∈ W', MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z := by
    intro z hz
    by_contra hn
    apply hg0 z hz
    have h1 : lsuD_d g z 1 = lsuD_d f z 1 := lsuD_d_val f z 1
    rw [h1]
    unfold lsuD_d
    rw [mfderiv_zero_of_not_mdifferentiableAt hn]
    rfl
  have hkc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 k := (poincareCurveHolomorphic N j).contMDiff
  let dF : ℂ → ℂ →L[ℝ] ℂ × ℂ := fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z
  have hkf : ∀ z ∈ W', k (f z) = F z := hgF
  have hdF : ∀ z ∈ W', ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k (f z) (lsuD_d g z v) : ℂ × ℂ) = dF z v := by
    intro z hz v
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k (f z) :=
      (hkc.restrictScalars ℝ).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp z h1 (hfd z hz)
    have h3 : (k ∘ f) =ᶠ[𝓝 z] F := by
      filter_upwards [hW'.mem_nhds hz] with w hw
      exact hkf w hw
    rw [h3.mfderiv_eq] at h2
    have h4 : lsuD_d g z v = lsuD_d f z v := lsuD_d_val f z v
    rw [h4]
    exact (DFunLike.congr_fun h2 v).symm
  -- logarithmic heights
  let τ : Fin B.numComponents → C.analyticSpace → ℝ := fun l =>
    Real.log ∘ poincareLogHeight P.c₀ (P.sectionNorm l).normSq
  have hτ : ∀ l y, y ∉ B.component l → ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (τ l) y := by
    intro l y hy
    exact poincareLogSmoothAt (smoothDensity_height_smooth (P.sectionNorm l) P.c₀ hy)
      (zero_lt_one.trans_le (P.height_ge_one l y hy)).ne'
  let lam : Fin B.numComponents → ℂ → ℝ := fun l z =>
    -poincareLeviTwoFormValue (τ l ∘ F) z 1 Complex.I
  have hlam : ∀ l, l ≠ j → ∀ z ∈ W', -poincareLeviTwoFormValue (τ l ∘ k) (f z)
      (lsuD_d g z 1) (lsuD_d g z Complex.I) = lam l z := by
    intro l hl z hz
    have hy : F z ∉ B.component l := by
      by_cases hli : l = i
      · exact hli ▸ hFi z (hW'W hz) (hW'0 z hz)
      · exact hFl l hl hli z (hW'W hz)
    have h1 := smoothDensity_levi_pullback (g := k) (value := τ l) (point := f z)
      (hkc.contMDiffAt) (((hkf z hz).symm ▸ hτ l _ hy).of_le cw_two_le)
      (lsuD_d g z 1) (lsuD_d g z Complex.I)
    have h2 := smoothDensity_levi_pullback (g := F) (value := τ l) (point := z)
      ((hFc z (hW'W hz)).of_le cw_two_le)
      ((hτ l _ hy).of_le cw_two_le) (1 : ℂ) Complex.I
    change _ = -poincareLeviTwoFormValue (τ l ∘ F) z 1 Complex.I
    rw [h1, h2]
    change -poincareLeviTwoFormValue (F := ℂ × ℂ) (τ l) (k (f z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k (f z) (lsuD_d g z 1) : ℂ × ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k (f z) (lsuD_d g z Complex.I) : ℂ × ℂ) = _
    rw [hdF z hz, hdF z hz, hkf z hz]
    rfl
  let bg : ℂ → ℝ := fun z => poincareTwoFormValue P.background (F z) (dF z 1) (dF z Complex.I)
  let Φ : ℂ → ℝ := fun z => poincareTwoFormValue (K.curvePair j).form (f z)
    (lsuD_d g z 1) (lsuD_d g z Complex.I)
  have hΦ : ∀ z ∈ W', Φ z = K.openData.multiple * bg z +
      ∑ l ∈ Finset.univ.erase j, lam l z := by
    intro z hz
    have h1 := K.curve_formula j (f z) (lsuD_d g z 1) (lsuD_d g z Complex.I)
    refine h1.trans ?_
    change K.openData.multiple * poincareTwoFormValue P.background (k (f z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k (f z) (lsuD_d g z 1) : ℂ × ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) k (f z) (lsuD_d g z Complex.I) : ℂ × ℂ) - _ = _
    rw [hdF z hz, hdF z hz, hkf z hz, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l hl => hlam l (Finset.ne_of_mem_erase hl) z hz
  have hΦpos : ∀ z ∈ W', 0 < Φ z := by
    intro z hz
    have h1 := (K.curvePair j).metric.pos (f z) (lsuD_d g z 1) (hg0 z hz)
    have h2 := (K.curvePair j).metric_eq (f z) (lsuD_d g z 1) (lsuD_d g z 1)
    simp only [Φ]
    rw [hgI z hz]
    exact lt_of_lt_of_eq h1 h2
  -- the singular height
  have hTi : ∀ z ∈ W, poincareLogHeight P.c₀ (P.sectionNorm i).normSq (F z) =
      P.c₀ - Real.log (Complex.normSq z) := by
    intro z hz
    obtain ⟨idx, hd, hu⟩ := P.crossing_unit c ⟨i, hi⟩
    have h1 := hu (F z) (hFs z hz)
    have h2 := (P.sectionNorm i).normSq_eq idx (F z) (by rw [hd]; exact hFs z hz)
    have h3 : (P.sectionNorm i).equation idx (F z) = z := by
      rw [h1.2]
      change (if _ then (ch (F z)).2 else (ch (F z)).1) = z
      rw [hcF z hz]
      exact hLi z
    unfold poincareLogHeight
    rw [h2, h1.1, h3, mul_one]
  have hh1 : ∀ z ∈ W', 1 ≤ P.c₀ - Real.log (Complex.normSq z) := by
    intro z hz
    rw [← hTi z (hW'W hz)]
    exact P.height_ge_one i _ (hFi z (hW'W hz) (hW'0 z hz))
  have hlami : ∀ z ∈ W', lam i z =
      1 / (‖z‖ ^ 2 * (P.c₀ - Real.log (Complex.normSq z)) ^ 2) := by
    intro z hz
    simp only [lam]
    rw [← cw_levi_log (hW'0 z hz) (hh1 z hz)]
    congr 1
    refine lsuA_levi_congr ?_ _ _
    filter_upwards [hW.mem_nhds (hW'W hz)] with w hw
    exact congrArg Real.log (hTi w hw)
  let kf : ℂ → ℝ := fun z => K.openData.multiple * bg z +
    ∑ l ∈ (Finset.univ.erase j).erase i, lam l z
  have hbgc : ContinuousOn bg W := by
    have h1 := (smoothDensity_smoothTwoForm_pullback hW hFr P.background (1 : ℂ) (1 : ℂ)).continuousOn
    refine h1.congr fun z hz => ?_
    have h2 := smoothDensity_mfderiv_complex ((hFc z hz).mdifferentiableAt (by simp)) (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h2
    change poincareTwoFormValue P.background (F z) (dF z 1) (dF z Complex.I) = _
    have h3 : dF z Complex.I = Complex.I • dF z 1 := h2
    rw [h3]
    rfl
  have hlamc : ∀ l, l ≠ j → l ≠ i → ContinuousOn (lam l) W := by
    intro l h1 h2
    have hs : ∀ z ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) (τ l ∘ F) z := by
      intro z hz
      have := (hτ l _ (hFl l h1 h2 z hz)).comp z (hFr.contMDiffAt (hW.mem_nhds hz))
      exact this.contDiffAt
    have h3 : ContinuousOn (fun z => -(leviForm (τ l ∘ F) z 1 1).re) W :=
      fun z hz => ((lsuC_levi_cont (hs z hz)).neg).continuousWithinAt
    refine h3.congr fun z hz => ?_
    simp only [lam]
    rw [cw_levi_re ((hs z hz).of_le cw_two_le)]
  have hkfc : ContinuousOn kf W := by
    refine (continuousOn_const.mul hbgc).add ?_
    exact continuousOn_finsetSum _ fun l hl => hlamc l
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  have hval : ∀ z ∈ W', Φ z * ‖z‖ ^ 2 =
      1 / (P.c₀ - Real.log (Complex.normSq z)) ^ 2 + ‖z‖ ^ 2 * kf z := by
    intro z hz
    have hzn : ‖z‖ ≠ 0 := (norm_pos_iff.2 (hW'0 z hz)).ne'
    have hhn : P.c₀ - Real.log (Complex.normSq z) ≠ 0 := (zero_lt_one.trans_le (hh1 z hz)).ne'
    rw [hΦ z hz, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩),
      hlami z hz]
    simp only [kf]
    field_simp
    ring
  obtain ⟨κ, hκ, hb⟩ := cw_elem hRR hkfc (fun z h1 h2 => hh1 z ⟨h1, h2⟩) (fun z h1 h2 => by
    rw [← hval z ⟨h1, h2⟩]
    exact mul_pos (hΦpos z ⟨h1, h2⟩) (pow_pos h1 2))
  refine ⟨κ, hκ, fun z h1 h2 => ?_⟩
  have hz : z ∈ W' := ⟨h1, h2.trans hRR⟩
  refine (hb z h1 h2).trans ?_
  rw [← hval z hz, lsuD_density_form K j a g haf z ⟨h1, h2⟩]
  have hfa : a ⟨z, ⟨h1, h2⟩⟩ = f z := Subtype.ext (haf ⟨z, ⟨h1, h2⟩⟩).symm
  rw [hfa]
  exact (ENNReal.toReal_ofReal (mul_nonneg (hΦpos z hz).le (by positivity))).ge

theorem cw_density_lower {R : ℝ} (A : CrossingAxisParametrizations N c R)
    (hR : letI := N.ambientCharts
      R < (N.crossingChart c).firstRadius ∧ R < (N.crossingChart c).secondRadius) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      κ / (1 + Real.log ‖z‖ ^ 2) ≤ (A.density₁ K z).toReal ∧
      κ / (1 + Real.log ‖z‖ ^ 2) ≤ (A.density₂ K z).toReal := by
  letI := N.ambientCharts
  have hij : A.i.1 ≠ A.j.1 := by
    intro h
    have h1 : A.i = A.j := Subtype.ext h
    have h2 := A.axis_i
    rw [h1, A.axis_j] at h2
    exact absurd h2 (by simp)
  have hRR := lt_min hR.1 hR.2
  have hm : ∀ z : ℂ, ‖z‖ < min (N.crossingChart c).firstRadius (N.crossingChart c).secondRadius →
      ‖z‖ < (N.crossingChart c).firstRadius ∧ ‖z‖ < (N.crossingChart c).secondRadius :=
    fun z hz => lt_min_iff.1 hz
  obtain ⟨κ₁, hκ₁, h1⟩ := cw_axis_lower (K := K) hRR hij A.j.2 A.i.2 A.first
    (ContinuousLinearMap.inl ℂ ℂ ℂ) (fun x y h => congrArg Prod.fst h)
    (fun z hz => by
      rw [(N.crossingChart c).target_eq]
      exact ⟨mem_ball_zero_iff.2 (hm z hz).1, Metric.mem_ball_self (N.crossingChart c).secondRadius_pos⟩)
    A.first_eq (fun z => by rw [if_pos A.axis_j]; rfl)
    (fun z => by rw [if_neg (by rw [A.axis_i]; simp)]; rfl)
  obtain ⟨κ₂, hκ₂, h2⟩ := cw_axis_lower (K := K) hRR hij.symm A.i.2 A.j.2 A.second
    (ContinuousLinearMap.inr ℂ ℂ ℂ) (fun x y h => congrArg Prod.snd h)
    (fun z hz => by
      rw [(N.crossingChart c).target_eq]
      exact ⟨Metric.mem_ball_self (N.crossingChart c).firstRadius_pos, mem_ball_zero_iff.2 (hm z hz).2⟩)
    A.second_eq (fun z => by rw [if_neg (by rw [A.axis_i]; simp)]; rfl)
    (fun z => by rw [if_pos A.axis_j]; rfl)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun z hz hzR => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (h1 z hz hzR)
    gcongr; exact min_le_left _ _
  · refine le_trans ?_ (h2 z hz hzR)
    gcongr; exact min_le_right _ _

theorem cw_S_exists (σ L κ : ℝ) (hL : 0 ≤ L) (hκ : 0 < κ) :
    ∃ S : ℝ, Real.log 4 ≤ S ∧ ∀ s t : ℝ, σ < s → σ < t → ¬ (s < S ∧ t < S) →
      L * Real.exp (-s) * Real.exp (-t) ≤ κ / 2 / (1 + t ^ 2) := by
  let q : ℝ := 16 * L * Real.exp (2 * |σ|) / κ
  have hq : 0 ≤ q := by positivity
  let S : ℝ := max (2 * Real.log (q + 1)) (Real.log 4)
  have hS4 : Real.log 4 ≤ S := le_max_right _ _
  have hS0 : 0 < S := cw_log4.trans_le hS4
  have hSe : Real.exp (-(S / 2)) ≤ 1 / (q + 1) := by
    have h1 : Real.log (q + 1) ≤ S / 2 := by
      have := le_max_left (2 * Real.log (q + 1)) (Real.log 4)
      change 2 * Real.log (q + 1) ≤ S at this
      linarith
    rw [one_div, ← Real.exp_log (show 0 < q + 1 by linarith), ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    linarith
  refine ⟨S, hS4, fun s t hs ht hn => ?_⟩
  have hσ := neg_abs_le σ
  have h1 : 1 + t ^ 2 ≤ 8 * Real.exp (|σ| + t / 2) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ |t| / 2 by positivity)
    have h3 : |t| / 2 ≤ |σ| + t / 2 := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [abs_nonneg σ]
    have h4 := Real.exp_le_exp.2 h3
    have h5 : (|t| / 2) ^ 2 = t ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
    rw [h5] at h2
    nlinarith [abs_nonneg t]
  have h6 : Real.exp (-s) * Real.exp (-t) * Real.exp (|σ| + t / 2) ≤
      Real.exp (2 * |σ|) * Real.exp (-(S / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rcases not_and_or.1 hn with h | h <;> push Not at h <;> linarith [abs_nonneg σ]
  rw [le_div_iff₀ (by positivity)]
  have h7 : L * Real.exp (-s) * Real.exp (-t) * (1 + t ^ 2) ≤
      8 * L * (Real.exp (2 * |σ|) * Real.exp (-(S / 2))) := by
    have h8 : L * Real.exp (-s) * Real.exp (-t) * (1 + t ^ 2) ≤
        L * Real.exp (-s) * Real.exp (-t) * (8 * Real.exp (|σ| + t / 2)) := by gcongr
    refine h8.trans ?_
    have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 8 * L by positivity)
    linarith
  refine h7.trans ?_
  have h10 : 8 * L * (Real.exp (2 * |σ|) * Real.exp (-(S / 2))) ≤
      8 * L * (Real.exp (2 * |σ|) * (1 / (q + 1))) := by gcongr
  refine h10.trans ?_
  have h11 : κ * q = 16 * L * Real.exp (2 * |σ|) := by simp only [q]; field_simp
  rw [mul_one_div, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

noncomputable def cwKi (β : ℝ) (q : NormalTubeCylinder) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((q 2 + β, q 3), (q 0, q 1))

theorem cwKi_left (β : ℝ) : Function.LeftInverse (cwKi β) (cwK β) := by
  intro x
  have h : (cwK β x) 2 + β = x.1.1 := sub_add_cancel _ _
  unfold cwKi
  rw [h]
  rfl

theorem cwKi_right (β : ℝ) : Function.RightInverse (cwKi β) (cwK β) := by
  intro q
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact add_sub_cancel_right (q 2) β
  · rfl

theorem cwKi_meas (β : ℝ) : Measurable (cwKi β) := by
  unfold cwKi
  fun_prop

theorem cwK_emb (β : ℝ) : MeasurableEmbedding (cwK β) :=
  MeasurableEmbedding.of_measurable_inverse (cwK_cont β).measurable
    (by rw [(cwKi_right β).surjective.range_eq]; exact MeasurableSet.univ) (cwKi_meas β)
    (cwKi_left β)

/-- Sum of the squared speeds in the selected coordinate. -/
noncomputable def cwe {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := cwr H u hu a x + cwg H u hu a x

def cwRect (σ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Ioi σ ×ˢ Set.Ioo 0 (2 * Real.pi)) ×ˢ (Set.Ioi σ ×ˢ Set.Ioo 0 (2 * Real.pi))

theorem cwRect_meas (σ : ℝ) : MeasurableSet (cwRect σ) :=
  (measurableSet_Ioi.prod measurableSet_Ioo).prod (measurableSet_Ioi.prod measurableSet_Ioo)

theorem cwe_first {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    cwe H u hu false x = crossingFirstEnergy (cwForm H u hu false x) (cwz false x) := by
  simp only [cwe, cwr, cwg, crossingFirstEnergy, Bool.false_eq_true, ite_false]

theorem cwe_second {c : B.crossings} (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    cwe H u hu true x.swap = crossingSecondEnergy (cwForm H u hu false x) (cwz false x) := by
  have h1 : cwForm H u hu true x.swap = cwForm H u hu false x := by
    simp only [cwForm, ite_true, Bool.false_eq_true, ite_false, Prod.fst_swap, Prod.snd_swap]
  have h2 : cwz true x.swap = cwz false x := by
    simp only [cwz, ite_true, Bool.false_eq_true, ite_false, Prod.fst_swap, Prod.snd_swap]
  simp only [cwe, cwr, cwg, crossingSecondEnergy, ite_true, h1, h2]

theorem cw_density_ineq {R : ℝ} (A : CrossingAxisParametrizations N c R)
    (hR : letI := N.ambientCharts
      R < (N.crossingChart c).firstRadius ∧ R < (N.crossingChart c).secondRadius)
    (hfin : Module.finrank ℝ E = 4) (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β)
    (hβ : β < diskLogRadius R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂(cwν (diskLogRadius R)).prod (cwν (diskLogRadius R)),
      ((A.density₂ K (cwP x.2)).toReal - L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) *
          cwe H u hu false x +
        ((A.density₁ K (cwP x.1)).toReal - L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) *
          cwe H u hu true x.swap ≤
      cwJ E (fun q => H.liftPoint (cwPt false β q)) (cwK β x) *
        ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy
          (H.liftPoint (cwPt false β (cwK β x))) := by
  letI := N.ambientCharts
  obtain ⟨L, hL, hest⟩ := crossingEnergyDensity_estimate (ρ := ρ) K A hR hproj hsmooth hmetric
  refine ⟨L, hL, ?_⟩
  have hUo : IsOpen (proj ⁻¹' crossingBaseRegion N c (crossingTruncatedBidisk R 0)) :=
    (crossingBidisk_isOpen c R).preimage hproj.toIsQuotientMap.continuous
  obtain ⟨hVf, hform⟩ := ksPullbackTensor_restrict_open 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy
    hUo (Set.subset_univ _) (f' := (u : X → Z)) (fun _ _ => rfl)
  have h3 := hest u hVf
  have h4 := (ae_restrict_iff' hUo.measurableSet).1 (h3.and hform)
  let Ψ : NormalTubeCylinder → X := fun q => H.liftPoint (cwPt false β q)
  have hΨ : CwLift N c proj false β Ψ := cw_model_lift H h1 h2
  let V : Set NormalTubeCylinder := cwKi β ⁻¹' cwRect (diskLogRadius R)
  have hVm : MeasurableSet V := cwKi_meas β (cwRect_meas _)
  have hKV : cwK β ⁻¹' V = cwRect (diskLogRadius R) := by
    ext x
    change cwKi β (cwK β x) ∈ cwRect (diskLogRadius R) ↔ _
    rw [cwKi_left β x]
  have hVW : V ⊆ cwW β := by
    rintro q ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    refine cw_mem_W.2 ⟨hβ.trans a3, ?_⟩
    have : diskLogRadius R < q 2 + β := a1
    linarith
  have hVA : V ⊆ cwAng := fun q hq => ⟨hq.2.2, hq.1.2⟩
  have hinj := cw_inj hΨ hVW hVA
  have h5 := cw_ae_comp hfin hVm (Ψ := Ψ) (fun q hq q' hq' he => hinj hq hq' (congrArg proj he))
    (fun q hq => cw_Psi_diff hsmooth hΨ (hVW hq))
    (((cw_J_cont hsmooth hmetric hΨ).mono hVW).aemeasurable hVm)
    (fun q hq => cw_J_pos hfin hsmooth hΨ (hVW hq)) h4
  have h6 := ((cw_K_mp β).restrict_preimage hVm).quasiMeasurePreserving.ae
    (h5.and (ae_restrict_mem hVm))
  rw [hKV] at h6
  rw [cwP_eq]
  filter_upwards [h6] with x ⟨hx, hxV⟩
  have hW := hVW hxV
  have hc := cw_coord hΨ hW
  have hzz : cwZ (cwPt false β (cwK β x)) = (cwP x.1, cwP x.2) := by
    rw [cwK_pt]; rfl
  have hxr : x ∈ cwRect (diskLogRadius R) := by rw [← hKV]; exact hxV
  have hmem : Ψ (cwK β x) ∈ proj ⁻¹' crossingBaseRegion N c (crossingTruncatedBidisk R 0) := by
    refine ⟨hc.1, ?_⟩
    change crossingCoordinate N c (proj (Ψ (cwK β x))) ∈ crossingTruncatedBidisk R 0
    rw [hc.2, hzz]
    have hn : ∀ y : ℝ × ℝ, diskLogRadius R < y.1 → cwP y ∈ complexAnnulus 0 R := by
      intro y hy
      have := (cw_annulus_iff A.radius_pos (y.1 + 1) y).2 ⟨hy, by linarith⟩
      exact ⟨(Real.exp_pos _).trans this.1, this.2⟩
    exact ⟨hn _ hxr.1.1, hn _ hxr.2.1⟩
  obtain ⟨h7, h8⟩ := hx hmem
  have hcz : (crossingCoordinate N c ∘ proj) (Ψ (cwK β x)) = cwZ (cwPt false β (cwK β x)) := hc.2
  have hdens : ksEnergyDensity 𝓘(ℝ, E) hVf (Ψ (cwK β x)) =
      ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (Ψ (cwK β x)) :=
    congrArg TauCeti.bilinFormTrace h8
  simp only [hcz, h8, hdens] at h7
  rw [cw_gram hfin hsmooth hΨ hW] at h7
  have hf := cw_form_eq H u hu false β x
  have hz2 := cwz_eq false β x
  rw [cwe_first, cwe_second, hf, hz2]
  have h9 := (abs_le.1 h7).1
  have hn1 : ‖(cwZ (cwPt false β (cwK β x))).1‖ = Real.exp (-x.1.1) := by
    rw [hzz]; exact cw_norm_polar _ _
  have hn2 : ‖(cwZ (cwPt false β (cwK β x))).2‖ = Real.exp (-x.2.1) := by
    rw [hzz]; exact cw_norm_polar _ _
  rw [hn1, hn2] at h9
  have hd1 : (cwZ (cwPt false β (cwK β x))).1 = cwP x.1 := congrArg Prod.fst hzz
  have hd2 : (cwZ (cwPt false β (cwK β x))).2 = cwP x.2 := congrArg Prod.snd hzz
  rw [← hd1, ← hd2]
  linarith

theorem cw_shell_le {R : ℝ} (A : CrossingAxisParametrizations N c R)
    (hfin : Module.finrank ℝ E = 4) (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X)) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β)
    (hβ : β < diskLogRadius R) (S T : ℝ) :
    ∫⁻ x in cwD S T, ENNReal.ofReal (cwJ E (fun q => H.liftPoint (cwPt false β q)) (cwK β x)) *
        ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy
          (H.liftPoint (cwPt false β (cwK β x))))
        ∂(cwν (diskLogRadius R)).prod (cwν (diskLogRadius R)) ≤
      ksEnergy 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (proj ⁻¹' (crossingBaseRegion N c
        (crossingShell R (Real.exp (-T)) (Real.exp (-S)))) ∩ F) := by
  letI := N.ambientCharts
  let Ψ : NormalTubeCylinder → X := fun q => H.liftPoint (cwPt false β q)
  have hΨ : CwLift N c proj false β Ψ := cw_model_lift H h1 h2
  let V : Set NormalTubeCylinder := cwKi β ⁻¹' (cwD S T ∩ cwRect (diskLogRadius R))
  have hVm : MeasurableSet V := cwKi_meas β ((cwD_meas S T).inter (cwRect_meas _))
  have hKV : cwK β ⁻¹' V = cwD S T ∩ cwRect (diskLogRadius R) := by
    ext x
    change cwKi β (cwK β x) ∈ cwD S T ∩ cwRect (diskLogRadius R) ↔ _
    rw [cwKi_left β x]
  have hVW : V ⊆ cwW β := by
    rintro q ⟨-, ⟨a1, a2⟩, ⟨a3, a4⟩⟩
    refine cw_mem_W.2 ⟨hβ.trans a3, ?_⟩
    have : diskLogRadius R < q 2 + β := a1
    linarith
  have hVA : V ⊆ cwAng := fun q hq => ⟨hq.2.2.2, hq.2.1.2⟩
  have hT : ∀ q ∈ V, proj (Ψ q) ∈ crossingBaseRegion N c
      (crossingShell R (Real.exp (-T)) (Real.exp (-S))) := by
    intro q hq
    have hc := cw_coord hΨ (hVW hq)
    refine ⟨hc.1, ?_⟩
    change crossingCoordinate N c (proj (Ψ q)) ∈
      crossingShell R (Real.exp (-T)) (Real.exp (-S))
    have hzz : cwZ (cwPt false β q) = (cwP (cwKi β q).1, cwP (cwKi β q).2) := rfl
    rw [hc.2, hzz]
    exact (cw_shell_iff A.radius_pos S T _).2 ⟨⟨hq.2.1.1, hq.2.2.1⟩, hq.1⟩
  have h := cw_energy_le hfin hproj hsmooth hmetric hΨ u hu hF hVm hVW hVA hT
  refine le_trans (le_of_eq ?_) h
  rw [cwP_eq, Measure.restrict_restrict (cwD_meas S T)]
  change ∫⁻ x in cwD S T ∩ cwRect (diskLogRadius R), _ = _
  rw [← hKV]
  exact (cw_K_mp β).setLIntegral_comp_preimage_emb (cwK_emb β) (fun q =>
    ENNReal.ofReal (cwJ E Ψ q) *
      ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (Ψ q))) V

theorem cwθ_univ : cwθ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  unfold cwθ
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

theorem cw_two_pi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem cw_const1 {σ : ℝ} {a : ℝ × (ℝ × ℝ) → ℝ≥0∞} (ha : Measurable a) :
    ∫⁻ x, a (x.1.1, x.2) / ENNReal.ofReal (2 * Real.pi) ∂(cwν σ).prod (cwν σ) =
      ∫⁻ q, a q ∂(cwm σ).prod (cwν σ) := by
  have hm : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      a (x.1.1, x.2) / ENNReal.ofReal (2 * Real.pi)) := (ha.comp (by fun_prop)).div_const _
  refine (cw_fub1 (μ := cwm σ) (θ := cwθ) (ν := cwν σ) hm.aemeasurable).trans ?_
  refine lintegral_congr fun q => ?_
  change ∫⁻ _, a q / ENNReal.ofReal (2 * Real.pi) ∂cwθ = a q
  rw [lintegral_const, cwθ_univ, ENNReal.div_mul_cancel cw_two_pi ENNReal.ofReal_ne_top]

theorem cw_const2 {σ : ℝ} {a : (ℝ × ℝ) × ℝ → ℝ≥0∞} (ha : Measurable a) :
    ∫⁻ x, a (x.1, x.2.1) / ENNReal.ofReal (2 * Real.pi) ∂(cwν σ).prod (cwν σ) =
      ∫⁻ q, a q ∂(cwν σ).prod (cwm σ) := by
  have hm : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      a (x.1, x.2.1) / ENNReal.ofReal (2 * Real.pi)) := (ha.comp (by fun_prop)).div_const _
  refine (cw_fub2 (μ := cwm σ) (θ := cwθ) (ν := cwν σ) hm.aemeasurable).trans ?_
  refine lintegral_congr fun q => ?_
  change ∫⁻ _, a q / ENNReal.ofReal (2 * Real.pi) ∂cwθ = a q
  rw [lintegral_const, cwθ_univ, ENNReal.div_mul_cancel cw_two_pi ENNReal.ofReal_ne_top]

theorem cw_delta_fin (σ L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ x, ENNReal.ofReal (L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) ∂(cwν σ).prod (cwν σ) < ⊤ := by
  have h0 : ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) ∂cwm σ < ⊤ := by
    have h := (exp_neg_integrableOn_Ioi σ one_pos).lintegral_lt_top
    simpa [cwm] using h
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (-y.1)) ∂cwν σ < ⊤ := by
    have h := lintegral_prod_mul (μ := cwm σ) (ν := cwθ)
      (f := fun s => ENNReal.ofReal (Real.exp (-s))) (g := fun _ => 1) (by fun_prop) (by fun_prop)
    simp only [mul_one] at h
    unfold cwν
    rw [h, lintegral_one]
    exact ENNReal.mul_lt_top h0 (measure_lt_top _ _)
  have h2 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), ENNReal.ofReal (L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) =
      ENNReal.ofReal L * ENNReal.ofReal (Real.exp (-x.1.1)) * ENNReal.ofReal (Real.exp (-x.2.1)) := by
    intro x
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hL]
  simp only [h2]
  rw [lintegral_prod_mul (μ := cwν σ) (ν := cwν σ)
    (f := fun y => ENNReal.ofReal L * ENNReal.ofReal (Real.exp (-y.1)))
    (g := fun y => ENNReal.ofReal (Real.exp (-y.1))) (by fun_prop) (by fun_prop),
    lintegral_const_mul _ (by fun_prop)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1) h1

def cwD1 (S T : ℝ) : Set (ℝ × (ℝ × ℝ)) := {q | q.1 < T ∧ q.2.1 < T ∧ ¬ (q.1 < S ∧ q.2.1 < S)}
def cwD2 (S T : ℝ) : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 < T ∧ q.2 < T ∧ ¬ (q.1.1 < S ∧ q.2 < S)}

theorem cwD1_meas (S T : ℝ) : MeasurableSet (cwD1 S T) := by
  have hf : Measurable (fun q : ℝ × (ℝ × ℝ) => ((q.1, (0 : ℝ)), q.2)) := by fun_prop
  exact hf (cwD_meas S T)

theorem cwD2_meas (S T : ℝ) : MeasurableSet (cwD2 S T) := by
  have hf : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
  exact hf (cwD_meas S T)

theorem cw_core {σ S T L L' : ℝ} {E₁ E₂ : ℝ≥0∞} (hE₁ : E₁ ≠ ⊤) (hE₂ : E₂ ≠ ⊤)
    {l1 l2 : ℝ × ℝ → ℝ} (ml1 : Measurable l1) (ml2 : Measurable l2) (hL : 0 ≤ L)
    {e1 e2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (he1 : AEMeasurable e1 ((cwν σ).prod (cwν σ)))
    (he2 : AEMeasurable e2 ((cwν σ).prod (cwν σ)))
    (c1 : ∀ᵐ q ∂(cwm σ).prod (cwν σ), E₁ ≤ ∫⁻ t, e1 ((q.1, t), q.2) ∂cwθ)
    (c2 : ∀ᵐ q ∂(cwν σ).prod (cwm σ), E₂ ≤ ∫⁻ t, e2 (q.1, (q.2, t)) ∂cwθ)
    (hfin : ∫⁻ x in cwD S T, (E₂ * ENNReal.ofReal (l1 x.1) + E₁ * ENNReal.ofReal (l2 x.2)) /
      ENNReal.ofReal (2 * Real.pi) ∂(cwν σ).prod (cwν σ) ≠ ⊤)
    (H : ∫⁻ x in cwD S T,
        (ENNReal.ofReal (l2 x.2 - L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) * e1 x +
          ENNReal.ofReal (l1 x.1 - L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) * e2 x)
        ∂(cwν σ).prod (cwν σ) ≤
      ∫⁻ x in cwD S T, (E₂ * ENNReal.ofReal (l1 x.1) + E₁ * ENNReal.ofReal (l2 x.2)) /
        ENNReal.ofReal (2 * Real.pi) ∂(cwν σ).prod (cwν σ) + ENNReal.ofReal L') :
    ∫⁻ q in cwD1 S T, ENNReal.ofReal (l2 q.2 - L * Real.exp (-q.1) * Real.exp (-q.2.1)) *
        ((∫⁻ t, e1 ((q.1, t), q.2) ∂cwθ) - E₁) ∂(cwm σ).prod (cwν σ) +
      ∫⁻ q in cwD2 S T, ENNReal.ofReal (l1 q.1 - L * Real.exp (-q.1.1) * Real.exp (-q.2)) *
        ((∫⁻ t, e2 (q.1, (q.2, t)) ∂cwθ) - E₂) ∂(cwν σ).prod (cwm σ) ≤
      (E₂ + E₁) / ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, ENNReal.ofReal
        (L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) ∂(cwν σ).prod (cwν σ) + ENNReal.ofReal L' := by
  let P4 := (cwν σ).prod (cwν σ)
  let c := ENNReal.ofReal (2 * Real.pi)
  let δ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => L * Real.exp (-x.1.1) * Real.exp (-x.2.1)
  let a1 : ℝ × (ℝ × ℝ) → ℝ≥0∞ := (cwD1 S T).indicator
    (fun q => ENNReal.ofReal (l2 q.2 - L * Real.exp (-q.1) * Real.exp (-q.2.1)))
  let a2 : (ℝ × ℝ) × ℝ → ℝ≥0∞ := (cwD2 S T).indicator
    (fun q => ENNReal.ofReal (l1 q.1 - L * Real.exp (-q.1.1) * Real.exp (-q.2)))
  have m1 : Measurable a1 := Measurable.indicator
    (((ml2.comp measurable_snd).sub (by fun_prop)).ennreal_ofReal) (cwD1_meas S T)
  have m2 : Measurable a2 := Measurable.indicator
    (((ml1.comp measurable_fst).sub (by fun_prop)).ennreal_ofReal) (cwD2_meas S T)
  have ha1 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), a1 (x.1.1, x.2) =
      (cwD S T).indicator (fun x => ENNReal.ofReal (l2 x.2 - δ x)) x := fun _ => rfl
  have ha2 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), a2 (x.1, x.2.1) =
      (cwD S T).indicator (fun x => ENNReal.ofReal (l1 x.1 - δ x)) x := fun _ => rfl
  let I : ℝ≥0∞ := ∫⁻ x in cwD S T, (E₂ * ENNReal.ofReal (l1 x.1) + E₁ * ENNReal.ofReal (l2 x.2)) / c ∂P4
  have hδ0 : ∀ x, 0 ≤ δ x := fun x => by positivity
  have g1 : ∫⁻ q, a1 q * E₁ ∂(cwm σ).prod (cwν σ) = ∫⁻ x, a1 (x.1.1, x.2) * E₁ / c ∂P4 :=
    (cw_const1 (a := fun q => a1 q * E₁) (m1.mul_const _)).symm
  have g2 : ∫⁻ q, a2 q * E₂ ∂(cwν σ).prod (cwm σ) = ∫⁻ x, a2 (x.1, x.2.1) * E₂ / c ∂P4 :=
    (cw_const2 (a := fun q => a2 q * E₂) (m2.mul_const _)).symm
  have f1 : ∫⁻ q, a1 q * E₁ ∂(cwm σ).prod (cwν σ) ≠ ⊤ := by
    rw [g1]
    refine ne_top_of_le_ne_top hfin ?_
    rw [← lintegral_indicator (cwD_meas S T)]
    refine lintegral_mono fun x => ?_
    rw [ha1]
    by_cases hx : x ∈ cwD S T
    · simp only [Set.indicator_of_mem hx]
      refine ENNReal.div_le_div_right (le_trans ?_ le_add_self) _
      rw [mul_comm]
      gcongr
      exact sub_le_self _ (hδ0 x)
    · simp only [Set.indicator_of_notMem hx, zero_mul, ENNReal.zero_div, le_refl]
  have f2 : ∫⁻ q, a2 q * E₂ ∂(cwν σ).prod (cwm σ) ≠ ⊤ := by
    rw [g2]
    refine ne_top_of_le_ne_top hfin ?_
    rw [← lintegral_indicator (cwD_meas S T)]
    refine lintegral_mono fun x => ?_
    rw [ha2]
    by_cases hx : x ∈ cwD S T
    · simp only [Set.indicator_of_mem hx]
      refine ENNReal.div_le_div_right (le_trans ?_ le_self_add) _
      rw [mul_comm]
      gcongr
      exact sub_le_self _ (hδ0 x)
    · simp only [Set.indicator_of_notMem hx, zero_mul, ENNReal.zero_div, le_refl]
  have hI : I ≤ ∫⁻ q, a1 q * E₁ ∂(cwm σ).prod (cwν σ) + ∫⁻ q, a2 q * E₂ ∂(cwν σ).prod (cwm σ) +
      (E₂ + E₁) / c * ∫⁻ x, ENNReal.ofReal (δ x) ∂P4 := by
    have p1 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.2)) := by fun_prop
    have p2 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1, x.2.1)) := by fun_prop
    have mm1 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => a1 (x.1.1, x.2) * E₁ / c) :=
      ((m1.comp p1).mul_const _).div_const _
    have mm2 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => a2 (x.1, x.2.1) * E₂ / c) :=
      ((m2.comp p2).mul_const _).div_const _
    have mm3 : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
        a1 (x.1.1, x.2) * E₁ / c + a2 (x.1, x.2.1) * E₂ / c) := mm1.add mm2
    have mδ : Measurable (fun x => ENNReal.ofReal (δ x)) := by fun_prop
    rw [g1, g2, ← lintegral_add_left mm1, ← lintegral_const_mul _ mδ, ← lintegral_add_left mm3]
    simp only [I]
    rw [← lintegral_indicator (cwD_meas S T)]
    refine lintegral_mono fun x => ?_
    simp only [ha1, ha2]
    by_cases hx : x ∈ cwD S T
    · simp only [Set.indicator_of_mem hx]
      have k1 : ENNReal.ofReal (l1 x.1) ≤ ENNReal.ofReal (l1 x.1 - δ x) + ENNReal.ofReal (δ x) := by
        refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
        rw [sub_add_cancel]
      have k2 : ENNReal.ofReal (l2 x.2) ≤ ENNReal.ofReal (l2 x.2 - δ x) + ENNReal.ofReal (δ x) := by
        refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
        rw [sub_add_cancel]
      calc (E₂ * ENNReal.ofReal (l1 x.1) + E₁ * ENNReal.ofReal (l2 x.2)) / c
          ≤ (E₂ * (ENNReal.ofReal (l1 x.1 - δ x) + ENNReal.ofReal (δ x)) +
              E₁ * (ENNReal.ofReal (l2 x.2 - δ x) + ENNReal.ofReal (δ x))) / c := by gcongr
        _ = _ := by
            simp only [div_eq_mul_inv]; ring
    · simp only [Set.indicator_of_notMem hx]; exact zero_le
  have H' : ∫⁻ x, (a1 (x.1.1, x.2) * e1 x + a2 (x.1, x.2.1) * e2 x) ∂P4 ≤
      ∫⁻ q, a1 q * E₁ ∂(cwm σ).prod (cwν σ) + ∫⁻ q, a2 q * E₂ ∂(cwν σ).prod (cwm σ) +
      ((E₂ + E₁) / c * ∫⁻ x, ENNReal.ofReal (δ x) ∂P4 + ENNReal.ofReal L') := by
    have k : ∫⁻ x, (a1 (x.1.1, x.2) * e1 x + a2 (x.1, x.2.1) * e2 x) ∂P4 =
        ∫⁻ x in cwD S T, (ENNReal.ofReal (l2 x.2 - δ x) * e1 x +
          ENNReal.ofReal (l1 x.1 - δ x) * e2 x) ∂P4 := by
      rw [← lintegral_indicator (cwD_meas S T)]
      refine lintegral_congr fun x => ?_
      rw [ha1, ha2]
      by_cases hx : x ∈ cwD S T
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, zero_mul, add_zero]
    rw [k, ← add_assoc]
    exact H.trans (add_le_add hI le_rfl)
  have := cw_excess (μ := cwm σ) (θ := cwθ) he1 he2 m1 m2 c1 c2 f1 f2 H'
  refine le_trans (le_of_eq ?_) this
  rw [← lintegral_indicator (cwD1_meas S T), ← lintegral_indicator (cwD2_meas S T)]
  congr 1
  · refine lintegral_congr fun q => ?_
    by_cases hx : q ∈ cwD1 S T
    · simp only [a1, Set.indicator_of_mem hx]
    · simp only [a1, Set.indicator_of_notMem hx, zero_mul]
  · refine lintegral_congr fun q => ?_
    by_cases hx : q ∈ cwD2 S T
    · simp only [a2, Set.indicator_of_mem hx]
    · simp only [a2, Set.indicator_of_notMem hx, zero_mul]

theorem cw_dens_ne_top (j : Fin B.numComponents) {R : ℝ}
    (a : crossingPuncturedDisk R → B.smoothComponent j) (z : ℂ) :
    crossingComponentDensity K j a z ≠ ⊤ := by
  unfold crossingComponentDensity
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem cw_mprod_eq (σ : ℝ) : (cwm σ).prod (cwν σ) =
    volume.restrict (Set.Ioi σ ×ˢ (Set.Ioi σ ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
  unfold cwν cwm cwθ
  rw [Measure.prod_restrict, Measure.prod_restrict]
  rfl

theorem cw_mprod_mem (σ : ℝ) : ∀ᵐ q ∂(cwm σ).prod (cwν σ), σ < q.1 ∧ σ < q.2.1 := by
  rw [cw_mprod_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod
    (measurableSet_Ioi.prod measurableSet_Ioo))] with q hq
  exact ⟨hq.1, hq.2.1⟩

theorem cw_circle_e (hfin : Module.finrank ℝ E = 4)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u) (a : Bool) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β) :
    ∀ᵐ q ∂(cwm β).prod (cwν β),
      ENNReal.ofReal (circleEnergy (ρ (if a then H.meridian₂ else H.meridian₁))) ≤
        ∫⁻ t, ENNReal.ofReal (cwe H u hu a ((q.1, t), q.2)) ∂cwθ := by
  have hτ : MeasurePreserving (fun w : (ℝ × (ℝ × ℝ)) × ℝ => ((w.1.1, w.2), w.1.2))
      (((cwm β).prod (cwν β)).prod cwθ) ((cwν β).prod (cwν β)) :=
    cw_tau (μ := cwm β) (θ := cwθ) (ν := cwν β)
  have h3 := Measure.ae_ae_of_ae_prod (hτ.quasiMeasurePreserving.ae
    (cw_meas hfin hsmooth hmetric H u hu a h1 h2).2.2)
  filter_upwards [cw_circle_bound hfin hsmooth hmetric H u hu a h1 h2, h3] with q h4 h5
  refine h4.trans (lintegral_mono_ae ?_)
  filter_upwards [h5] with t ht
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ht.1)

theorem cw_master {R : ℝ} (A : CrossingAxisParametrizations N c R) (hRq : 1 / 4 ≤ R)
    (hR : letI := N.ambientCharts
      R < (N.crossingChart c).firstRadius ∧ R < (N.crossingChart c).secondRadius)
    (hfin : Module.finrank ℝ E = 4) (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X)) {β : ℝ}
    (h1 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).firstRadius ≤ β)
    (h2 : letI := N.ambientCharts; diskLogRadius (N.crossingChart c).secondRadius ≤ β)
    (hβ : β < diskLogRadius R)
    (hShell : ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ normalTubeCutoffRadius →
      let D := crossingShell R r₁ r₂
      let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (fun g x => u.map_smul' g x)
        hu.hasLocallyFiniteKSEnergy hF (crossingBaseRegion N c D)
      Eu < ⊤ ∧ Eu.toReal ≤ (A.modelMeasure K (ρ H.meridian₁) (ρ H.meridian₂) D).toReal + L) :
    ∃ (S κ : ℝ) (Cst : ℝ≥0∞), Real.log 4 ≤ S ∧ 0 < κ ∧ Cst ≠ ⊤ ∧ ∀ (a : Bool) (T : ℝ),
      ∫⁻ q in cwD1 S T, ENNReal.ofReal (κ / (1 + q.2.1 ^ 2)) *
        ((∫⁻ t, ENNReal.ofReal (cwe H u hu a ((q.1, t), q.2)) ∂cwθ) -
          ENNReal.ofReal (circleEnergy (ρ (if a then H.meridian₂ else H.meridian₁))))
        ∂(cwm (diskLogRadius R)).prod (cwν (diskLogRadius R)) ≤ Cst := by
  obtain ⟨κ₀, hκ₀, hlow⟩ := cw_density_lower (K := K) A hR
  obtain ⟨L, hL, hineq⟩ := cw_density_ineq A hR hfin hproj hsmooth hmetric H u hu h1 h2 hβ
  obtain ⟨S, hS4, hS⟩ := cw_S_exists (diskLogRadius R) L κ₀ hL hκ₀
  obtain ⟨L', hL'⟩ := hShell
  obtain ⟨m1, m2, -⟩ := lsu_axis_density K A
  let σ := diskLogRadius R
  let l1 : ℝ × ℝ → ℝ := fun y => (A.density₁ K (cwP y)).toReal
  let l2 : ℝ × ℝ → ℝ := fun y => (A.density₂ K (cwP y)).toReal
  have ml1 : Measurable l1 := (m1.comp cwP_mp.measurable).ennreal_toReal
  have ml2 : Measurable l2 := (m2.comp cwP_mp.measurable).ennreal_toReal
  have hl1 : ∀ y, ENNReal.ofReal (l1 y) = A.density₁ K (cwP y) := fun y =>
    ENNReal.ofReal_toReal (cw_dens_ne_top _ _ _)
  have hl2 : ∀ y, ENNReal.ofReal (l2 y) = A.density₂ K (cwP y) := fun y =>
    ENNReal.ofReal_toReal (cw_dens_ne_top _ _ _)
  have hlow' : ∀ y : ℝ × ℝ, σ < y.1 → κ₀ / (1 + y.1 ^ 2) ≤ l1 y ∧ κ₀ / (1 + y.1 ^ 2) ≤ l2 y := by
    intro y hy
    have hn := (cw_annulus_iff A.radius_pos (y.1 + 1) y).2 ⟨hy, by linarith⟩
    have h3 := hlow (cwP y) ((Real.exp_pos _).trans hn.1) hn.2
    have h4 : ‖cwP y‖ = Real.exp (-y.1) := cw_norm_polar _ _
    rw [h4, Real.log_exp, neg_sq] at h3
    exact h3
  let E₁ := ENNReal.ofReal (circleEnergy (ρ H.meridian₁))
  let E₂ := ENNReal.ofReal (circleEnergy (ρ H.meridian₂))
  let e1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (cwe H u hu false x)
  let e2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (cwe H u hu true x.swap)
  have h1' := h1.trans hβ.le
  have h2' := h2.trans hβ.le
  have mf := cw_meas hfin hsmooth hmetric H u hu false h1' h2'
  have mt := cw_meas hfin hsmooth hmetric H u hu true h1' h2'
  have hsw : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ))
      ((cwν σ).prod (cwν σ)) ((cwν σ).prod (cwν σ)) := Measure.measurePreserving_swap
  have he1 : AEMeasurable e1 ((cwν σ).prod (cwν σ)) := (mf.1.add mf.2.1).ennreal_ofReal
  have he2 : AEMeasurable e2 ((cwν σ).prod (cwν σ)) :=
    ((mt.1.add mt.2.1).comp_quasiMeasurePreserving hsw.quasiMeasurePreserving).ennreal_ofReal
  have hn1 : ∀ᵐ x ∂(cwν σ).prod (cwν σ), 0 ≤ cwe H u hu false x := by
    filter_upwards [mf.2.2] with x hx
    exact add_nonneg hx.1 hx.2
  have hn2 : ∀ᵐ x ∂(cwν σ).prod (cwν σ), 0 ≤ cwe H u hu true x.swap := by
    filter_upwards [hsw.quasiMeasurePreserving.ae mt.2.2] with x hx
    exact add_nonneg hx.1 hx.2
  have c1 : ∀ᵐ q ∂(cwm σ).prod (cwν σ), E₁ ≤ ∫⁻ t, e1 ((q.1, t), q.2) ∂cwθ :=
    cw_circle_e hfin hsmooth hmetric H u hu false h1' h2'
  have hsw2 : MeasurePreserving (Prod.swap : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ))
      ((cwν σ).prod (cwm σ)) ((cwm σ).prod (cwν σ)) := Measure.measurePreserving_swap
  have c2 : ∀ᵐ q ∂(cwν σ).prod (cwm σ), E₂ ≤ ∫⁻ t, e2 (q.1, (q.2, t)) ∂cwθ :=
    hsw2.quasiMeasurePreserving.ae (cw_circle_e hfin hsmooth hmetric H u hu true h1' h2')
  let Cst : ℝ≥0∞ := (E₂ + E₁) / ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, ENNReal.ofReal
        (L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) ∂(cwν σ).prod (cwν σ) + ENNReal.ofReal L'
  have hCst : Cst ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_ (cw_delta_fin σ L hL).ne, ENNReal.ofReal_ne_top⟩
    exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      cw_two_pi
  refine ⟨S, κ₀ / 2, Cst, hS4, by positivity, hCst, fun a T => ?_⟩
  by_cases hTS : T ≤ S
  · have : cwD1 S T = ∅ := by
      ext q
      simp only [cwD1, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨b1, b2, b3⟩
      exact b3 ⟨b1.trans_le hTS, b2.trans_le hTS⟩
    rw [this]; simp
  push Not at hTS
  have hr2 : Real.exp (-S) ≤ 1 / 4 := by
    have : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← this]
    exact Real.exp_le_exp.2 (by linarith)
  have hr12 : Real.exp (-T) < Real.exp (-S) := Real.exp_lt_exp.2 (by linarith)
  have hmod := cw_model (K := K) A (ρ H.meridian₁) (ρ H.meridian₂) S T
  have hmfin : A.modelMeasure K (ρ H.meridian₁) (ρ H.meridian₂)
      (crossingShell R (Real.exp (-T)) (Real.exp (-S))) < ⊤ :=
    lsuH_model_finite K A _ _ (Real.exp_pos _) (hr12.trans_le (hr2.trans hRq)) _
  have hmod' : ∫⁻ x in cwD S T, (E₂ * ENNReal.ofReal (l1 x.1) + E₁ * ENNReal.ofReal (l2 x.2)) /
      ENNReal.ofReal (2 * Real.pi) ∂(cwν σ).prod (cwν σ) =
      A.modelMeasure K (ρ H.meridian₁) (ρ H.meridian₂)
        (crossingShell R (Real.exp (-T)) (Real.exp (-S))) := by
    rw [hmod]
    simp only [hl1, hl2]
    rfl
  have hEu : ksEnergy 𝓘(ℝ, E) hu.hasLocallyFiniteKSEnergy (proj ⁻¹' (crossingBaseRegion N c
        (crossingShell R (Real.exp (-T)) (Real.exp (-S)))) ∩ F) ≤
      A.modelMeasure K (ρ H.meridian₁) (ρ H.meridian₂)
        (crossingShell R (Real.exp (-T)) (Real.exp (-S))) + ENNReal.ofReal L' := by
    obtain ⟨b1, b2⟩ := hL' (Real.exp (-T)) (Real.exp (-S)) (Real.exp_pos _) hr12 hr2
    have b3 := ENNReal.ofReal_le_ofReal b2
    rw [ENNReal.ofReal_toReal b1.ne] at b3
    refine le_trans b3 (ENNReal.ofReal_add_le.trans ?_)
    gcongr
    exact ENNReal.ofReal_toReal_le
  have hrect : ∀ᵐ x ∂(cwν σ).prod (cwν σ), σ < x.1.1 ∧ σ < x.2.1 := by
    rw [cwP_eq]
    filter_upwards [ae_restrict_mem (cwRect_meas σ)] with x hx
    exact ⟨hx.1.1, hx.2.1⟩
  have hbd : ∀ s t : ℝ, σ < s → σ < t → ¬ (s < S ∧ t < S) → ∀ y : ℝ × ℝ, y.1 = t →
      κ₀ / 2 / (1 + t ^ 2) ≤ l1 y - L * Real.exp (-s) * Real.exp (-t) ∧
      κ₀ / 2 / (1 + t ^ 2) ≤ l2 y - L * Real.exp (-s) * Real.exp (-t) := by
    rintro s t hs ht hn y rfl
    have b1 := hS s y.1 hs ht hn
    have b2 := hlow' y ht
    have b3 : κ₀ / (1 + y.1 ^ 2) = κ₀ / 2 / (1 + y.1 ^ 2) + κ₀ / 2 / (1 + y.1 ^ 2) := by ring
    rw [b3] at b2
    exact ⟨by linarith [b2.1], by linarith [b2.2]⟩
  have hH : ∫⁻ x in cwD S T,
        (ENNReal.ofReal (l2 x.2 - L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) * e1 x +
          ENNReal.ofReal (l1 x.1 - L * Real.exp (-x.1.1) * Real.exp (-x.2.1)) * e2 x)
        ∂(cwν σ).prod (cwν σ) ≤
      ∫⁻ x in cwD S T, (E₂ * ENNReal.ofReal (l1 x.1) + E₁ * ENNReal.ofReal (l2 x.2)) /
        ENNReal.ofReal (2 * Real.pi) ∂(cwν σ).prod (cwν σ) + ENNReal.ofReal L' := by
    rw [hmod']
    refine le_trans (le_trans ?_ (cw_shell_le A hfin hproj hsmooth hmetric H u hu hF h1 h2 hβ S T)) hEu
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hineq, ae_restrict_of_ae hn1, ae_restrict_of_ae hn2,
      ae_restrict_of_ae hrect, ae_restrict_mem (cwD_meas S T)] with x b1 b2 b3 b4 b5
    have b6 := (hbd x.1.1 x.2.1 b4.1 b4.2 b5.2.2 x.2 rfl).2
    have b7 := (hbd x.2.1 x.1.1 b4.2 b4.1 (fun h => b5.2.2 h.symm) x.1 rfl).1
    have b8 : 0 ≤ l2 x.2 - L * Real.exp (-x.1.1) * Real.exp (-x.2.1) :=
      le_trans (by positivity) b6
    have b9 : 0 ≤ l1 x.1 - L * Real.exp (-x.1.1) * Real.exp (-x.2.1) := by
      have : L * Real.exp (-x.1.1) * Real.exp (-x.2.1) =
        L * Real.exp (-x.2.1) * Real.exp (-x.1.1) := by ring
      rw [this]
      exact le_trans (by positivity) b7
    have b10 : 0 ≤ cwJ E (fun q => H.liftPoint (cwPt false β q)) (cwK β x) := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul b8, ← ENNReal.ofReal_mul b9, ← ENNReal.ofReal_mul b10,
      ← ENNReal.ofReal_add (mul_nonneg b8 b2) (mul_nonneg b9 b3)]
    exact ENNReal.ofReal_le_ofReal b1
  have key := cw_core (σ := σ) (S := S) (T := T) (L := L) (L' := L') (E₁ := E₁) (E₂ := E₂)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ml1 ml2 hL he1 he2 c1 c2
    (by rw [hmod']; exact hmfin.ne) hH
  cases a
  · refine le_trans ?_ (le_trans le_self_add key)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (cw_mprod_mem σ), ae_restrict_mem (cwD1_meas S T)]
      with q b1 b2
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact (hbd q.1 q.2.1 b1.1 b1.2 b2.2.2 q.2 rfl).2
  · refine le_trans ?_ (le_trans le_add_self key)
    have hpre : Prod.swap ⁻¹' cwD1 S T = cwD2 S T := by
      ext q
      change (q.2 < T ∧ q.1.1 < T ∧ ¬ (q.2 < S ∧ q.1.1 < S)) ↔
        (q.1.1 < T ∧ q.2 < T ∧ ¬ (q.1.1 < S ∧ q.2 < S))
      tauto
    rw [← hsw2.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding, hpre]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (hsw2.quasiMeasurePreserving.ae (cw_mprod_mem σ)),
      ae_restrict_mem (cwD2_meas S T)] with q b1 b2
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have b3 := (hbd q.2 q.1.1 b1.1 b1.2 (fun h => b2.2.2 h.symm) q.1 rfl).1
    have : L * Real.exp (-q.1.1) * Real.exp (-q.2) =
        L * Real.exp (-q.2) * Real.exp (-q.1.1) := by ring
    rw [this]
    exact b3

theorem cw_meas1 : crossingLogRadiusMeasure = cwm (Real.log 4) :=
  (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm

theorem cw_meas2 : crossingAngleMeasure = cwθ :=
  (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm

theorem cw_meas3 : crossingCylinderMeasure = cwν (Real.log 4) := by
  unfold crossingCylinderMeasure cwν
  rw [cw_meas1, cw_meas2]

theorem cw_log_lt {R r : ℝ} (hR : 0 < R) (h : R < r) : diskLogRadius r < diskLogRadius R := by
  unfold diskLogRadius
  rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_lt_neg_iff]
  exact Real.log_lt_log hR h

theorem cw_weighted {R : ℝ} (A : CrossingAxisParametrizations N c R) (hRq : 1 / 4 ≤ R)
    (hR : letI := N.ambientCharts
      R < (N.crossingChart c).firstRadius ∧ R < (N.crossingChart c).secondRadius)
    (hfin : Module.finrank ℝ E = 4) (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (hShell : ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ normalTubeCutoffRadius →
      let D := crossingShell R r₁ r₂
      let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (fun g x => u.map_smul' g x)
        hu.hasLocallyFiniteKSEnergy hF (crossingBaseRegion N c D)
      Eu < ⊤ ∧ Eu.toReal ≤ (A.modelMeasure K (ρ H.meridian₁) (ρ H.meridian₂) D).toReal + L)
    (a : Bool) :
    ∫⁻ q, ENNReal.ofReal (1 / q.2.1 ^ 2) *
        ((∫⁻ t, ENNReal.ofReal (cwe H u hu a ((q.1, t), q.2)) ∂cwθ) -
          ENNReal.ofReal (circleEnergy (ρ (if a then H.meridian₂ else H.meridian₁))))
        ∂(cwm (Real.log 4)).prod (cwν (Real.log 4)) < ⊤ := by
  letI := N.ambientCharts
  let β := max (diskLogRadius (N.crossingChart c).firstRadius)
    (diskLogRadius (N.crossingChart c).secondRadius)
  have h1 : diskLogRadius (N.crossingChart c).firstRadius ≤ β := le_max_left _ _
  have h2 : diskLogRadius (N.crossingChart c).secondRadius ≤ β := le_max_right _ _
  have hβ : β < diskLogRadius R :=
    max_lt (cw_log_lt A.radius_pos hR.1) (cw_log_lt A.radius_pos hR.2)
  have hσ : diskLogRadius R ≤ Real.log 4 := by
    unfold diskLogRadius
    refine Real.log_le_log (one_div_pos.2 A.radius_pos) ?_
    rw [div_le_iff₀ A.radius_pos]; linarith
  obtain ⟨S, κ, Cst, hS4, hκ, hCst, hb⟩ := cw_master (K := K) A hRq hR hfin hproj hsmooth hmetric
    H u hu hF h1 h2 hβ hShell
  let l := Real.log 4
  have hl : 0 < l := cw_log4
  let σ := diskLogRadius R
  let I : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ∫⁻ t, ENNReal.ofReal (cwe H u hu a ((q.1, t), q.2)) ∂cwθ
  let Q : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    I q - ENNReal.ofReal (circleEnergy (ρ (if a then H.meridian₂ else H.meridian₁)))
  let μ := (cwm l).prod (cwν l)
  let Dn : ℕ → Set (ℝ × (ℝ × ℝ)) := fun n => cwD1 S n
  let sq : Set (ℝ × (ℝ × ℝ)) := {q | q.1 < S ∧ q.2.1 < S}
  have hμle : μ ≤ (cwm σ).prod (cwν σ) := by
    simp only [μ]
    rw [cw_mprod_eq, cw_mprod_eq]
    refine Measure.restrict_mono ?_ le_rfl
    rintro q ⟨b1, b2, b3⟩
    exact ⟨hσ.trans_lt b1, hσ.trans_lt b2, b3⟩
  have hmono : Monotone Dn := by
    intro m n hmn q hq
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨hq.1.trans_le this, hq.2.1.trans_le this, hq.2.2⟩
  have hbig : ∫⁻ q in ⋃ n, Dn n, ENNReal.ofReal (κ / (1 + q.2.1 ^ 2)) * Q q
      ∂(cwm σ).prod (cwν σ) ≤ Cst := by
    rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le fun n => hb a n
  have hcov : (Set.univ : Set (ℝ × (ℝ × ℝ))) = (⋃ n, Dn n) ∪ sq := by
    ext q
    simp only [Set.mem_univ, true_iff]
    by_cases h : q.1 < S ∧ q.2.1 < S
    · exact Or.inr h
    · left
      obtain ⟨n, hn⟩ := exists_nat_gt (max q.1 q.2.1)
      exact Set.mem_iUnion.2 ⟨n, (le_max_left _ _).trans_lt hn, (le_max_right _ _).trans_lt hn, h⟩
  have hDm : MeasurableSet (⋃ n, Dn n) := MeasurableSet.iUnion fun n => cwD1_meas S n
  have hsqm : MeasurableSet sq := by
    have hf : Measurable (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) := by fun_prop
    exact hf ((measurableSet_Iio (a := S)).prod (measurableSet_Iio (a := S)))
  change ∫⁻ q, ENNReal.ofReal (1 / q.2.1 ^ 2) * Q q ∂μ < ⊤
  rw [← setLIntegral_univ, hcov]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · let M : ℝ := (1 / l ^ 2 + 1) / κ
    have hM : 0 ≤ M := by positivity
    have h3 : ∫⁻ q in ⋃ n, Dn n, ENNReal.ofReal (1 / q.2.1 ^ 2) * Q q ∂μ ≤
        ∫⁻ q in ⋃ n, Dn n, ENNReal.ofReal M * (ENNReal.ofReal (κ / (1 + q.2.1 ^ 2)) * Q q) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (cw_mprod_mem l)] with q hq
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hy : 0 < q.2.1 := hl.trans hq.2
      have h4 : 1 / q.2.1 ^ 2 ≤ 1 / l ^ 2 := by
        have := hq.2.le
        gcongr
      have h5 : M * (κ / (1 + q.2.1 ^ 2)) = (1 / l ^ 2 + 1) / (1 + q.2.1 ^ 2) := by
        simp only [M]; field_simp
      rw [h5, le_div_iff₀ (by positivity)]
      have h6 : 1 / q.2.1 ^ 2 * (1 + q.2.1 ^ 2) = 1 / q.2.1 ^ 2 + 1 := by field_simp
      rw [h6]; linarith
    refine lt_of_le_of_lt h3 ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono le_rfl hμle) le_rfl) ?_
    exact hbig.trans_lt hCst.lt_top
  · let box : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | (l ≤ x.1.1 ∧ x.1.1 ≤ S) ∧ l ≤ x.2.1 ∧ x.2.1 ≤ S}
    have hboxm : MeasurableSet box := by
      have hf : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.2.1)) := by fun_prop
      exact hf ((measurableSet_Icc (a := l) (b := S)).prod (measurableSet_Icc (a := l) (b := S)))
    have hbox := cw_box_finite hfin hsmooth hmetric H u hu a h1 h2
      (hβ.trans_le hσ : β < l) S
    have hPle : (cwν l).prod (cwν l) ≤ (cwν β).prod (cwν β) := by
      rw [cwP_eq, cwP_eq]
      refine Measure.restrict_mono ?_ le_rfl
      have hbl : β < l := hβ.trans_le hσ
      rintro x ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      exact ⟨⟨hbl.trans b1, b2⟩, ⟨hbl.trans b3, b4⟩⟩
    have hbl : β < l := hβ.trans_le hσ
    have hm := cw_meas hfin hsmooth hmetric H u hu a (h1.trans hbl.le) (h2.trans hbl.le)
    let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := box.indicator (fun x => ENNReal.ofReal (cwe H u hu a x))
    have hgm : AEMeasurable g ((cwν l).prod (cwν l)) :=
      ((hm.1.add hm.2.1).ennreal_ofReal).indicator hboxm
    have hgf : ∫⁻ x, g x ∂(cwν l).prod (cwν l) < ⊤ := by
      simp only [g]
      rw [lintegral_indicator hboxm]
      exact lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono le_rfl hPle) le_rfl) hbox
    have hfub : ∫⁻ x, g x ∂(cwν l).prod (cwν l) = ∫⁻ q, ∫⁻ t, g ((q.1, t), q.2) ∂cwθ ∂μ :=
      cw_fub1 (μ := cwm l) (θ := cwθ) (ν := cwν l) hgm
    rw [hfub] at hgf
    have h3 : ∫⁻ q in sq, ENNReal.ofReal (1 / q.2.1 ^ 2) * Q q ∂μ ≤
        ∫⁻ q in sq, ENNReal.ofReal (1 / l ^ 2) * ∫⁻ t, g ((q.1, t), q.2) ∂cwθ ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (cw_mprod_mem l), ae_restrict_mem hsqm] with q hq hqs
      have hy : l ≤ q.2.1 := hq.2.le
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) ?_
      refine tsub_le_self.trans (le_of_eq ?_)
      refine lintegral_congr fun t => ?_
      have : ((q.1, t), q.2) ∈ box := ⟨⟨hq.1.le, hqs.1.le⟩, hy, hqs.2.le⟩
      exact (Set.indicator_of_mem this (fun x => ENNReal.ofReal (cwe H u hu a x))).symm
    refine lt_of_le_of_lt h3 ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hgf)

end CwFacts

/-- The circle defects and squared radial speeds have finite weighted integrals
on the crossing end. The product and iterated forms are those of
`MeasureTheory.integral_prod` and `MeasureTheory.lintegral_prod`, respectively.
The shell hypothesis is the local shell upper bound for the surface section. -/
theorem crossing_weighted_energy_finite
    (_hSurface : Module.finrank ℂ E = 2) (K : C.PoincareKahler P)
    {c : B.crossings} {R : ℝ} (A : CrossingAxisParametrizations N c R)
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N c)
    (_hR : 1 / 4 ≤ R)
    (_hChart : letI := N.ambientCharts
      R < (N.crossingChart c).firstRadius ∧ R < (N.crossingChart c).secondRadius)
    (_hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ v w = K.openData.pair.metric.inner (proj x) (d v) (d w))
    (_hss₁ : Metric.IsSemisimple (ρ H.meridian₁))
    (_hss₂ : Metric.IsSemisimple (ρ H.meridian₂))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (_hShell : ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ normalTubeCutoffRadius →
      let D := crossingShell R r₁ r₂
      let Eu := sectionEnergy 𝓘(ℝ, E) proj (ρ := ρ) (fun g x => u.map_smul' g x)
        hu.hasLocallyFiniteKSEnergy hF (crossingBaseRegion N c D)
      Eu < ⊤ ∧ Eu.toReal ≤ (A.modelMeasure K (ρ H.meridian₁) (ρ H.meridian₂) D).toReal + L) :
    let z := fun (x y : ℝ × ℝ) => crossingPolarPoint (Real.exp (-x.1)) x.2 (Real.exp (-y.1)) y.2
    let p := crossingSectionForm H u hu
    ∀ a : Bool,
      let e := fun x y => if a then crossingSecondEnergy (p y x) (z y x)
        else crossingFirstEnergy (p x y) (z x y)
      let Ea := circleEnergy (ρ (if a then H.meridian₂ else H.meridian₁))
      let f := fun q : ℝ × (ℝ × ℝ) => crossingCircleDefect e Ea q.1 q.2 / q.2.1 ^ 2
      let radial := fun q : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (
        (if a then ksDirectionalEnergy (p q.2 q.1) (0, (z q.2 q.1).2)
          else ksDirectionalEnergy (p q.1 q.2) ((z q.1 q.2).1, 0)) / q.2.1 ^ 2)
      Integrable f (crossingLogRadiusMeasure.prod crossingCylinderMeasure) ∧
      (∫ q, f q ∂(crossingLogRadiusMeasure.prod crossingCylinderMeasure)) =
        (∫ s, (∫ y, f (s, y) ∂crossingCylinderMeasure) ∂crossingLogRadiusMeasure) ∧
      (∫⁻ q, radial q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure)) =
        (∫⁻ x, (∫⁻ y, radial (x, y) ∂crossingCylinderMeasure) ∂crossingCylinderMeasure) ∧
      (∫⁻ q, radial q ∂(crossingCylinderMeasure.prod crossingCylinderMeasure)) < ⊤ := by
  intro z p a e Ea f radial
  letI := N.ambientCharts
  have hfin : Module.finrank ℝ E = 4 := by
    rw [finrank_real_of_complex, _hSurface]
  have hl1 : diskLogRadius (N.crossingChart c).firstRadius ≤ Real.log 4 := by
    unfold diskLogRadius
    have h0 := (N.crossingChart c).firstRadius_pos
    refine Real.log_le_log (one_div_pos.2 h0) ?_
    rw [div_le_iff₀ h0]; linarith [_hChart.1]
  have hl2 : diskLogRadius (N.crossingChart c).secondRadius ≤ Real.log 4 := by
    unfold diskLogRadius
    have h0 := (N.crossingChart c).secondRadius_pos
    refine Real.log_le_log (one_div_pos.2 h0) ?_
    rw [div_le_iff₀ h0]; linarith [_hChart.2]
  have hw := cw_weighted A _hR _hChart hfin _hproj _hsmooth _hmetric H u hu hF _hShell a
  have hm := cw_meas hfin _hsmooth _hmetric H u hu a hl1 hl2
  have hc := cw_circle_bound hfin _hsmooth _hmetric H u hu a hl1 hl2
  rw [← cw_meas1, ← cw_meas3, ← cw_meas2] at hw hc
  rw [← cw_meas3] at hm
  have hfinal := cw_final (r := fun x y => cwr H u hu a (x, y)) (g := fun x y => cwg H u hu a (x, y))
    (lsuD_circleEnergy_nonneg (ρ (if a then H.meridian₂ else H.meridian₁)))
    hm.1 hm.2.1 (hm.2.2.mono fun q h => h.1) (hm.2.2.mono fun q h => h.2) hc hw
  have he : e = fun x y => cwr H u hu a (x, y) + cwg H u hu a (x, y) := by
    funext x y
    cases a <;> simp only [e, p, z, cwr, cwg, cwForm, cwz, crossingFirstEnergy, crossingSecondEnergy,
      Bool.false_eq_true, ite_true, ite_false]
  have hr : radial = fun q => ENNReal.ofReal (cwr H u hu a (q.1, q.2) / q.2.1 ^ 2) := by
    funext q
    cases a <;> simp only [radial, p, z, cwr, cwForm, cwz, Bool.false_eq_true, ite_true, ite_false]
  have hf : f = fun q : ℝ × (ℝ × ℝ) => crossingCircleDefect
      (fun x y => cwr H u hu a (x, y) + cwg H u hu a (x, y)) Ea q.1 q.2 / q.2.1 ^ 2 := by
    simp only [f, he]
  rw [hf, hr]
  exact hfinal
/-


section
open Lean Elab Command
end
#check (lsu_tensor_transfer (Z := ℝ))
example : True := by
  have := @lsu_tensor_transfer
  trivial
set_option pp.explicit false
#check @lsuB2_measure_le_energyMeasure
#check @lsuB2_lintegral_image
#check @uvShell_energyMeasure_apply
#check @uvShell_liftMeasure
#check @uvShell_liftMeasure_preserving
#check @uvShell_deckIsometry
#check @uvShell_deckDifferential
#check @uvShell_riemannianDist_le
#check @lsu_tensor_transfer
#check @lsuB2_lift_bijective
#check @lsuB2_lift_deriv
#check @lsuB3_circle_ae
#check @crossingEnergyDensity_estimate
#check @smoothDensity_volume_image_basis
#check @smoothDensity_inverseInterior_smooth
#check @lsuH_model_finite
#check @lsuE_crossingRegion_measurable
#check @lsuB1_trace_aemeasurable
#check @smoothDensity_pullbackMetric_smooth
#check @lsuB1_qmp

-/
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_crossings_9cd68959"
  let nodes := parse "AwmState"
  let stamps := parse "AwmBuild"
  -- The module's own constants, and the index of the module that holds them: imported, the
  -- module's; at the end of its own source (`inline`), none, as Lean has for whatever the
  -- file being elaborated declares.
  let _ := modName
  let ownIdx : Option ModuleIdx := Option.none
  let ownNames : Array Name := env.constants.map₂.toList.toArray.map (·.1)
  let moduleNames := env.header.moduleNames
  -- Everything a constant refers to, a theorem's proof included: the compiled module holds it.
  let refsOf : ConstantInfo → Array Name := fun ci =>
    let base := ci.type.getUsedConstants
    let more : Array Name :=
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else if let .thmInfo tv := ci then tv.value.getUsedConstants
      else if let .inductInfo iv := ci then iv.ctors.toArray ++ iv.all.toArray
      else if let .ctorInfo cv := ci then #[cv.induct]
      else if let .recInfo rv := ci then rv.all.toArray
        ++ (rv.rules.toArray.map (fun r => r.rhs.getUsedConstants.push r.ctor)).flatten
      else #[]
    base ++ more
  -- A theorem Lean made up for another declaration (an equation lemma, a matcher's, a
  -- `simp` auxiliary, a proof it abstracted out of a definition) is no declaration of the
  -- text: it is written wherever it is first needed, so which module holds it depends on
  -- what that module imports, and Lean lets several modules hold the same one (only while
  -- they state the same: one kept from a declaration's earlier body is refused beside the
  -- new one, see below and `STALE_AXIOMS_QUERY`). It has no
  -- place in the source and its name extends the declaration's; it stands for that
  -- declaration here.
  let baseOf : Name → Option Name := fun c => Id.run do
    for start in [c, privateToUserName c] do
      let mut p := start.getPrefix
      for _ in [0:64] do
        if p.isAnonymous then break
        if env.contains p then return Option.some p
        p := p.getPrefix
    return Option.none
  let isAux : Name → CommandElabM Bool := fun c => do
    if !((env.find? c).any (fun ci => ci matches .thmInfo _)) then return false
    if (← findDeclarationRanges? c).isSome then return false
    return (baseOf c).isSome
  -- An interface twin (`name.mcInterface`) is how `name` was read off its signature: a proof
  -- Lean abstracted out of that signature is written under the twin, and `name`'s type cites
  -- it, so a proof restating that type refers to it (2026-11-29, project 28). It is `name`'s.
  let written : Name → CommandElabM Name := fun c => do
    let mut r := c
    for _ in [0:8] do
      if let .str p "mcInterface" := r then
        r := p
        continue
      if !(← isAux r) then break
      r := (baseOf r).getD r
    return r
  let mut decls : Array (Name × ConstantInfo) := #[]
  -- Of `decls`, those Lean made up for a declaration and wrote no source for (a `match`'s
  -- auxiliary definition, a recursor): their names depend on what the environment already
  -- held, so two builds of one text on different imports may name them differently
  -- (2026-12-21, project 48: `….match_1_1` on every earlier node, `….match_1_3` on the
  -- nodes the text names). Reported apart; no fingerprint covers the list.
  let mut generated : NameSet := {}
  let mut openData : NameSet := {}
  let mut ownRefs : Array (Name × Array Name) := #[]
  let mut seen : NameSet := {}
  let mut used : Array (Name × Name) := #[]
  -- Of each own constant naming `sorryAx`: the declaration it stands for, whether the `sorry`
  -- is in that declaration's own type, and whether it is synthetic (`sorryAx _ true`, Lean's
  -- mark for a term it failed to elaborate). Only words the refusal; `sorried` is the verdict.
  let mut sorryParts : Array (Name × Bool × Bool) := #[]
  for (c, ci) in ownNames.filterMap (fun c => (env.find? c).map (fun ci => (c, ci))) do
    -- the module's stamp is the build's, not the text's
    if stamps.isPrefixOf c then continue
    -- nor are the twins the interface commands elaborate to read a type off
    if (`McInterface).isPrefixOf c then continue
    if let .str _ "mcInterface" := c then continue
    let mut owner := c
    if ← isAux c then
      -- A proof Lean took out of one of this module's declarations is part of it: what the
      -- proof refers to, the declaration does (2026-11-25, project 9: a definition used an
      -- earlier node's theorem only inside such a proof, and the node was not imported).
      owner ← written c
      if owner == c then continue
    else
      decls := decls.push (c, ci)
      if (← findDeclarationRanges? c).isNone && (baseOf c).isSome then
        generated := generated.insert c
      if let .axiomInfo _ := ci then
        if !(← liftTermElabM (Meta.isProp ci.type)) then
          openData := openData.insert c
    -- One Lean made up here for a declaration of another module (an equation lemma a proof
    -- here unfolded it by) states that declaration as it was when this module was built, and
    -- whatever imports this module reads it so. So what it refers to, this module rests on,
    -- the declaration itself above all, though no term of this module names either: a
    -- definitional unfolding leaves no trace in a proof (2026-12-18, project 48:
    -- `SymSurface.kappaM.eq_1`, kept from the definition's earlier body by a close that
    -- did not move when it was redrafted, and refused beside a module built on the new
    -- one). It is no declaration of this module, so nothing else here counts it.
    if owner == c || env.getModuleIdxFor? owner == ownIdx then
      ownRefs := ownRefs.push (owner, refsOf ci)
      if (refsOf ci).contains ``sorryAx then
        let val? : Option Expr :=
          if let .defnInfo dv := ci then Option.some dv.value
          else if let .opaqueInfo ov := ci then Option.some ov.value
          else if let .thmInfo tv := ci then Option.some tv.value
          else Option.none
        sorryParts := sorryParts.push (owner, owner == c && ci.type.hasSorry,
          ci.type.hasSyntheticSorry || val?.any (·.hasSyntheticSorry))
    for r0 in refsOf ci do
      let r ← written r0
      if seen.contains r then continue
      seen := seen.insert r
      if let Option.some j := env.getModuleIdxFor? r then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          used := used.push (moduleNames[j.toNat]!, r)
  -- A made-up theorem a term refers to counts by what it states, not by its name: Lean
  -- shares one abstracted proof among every declaration of a module that needs the same
  -- fact, under the name of whichever came first, so the name says what else the module
  -- holds (2026-11-25, project 3: a definition's term named a proof of the line above it in
  -- the draft and one of a helper the close added). Every term hashed below refers only to
  -- the constants listed here.
  let mut auxKeys : Std.HashMap Name UInt64 := {}
  let mut looked : NameSet := {}
  for (_, rs) in ownRefs ++ (used.filterMap fun (_, r) => (env.find? r).map ((r, refsOf ·))) do
    for r in rs do
      if looked.contains r then continue
      looked := looked.insert r
      if ← isAux r then
        if let Option.some ci := env.find? r then
          auxKeys := auxKeys.insert r (mixHash 13 (hash ci.type))
  let binfo : BinderInfo → UInt64 := fun bi =>
    if bi matches .default then 1 else if bi matches .implicit then 2
    else if bi matches .strictImplicit then 3 else 4
  let kids : Expr → List Expr := fun e =>
    if let .app f a := e then [f, a] else if let .lam _ t b _ := e then [t, b]
    else if let .forallE _ t b _ := e then [t, b]
    else if let .letE _ t v b _ := e then [t, v, b] else if let .mdata _ b := e then [b]
    else if let .proj _ _ b := e then [b] else []
  -- A binder Lean named itself (`[Fintype n]`) has a name made from where the text stood,
  -- another one in every text: only the name as written is the declaration's.
  let bname : Name → UInt64 := fun n => hash n.eraseMacroScopes
  let node : Expr → List UInt64 → UInt64 := fun x hs =>
    let sub := hs.foldl mixHash 31
    if let .bvar i := x then mixHash 1 (hash i)
    else if let .fvar f := x then mixHash 2 (hash f.name)
    else if let .mvar m := x then mixHash 3 (hash m.name)
    else if let .sort l := x then mixHash 4 (hash l)
    else if let .const n ls := x then mixHash 5 (mixHash ((auxKeys.get? n).getD (hash n)) (hash ls))
    else if x matches .app .. then mixHash 6 sub
    else if let .lam n _ _ bi := x then mixHash 7 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .forallE n _ _ bi := x then mixHash 8 (mixHash (bname n) (mixHash (binfo bi) sub))
    else if let .letE n _ _ _ nd := x then mixHash 9 (mixHash (bname n) (mixHash (hash nd) sub))
    else if let .lit l := x then mixHash 10 (hash l)
    else if x matches .mdata .. then sub
    else if let .proj s i _ := x then mixHash 12 (mixHash (hash s) (mixHash (hash i) sub))
    else sub   -- unreachable: every constructor of `Expr` is above
  let _strictBEq : BEq Expr := ⟨Expr.equal⟩
  let strict : Expr → StateM (Std.HashMap Expr UInt64) (Option UInt64) := fun e => do
    let mut stack : List (Expr × Bool) := [(e, false)]
    for _ in [0:4000000] do
      if let (x, ready) :: rest := stack then
        stack := rest
        let memo ← get
        if memo.contains x then continue
        let ks := kids x
        if !ready && !ks.isEmpty then
          stack := (ks.map (·, false)) ++ ((x, true) :: stack)
        else
          let hs := ks.filterMap memo.get?
          if hs.length != ks.length then return Option.none
          modify (·.insert x (node x hs))
      else
        break
    if !stack.isEmpty then return Option.none
    return (← get).get? e
  let constHash : Name → ConstantInfo → StateM (Std.HashMap Expr UInt64) (Option UInt64) :=
    fun c ci => do
      let ty? ← strict ci.type
      if ty?.isNone then return Option.none
      let base := mixHash (hash c) (mixHash (ty?.getD 0) (hash ci.levelParams))
      let mut kindPart : UInt64 := 28           -- `.quotInfo`
      if let .defnInfo dv := ci then
        let v? ← strict dv.value
        if v?.isNone then return Option.none
        kindPart := mixHash 21 (mixHash (v?.getD 0) (hash (dv.safety == .safe, dv.safety == .unsafe)))
      else if let .opaqueInfo ov := ci then
        let v? ← strict ov.value
        if v?.isNone then return Option.none
        kindPart := mixHash 22 (mixHash (v?.getD 0) (hash ov.isUnsafe))
      -- proved or assumed: the same to whoever uses it
      else if ci matches .thmInfo _ then
        kindPart := 23
      else if let .axiomInfo av := ci then
        kindPart := if av.isUnsafe then 24 else 23
      else if let .inductInfo iv := ci then
        kindPart := mixHash 25 (mixHash (hash (iv.numParams, iv.numIndices,
            iv.isRec, iv.isUnsafe, iv.numNested)) (mixHash (hash iv.ctors) (hash iv.all)))
      else if let .ctorInfo cv := ci then
        kindPart := mixHash 26 (hash (cv.induct, cv.cidx, cv.numParams, cv.numFields))
      else if let .recInfo rv := ci then
        kindPart := mixHash 27 (hash (rv.numParams, rv.numIndices, rv.numMotives,
            rv.numMinors, rv.k))
      return Option.some (mixHash base kindPart)
  let show_ : Option UInt64 → Json := fun h? =>
    if let Option.some h := h? then Json.str (toString h) else Json.str ""
  let mut memo : Std.HashMap Expr UInt64 := {}
  let mut declares : Array (String × Json) := #[]
  let mut unknown : Array Json := #[]
  for (c, ci) in decls do
    let (h, memo') := (constHash c ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString c))
    declares := declares.push (toString c, show_ h)
  let mut uses : Array Json := #[]
  for (m, r, ci) in used.filterMap (fun (m, r) => (env.find? r).map (fun ci => (m, r, ci))) do
    let (h, memo') := (constHash r ci).run memo
    memo := memo'
    if h.isNone then unknown := unknown.push (Json.str (toString r))
    uses := uses.push (Json.mkObj [("module", Json.str (toString m)),
      ("name", Json.str (toString r)), ("fingerprint", show_ h)])
  -- A declaration whose terms still name `sorryAx` (a `sorry` that was not built as its axiom)
  -- is no module: everything that imports it would rest on `sorry` without a word.
  let mut sorried : NameSet := {}
  for (c, rs) in ownRefs do
    if rs.contains ``sorryAx then sorried := sorried.insert c
  let mut sorryKinds : Std.HashMap Name (Bool × Bool) := {}
  for (c, inType, synth) in sorryParts do
    let was := (sorryKinds.get? c).getD (false, false)
    sorryKinds := sorryKinds.insert c (was.1 || inType, was.2 || synth)
  -- what rests on open data, here: its fingerprint moves with theirs
  let mut grew := !openData.isEmpty
  while grew do
    grew := false
    for (c, rs) in ownRefs do
      if !openData.contains c && rs.any openData.contains then
        openData := openData.insert c
        grew := true
  -- The library constants the module's declarations name in their statements and in their
  -- definitions' bodies (not in proofs, and not Lean's core): which of the plan's carriers a
  -- text uses, for carrier tracking (owner, 2026-12-15). Read by `read_library_refs`; no
  -- fingerprint covers it, so adding it moved no recorded verdict.
  let mut libRefs : NameSet := {}
  for (_, ci) in decls do
    let rs := ci.type.getUsedConstants ++ (
      if let .defnInfo dv := ci then dv.value.getUsedConstants
      else if let .opaqueInfo ov := ci then ov.value.getUsedConstants
      else #[])
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !nodes.isPrefixOf mn && !stamps.isPrefixOf mn && !(`Init).isPrefixOf mn
            && !(`Std).isPrefixOf mn && !(`Lean).isPrefixOf mn then
          libRefs := libRefs.insert r
  -- The modules declaring what the module's own constants refer to, proofs included, that
  -- the prelude does not bring (it and what it imports, Lean's core with them) and that are
  -- no node's nor stamp: the library modules the text needs imported of its own (owner,
  -- 2026-12-22). Read by `read_library_modules`; no fingerprint covers it.
  let prelude := parse "AwmPrelude"
  let mut index : Std.HashMap Name Nat := {}
  for i in [0:moduleNames.size] do
    index := index.insert moduleNames[i]! i
  let mut base : NameSet := {}
  let mut todo : Array Name := moduleNames.filter (prelude.isPrefixOf ·)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if base.contains m then continue
    base := base.insert m
    if let Option.some i := index.get? m then
      for imp in env.header.moduleData[i]!.imports do
        if !base.contains imp.module then todo := todo.push imp.module
  let mut libMods : NameSet := {}
  for (_, rs) in ownRefs do
    for r in rs do
      if let Option.some j := env.getModuleIdxFor? r then
        let mn := moduleNames[j.toNat]!
        if !base.contains mn && !nodes.isPrefixOf mn && !stamps.isPrefixOf mn then
          libMods := libMods.insert mn
  -- The axioms of other node modules the module's declarations rest on, as Lean collects
  -- them (`collectAxioms`, which for an imported constant reads what its module kept), and
  -- every axiom among the module's own constants. A module keeps the axioms its
  -- declarations reached when it was built, and was elaborated with them opaque: once one
  -- is a definition or a theorem in its owner's module, the module is built again (owner,
  -- 2026-12-27, project 59; `axiom_record`). Read by `read_axiom_record`; no fingerprint
  -- covers either list.
  let mut ownAxioms : NameSet := {}
  for c in ownNames do
    if stamps.isPrefixOf c then continue
    if let Option.some (.axiomInfo _) := env.find? c then
      ownAxioms := ownAxioms.insert c
  let mut reached : NameSet := {}
  for (c, _) in decls do
    for a in (← collectAxioms c) do
      if reached.contains a then continue
      if let Option.some j := env.getModuleIdxFor? a then
        if Option.some j != ownIdx && nodes.isPrefixOf moduleNames[j.toNat]! then
          reached := reached.insert a
  let reachedJson : Array Json := reached.toArray.filterMap fun a =>
    (env.getModuleIdxFor? a).map fun j => Json.mkObj [
      ("module", Json.str (toString moduleNames[j.toNat]!)), ("name", Json.str (toString a))]
  IO.println (Json.compress (Json.mkObj [("awm_module_facts", Json.num 1),
    ("axioms", Json.arr (ownAxioms.toArray.map (fun c => Json.str (toString c)))),
    ("reached_axioms", Json.arr reachedJson),
    ("declares", Json.mkObj declares.toList), ("uses", Json.arr uses),
    ("unknown", Json.arr unknown), ("open_data", Json.arr (openData.toArray.map (fun c => Json.str (toString c)))),
    ("sorried", Json.arr (sorried.toArray.map (fun c => Json.str (toString c)))),
    ("sorry_kinds", Json.mkObj (sorryKinds.toList.map (fun p => (toString p.1,
      Json.mkObj [("type", Json.bool p.2.1), ("synthetic", Json.bool p.2.2)])))),
    ("library_refs", Json.arr (libRefs.toArray.map (fun c => Json.str (toString c)))),
    ("library_modules", Json.arr (libMods.toArray.map (fun c => Json.str (toString c)))),
    ("generated", Json.arr (generated.toArray.map (fun c => Json.str (toString c))))]))
