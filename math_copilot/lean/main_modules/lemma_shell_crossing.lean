import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.Covering.PuncturedDisc
import TauCeti.Topology.MetricSpace.CATZero
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_pullback_d283db9d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_pullback_props_67714040
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_trace_distance_786c0e86
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_sobolev_local_6c08f16d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_7443efc657_d10edff4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lines_b749bfcb
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_section_energy_5f5076e0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_finite_energy_db1df66b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_normal_tubes_afd98934
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_685e20bc70_56933aba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_e81e27b157_20b3c592
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_conformal_b076a6b3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_section_energy_open_1dadeeed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_divisor_line_bundle_00477cd7
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_normal_tube_charts_cf04afe6
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_poincare_kahler_b93ef452
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_965a96a31d_5c97dd12
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_flat_torus_da62c50f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_96d5db74ae_d78fae4e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_09129439dc_4874bd20
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_smooth_density_22bacfa8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_d66fe329bb_15dc22d3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_c775244cea_1949ca86
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_crossing_2ee1ebef : String := "f6f9c6c81d5146fb945e0748484d9679"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ENNReal TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- The crossing coordinates on the open surface, used on the chart source. -/
noncomputable def crossingCoordinate (N : C.NormalTubes B) (b : B.crossings) (x : M) : ℂ × ℂ :=
  letI := N.ambientCharts
  (N.crossingChart b).chart (C.inclusion x)

/-- The representative downstairs of a coordinate region in the crossing chart. -/
def crossingBaseRegion (N : C.NormalTubes B) (b : B.crossings) (D : Set (ℂ × ℂ)) : Set M :=
  letI := N.ambientCharts
  C.inclusion ⁻¹' (N.crossingChart b).chart.source ∩ crossingCoordinate N b ⁻¹' D

lemma crossingBaseRegion_isOpen (b : B.crossings) {D : Set (ℂ × ℂ)} (hD : IsOpen D) :
    IsOpen (crossingBaseRegion N b D) := by
  letI := N.ambientCharts
  let c := (N.crossingChart b).chart
  change IsOpen (C.inclusion ⁻¹' (c.source ∩ c ⁻¹' D))
  exact (c.continuousOn.isOpen_inter_preimage c.open_source hD).preimage C.interior_embedding.continuous

lemma crossingBidisk_isOpen (b : B.crossings) (R : ℝ) :
    IsOpen (crossingBaseRegion N b (crossingTruncatedBidisk R 0)) :=
  crossingBaseRegion_isOpen b ((crossingPuncturedDisk R).isOpen.prod (crossingPuncturedDisk R).isOpen)

/-- The frame dual to logarithmic polar coordinates, up to signs of the radial parameters. -/
noncomputable def crossingLogPolarFrame (z : ℂ × ℂ) : Fin 4 → ℂ × ℂ :=
  ![(z.1, 0), (Complex.I * z.1, 0), (0, z.2), (0, Complex.I * z.2)]

/-- The first axis area, obtained by integrating the component area density. -/
noncomputable def CrossingAxisParametrizations.area₁ {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (K : C.PoincareKahler P) : ℝ≥0∞ :=
  ∫⁻ z in crossingPuncturedDisk R, A.density₁ K z ∂crossingLogPolarMeasure

noncomputable def CrossingAxisParametrizations.area₂ {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (K : C.PoincareKahler P) : ℝ≥0∞ :=
  ∫⁻ z in crossingPuncturedDisk R, A.density₂ K z ∂crossingLogPolarMeasure

set_option backward.isDefEq.respectTransparency false

lemma shellCrossing_radialIntegral (density : ℝ → ℝ≥0∞) (hdensity : Measurable density)
    {inner outer : ℝ} (hinner : 0 ≤ inner) :
    (∫⁻ point in complexAnnulus inner outer, density ‖point‖ ∂crossingLogPolarMeasure) =
      (∫⁻ radius in Set.Ioo inner outer, ENNReal.ofReal radius⁻¹ * density radius) *
        ENNReal.ofReal (2 * Real.pi) := by
  let annulus := complexAnnulus inner outer
  have hannulus : MeasurableSet annulus :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  let weight : ℂ → ℝ≥0∞ := fun point ↦ ENNReal.ofReal ((‖point‖ ^ 2)⁻¹)
  have hweight : Measurable weight := by dsimp [weight]; fun_prop
  have hpointDensity : Measurable (fun z : ℂ ↦ density ‖z‖) :=
    hdensity.comp continuous_norm.measurable
  change (∫⁻ point in annulus, density ‖point‖ ∂volume.withDensity weight) = _
  rw [restrict_withDensity hannulus,
    lintegral_withDensity_eq_lintegral_mul _ hweight hpointDensity,
    ← lintegral_indicator hannulus, ← Complex.lintegral_comp_polarCoord_symm]
  have hrestrict :
      (∫⁻ point in polarCoord.target,
        ENNReal.ofReal point.1 • annulus.indicator (fun z ↦ weight z * density ‖z‖)
          (Complex.polarCoord.symm point)) =
      ∫⁻ point in Set.Ioo inner outer ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal point.1⁻¹ * density point.1 := by
    rw [← lintegral_indicator (polarCoord.open_target.measurableSet),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    apply lintegral_congr
    intro point
    change ((Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator _ point = _
    by_cases hpolar : point ∈ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)
    · rw [Set.indicator_of_mem hpolar]
      have hpos : 0 < point.1 := hpolar.1
      have hmem : Complex.polarCoord.symm point ∈ annulus ↔
          point ∈ Set.Ioo inner outer ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        simp [annulus, complexAnnulus, abs_of_pos hpos, hpolar.2]
      by_cases hrect : point ∈ Set.Ioo inner outer ×ˢ Set.Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hrect, Set.indicator_of_mem (hmem.mpr hrect)]
        change ENNReal.ofReal point.1 *
          (ENNReal.ofReal ((‖Complex.polarCoord.symm point‖ ^ 2)⁻¹) *
            density ‖Complex.polarCoord.symm point‖) = _
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le,
          Complex.norm_polarCoord_symm, abs_of_pos hpos]
        rw [show point.1 * (point.1 ^ 2)⁻¹ = point.1⁻¹ by field_simp]
      · rw [Set.indicator_of_notMem hrect, Set.indicator_of_notMem (mt hmem.mp hrect), smul_zero]
    · rw [Set.indicator_of_notMem hpolar, Set.indicator_of_notMem]
      exact fun hrect ↦ hpolar ⟨hinner.trans_lt hrect.1.1, hrect.2⟩
  rw [Pi.mul_def, hrestrict, Measure.volume_eq_prod]
  rw [setLIntegral_prod _ (by fun_prop :
    Measurable (fun point : ℝ × ℝ ↦ ENNReal.ofReal point.1⁻¹ * density point.1)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop)]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]

lemma shellCrossing_lintegral_logPolar {R : ℝ} (hR : 0 < R)
    (density : ℂ → ℝ≥0∞) (hdensity : Measurable density) :
    (∫⁻ point in complexAnnulus 0 R, density point ∂crossingLogPolarMeasure) =
      ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi, ∫⁻ time in Set.Ioi (diskLogRadius R),
        density (ksLogPolarPoint time angle) := by
  let annulus := complexAnnulus 0 R
  let angles := Set.Ioo (-Real.pi) Real.pi
  let radii := Set.Ioo (0 : ℝ) R
  let times := Set.Ioi (diskLogRadius R)
  have hannulus : MeasurableSet annulus := by
    change MeasurableSet ({p : ℂ | (0 : ℝ) < ‖p‖} ∩ {p : ℂ | ‖p‖ < R})
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  let weight : ℂ → ℝ≥0∞ := fun point ↦ ENNReal.ofReal ((‖point‖ ^ 2)⁻¹)
  let polarWeight : ℝ × ℝ → ℝ≥0∞ := fun point ↦
    ENNReal.ofReal point.1⁻¹ * density (Complex.polarCoord.symm point)
  have hweight : Measurable weight := by dsimp [weight]; fun_prop
  have hpolarWeight : Measurable polarWeight := by
    dsimp only [polarWeight]
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  change (∫⁻ point in annulus, density point ∂volume.withDensity weight) = _
  rw [restrict_withDensity hannulus, lintegral_withDensity_eq_lintegral_mul _ hweight hdensity,
    ← lintegral_indicator hannulus, ← Complex.lintegral_comp_polarCoord_symm]
  have hpolar :
      (∫⁻ point in polarCoord.target,
        ENNReal.ofReal point.1 • annulus.indicator (fun z ↦ weight z * density z)
          (Complex.polarCoord.symm point)) = ∫⁻ point in radii ×ˢ angles, polarWeight point := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    apply lintegral_congr
    intro point
    change ((Set.Ioi (0 : ℝ)) ×ˢ angles).indicator _ point = _
    by_cases hpoint : point ∈ (Set.Ioi (0 : ℝ) ×ˢ angles)
    · rw [Set.indicator_of_mem hpoint]
      have hpos : 0 < point.1 := hpoint.1
      have hmem : Complex.polarCoord.symm point ∈ annulus ↔ point ∈ radii ×ˢ angles := by
        simp only [annulus, radii, complexAnnulus, Set.mem_ofPred_eq, Set.mem_prod,
          Complex.norm_polarCoord_symm, abs_of_pos hpos, hpoint.2, and_true, Set.mem_Ioo]
      by_cases hrect : point ∈ radii ×ˢ angles
      · rw [Set.indicator_of_mem hrect, Set.indicator_of_mem (hmem.mpr hrect)]
        change ENNReal.ofReal point.1 *
          (ENNReal.ofReal ((‖Complex.polarCoord.symm point‖ ^ 2)⁻¹) *
            density (Complex.polarCoord.symm point)) = polarWeight point
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, Complex.norm_polarCoord_symm,
          abs_of_pos hpos, show point.1 * (point.1 ^ 2)⁻¹ = point.1⁻¹ by field_simp]
      · rw [Set.indicator_of_notMem hrect, Set.indicator_of_notMem (mt hmem.mp hrect), smul_zero]
    · rw [Set.indicator_of_notMem hpoint, Set.indicator_of_notMem]
      exact fun hrect ↦ hpoint ⟨hrect.1.1, hrect.2⟩
  rw [Pi.mul_def, hpolar, Measure.volume_eq_prod, setLIntegral_prod_symm _ hpolarWeight.aemeasurable]
  apply lintegral_congr
  intro angle
  let radius := fun time : ℝ ↦ Real.exp (-time)
  have himage : radius '' times = radii := by
    ext point
    constructor
    · rintro ⟨time, htime, rfl⟩
      exact ⟨Real.exp_pos _, (protoAux_logRadius_lt hR).mp htime⟩
    · intro hp
      have heq : radius (-Real.log point) = point := by simp [radius, Real.exp_log hp.1]
      refine ⟨-Real.log point, (protoAux_logRadius_lt hR).mpr ?_, heq⟩
      change radius (-Real.log point) < R
      rw [heq]
      exact hp.2
  have hderiv (time : ℝ) : HasDerivAt radius (-radius time) time := by
    change HasDerivAt (Real.exp ∘ Neg.neg) (-Real.exp (-time)) time
    simpa only [mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-time)).comp time (hasDerivAt_neg time)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun time _ ↦ (hderiv time).hasDerivWithinAt) (Real.exp_injective.comp neg_injective).injOn]
  apply lintegral_congr
  intro time
  have hpos : 0 < radius time := Real.exp_pos _
  dsimp only [polarWeight]
  rw [abs_neg, abs_of_pos hpos, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
  congr 1
  rw [Complex.polarCoord_symm_apply, ksLogPolarPoint, Complex.exp_add, Complex.exp_mul_I,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin]

lemma shellCrossing_logReferenceMap {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (fun pair : ℝ × ℝ ↦ ksLogPolarPoint pair.1 pair.2)
      (((volume : Measure ℝ).restrict (Set.Ioi (diskLogRadius R))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)))
      (crossingLogPolarMeasure.restrict (complexAnnulus 0 R)) := by
  let map := fun pair : ℝ × ℝ ↦ ksLogPolarPoint pair.1 pair.2
  have hmap : Measurable map := by dsimp [map, ksLogPolarPoint]; fun_prop
  refine ⟨hmap, Measure.ext fun region hregion ↦ ?_⟩
  let indicator := region.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞))
  have hindicator : Measurable indicator := measurable_const.indicator hregion
  have h := shellCrossing_lintegral_logPolar hR indicator hindicator
  change _ = ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi, ∫⁻ time in Set.Ioi (diskLogRadius R),
    (indicator ∘ map) (time, angle) at h
  rw [← lintegral_prod_symm (indicator ∘ map) (hindicator.comp hmap).aemeasurable] at h
  simp only [Function.comp_apply] at h
  rw [← lintegral_map hindicator hmap] at h
  simpa only [indicator, lintegral_indicator hregion, lintegral_one, Measure.restrict_apply_univ]
    using h.symm

lemma shellCrossing_radiusProductIntegral {R : ℝ} :
    (∫⁻ z in crossingTruncatedBidisk R 0,
      ENNReal.ofReal (‖z.1‖ * ‖z.2‖) ∂crossingReferenceMeasure) =
      (ENNReal.ofReal R * ENNReal.ofReal (2 * Real.pi)) ^ 2 := by
  let disk := complexAnnulus 0 R
  let μ := crossingLogPolarMeasure
  have hμ : SFinite μ := by unfold μ crossingLogPolarMeasure; infer_instance
  have hnorm : Measurable (fun z : ℂ ↦ ENNReal.ofReal ‖z‖) := by fun_prop
  have hsingle : (∫⁻ z in disk, ENNReal.ofReal ‖z‖ ∂μ) =
      ENNReal.ofReal R * ENNReal.ofReal (2 * Real.pi) := by
    change (∫⁻ z in complexAnnulus 0 R, ENNReal.ofReal ‖z‖ ∂crossingLogPolarMeasure) = _
    rw [shellCrossing_radialIntegral ENNReal.ofReal ENNReal.measurable_ofReal le_rfl]
    congr 1
    calc
      _ = ∫⁻ _ in Set.Ioo (0 : ℝ) R, (1 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le), inv_mul_cancel₀ hr.1.ne', ENNReal.ofReal_one]
      _ = _ := by simp
  change (∫⁻ z in disk ×ˢ disk, ENNReal.ofReal (‖z.1‖ * ‖z.2‖) ∂μ.prod μ) = _
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
  rw [← Measure.prod_restrict, lintegral_prod_mul hnorm.aemeasurable hnorm.aemeasurable,
    hsingle, sq]

lemma shellCrossing_annulusMass {inner outer : ℝ} (hinner : 0 < inner)
    (hio : inner ≤ outer) :
    crossingLogPolarMeasure (complexAnnulus inner outer) =
      ENNReal.ofReal (Real.log outer - Real.log inner) * ENNReal.ofReal (2 * Real.pi) := by
  rw [← Measure.restrict_apply_univ, ← lintegral_one,
    shellCrossing_radialIntegral (fun _ ↦ 1) measurable_const hinner.le]
  simp only [mul_one]
  congr 1
  have hint : IntervalIntegrable (fun radius : ℝ ↦ radius⁻¹) volume inner outer :=
    (continuousOn_id.inv₀ (fun radius hradius ↦
      ne_of_gt (hinner.trans_le ((Set.uIcc_of_le hio ▸ hradius).1)))).intervalIntegrable
  have hpos : ∀ᵐ radius ∂(volume : Measure ℝ).restrict (Set.Ioo inner outer), 0 ≤ radius⁻¹ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun radius hradius ↦
      inv_nonneg.mpr (hinner.trans hradius.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Set.Ioo_subset_Ioc_self) hpos,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hio,
    integral_inv_of_pos hinner (hinner.trans_le hio),
    Real.log_div (hinner.trans_le hio).ne' hinner.ne']

lemma shellCrossing_truncatedMass {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y)
    (first second : ℂ → ℝ≥0∞) (hfirst : Measurable first) (hsecond : Measurable second)
    {inner outer : ℝ} (hinner : 0 < inner) (hio : inner ≤ outer) :
    crossingModelMeasure gi gj first second (crossingTruncatedBidisk outer inner) =
      (ENNReal.ofReal (circleEnergy gj) *
          (∫⁻ point in complexAnnulus inner outer, first point ∂crossingLogPolarMeasure) +
        ENNReal.ofReal (circleEnergy gi) *
          (∫⁻ point in complexAnnulus inner outer, second point ∂crossingLogPolarMeasure)) *
        ENNReal.ofReal (Real.log outer - Real.log inner) := by
  let annulus := complexAnnulus inner outer
  let μ := crossingLogPolarMeasure
  have hμ : SFinite μ := by unfold μ crossingLogPolarMeasure; infer_instance
  have hannulus : MeasurableSet annulus :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  let circumference := ENNReal.ofReal (2 * Real.pi)
  let gjEnergy := ENNReal.ofReal (circleEnergy gj)
  let giEnergy := ENNReal.ofReal (circleEnergy gi)
  have hpos : circumference ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hfinite : circumference ≠ ⊤ := ENNReal.ofReal_ne_top
  change crossingModelMeasure gi gj first second (annulus ×ˢ annulus) = _
  rw [crossingModelMeasure_eq _ _ _ _ _ (hannulus.prod hannulus)]
  change (∫⁻ point in annulus ×ˢ annulus,
      (gjEnergy * first point.1 + giEnergy * second point.2) / circumference ∂μ.prod μ) = _
  have hprodFirst : Measurable (fun point : ℂ × ℂ ↦ first point.1) :=
    hfirst.comp measurable_fst
  have hprodSecond : Measurable (fun point : ℂ × ℂ ↦ second point.2) :=
    hsecond.comp measurable_snd
  simp_rw [div_eq_mul_inv, add_mul, mul_right_comm _ _ circumference⁻¹]
  rw [lintegral_add_left (hprodFirst.const_mul _), lintegral_const_mul _ hprodFirst,
    lintegral_const_mul _ hprodSecond,
    setLIntegral_prod _ hprodFirst.aemeasurable,
    setLIntegral_prod_symm _ hprodSecond.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ hfirst, lintegral_mul_const _ hsecond,
    shellCrossing_annulusMass hinner hio]
  let depth := ENNReal.ofReal (Real.log outer - Real.log inner)
  have cancel (energy integral : ℝ≥0∞) :
      energy * circumference⁻¹ * (integral * (depth * circumference)) =
        energy * integral * depth := by
    calc
      _ = (energy * integral * depth) * (circumference⁻¹ * circumference) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hpos hfinite, mul_one]
  exact congrArg₂ (· + ·) (cancel _ _) (cancel _ _)

lemma shellCrossing_subtractMasses {R area bound : ℝ} {mass : ℝ → ℝ}
    (hm : ∀ radius, 0 < radius → radius ≤ R →
      |mass radius - area * (Real.log R - Real.log radius)| ≤ bound)
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ R) :
    |(mass r₁ - mass r₂) - area * (Real.log r₂ - Real.log r₁)| ≤ 2 * bound := by
  calc
    _ = |(mass r₁ - area * (Real.log R - Real.log r₁)) -
        (mass r₂ - area * (Real.log R - Real.log r₂))| := by ring_nf
    _ ≤ |mass r₁ - area * (Real.log R - Real.log r₁)| +
        |mass r₂ - area * (Real.log R - Real.log r₂)| := abs_sub _ _
    _ ≤ 2 * bound := by
      linarith [hm r₁ h₁ (h₁₂.le.trans h₂), hm r₂ (h₁.trans h₁₂) h₂]

lemma shellCrossing_shellMass_of_tails {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y)
    (first second : ℂ → ℝ≥0∞) (hfirst : Measurable first) (hsecond : Measurable second)
    (R : ℝ) (boundFirst boundSecond : ℝ)
    (hfinFirst : (∫⁻ point in complexAnnulus 0 R, first point ∂crossingLogPolarMeasure) ≠ ⊤)
    (hfinSecond : (∫⁻ point in complexAnnulus 0 R, second point ∂crossingLogPolarMeasure) ≠ ⊤)
    (htailFirst : ∀ s, 0 < s → s ≤ R → (Real.log R - Real.log s) *
      (∫⁻ point in complexAnnulus 0 R \ complexAnnulus s R,
        first point ∂crossingLogPolarMeasure).toReal ≤ boundFirst)
    (htailSecond : ∀ s, 0 < s → s ≤ R → (Real.log R - Real.log s) *
      (∫⁻ point in complexAnnulus 0 R \ complexAnnulus s R,
        second point ∂crossingLogPolarMeasure).toReal ≤ boundSecond) :
    ∃ bound : ℝ, ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      |(crossingModelMeasure gi gj first second (crossingShell R r₁ r₂)).toReal -
        (circleEnergy gj *
            (∫⁻ point in complexAnnulus 0 R, first point ∂crossingLogPolarMeasure).toReal +
          circleEnergy gi *
            (∫⁻ point in complexAnnulus 0 R, second point ∂crossingLogPolarMeasure).toReal) *
        (Real.log r₂ - Real.log r₁)| ≤ bound := by
  let model := crossingModelMeasure gi gj first second
  let depth := fun s ↦ Real.log R - Real.log s
  let full := fun (density : ℂ → ℝ≥0∞) ↦
    ∫⁻ point in complexAnnulus 0 R, density point ∂crossingLogPolarMeasure
  let cut := fun (density : ℂ → ℝ≥0∞) s ↦
    ∫⁻ point in complexAnnulus s R, density point ∂crossingLogPolarMeasure
  let tail := fun (density : ℂ → ℝ≥0∞) s ↦ ∫⁻ point in complexAnnulus 0 R \ complexAnnulus s R,
    density point ∂crossingLogPolarMeasure
  let area := circleEnergy gj * (full first).toReal + circleEnergy gi * (full second).toReal
  let error := circleEnergy gj * boundFirst + circleEnergy gi * boundSecond
  have hannulus (s : ℝ) : MeasurableSet (complexAnnulus s R) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hsub {s t : ℝ} (hst : s ≤ t) : complexAnnulus t R ⊆ complexAnnulus s R :=
    fun _ hpoint ↦ ⟨hst.trans_lt hpoint.1, hpoint.2⟩
  have hcut {density : ℂ → ℝ≥0∞} (hfin : full density ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
      cut density s ≠ ⊤ := ne_top_of_le_ne_top hfin (lintegral_mono_set (hsub hs))
  have hsplit {density : ℂ → ℝ≥0∞} (hfin : full density ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
      (full density).toReal = (tail density s).toReal + (cut density s).toReal := by
    have hpartition : tail density s + cut density s = full density := by
      dsimp [tail, cut, full]
      rw [← lintegral_union (hannulus s) Set.disjoint_sdiff_left,
        Set.sdiff_union_of_subset (hsub hs)]
    have htail : tail density s ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (lintegral_mono_set Set.sdiff_subset)
    rw [← hpartition, ENNReal.toReal_add htail (hcut hfin hs)]
  have hm {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
      model (crossingTruncatedBidisk R s) =
        (ENNReal.ofReal (circleEnergy gj) * cut first s +
          ENNReal.ofReal (circleEnergy gi) * cut second s) * ENNReal.ofReal (depth s) :=
    shellCrossing_truncatedMass gi gj first second hfirst hsecond hs hsR
  have hfinite {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
      model (crossingTruncatedBidisk R s) ≠ ⊤ := by
    rw [hm hs hsR]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcut hfinFirst hs.le),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcut hfinSecond hs.le)⟩) ENNReal.ofReal_ne_top
  have hgj : 0 ≤ circleEnergy gj := pbn_circleEnergy_nonneg gj
  have hgi : 0 ≤ circleEnergy gi := pbn_circleEnergy_nonneg gi
  have hremainder : ∀ s, 0 < s → s ≤ R →
      |(model (crossingTruncatedBidisk R s)).toReal - area * depth s| ≤ error := by
    intro s hs hsR
    have hdepth : 0 ≤ depth s := sub_nonneg.mpr (Real.log_le_log hs hsR)
    rw [hm hs hsR, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcut hfinFirst hs.le))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcut hfinSecond hs.le))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hgj, ENNReal.toReal_ofReal hgi,
      ENNReal.toReal_ofReal hdepth, area, hsplit hfinFirst hs.le, hsplit hfinSecond hs.le]
    calc
      _ = |-(circleEnergy gj * (depth s * (tail first s).toReal) +
          circleEnergy gi * (depth s * (tail second s).toReal))| := by ring_nf
      _ ≤ error := by
        rw [abs_neg, abs_of_nonneg (add_nonneg
          (mul_nonneg hgj (mul_nonneg hdepth ENNReal.toReal_nonneg))
          (mul_nonneg hgi (mul_nonneg hdepth ENNReal.toReal_nonneg)))]
        exact add_le_add (mul_le_mul_of_nonneg_left (htailFirst s hs hsR) hgj)
          (mul_le_mul_of_nonneg_left (htailSecond s hs hsR) hgi)
  refine ⟨2 * error, fun r₁ r₂ h₁ h₁₂ h₂ ↦ ?_⟩
  change |(model (crossingTruncatedBidisk R r₁ \ crossingTruncatedBidisk R r₂)).toReal -
    area * (Real.log r₂ - Real.log r₁)| ≤ _
  have hshell : crossingTruncatedBidisk R r₂ ⊆ crossingTruncatedBidisk R r₁ :=
    Set.prod_mono (hsub h₁₂.le) (hsub h₁₂.le)
  rw [measure_sdiff hshell ((hannulus r₂).prod (hannulus r₂)).nullMeasurableSet
    (hfinite (h₁.trans h₁₂) h₂), ENNReal.toReal_sub_of_le (measure_mono hshell)
      (hfinite h₁ (h₁₂.le.trans h₂))]
  exact shellCrossing_subtractMasses hremainder h₁ h₁₂ h₂

lemma shellCrossing_radialTail {R s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    (∫⁻ point in complexAnnulus 0 s,
      ENNReal.ofReal ((1 + (Real.log R - Real.log ‖point‖)) ^ 2)⁻¹
        ∂crossingLogPolarMeasure) ≤
      ENNReal.ofReal ((1 + (Real.log R - Real.log s))⁻¹ * (2 * Real.pi)) := by
  let height : ℝ → ℝ := fun radius ↦ 1 + (Real.log R - Real.log radius)
  let density : ℝ → ℝ≥0∞ := fun radius ↦ ENNReal.ofReal ((height radius ^ 2)⁻¹)
  have hmeas : Measurable density := by dsimp [density, height]; fun_prop
  have hheight {radius : ℝ} (hr : 0 < radius) (hrR : radius ≤ R) : 0 < height radius :=
    add_pos_of_pos_of_nonneg zero_lt_one (sub_nonneg.mpr (Real.log_le_log hr hrR))
  change (∫⁻ point in complexAnnulus 0 s, density ‖point‖ ∂crossingLogPolarMeasure) ≤
    ENNReal.ofReal ((height s)⁻¹ * (2 * Real.pi))
  rw [shellCrossing_radialIntegral density hmeas le_rfl,
    ENNReal.ofReal_mul (inv_nonneg.mpr (hheight hs hsR).le)]
  refine mul_le_mul_left ?_ (ENNReal.ofReal (2 * Real.pi))
  let lower (index : ℕ) := s / ((index : ℝ) + 1)
  have hlowerPos (index : ℕ) : 0 < lower index := div_pos hs (by positivity)
  have hlowerLe (index : ℕ) : lower index ≤ s :=
    div_le_self hs.le (le_add_of_nonneg_left (Nat.cast_nonneg index))
  have hcover : Set.Ioo 0 s = ⋃ index : ℕ, Set.Ioo (lower index) s := by
    ext radius
    constructor
    · intro hr
      obtain ⟨index, hindex⟩ := exists_nat_gt (s / radius)
      refine Set.mem_iUnion.mpr ⟨index, ?_, hr.2⟩
      have hindex' : s / radius < (index : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        rw [mul_comm]; exact (div_lt_iff₀ hr.1).mp hindex')
    · intro hr
      obtain ⟨index, hindex⟩ := Set.mem_iUnion.mp hr
      exact ⟨(hlowerPos index).trans hindex.1, hindex.2⟩
  have hdirected : Directed (· ⊆ ·) (fun index : ℕ ↦ Set.Ioo (lower index) s) := by
    have hanti : Antitone lower := by
      intro first second hle
      dsimp [lower]
      exact div_le_div_of_nonneg_left hs.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
    intro first second
    exact ⟨max first second, Set.Ioo_subset_Ioo_left (hanti (le_max_left first second)),
      Set.Ioo_subset_Ioo_left (hanti (le_max_right first second))⟩
  rw [hcover, setLIntegral_iUnion_of_directed _ hdirected]
  apply iSup_le
  intro index
  let slope : ℝ → ℝ := fun radius ↦ radius⁻¹ * (height radius ^ 2)⁻¹
  have hpos {radius : ℝ} (hr : radius ∈ Set.uIcc (lower index) s) :
      0 < radius ∧ 0 < height radius := by
    rw [Set.uIcc_of_le (hlowerLe index)] at hr
    exact ⟨(hlowerPos index).trans_le hr.1, hheight ((hlowerPos index).trans_le hr.1) (hr.2.trans hsR)⟩
  have hcontHeight : ContinuousOn height (Set.uIcc (lower index) s) :=
    continuousOn_const.add (continuousOn_const.sub (continuousOn_id.log fun _ hr ↦ (hpos hr).1.ne'))
  have hint : IntervalIntegrable slope volume (lower index) s :=
    ((continuousOn_id.inv₀ (fun _ hr ↦ (hpos hr).1.ne')).mul
      ((hcontHeight.pow 2).inv₀ (fun _ hr ↦ pow_ne_zero 2 (hpos hr).2.ne'))).intervalIntegrable
  have hderiv : ∀ radius ∈ Set.uIcc (lower index) s,
      HasDerivAt (fun radius ↦ (height radius)⁻¹) (slope radius) radius := by
    intro radius hr
    have hlog := (Real.hasDerivAt_log (hpos hr).1.ne').const_sub (Real.log R)
    have hsum : HasDerivAt height (-radius⁻¹) radius := hlog.const_add 1
    convert hsum.inv (hpos hr).2.ne' using 1
    simp [slope, div_eq_mul_inv]
  have hnonneg : ∀ᵐ radius ∂(volume : Measure ℝ).restrict (Set.Ioo (lower index) s),
      0 ≤ slope radius := (ae_restrict_mem measurableSet_Ioo).mono fun radius hr ↦
    mul_nonneg (inv_nonneg.mpr ((hlowerPos index).trans hr.1).le) (by positivity)
  calc
    _ = ∫⁻ radius in Set.Ioo (lower index) s, ENNReal.ofReal (slope radius) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro radius hr
      change ENNReal.ofReal radius⁻¹ * ENNReal.ofReal ((height radius ^ 2)⁻¹) =
        ENNReal.ofReal (radius⁻¹ * (height radius ^ 2)⁻¹)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr ((hlowerPos index).trans hr.1).le)]
    _ = ENNReal.ofReal ((height s)⁻¹ - (height (lower index))⁻¹) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Set.Ioo_subset_Ioc_self) hnonneg,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hlowerLe index),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    _ ≤ ENNReal.ofReal ((height s)⁻¹) :=
      ENNReal.ofReal_le_ofReal (sub_le_self _ (inv_nonneg.mpr (hheight (hlowerPos index)
        ((hlowerLe index).trans hsR)).le))

lemma shellCrossing_tails_of_majorant {R bound : ℝ} (hR : 0 < R) (hbound : 0 ≤ bound)
    (density : ℂ → ℝ≥0∞)
    (hdom : ∀ point ∈ complexAnnulus 0 R, density point ≤
      ENNReal.ofReal (bound * ((1 + (Real.log R - Real.log ‖point‖)) ^ 2)⁻¹)) :
    (∫⁻ point in complexAnnulus 0 R, density point ∂crossingLogPolarMeasure) ≠ ⊤ ∧
      ∀ s, 0 < s → s ≤ R → (Real.log R - Real.log s) *
        (∫⁻ point in complexAnnulus 0 R \ complexAnnulus s R,
          density point ∂crossingLogPolarMeasure).toReal ≤ bound * (2 * Real.pi) := by
  let majorant : ℂ → ℝ≥0∞ := fun point ↦
    ENNReal.ofReal ((1 + (Real.log R - Real.log ‖point‖)) ^ 2)⁻¹
  have hmeas : Measurable majorant := by dsimp [majorant]; fun_prop
  have hrad {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
      (∫⁻ point in complexAnnulus 0 s, density point ∂crossingLogPolarMeasure) ≤
        ENNReal.ofReal (bound * ((1 + (Real.log R - Real.log s))⁻¹ * (2 * Real.pi))) := by
    calc
      _ ≤ ∫⁻ point in complexAnnulus 0 s, ENNReal.ofReal bound * majorant point
            ∂crossingLogPolarMeasure := by
        apply setLIntegral_mono (hmeas.const_mul _)
        intro point hp
        rw [← ENNReal.ofReal_mul hbound]
        exact hdom point ⟨hp.1, hp.2.trans_le hsR⟩
      _ ≤ _ := by
        rw [lintegral_const_mul _ hmeas, ENNReal.ofReal_mul hbound]
        exact mul_le_mul_right (shellCrossing_radialTail hs hsR) _
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrad hR le_rfl), ?_⟩
  intro s hs hsR
  let depth := Real.log R - Real.log s
  have hdepth : 0 ≤ depth := sub_nonneg.mpr (Real.log_le_log hs hsR)
  have hnull : crossingLogPolarMeasure (Metric.sphere (0 : ℂ) s) = 0 :=
    withDensity_absolutelyContinuous _ _ (Measure.addHaar_sphere volume (0 : ℂ) s)
  have hsub : complexAnnulus 0 R \ complexAnnulus s R ⊆
      complexAnnulus 0 s ∪ Metric.sphere (0 : ℂ) s := by
    intro point hp
    have hle : ‖point‖ ≤ s := le_of_not_gt (fun hlt ↦ hp.2 ⟨hlt, hp.1.2⟩)
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl ⟨hp.1.1, hlt⟩
    · exact Or.inr (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
  have hcompare : (∫⁻ point in complexAnnulus 0 R \ complexAnnulus s R,
        density point ∂crossingLogPolarMeasure) ≤
      ENNReal.ofReal (bound * ((1 + depth)⁻¹ * (2 * Real.pi))) := by
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    exact hrad hs hsR
  have hn : 0 ≤ bound * ((1 + depth)⁻¹ * (2 * Real.pi)) := by positivity
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompare
  rw [ENNReal.toReal_ofReal hn] at hreal
  change depth * _ ≤ _
  refine (mul_le_mul_of_nonneg_left hreal hdepth).trans ?_
  have hratio : depth / (1 + depth) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc
    _ = (depth / (1 + depth)) * (bound * (2 * Real.pi)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hratio

open scoped ContDiff in
lemma shellCrossing_axisParam_smooth (j : Fin B.numComponents) {R : ℝ}
    (param : crossingPuncturedDisk R → B.smoothComponent j) (ambient : ℂ → C.analyticSpace)
    (hambient : letI := N.ambientCharts
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 ambient (crossingPuncturedDisk R))
    (hparam : ∀ z, B.smoothComponentInclusion j (param z) = ambient z.1) :
    letI := N.componentCharts j
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 2 param := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.componentCharts j
  letI := N.componentComplex j
  let inclusion := B.smoothComponentInclusion j
  have hhol : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) inclusion := poincareCurveHolomorphic N j
  have hinducing : Topology.IsInducing inclusion :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hcomp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 (inclusion ∘ param) := by
    have heq : inclusion ∘ param = ambient ∘ Subtype.val := funext hparam
    rw [heq]
    exact hambient.comp_contMDiff contMDiff_subtype_val (fun z ↦ z.2)
  intro z
  have hinj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) inclusion (param z)) := by
    intro left right heq
    have hder := (hhol (param z)).mfderiv_restrictScalars ℝ
    have hl := DFunLike.congr_fun hder left
    have hr := DFunLike.congr_fun hder right
    exact (poincareCurveDerivative N j (param z)) (hl.trans (heq ▸ hr.symm))
  have himm : IsImmersionAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 inclusion (param z) :=
    ((hhol.contMDiff.of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contMDiffOn
      (s := Set.univ) |>.isImmersionAt_iff_injective_mfderiv isOpen_univ (Set.mem_univ _) (by norm_num)).mpr
      hinj
  exact (ContMDiffAt.iff_comp_isImmersionAt himm).mpr
    ⟨hinducing.continuous_iff.mpr hcomp.continuous |>.continuousAt, hcomp z⟩

lemma shellCrossing_unitHeight (b : B.crossings)
    (incident : {j : Fin B.numComponents // b.1 ∈ B.component j}) :
    letI := N.ambientCharts
    ∀ point ∈ (N.crossingChart b).chart.target,
      smoothDensity_ambientHeight P incident.1 ((N.crossingChart b).chart.symm point) =
        P.c₀ - Real.log (Complex.normSq (protoNrm ((N.crossingChart b).axis incident) point)) := by
  letI := N.ambientCharts
  let chart := (N.crossingChart b).chart
  intro point hpoint
  obtain ⟨frame, hsource, hunit⟩ := P.crossing_unit b incident
  have hy : chart.symm point ∈ chart.source := chart.map_target hpoint
  have hframe : chart.symm point ∈ (P.sectionNorm incident.1).line.domain frame := by
    rw [hsource]
    exact hy
  have hnorm := (P.sectionNorm incident.1).normSq_eq frame (chart.symm point) hframe
  rw [(hunit _ hy).1, (hunit _ hy).2, chart.right_inv hpoint, mul_one] at hnorm
  dsimp only [chart] at hnorm
  simp only [smoothDensity_ambientHeight, poincareLogHeight, hnorm, protoNrm]

open scoped ContDiff in
lemma shellCrossing_singularEval {constant : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hpos : 0 < constant - Real.log (Complex.normSq z)) (left right : ℂ) :
    -poincareLeviTwoFormValue (fun w : ℂ ↦ Real.log (constant - Real.log (Complex.normSq w)))
      z left (Complex.I • right) = (‖z‖ ^ 2)⁻¹ /
        (constant - Real.log (Complex.normSq z)) ^ 2 * smoothDensity_complexDot left right := by
  let height : ℂ → ℝ := fun w ↦ constant - Real.log (Complex.normSq w)
  have hsmoothLog : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w ↦ Real.log (Complex.normSq w)) z :=
    poincareLogNormSmoothAt contMDiffAt_id hz
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ height z := contMDiffAt_const.sub hsmoothLog
  have hlevi : manifoldLeviForm ℂ height z = 0 := by
    dsimp [height]
    rw [poincareLeviConstSub (hsmoothLog.of_le (by norm_num)) constant,
      manifoldLeviForm_eq_leviForm, poincareLeviLogNormModel hz, neg_zero]
  have hd := (smoothDensity_dlogNorm hz).const_sub constant
  have hder (vec : ℂ) : (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) height z vec) =
      -(2 * (z⁻¹ * vec).re) := by
    rw [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have hvector (vec : ℂ) : smoothDensity_heightVector height z vec = z⁻¹ * vec := by
    let d : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) height z
    change (⟨-d vec / 2, d (Complex.I • vec) / 2⟩ : ℂ) = z⁻¹ * vec
    have hd' (v : ℂ) : d v = -(2 * (z⁻¹ * v).re) := hder v
    rw [hd', hd']
    apply Complex.ext <;>
      simp only [smul_eq_mul, neg_neg, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_sub] <;> ring
  have hformula := smoothDensity_logLevi (hsmooth.of_le (by norm_num)) hpos left right
  change -poincareLeviTwoFormValue (Real.log ∘ height) z left (Complex.I • right) = _
  rw [hformula, hvector, hvector]
  simp only [poincareLeviTwoFormValue, hlevi, LinearMap.zero_apply, Complex.zero_im, zero_div,
    sub_zero]
  rw [show smoothDensity_complexDot (z⁻¹ * left) (z⁻¹ * right) =
      Complex.normSq z⁻¹ * smoothDensity_complexDot left right by
    simp only [smoothDensity_complexDot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring]
  simp only [height, Complex.normSq_inv, Complex.normSq_eq_norm_sq, norm_inv, inv_pow]
  ring

lemma shellCrossing_singularLevi {constant : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hpos : 0 < constant - Real.log (Complex.normSq z)) :
    -poincareLeviTwoFormValue (fun w : ℂ ↦ Real.log (constant - Real.log (Complex.normSq w)))
      z 1 Complex.I = (‖z‖ ^ 2)⁻¹ / (constant - Real.log (Complex.normSq z)) ^ 2 := by
  simpa only [smul_eq_mul, mul_one, smoothDensity_complexDot, Complex.one_re, Complex.one_im,
    zero_mul, add_zero] using shellCrossing_singularEval hz hpos 1 1

open scoped ContDiff in
set_option maxHeartbeats 1000000 in
lemma shellCrossing_axisFormula (K : C.PoincareKahler P) (j : Fin B.numComponents) {R : ℝ}
    (param : crossingPuncturedDisk R → B.smoothComponent j) (ambient : ℂ → C.analyticSpace)
    (hambient : letI := N.ambientCharts
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 ambient (crossingPuncturedDisk R))
    (hparam : ∀ z, B.smoothComponentInclusion j (param z) = ambient z.1)
    (z : crossingPuncturedDisk R) :
    letI := N.ambientCharts
    letI := N.ambientReal
    letI := N.componentCharts j
    letI := N.componentReal j
    letI := N.componentComplex j
    let d := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ambient z.1
    let dp := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) param z
    let value := K.openData.multiple * poincareTwoFormValue P.background (ambient z.1)
        (d (1 : ℂ)) (d Complex.I) -
        ∑ index ∈ Finset.univ.erase j,
          poincareLeviTwoFormValue
            (fun w : ℂ ↦ Real.log (smoothDensity_ambientHeight P index (ambient w)))
              z.1 1 Complex.I
    crossingComponentDensity K j param z.1 = ENNReal.ofReal (value * ‖z.1‖ ^ 2) ∧
    poincareTwoFormValue (K.curvePair j).form (param z) (dp (1 : ℂ)) (dp Complex.I) = value := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI := N.componentReal j
  let inclusion := B.smoothComponentInclusion j
  let val := (Subtype.val : crossingPuncturedDisk R → ℂ)
  have hcomp : inclusion ∘ param = ambient ∘ val := funext hparam
  have hval : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 2 val := contMDiff_subtype_val
  have hvalReal : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 val := contMDiff_subtype_val
  have hparamSmooth := shellCrossing_axisParam_smooth (N := N) j param ambient hambient hparam
  have hparamReal : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 param := hparamSmooth.restrictScalars ℝ
  have hincHol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ inclusion :=
    (poincareCurveHolomorphic N j).contMDiff
  have hincReal : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ inclusion :=
    (hincHol.restrictScalars ℝ).of_le (by simp)
  have hpoint := (hambient z.1 z.2).contMDiffAt ((crossingPuncturedDisk R).isOpen.mem_nhds z.2)
  have hpointReal : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 2 ambient z.1 :=
    hpoint.restrictScalars ℝ
  let da : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) param z
  let di : ℂ →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) inclusion (param z)
  let d : ℂ →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ambient z.1
  have hchain (vec : ℂ) : di (da vec) = d vec := by
    calc
      _ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (inclusion ∘ param) z vec :=
        (mfderiv_comp_apply z (hincReal.mdifferentiableAt (by simp))
          (hparamReal.mdifferentiableAt (by norm_num)) vec).symm
      _ = _ := by
        rw [hcomp]
        calc
          _ = d (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) val z vec) :=
            mfderiv_comp_apply z (hpointReal.mdifferentiableAt (by norm_num))
              (hvalReal.mdifferentiableAt (by norm_num)) vec
          _ = _ := by
            simp only [val, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
              TauCeti.Manifold.tangentSpaceOpenEquiv_apply] <;> rfl
  have hterm (index : Fin B.numComponents) (hne : index ≠ j) :
      poincareLeviTwoFormValue
          (fun w ↦ Real.log (smoothDensity_ambientHeight P index (inclusion w)))
            (param z) (da (1 : ℂ)) (da Complex.I) =
      poincareLeviTwoFormValue
          (fun w ↦ Real.log (smoothDensity_ambientHeight P index (ambient w)))
            z.1 1 Complex.I := by
    let potential : C.analyticSpace → ℝ := Real.log ∘ smoothDensity_ambientHeight P index
    have hoff : inclusion (param z) ∉ B.component index := poincareCurveOff j (param z) hne
    have hpot : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ potential (inclusion (param z)) :=
      poincareLogSmoothAt (smoothDensity_height_smooth (P.sectionNorm index) P.c₀ hoff)
        (zero_lt_one.trans_le (P.height_ge_one index _ hoff)).ne'
    have hleft := smoothDensity_levi_pullback (hparamSmooth z)
      ((hpot.comp _ (hincReal (param z))).of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        (1 : ℂ) Complex.I
    have hpot' : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ potential (ambient z.1) :=
      hparam z ▸ hpot
    have hright := smoothDensity_levi_pullback (hval z)
      ((hpot'.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp _ hpointReal) (1 : ℂ) Complex.I
    calc
      _ = poincareLeviTwoFormValue (potential ∘ (inclusion ∘ param)) z 1 Complex.I := hleft.symm
      _ = poincareLeviTwoFormValue ((potential ∘ ambient) ∘ val) z 1 Complex.I := by
        rw [hcomp]; rfl
      _ = _ := hright.trans (by
        simp only [val, potential, Function.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
          ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] <;> rfl)
  let value := K.openData.multiple * poincareTwoFormValue P.background (ambient z.1)
      (d (1 : ℂ)) (d Complex.I) - ∑ index ∈ Finset.univ.erase j,
        poincareLeviTwoFormValue (fun w ↦ Real.log (smoothDensity_ambientHeight P index (ambient w)))
          z.1 1 Complex.I
  have hform : poincareTwoFormValue (K.curvePair j).form (param z) (da (1 : ℂ)) (da Complex.I) =
      value := by
    let term (index : Fin B.numComponents) := poincareLeviTwoFormValue
      (fun w ↦ Real.log (smoothDensity_ambientHeight P index (inclusion w)))
        (param z) (da (1 : ℂ)) (da Complex.I)
    calc
      _ = K.openData.multiple * poincareTwoFormValue P.background (inclusion (param z))
        (di (da (1 : ℂ))) (di (da Complex.I)) - ∑ index ∈ Finset.univ.erase j, term index :=
        K.curve_formula j (param z) (da (1 : ℂ)) (da Complex.I)
      _ = _ := by
        rw [show inclusion (param z) = ambient z.1 from hparam z, hchain 1, hchain Complex.I]
        exact congrArg ((K.openData.multiple * poincareTwoFormValue P.background (ambient z.1)
          (d (1 : ℂ)) (d Complex.I)) - ·)
          (Finset.sum_congr rfl (fun index hi ↦ hterm index (Finset.mem_erase.mp hi).1))
  refine ⟨?_, hform⟩
  simp only [crossingComponentDensity, dif_pos z.2]
  exact congrArg (fun coeff : ℝ ↦ ENNReal.ofReal (coeff * ‖z.1‖ ^ 2)) hform

open scoped ContDiff in
lemma shellCrossing_leviContinuous {potential : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hpot : ContDiffOn ℝ ∞ potential W) :
    ContinuousOn (fun z ↦ poincareLeviTwoFormValue potential z (1 : ℂ) Complex.I) W := by
  have hfirst := hpot.fderiv_of_isOpen (m := ∞) hW (by simp)
  have hsecond := hfirst.continuousOn_fderiv_of_isOpen hW (by simp)
  simp only [poincareLeviTwoFormValue, manifoldLeviForm_eq_leviForm, im_leviForm_apply]
  exact (((hsecond.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
    ((hsecond.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const _

open scoped ContDiff in
set_option maxHeartbeats 1500000 in
lemma shellCrossing_axisMajorant_cont (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (axis : Bool) (along across : {j : Fin B.numComponents // b.1 ∈ B.component j})
    (halong : letI := N.ambientCharts; (N.crossingChart b).axis along = axis)
    (hacross : letI := N.ambientCharts; (N.crossingChart b).axis across = !axis)
    (hR : 0 < R) (hsmall : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius)
    (param : crossingPuncturedDisk R → B.smoothComponent along.1)
    (hparam : letI := N.ambientCharts; ∀ z : crossingPuncturedDisk R,
      B.smoothComponentInclusion along.1 (param z) = (N.crossingChart b).chart.symm
        (protoOnAxis axis z.1)) :
    Measurable (crossingComponentDensity K along.1 param) ∧
      ContinuousOn (crossingComponentDensity K along.1 param) (crossingPuncturedDisk R) ∧
      ∃ bound : ℝ, 0 ≤ bound ∧ ∀ z ∈ complexAnnulus 0 R,
        crossingComponentDensity K along.1 param z ≤
          ENNReal.ofReal (bound * ((1 + (Real.log R - Real.log ‖z‖)) ^ 2)⁻¹) := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let chart := N.crossingChart b
  let W := Metric.ball (0 : ℂ) (min chart.firstRadius chart.secondRadius)
  let disk := crossingPuncturedDisk R
  let ambient := chart.chart.symm ∘ protoOnAxis axis
  have hW : IsOpen W := Metric.isOpen_ball
  have hclosed : Metric.closedBall (0 : ℂ) R ⊆ W := by
    intro z hz
    exact lt_of_le_of_lt hz (lt_min hsmall.1 hsmall.2)
  have hdisk : (disk : Set ℂ) ⊆ W := fun z hz ↦ hclosed (by simpa using hz.2.le)
  have htar : Set.MapsTo (protoOnAxis axis) W chart.chart.target := by
    intro z hz
    have hz' : ‖z‖ < min chart.firstRadius chart.secondRadius := by simpa [W] using hz
    have hfirst := hz'.trans_le (min_le_left chart.firstRadius chart.secondRadius)
    have hsecond := hz'.trans_le (min_le_right chart.firstRadius chart.secondRadius)
    cases axis
    · simpa [chart.target_eq, protoOnAxis, Metric.mem_ball, dist_zero_right] using
        And.intro chart.firstRadius_pos hsecond
    · simpa [chart.target_eq, protoOnAxis, Metric.mem_ball, dist_zero_right] using
        And.intro hfirst chart.secondRadius_pos
  have hsource {z : ℂ} (hz : z ∈ W) : ambient z ∈ chart.chart.source :=
    chart.chart.map_target (htar hz)
  have hcoord {z : ℂ} (hz : z ∈ W) : chart.chart (ambient z) = protoOnAxis axis z :=
    chart.chart.right_inv (htar hz)
  have haxisSmooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (protoOnAxis axis) := by
    have hscalar (vec : ℂ × ℂ) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
        (fun z : ℂ ↦ z • vec) :=
      (show ContDiff ℂ ∞ (fun z : ℂ ↦ z • vec) from contDiff_id.smul contDiff_const).contMDiff
    cases axis
    · convert hscalar (0, 1) using 1
      funext z
      simp [protoOnAxis, Prod.smul_mk, smul_eq_mul]
    · convert hscalar (1, 0) using 1
      funext z
      simp [protoOnAxis, Prod.smul_mk, smul_eq_mul]
  have hhol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ ambient W :=
    (chart.holo_inv.contMDiffOn chart.chart.open_target).comp haxisSmooth.contMDiffOn htar
  have hreal : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ambient W := hhol.restrictScalars ℝ
  have hnormal (z : ℂ) : protoNrm (chart.axis across) (protoOnAxis axis z) = z := by
    rw [hacross]
    cases axis <;> rfl
  have hdistinct : across.1 ≠ along.1 := by
    intro heq
    have heq' : across = along := Subtype.ext heq
    rw [heq', halong] at hacross
    cases axis <;> simp at hacross
  let others := (Finset.univ.erase along.1).erase across.1
  have hnotIncident {index : Fin B.numComponents} (hi : index ∈ others) :
      b.1 ∉ B.component index := by
    intro hincident
    let inc : {j : Fin B.numComponents // b.1 ∈ B.component j} := ⟨index, hincident⟩
    have hbool : chart.axis inc = axis ∨ chart.axis inc = !axis := by
      cases axis <;> cases chart.axis inc <;> simp
    rcases hbool with hbool | hbool
    · have heq := chart.axis.injective (hbool.trans halong.symm)
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (congrArg Subtype.val heq)
    · have heq := chart.axis.injective (hbool.trans hacross.symm)
      exact (Finset.mem_erase.mp hi).1 (congrArg Subtype.val heq)
  let potential (index : Fin B.numComponents) (z : ℂ) :=
    Real.log (smoothDensity_ambientHeight P index (ambient z))
  let levy (index : Fin B.numComponents) (z : ℂ) :=
    poincareLeviTwoFormValue (potential index) z (1 : ℂ) Complex.I
  let deriv (z : ℂ) : ℂ →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ambient z
  let bg (z : ℂ) := poincareTwoFormValue P.background (ambient z) (deriv z (1 : ℂ))
    (Complex.I • (show ℂ × ℂ from deriv z (1 : ℂ)))
  let regular (z : ℂ) := K.openData.multiple * bg z - ∑ index ∈ others, levy index z
  have hreg : ContinuousOn regular W := by
    have hbg : ContinuousOn bg W :=
      (smoothDensity_smoothTwoForm_pullback hW hreal P.background 1 1).continuousOn
    apply (continuousOn_const.mul hbg).sub
    refine continuousOn_finsetSum others fun index hi ↦ ?_
    apply shellCrossing_leviContinuous hW
    intro z hz
    have hoff : ambient z ∉ B.component index := fun hc ↦
      Set.disjoint_left.mp (chart.absent index (hnotIncident hi)) hc (hsource hz)
    have hs := poincareLogSmoothAt (smoothDensity_height_smooth (P.sectionNorm index) P.c₀ hoff)
      (zero_lt_one.trans_le (P.height_ge_one index _ hoff)).ne'
    exact (hs.comp z ((hreal z hz).contMDiffAt (hW.mem_nhds hz))).contDiffAt.contDiffWithinAt
  let height (z : ℂ) := P.c₀ - Real.log (Complex.normSq z)
  have heqHeight {z : ℂ} (hz : z ∈ W) :
      smoothDensity_ambientHeight P across.1 (ambient z) = height z := by
    rw [show ambient z = chart.chart.symm (protoOnAxis axis z) from rfl,
      shellCrossing_unitHeight b across _ (htar hz), hnormal]
  have hRmem : (R : ℂ) ∈ W := hclosed (by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hR.le])
  have hRoff : ambient (R : ℂ) ∉ B.component across.1 := by
    intro hmem
    have hzero := (chart.component_eq across ⟨ambient (R : ℂ), hsource hRmem⟩).mp hmem
    change protoNrm (chart.axis across) (chart.chart (ambient (R : ℂ))) = 0 at hzero
    rw [hcoord hRmem, hnormal] at hzero
    exact (Complex.ofReal_ne_zero.mpr hR.ne') hzero
  have hheightR : 1 ≤ height (R : ℂ) := by
    rw [← heqHeight hRmem]
    exact P.height_ge_one across.1 _ hRoff
  have hlogNorm (z : ℂ) : Real.log (Complex.normSq z) = 2 * Real.log ‖z‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    norm_num
  have hheight {z : ℂ} (hz : z ∈ disk) :
      1 + (Real.log R - Real.log ‖z‖) ≤ height z := by
    have hlog := Real.log_le_log hz.1 hz.2.le
    dsimp [height] at hheightR ⊢
    rw [hlogNorm] at hheightR ⊢
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hheightR
    linarith
  have hpositive {z : ℂ} (hz : z ∈ disk) : 0 < height z :=
    lt_of_lt_of_le (by linarith [Real.log_le_log hz.1 hz.2.le]) (hheight hz)
  have hdensity {z : ℂ} (hz : z ∈ disk) : crossingComponentDensity K along.1 param z =
      ENNReal.ofReal (regular z * ‖z‖ ^ 2 + (height z ^ 2)⁻¹) := by
    have hsign : -levy across.1 z = (‖z‖ ^ 2)⁻¹ / height z ^ 2 := by
      have hevent : potential across.1 =ᶠ[nhds z] fun w ↦ Real.log (height w) := by
        filter_upwards [hW.mem_nhds (hdisk hz)] with w hw
        exact congrArg Real.log (heqHeight hw)
      simpa only [levy, poincareLeviTwoFormValue, manifoldLeviForm_congr_of_eventuallyEq hevent]
        using shellCrossing_singularLevi (norm_pos_iff.mp hz.1) (hpositive hz)
    have hrot : deriv z Complex.I = Complex.I • (show ℂ × ℂ from deriv z (1 : ℂ)) := by
      have hat := (hhol z (hdisk hz)).contMDiffAt (hW.mem_nhds (hdisk hz))
      have he : deriv z (Complex.I • (1 : ℂ)) = Complex.I • deriv z (1 : ℂ) :=
        smoothDensity_mfderiv_complex
        (hat.mdifferentiableAt (by simp)) (1 : ℂ)
      rw [show Complex.I • (1 : ℂ) = Complex.I by simp [smul_eq_mul]] at he
      exact he
    have hsplit := Finset.sum_erase_add ((Finset.univ.erase along.1) : Finset _) (levy · z)
      (a := across.1) (by simp [hdistinct])
    rw [(shellCrossing_axisFormula K along.1 param ambient
      ((hhol.mono hdisk).of_le (by simp)) hparam (⟨z, hz⟩ : disk)).1]
    change ENNReal.ofReal ((K.openData.multiple * poincareTwoFormValue P.background (ambient z)
      (deriv z (1 : ℂ)) (deriv z Complex.I) - ∑ index ∈ Finset.univ.erase along.1, levy index z) *
      ‖z‖ ^ 2) = _
    rw [hrot, ← hsplit]
    congr 1
    change (K.openData.multiple * bg z - (_ + levy across.1 z)) * ‖z‖ ^ 2 = _
    rw [show levy across.1 z = -((‖z‖ ^ 2)⁻¹ / height z ^ 2) by linarith]
    dsimp [regular, others]
    field_simp [hz.1.ne', (hpositive hz).ne']
    <;> ring
  have hcontHeight : ContinuousOn height disk := continuousOn_const.sub
    (Complex.continuous_normSq.continuousOn.log (fun z hz ↦ by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_ne_zero _ hz.1.ne'))
  let formula (z : ℂ) := ENNReal.ofReal (regular z * ‖z‖ ^ 2 + (height z ^ 2)⁻¹)
  have hformula : ContinuousOn formula disk := ENNReal.continuous_ofReal.comp_continuousOn
    (((hreg.mono hdisk).mul (continuous_norm.continuousOn.pow 2)).add
      ((hcontHeight.pow 2).inv₀ fun _ hz ↦ pow_ne_zero 2 (hpositive hz).ne'))
  have heq : crossingComponentDensity K along.1 param = (disk : Set ℂ).piecewise formula 0 := by
    ext z
    by_cases hz : z ∈ disk
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
      exact hdensity hz
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]
      simp [crossingComponentDensity, show z ∉ crossingPuncturedDisk R from hz]
  refine ⟨heq ▸ hformula.measurable_piecewise continuousOn_const disk.isOpen.measurableSet,
    hformula.congr (fun _ hz ↦ hdensity hz), ?_⟩
  obtain ⟨bound, hbound, hmax⟩ :=
    tubeCompactBound_09129439dc (isCompact_closedBall (0 : ℂ) R) (hreg.mono hclosed)
  refine ⟨bound * R ^ 2 + 1, by positivity, fun z hz ↦ ?_⟩
  let depth := Real.log R - Real.log ‖z‖
  have hdepth : 0 ≤ depth := sub_nonneg.mpr (Real.log_le_log hz.1 hz.2.le)
  have hht : (height z ^ 2)⁻¹ ≤ ((1 + depth) ^ 2)⁻¹ := by
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hheight hz) 2)
  have hrad : ‖z‖ ^ 2 ≤ R ^ 2 * ((1 + depth) ^ 2)⁻¹ := by
    have hexp := Real.add_one_le_exp depth
    rw [show Real.exp depth = R / ‖z‖ by
      simp [depth, Real.exp_sub, Real.exp_log hR, Real.exp_log hz.1]] at hexp
    have hradius : ‖z‖ ≤ R / (1 + depth) := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa [mul_comm, add_comm] using (le_div_iff₀ hz.1).mp hexp
    simpa only [div_eq_mul_inv, mul_pow, inv_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hradius 2
  rw [hdensity hz]
  apply ENNReal.ofReal_le_ofReal
  have hregBound := mul_le_mul_of_nonneg_right (hmax z (by simpa using hz.2.le)) (sq_nonneg ‖z‖)
  have hradBound := mul_le_mul_of_nonneg_left hrad hbound
  nlinarith

def shellCrossing_rotate (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] : V →ₗ[ℝ] V where
  toFun vec := Complex.I • vec
  map_add' := smul_add Complex.I
  map_smul' coefficient vec := by
    simp only [RingHom.id_apply]
    exact smul_comm Complex.I coefficient vec

noncomputable def shellCrossing_leviBilin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (potential : V → ℝ) (point : V) : LinearMap.BilinForm ℝ V :=
  let hess := (fderiv ℝ (fderiv ℝ potential) point).toBilinForm
  (4 : ℝ)⁻¹ • (hess + hess.comp (shellCrossing_rotate V) (shellCrossing_rotate V))

lemma shellCrossing_leviBilin_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (potential : V → ℝ) (point left right : V) :
    shellCrossing_leviBilin potential point left right =
      poincareLeviTwoFormValue potential point left (Complex.I • right) := by
  change _ = (manifoldLeviForm V potential point left (Complex.I • right)).im
  rw [manifoldLeviForm_eq_leviForm, map_smul]
  simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, TauCeti.re_leviForm_apply]
  change (4 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ potential) point left right +
    fderiv ℝ (fderiv ℝ potential) point (Complex.I • left) (Complex.I • right)) = _
  ring

open scoped ContDiff in
lemma shellCrossing_leviBilin_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {potential : V → ℝ} {W : Set V} (hW : IsOpen W) (hpot : ContDiffOn ℝ ∞ potential W)
    (left right : V) : ContDiffOn ℝ ∞ (fun z ↦ shellCrossing_leviBilin potential z left right) W := by
  have hf := (hpot.fderiv_of_isOpen (m := ∞) hW (by simp)).fderiv_of_isOpen
    (m := ∞) hW (by simp)
  change ContDiffOn ℝ ∞ (fun z ↦ (4 : ℝ)⁻¹ *
    (fderiv ℝ (fderiv ℝ potential) z left right +
      fderiv ℝ (fderiv ℝ potential) z (Complex.I • left) (Complex.I • right))) W
  exact contDiffOn_const.mul (((hf.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
    ((hf.clm_apply contDiffOn_const).clm_apply contDiffOn_const))

noncomputable def shellCrossing_coordPotential (b : B.crossings) (index : Fin B.numComponents) :
    (ℂ × ℂ) → ℝ :=
  letI := N.ambientCharts
  fun z ↦ Real.log (smoothDensity_ambientHeight P index ((N.crossingChart b).chart.symm z))

noncomputable def shellCrossing_regularForm (K : C.PoincareKahler P) (b : B.crossings)
    (indices : Finset (Fin B.numComponents)) (point : ℂ × ℂ) : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  letI := N.ambientCharts
  letI := N.ambientReal
  let ambient := (N.crossingChart b).chart.symm
  let deriv : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ambient point
  K.openData.multiple •
    (smoothDensity_formBilin P.background (ambient point)).comp deriv.toLinearMap deriv.toLinearMap -
    ∑ index ∈ indices, shellCrossing_leviBilin (shellCrossing_coordPotential (P := P) b index) point

open scoped ContDiff in
lemma shellCrossing_coordPotential_smooth (b : B.crossings) (index : Fin B.numComponents)
    {point : ℂ × ℂ} (htar : letI := N.ambientCharts; point ∈ (N.crossingChart b).chart.target)
    (hoff : letI := N.ambientCharts; (N.crossingChart b).chart.symm point ∉ B.component index) :
    ContDiffAt ℝ ∞ (shellCrossing_coordPotential (P := P) b index) point := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let chart := N.crossingChart b
  have hInv : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ chart.chart.symm point :=
    ((chart.holo_inv.contMDiffOn chart.chart.open_target) point htar).contMDiffAt
    (chart.chart.open_target.mem_nhds htar)
  have hlog := poincareLogSmoothAt (smoothDensity_height_smooth (P.sectionNorm index) P.c₀ hoff)
    (zero_lt_one.trans_le (P.height_ge_one index _ hoff)).ne'
  exact (hlog.comp _ (hInv.restrictScalars ℝ)).contDiffAt

open scoped ContDiff in
lemma shellCrossing_regularForm_smooth (K : C.PoincareKahler P) (b : B.crossings)
    (indices : Finset (Fin B.numComponents))
    (habsent : ∀ index ∈ indices, b.1 ∉ B.component index) (left right : ℂ × ℂ) :
    letI := N.ambientCharts
    ContDiffOn ℝ ∞ (fun z ↦ shellCrossing_regularForm K b indices z left right)
      (N.crossingChart b).chart.target := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let chart := N.crossingChart b
  let ambient := chart.chart.symm
  let deriv (z : ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ambient z
  have hambient : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ambient chart.chart.target :=
    (chart.holo_inv.contMDiffOn chart.chart.open_target).restrictScalars ℝ
  have hreg (index : Fin B.numComponents) (hi : index ∈ indices) :
      ContDiffOn ℝ ∞ (shellCrossing_coordPotential (P := P) b index) chart.chart.target := by
    intro z hz
    refine (shellCrossing_coordPotential_smooth b index hz ?_).contDiffWithinAt
    exact fun hoff ↦ Set.disjoint_left.mp (chart.absent index (habsent index hi))
      hoff (chart.chart.map_target hz)
  have hsum : ContDiffOn ℝ ∞
      (fun z ↦ ∑ index ∈ indices,
        shellCrossing_leviBilin (shellCrossing_coordPotential (P := P) b index) z left right)
      chart.chart.target :=
    ContDiffOn.sum fun index hi ↦ shellCrossing_leviBilin_smooth
      chart.chart.open_target (hreg index hi) left right
  have hbg := smoothDensity_smoothTwoForm_pullback chart.chart.open_target hambient
    P.background left right
  apply ((contDiffOn_const (c := K.openData.multiple) |>.mul hbg).sub hsum).congr
  intro z _
  simp only [shellCrossing_regularForm, LinearMap.sub_apply, LinearMap.BilinForm.sum_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.comp_apply, smul_eq_mul, smoothDensity_formBilin,
    LinearMap.mk₂_apply]
  rfl

def shellCrossing_normalLinear (axis : Bool) : (ℂ × ℂ) →L[ℂ] ℂ :=
  if axis then
    { toFun := Prod.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_snd }
  else
    { toFun := Prod.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_fst }

lemma shellCrossing_normalLinear_apply (axis : Bool) (point : ℂ × ℂ) :
    shellCrossing_normalLinear axis point = protoNrm axis point := by
  cases axis <;> rfl

noncomputable def shellCrossing_singularWeight (constant : ℝ) (z : ℂ) : ℝ :=
  (‖z‖ ^ 2)⁻¹ / (constant - Real.log (Complex.normSq z)) ^ 2

open scoped ContDiff in
lemma shellCrossing_unit_bilin (b : B.crossings)
    (incident : {j : Fin B.numComponents // b.1 ∈ B.component j}) (point left right : ℂ × ℂ)
    (htar : letI := N.ambientCharts; point ∈ (N.crossingChart b).chart.target)
    (hnormal : letI := N.ambientCharts; protoNrm ((N.crossingChart b).axis incident) point ≠ 0) :
    letI := N.ambientCharts
    let normal := protoNrm ((N.crossingChart b).axis incident);
    -shellCrossing_leviBilin (shellCrossing_coordPotential (P := P) b incident.1) point left right =
      shellCrossing_singularWeight P.c₀ (normal point) *
        smoothDensity_complexDot (normal left) (normal right) := by
  letI := N.ambientCharts
  let chart := N.crossingChart b
  let normal := shellCrossing_normalLinear (chart.axis incident)
  let height (z : ℂ) := P.c₀ - Real.log (Complex.normSq z)
  let ψ := Real.log ∘ height
  have hn (vec : ℂ × ℂ) : normal vec = protoNrm (chart.axis incident) vec :=
    shellCrossing_normalLinear_apply _ vec
  have hOff : chart.chart.symm point ∉ B.component incident.1 := by
    intro hmem
    apply hnormal
    have hzero := (chart.component_eq incident ⟨_, chart.chart.map_target htar⟩).mp hmem
    change protoNrm (chart.axis incident) (chart.chart (chart.chart.symm point)) = 0 at hzero
    simpa only [chart.chart.right_inv htar] using hzero
  have hpositive : 0 < height (normal point) := by
    change 0 < P.c₀ - Real.log (Complex.normSq (normal point))
    rw [hn, ← shellCrossing_unitHeight b incident point htar]
    exact zero_lt_one.trans_le (P.height_ge_one incident.1 _ hOff)
  have hnz : normal point ≠ 0 := hn point ▸ hnormal
  have hheight : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ height (normal point) :=
    contMDiffAt_const.sub (poincareLogNormSmoothAt contMDiffAt_id hnz)
  have hψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 ψ (normal point) :=
    (poincareLogSmoothAt hheight hpositive.ne').of_le (by simp)
  have hEq : shellCrossing_coordPotential (P := P) b incident.1 =ᶠ[nhds point] ψ ∘ normal := by
    filter_upwards [chart.chart.open_target.mem_nhds htar] with z hz
    change Real.log (smoothDensity_ambientHeight P incident.1 (chart.chart.symm z)) = _
    rw [shellCrossing_unitHeight b incident z hz]
    simp only [Function.comp_apply, ψ, height, hn] <;> rfl
  have hN : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) 2 normal point :=
    normal.contDiff.contMDiff.contMDiffAt
  have hder (vec : ℂ × ℂ) :
      (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) normal point vec) = normal vec := by
    let normalReal := normal.restrictScalars ℝ
    change (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) normalReal point vec) = normalReal vec
    rw [mfderiv_eq_fderiv, normalReal.hasFDerivAt.fderiv]
    rfl
  have heval := smoothDensity_levi_pullback hN hψ left (Complex.I • right)
  rw [hder, hder, map_smul] at heval
  change -shellCrossing_leviBilin _ point left right =
    shellCrossing_singularWeight P.c₀ (protoNrm _ point) *
      smoothDensity_complexDot (protoNrm _ left) (protoNrm _ right)
  rw [shellCrossing_leviBilin_apply]
  have hpull : poincareLeviTwoFormValue (shellCrossing_coordPotential (P := P) b incident.1)
      point left (Complex.I • right) = poincareLeviTwoFormValue (ψ ∘ normal)
        point left (Complex.I • right) := by
    simp only [poincareLeviTwoFormValue, manifoldLeviForm_congr_of_eventuallyEq hEq]
  rw [hpull, heval, ← hn point, ← hn left, ← hn right]
  exact shellCrossing_singularEval hnz hpositive (normal left) (normal right)

lemma shellCrossing_form_bound (form : LinearMap.BilinForm ℝ (ℂ × ℂ)) {bound : ℝ}
    (hbound : 0 ≤ bound) (hframe : ∀ row col : Fin 4,
      |form (smoothDensity_productFrame row) (smoothDensity_productFrame col)| ≤ bound)
    (left right : ℂ × ℂ) : |form left right| ≤ 16 * bound * ‖left‖ * ‖right‖ := by
  let frame := smoothDensity_productFrame
  let coeff := smoothDensity_productCoeff
  have heq : form left right = ∑ row : Fin 4, ∑ col : Fin 4,
      coeff left row * coeff right col * form (frame row) (frame col) := by
    conv_lhs =>
      rw [← smoothDensity_product_decompose left, ← smoothDensity_product_decompose right]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [Finset.sum_comm]
  rw [heq]
  calc
    _ ≤ ∑ row : Fin 4, ∑ col : Fin 4,
        |coeff left row * coeff right col * form (frame row) (frame col)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _row : Fin 4, ∑ _col : Fin 4, ‖left‖ * ‖right‖ * bound := by
      refine Finset.sum_le_sum fun row _ ↦ Finset.sum_le_sum fun col _ ↦ ?_
      simp only [abs_mul]
      exact mul_le_mul
        (mul_le_mul (smoothDensity_productCoeff_le left row) (smoothDensity_productCoeff_le right col)
          (abs_nonneg _) (norm_nonneg _)) (hframe row col) (abs_nonneg _) (by positivity)
    _ = _ := by simp [Finset.sum_const]; ring

open scoped ContDiff in
lemma shellCrossing_regularForm_bounds (K : C.PoincareKahler P) (b : B.crossings)
    (indices : Finset (Fin B.numComponents))
    (habsent : ∀ index ∈ indices, b.1 ∉ B.component index) {R : ℝ}
    (hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius) :
    let disk := Metric.closedBall (0 : ℂ × ℂ) R
    let form := shellCrossing_regularForm K b indices
    ∃ bound : ℝ, 0 ≤ bound ∧
      (∀ z ∈ disk, ∀ left right, |form z left right| ≤ bound * ‖left‖ * ‖right‖) ∧
      (∀ z ∈ disk, ∀ z' ∈ disk, ∀ left right,
        |form z left right - form z' left right| ≤ bound * dist z z' * ‖left‖ * ‖right‖) := by
  letI := N.ambientCharts
  let disk := Metric.closedBall (0 : ℂ × ℂ) R
  let form := shellCrossing_regularForm K b indices
  let chart := N.crossingChart b
  let coeff (pair : Fin 4 × Fin 4) (z : ℂ × ℂ) :=
    form z (smoothDensity_productFrame pair.1) (smoothDensity_productFrame pair.2)
  have hsub : disk ⊆ chart.chart.target := by
    intro z hz
    change z ∈ Metric.closedBall (0 : ℂ × ℂ) R at hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
    rw [chart.target_eq]
    exact ⟨by simpa using hz.1.trans_lt hR.1, by simpa using hz.2.trans_lt hR.2⟩
  have hcompact : IsCompact disk := isCompact_closedBall _ _
  have hconvex : Convex ℝ disk := convex_closedBall _ _
  have hsmooth (pair : Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (coeff pair) disk :=
    (shellCrossing_regularForm_smooth K b indices habsent _ _).mono hsub
  have hlip (pair : Fin 4 × Fin 4) : ∃ bound : NNReal, LipschitzOnWith bound (coeff pair) disk :=
    (hsmooth pair).exists_lipschitzOnWith (by simp) hconvex hcompact
  have hsup (pair : Fin 4 × Fin 4) : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ z ∈ disk, |coeff pair z| ≤ bound :=
    tubeCompactBound_09129439dc hcompact (hsmooth pair).continuousOn.abs
  choose lip hlip using hlip
  choose sup hsup hsup' using hsup
  let total : ℝ := ∑ pair : Fin 4 × Fin 4, ((lip pair : ℝ) + sup pair)
  have hpair (pair : Fin 4 × Fin 4) : (lip pair : ℝ) + sup pair ≤ total :=
    Finset.single_le_sum (fun other _ ↦ add_nonneg (NNReal.zero_le_coe) (hsup other)) (Finset.mem_univ pair)
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun pair _ ↦ add_nonneg (NNReal.zero_le_coe) (hsup pair))
  refine ⟨16 * total, by positivity, ?_, ?_⟩
  · intro z hz left right
    exact shellCrossing_form_bound (form z) htotal (fun row col ↦
      (hsup' (row, col) z hz).trans (le_add_of_nonneg_left NNReal.zero_le_coe |>.trans (hpair _))) left right
  · intro z hz z' hz' left right
    have hcoef (row col : Fin 4) :
        |(form z - form z') (smoothDensity_productFrame row) (smoothDensity_productFrame col)| ≤
          total * dist z z' := by
      change |coeff (row, col) z - coeff (row, col) z'| ≤ _
      rw [← Real.dist_eq]
      exact ((lipschitzOnWith_iff_dist_le_mul.mp (hlip (row, col))) z hz z' hz').trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hsup (row, col))).trans (hpair _)) dist_nonneg)
    have h := shellCrossing_form_bound (form z - form z') (mul_nonneg htotal dist_nonneg)
      hcoef left right
    simpa only [LinearMap.sub_apply, mul_assoc] using h

lemma shellCrossing_distinct {b : B.crossings} {R : ℝ}
    (axes : CrossingAxisParametrizations N b R) : axes.i.1 ≠ axes.j.1 := by
  letI := N.ambientCharts
  intro heq
  have heq' : axes.i = axes.j := Subtype.ext heq
  have h := axes.axis_i
  rw [heq', axes.axis_j] at h
  contradiction

def shellCrossing_otherIndices {b : B.crossings} {R : ℝ}
    (axes : CrossingAxisParametrizations N b R) : Finset (Fin B.numComponents) :=
  (Finset.univ.erase axes.i.1).erase axes.j.1

lemma shellCrossing_otherIndices_absent {b : B.crossings} {R : ℝ}
    (axes : CrossingAxisParametrizations N b R) (index : Fin B.numComponents)
    (hi : index ∈ shellCrossing_otherIndices axes) : b.1 ∉ B.component index := by
  letI := N.ambientCharts
  intro hinc
  let inc : {j : Fin B.numComponents // b.1 ∈ B.component j} := ⟨index, hinc⟩
  have he : (N.crossingChart b).axis inc = false ∨ (N.crossingChart b).axis inc = true :=
    (Bool.eq_false_or_eq_true _).symm
  rcases he with he | he
  · have hc := (N.crossingChart b).axis.injective (he.trans axes.axis_i.symm)
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (congrArg Subtype.val hc)
  · have hc := (N.crossingChart b).axis.injective (he.trans axes.axis_j.symm)
    exact (Finset.mem_erase.mp hi).1 (congrArg Subtype.val hc)

open scoped ContDiff in
set_option maxHeartbeats 1000000 in
lemma shellCrossing_metric_eval (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (axes : CrossingAxisParametrizations N b R) (point : M)
    (hpoint : letI := N.ambientCharts; C.inclusion point ∈ (N.crossingChart b).chart.source)
    (left right : E) :
    let z := crossingCoordinate N b point
    let d : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) point
    K.openData.pair.metric.inner point left right =
      shellCrossing_regularForm K b (shellCrossing_otherIndices axes) z (d left) (d right) +
        shellCrossing_singularWeight P.c₀ z.1 * smoothDensity_complexDot (d left).1 (d right).1 +
        shellCrossing_singularWeight P.c₀ z.2 * smoothDensity_complexDot (d left).2 (d right).2 := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let chart := N.crossingChart b
  let q := crossingCoordinate N b
  let z := q point
  let d : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) q point
  let di : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion point
  let da : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) chart.chart.symm z
  have htar : z ∈ chart.chart.target := chart.chart.map_source hpoint
  have hleftInv : chart.chart.symm z = C.inclusion point := chart.chart.left_inv hpoint
  have hlocal : C.inclusion =ᶠ[nhds point] chart.chart.symm ∘ q := by
    filter_upwards [(chart.chart.open_source.preimage C.interior_embedding.continuous).mem_nhds hpoint]
      with y hy
    exact (chart.chart.left_inv hy).symm
  have hq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) ∞ q point :=
    (((chart.holo.contMDiffOn chart.chart.open_source) _ hpoint).contMDiffAt
      (chart.chart.open_source.mem_nhds hpoint)).comp point (poincareInclusionHolomorphic N).contMDiff.contMDiffAt
  have hqReal : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) ∞ q point := hq.restrictScalars ℝ
  have ha : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ chart.chart.symm z :=
    ((chart.holo_inv.contMDiffOn chart.chart.open_target) _ htar).contMDiffAt
      (chart.chart.open_target.mem_nhds htar)
  have hda (vec : E) : di vec = da (d vec) := by
    calc
      _ = (show ℂ × ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (chart.chart.symm ∘ q) point vec) := by
        exact DFunLike.congr_fun (hlocal.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ × ℂ))) vec
      _ = _ := mfderiv_comp_apply point ((ha.restrictScalars ℝ).mdifferentiableAt (by simp))
        (hqReal.mdifferentiableAt (by simp)) vec
  have hdi (vec : E) : di (Complex.I • vec) = Complex.I • di vec :=
    smoothDensity_mfderiv_complex (poincareInclusionHolomorphic N point) vec
  have hd (vec : E) : d (Complex.I • vec) = Complex.I • d vec :=
    smoothDensity_mfderiv_complex (hq.mdifferentiableAt (by simp)) vec
  let penalty (index : Fin B.numComponents) :=
    shellCrossing_leviBilin (shellCrossing_coordPotential (P := P) b index) z (d left) (d right)
  have hlevi (index : Fin B.numComponents) :
      poincareLeviTwoFormValue (fun y : M ↦ Real.log (P.T index y)) point left (Complex.I • right) =
        penalty index := by
    let potential := shellCrossing_coordPotential (P := P) b index
    have hEq : (fun y : M ↦ Real.log (P.T index y)) =ᶠ[nhds point] potential ∘ q :=
      hlocal.mono fun y hy ↦ congrArg (Real.log ∘ smoothDensity_ambientHeight P index) hy
    have hp : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 potential z :=
      ((shellCrossing_coordPotential_smooth b index htar
        (hleftInv.symm ▸ poincareInclusionOff point index)).contMDiffAt).of_le (by simp)
    have hpull := smoothDensity_levi_pullback (hq.of_le (by simp)) hp left (Complex.I • right)
    change _ = shellCrossing_leviBilin potential z (d left) (d right)
    rw [shellCrossing_leviBilin_apply, ← hd right]
    calc
      _ = poincareLeviTwoFormValue (potential ∘ q) point left (Complex.I • right) := by
        simp only [poincareLeviTwoFormValue, manifoldLeviForm_congr_of_eventuallyEq hEq]
      _ = _ := hpull
  have hmem_i : axes.i.1 ∈ (Finset.univ : Finset (Fin B.numComponents)) := Finset.mem_univ _
  have hmem_j : axes.j.1 ∈ (Finset.univ.erase axes.i.1 : Finset (Fin B.numComponents)) :=
    Finset.mem_erase.mpr ⟨(shellCrossing_distinct axes).symm, Finset.mem_univ _⟩
  have hsum_i := Finset.sum_erase_add Finset.univ penalty hmem_i
  have hsum_j := Finset.sum_erase_add (Finset.univ.erase axes.i.1) penalty hmem_j
  have hnonzero (incident : {j : Fin B.numComponents // b.1 ∈ B.component j}) :
      protoNrm (chart.axis incident) z ≠ 0 := by
    intro hzero
    apply poincareInclusionOff point incident.1
    exact (chart.component_eq incident ⟨_, hpoint⟩).mpr hzero
  have hsing_i := shellCrossing_unit_bilin (P := P) b axes.i z (d left) (d right) htar (hnonzero axes.i)
  have hsing_j := shellCrossing_unit_bilin (P := P) b axes.j z (d left) (d right) htar (hnonzero axes.j)
  change -penalty axes.i.1 = _ at hsing_i
  change -penalty axes.j.1 = _ at hsing_j
  simp only [show (N.crossingChart b).axis axes.i = false from axes.axis_i, protoNrm, Bool.false_eq_true,
    if_false] at hsing_i
  simp only [show (N.crossingChart b).axis axes.j = true from axes.axis_j, protoNrm, if_true] at hsing_j
  change K.openData.pair.metric.inner point left right = _
  rw [K.openData.pair.metric_eq, K.openData.formula]
  change K.openData.multiple * poincareTwoFormValue P.background (C.inclusion point)
    (di left) (di (Complex.I • right)) - _ = _
  simp_rw [hlevi]
  rw [← hsum_i, ← hsum_j, hdi, hda left, hda right, ← hleftInv]
  simp only [shellCrossing_regularForm, LinearMap.sub_apply, LinearMap.BilinForm.sum_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.comp_apply, smul_eq_mul, smoothDensity_formBilin,
    LinearMap.mk₂_apply]
  let regular := K.openData.multiple * poincareTwoFormValue P.background (chart.chart.symm z)
    (da (d left)) (Complex.I • da (d right))
  let rest := ∑ index ∈ shellCrossing_otherIndices axes, penalty index
  change regular - (rest + penalty axes.j.1 + penalty axes.i.1) = regular - rest +
    shellCrossing_singularWeight P.c₀ z.1 * smoothDensity_complexDot (d left).1 (d right).1 +
    shellCrossing_singularWeight P.c₀ z.2 * smoothDensity_complexDot (d left).2 (d right).2
  rw [← hsing_i, ← hsing_j]
  ring

def shellCrossing_axisLinear (axis : Bool) : ℂ →L[ℂ] (ℂ × ℂ) :=
  if axis then
    { toFun := fun z ↦ (z, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (zero_add _).symm
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm
      cont := continuous_id.prodMk continuous_const }
  else
    { toFun := fun z ↦ (0, z)
      map_add' := fun _ _ ↦ Prod.ext (zero_add _).symm rfl
      map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm rfl
      cont := continuous_const.prodMk continuous_id }

lemma shellCrossing_axisLinear_apply (axis : Bool) (z : ℂ) :
    shellCrossing_axisLinear axis z = protoOnAxis axis z := by
  cases axis <;> rfl

lemma shellCrossing_axis_norm (axis : Bool) (z : ℂ) : ‖protoOnAxis axis z‖ = ‖z‖ := by
  cases axis <;> simp [protoOnAxis, Prod.norm_def, norm_nonneg]

lemma shellCrossing_i_sq {V : Type*} [AddCommGroup V] [Module ℂ V] (vec : V) :
    Complex.I • (Complex.I • vec) = -vec := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

lemma shellCrossing_complexInvariant_skew {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (form : LinearMap.BilinForm ℝ V)
    (hI : ∀ left right, form (Complex.I • left) (Complex.I • right) = form left right)
    (left right : V) : form (Complex.I • left) right = -form left (Complex.I • right) := by
  have h := hI left (Complex.I • right)
  rw [shellCrossing_i_sq, map_neg] at h
  linarith

lemma shellCrossing_lineDiag (form : LinearMap.BilinForm ℝ (ℂ × ℂ))
    (hI : ∀ left right, form (Complex.I • left) (Complex.I • right) = form left right)
    (axis : Bool) (z : ℂ) :
    form (protoOnAxis axis z) (protoOnAxis axis z) =
      ‖z‖ ^ 2 * form (protoOnAxis axis 1) (protoOnAxis axis 1) := by
  let basisVec := protoOnAxis axis (1 : ℂ)
  have hz : protoOnAxis axis z = z.re • basisVec + z.im • (Complex.I • basisVec) := by
    cases axis <;> apply Prod.ext <;> apply Complex.ext <;>
      simp [basisVec, protoOnAxis, Prod.smul_mk, smul_eq_mul, Complex.real_smul] <;> ring
  have hcross := shellCrossing_complexInvariant_skew form hI basisVec basisVec
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hI, hcross, RingHom.id_apply]
  ring

open scoped ContDiff in
lemma shellCrossing_regularForm_invariant (K : C.PoincareKahler P) (b : B.crossings)
    (indices : Finset (Fin B.numComponents)) (z left right : ℂ × ℂ)
    (htar : letI := N.ambientCharts; z ∈ (N.crossingChart b).chart.target) :
    shellCrossing_regularForm K b indices z (Complex.I • left) (Complex.I • right) =
      shellCrossing_regularForm K b indices z left right := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let chart := N.crossingChart b
  let a := chart.chart.symm
  let da : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) a z
  have ha : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) a z :=
    chart.holo_inv.mdifferentiableAt (chart.chart.open_target.mem_nhds htar)
  have hd (vec : ℂ × ℂ) : da (Complex.I • vec) = Complex.I • da vec :=
    smoothDensity_mfderiv_complex ha vec
  have hbg := P.background_kahler.compatible.invariant (a z) (da left) (Complex.I • da right)
  simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hbg
  have hlevi (potential : (ℂ × ℂ) → ℝ) : shellCrossing_leviBilin potential z
        (Complex.I • left) (Complex.I • right) = shellCrossing_leviBilin potential z left right := by
    let hess := fderiv ℝ (fderiv ℝ potential) z
    change (4 : ℝ)⁻¹ * (hess (Complex.I • left) (Complex.I • right) +
        hess (Complex.I • (Complex.I • left)) (Complex.I • (Complex.I • right))) =
      (4 : ℝ)⁻¹ * (hess left right + hess (Complex.I • left) (Complex.I • right))
    simp only [shellCrossing_i_sq, map_neg, ContinuousLinearMap.neg_apply, neg_neg, add_comm]
  simp only [shellCrossing_regularForm, LinearMap.sub_apply, LinearMap.BilinForm.sum_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.comp_apply, smul_eq_mul, smoothDensity_formBilin,
    LinearMap.mk₂_apply, hlevi]
  change K.openData.multiple * (P.background.eval₂ (a z) (da (Complex.I • left))
    (Complex.I • da (Complex.I • right))) - _ =
      K.openData.multiple * (P.background.eval₂ (a z) (da left) (Complex.I • da right)) - _
  rw [hd, hd, hbg]

open scoped ContDiff in
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma shellCrossing_axis_diagonal (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (axis : Bool) (along across : {index : Fin B.numComponents // b.1 ∈ B.component index})
    (halong : letI := N.ambientCharts; (N.crossingChart b).axis along = axis)
    (hacross : letI := N.ambientCharts; (N.crossingChart b).axis across = !axis)
    (hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius)
    (param : crossingPuncturedDisk R → B.smoothComponent along.1)
    (hparam : letI := N.ambientCharts; ∀ z : crossingPuncturedDisk R,
      B.smoothComponentInclusion along.1 (param z) = (N.crossingChart b).chart.symm
        (protoOnAxis axis z.1)) (z : crossingPuncturedDisk R) :
    let v := protoOnAxis axis z.1
    let indices := (Finset.univ.erase along.1).erase across.1
    (crossingComponentDensity K along.1 param z.1).toReal =
      shellCrossing_regularForm K b indices v v v + shellCrossing_singularWeight P.c₀ z.1 * ‖z.1‖ ^ 2 := by
  classical
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI := N.componentCharts along.1
  letI := N.componentReal along.1
  letI := N.componentComplex along.1
  let chart := N.crossingChart b
  let a := chart.chart.symm
  let axisCL := shellCrossing_axisLinear axis
  let ambient := a ∘ axisCL
  let indices : Finset (Fin B.numComponents) := (Finset.univ.erase along.1).erase across.1
  have haxis (w : ℂ) : axisCL w = protoOnAxis axis w := shellCrossing_axisLinear_apply axis w
  have htar : Set.MapsTo axisCL (crossingPuncturedDisk R : Set ℂ) chart.chart.target := by
    intro w hw
    rw [haxis, chart.target_eq]
    have hfirst : ‖w‖ < chart.firstRadius := hw.2.trans hR.1
    have hsecond : ‖w‖ < chart.secondRadius := hw.2.trans hR.2
    cases axis
    · simpa [protoOnAxis, Metric.mem_ball] using And.intro chart.firstRadius_pos hsecond
    · simpa [protoOnAxis, Metric.mem_ball] using And.intro hfirst chart.secondRadius_pos
  have hAxis : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 axisCL := axisCL.contDiff.contMDiff
  have ha : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) 2 a chart.chart.target :=
    chart.holo_inv.contMDiffOn chart.chart.open_target
  have hambient : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 ambient (crossingPuncturedDisk R) :=
    ha.comp hAxis.contMDiffOn htar
  have hparam' (w : crossingPuncturedDisk R) : B.smoothComponentInclusion along.1 (param w) = ambient w.1 :=
    (hparam w).trans (congrArg a (haxis w.1).symm)
  have hp : axisCL z.1 ∈ chart.chart.target := htar z.2
  have hInv := (ha _ hp).contMDiffAt (chart.chart.open_target.mem_nhds hp)
  let p := axisCL z.1
  let left : ℂ × ℂ := axisCL 1
  let da : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) a p
  let d : ℂ →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ambient z.1
  have hder (vec : ℂ) : (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) axisCL z.1 vec) = axisCL vec := by
    let axisReal := axisCL.restrictScalars ℝ
    change (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) axisReal z.1 vec) = axisReal vec
    rw [mfderiv_eq_fderiv, axisReal.hasFDerivAt.fderiv]
    rfl
  have hchain (vec : ℂ) : d vec = da (axisCL vec) := by
    calc
      _ = da (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) axisCL z.1 vec) :=
        mfderiv_comp_apply z.1 ((hInv.restrictScalars ℝ).mdifferentiableAt (by norm_num))
          (hAxis.restrictScalars ℝ |>.mdifferentiableAt (by norm_num)) vec
      _ = _ := congrArg da (hder vec)
  have hI : axisCL Complex.I = Complex.I • left := by
    simpa only [smul_eq_mul, mul_one] using axisCL.map_smul Complex.I (1 : ℂ)
  have hda : da (Complex.I • left) = Complex.I • da left :=
    smoothDensity_mfderiv_complex (hInv.mdifferentiableAt (by norm_num)) left
  let eval (index : Fin B.numComponents) :=
    shellCrossing_leviBilin (shellCrossing_coordPotential (P := P) b index) p left left
  have hterm (index : Fin B.numComponents) (hne : index ≠ along.1) :
      poincareLeviTwoFormValue (fun w ↦ Real.log (smoothDensity_ambientHeight P index (ambient w)))
        z.1 1 Complex.I = eval index := by
    let potential := shellCrossing_coordPotential (P := P) b index
    have hoff : a p ∉ B.component index := by
      change ambient z.1 ∉ B.component index
      rw [← hparam' z]
      exact poincareCurveOff along.1 (param z) hne
    have hpot : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 potential p :=
      ((shellCrossing_coordPotential_smooth b index hp hoff).contMDiffAt).of_le (by simp)
    have h := smoothDensity_levi_pullback (hAxis z.1) hpot (1 : ℂ) Complex.I
    change poincareLeviTwoFormValue (potential ∘ axisCL) z.1 1 Complex.I = _
    rw [h, hder, hder, hI]
    exact (shellCrossing_leviBilin_apply potential p left left).symm
  have hsum : (∑ index ∈ Finset.univ.erase along.1,
      poincareLeviTwoFormValue (fun w ↦ Real.log (smoothDensity_ambientHeight P index (ambient w))) z.1 1 Complex.I) =
      ∑ index ∈ Finset.univ.erase along.1, eval index :=
    Finset.sum_congr rfl (fun index hi ↦ hterm index (Finset.mem_erase.mp hi).1)
  have hdistinct : across.1 ≠ along.1 := by
    intro heq
    have heq' : across = along := Subtype.ext heq
    rw [heq', halong] at hacross
    cases axis <;> simp at hacross
  have hsplit := Finset.sum_erase_add (Finset.univ.erase along.1) eval (a := across.1)
    (Finset.mem_erase.mpr ⟨hdistinct, Finset.mem_univ _⟩)
  have hn : ∀ w : ℂ, protoNrm (chart.axis across) (axisCL w) = w := by
    intro w
    rw [haxis, hacross]
    cases axis <;> rfl
  have hz : z.1 ≠ 0 := (norm_pos_iff.mp z.2.1)
  have hsing := shellCrossing_unit_bilin (P := P) b across p left left hp (by
    change protoNrm (chart.axis across) (axisCL z.1) ≠ 0
    rw [hn]
    exact hz)
  change -eval across.1 = shellCrossing_singularWeight P.c₀ (protoNrm (chart.axis across) p) *
    smoothDensity_complexDot (protoNrm (chart.axis across) left) (protoNrm (chart.axis across) left) at hsing
  simp only [p, left, hn, smoothDensity_complexDot, Complex.one_re, Complex.one_im,
    mul_one, mul_zero, add_zero] at hsing
  let raw := (K.openData.multiple * poincareTwoFormValue P.background (ambient z.1)
    (d (1 : ℂ)) (d Complex.I) - ∑ index ∈ Finset.univ.erase along.1, eval index) * ‖z.1‖ ^ 2
  have hformula := shellCrossing_axisFormula K along.1 param ambient hambient hparam' z
  have hdensity : crossingComponentDensity K along.1 param z.1 = ENNReal.ofReal raw := by
    have he := hformula.1
    rw [hsum] at he
    exact he
  have hraw : 0 ≤ raw := by
    have hparamSmooth := shellCrossing_axisParam_smooth (N := N) along.1 param ambient hambient hparam'
    let dp : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) param z
    have hrot : dp Complex.I = Complex.I • dp (1 : ℂ) := by
      have he : dp (Complex.I • (1 : ℂ)) = Complex.I • dp (1 : ℂ) :=
        smoothDensity_mfderiv_complex (hparamSmooth.mdifferentiableAt (by norm_num)) (1 : ℂ)
      rw [show Complex.I • (1 : ℂ) = Complex.I by simp [smul_eq_mul]] at he
      exact he
    have hform : poincareTwoFormValue (K.curvePair along.1).form (param z) (dp (1 : ℂ)) (dp Complex.I) =
        (K.curvePair along.1).metric.inner (param z) (dp (1 : ℂ)) (dp (1 : ℂ)) := by
      rw [hrot, (K.curvePair along.1).metric_eq]
    have hpos : 0 ≤ (K.curvePair along.1).metric.inner (param z) (dp (1 : ℂ)) (dp (1 : ℂ)) := by
      by_cases hzero : dp (1 : ℂ) = 0
      · simp [hzero]
      · exact ((K.curvePair along.1).metric.pos _ _ hzero).le
    have he := hformula.2
    rw [hsum] at he
    change poincareTwoFormValue (K.curvePair along.1).form (param z) (dp (1 : ℂ)) (dp Complex.I) =
      K.openData.multiple * poincareTwoFormValue P.background (ambient z.1) (d (1 : ℂ)) (d Complex.I) -
        ∑ index ∈ Finset.univ.erase along.1, eval index at he
    change 0 ≤ (K.openData.multiple * poincareTwoFormValue P.background (ambient z.1)
      (d (1 : ℂ)) (d Complex.I) - ∑ index ∈ Finset.univ.erase along.1, eval index) * ‖z.1‖ ^ 2
    rw [← he, hform]
    exact mul_nonneg hpos (sq_nonneg _)
  rw [hdensity, ENNReal.toReal_ofReal hraw]
  change raw = shellCrossing_regularForm K b indices (protoOnAxis axis z.1)
    (protoOnAxis axis z.1) (protoOnAxis axis z.1) + _
  rw [← haxis]
  have hdiag := shellCrossing_lineDiag (shellCrossing_regularForm K b indices p)
    (fun v w ↦ shellCrossing_regularForm_invariant K b indices p v w hp) axis z.1
  simp only [← haxis] at hdiag
  rw [hdiag]
  dsimp only [raw]
  rw [hchain, hchain, hI, hda, ← hsplit]
  simp only [shellCrossing_regularForm, LinearMap.sub_apply, LinearMap.BilinForm.sum_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.comp_apply, smul_eq_mul, smoothDensity_formBilin,
    LinearMap.mk₂_apply]
  let main := K.openData.multiple * poincareTwoFormValue P.background (a p) (da left)
    (Complex.I • da left)
  let remainder := ∑ index ∈ indices, eval index
  change (main - (remainder + eval across.1)) * ‖z.1‖ ^ 2 =
    ‖z.1‖ ^ 2 * (main - remainder) + shellCrossing_singularWeight P.c₀ z.1 * ‖z.1‖ ^ 2
  rw [show eval across.1 = -(shellCrossing_singularWeight P.c₀ z.1) by linarith only [hsing]]
  ring

noncomputable def shellCrossing_logBasis (z : ℂ × ℂ) (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0) :
    Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  let frame := (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv
  let scaleFirst := (LinearEquiv.smulOfNeZero ℂ ℂ z.1 hz₁).restrictScalars ℝ
  let scaleSecond := (LinearEquiv.smulOfNeZero ℂ ℂ z.2 hz₂).restrictScalars ℝ
  frame.map (scaleFirst.prodCongr scaleSecond)

lemma shellCrossing_logBasis_apply (z : ℂ × ℂ) (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0) (index : Fin 4) :
    shellCrossing_logBasis z hz₁ hz₂ index = crossingLogPolarFrame z index := by
  fin_cases index <;> apply Prod.ext <;>
    change _ = _ <;>
    simp [shellCrossing_logBasis, crossingLogPolarFrame, Module.Basis.reindex_apply,
      LinearEquiv.smulOfNeZero, mul_comm, smul_eq_mul, finSumFinEquiv, Fin.addCases]

open scoped ContDiff in
lemma shellCrossing_coordinate_diff (b : B.crossings) {point : M}
    (hpoint : letI := N.ambientCharts; C.inclusion point ∈ (N.crossingChart b).chart.source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) point ∧
    (show E →L[ℝ] (ℂ × ℂ) from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) point).IsInvertible ∧
    ∀ vec : E, (show ℂ × ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) point (Complex.I • vec)) =
      Complex.I • (show ℂ × ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) point vec) := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  let chart := N.crossingChart b
  let q := crossingCoordinate N b
  let z := q point
  let d : E →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) q point
  have htar : z ∈ chart.chart.target := chart.chart.map_source hpoint
  have hq : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) q point :=
    (chart.holo.mdifferentiableAt (chart.chart.open_source.mem_nhds hpoint)).comp point
      (poincareInclusionHolomorphic N point)
  have hreal := hq.restrictScalars ℝ
  refine ⟨hreal, ?_, fun vec ↦ smoothDensity_mfderiv_complex hq vec⟩
  have ha : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) chart.chart.symm z :=
    chart.holo_inv.mdifferentiableAt (chart.chart.open_target.mem_nhds htar)
  have hlocal : C.inclusion =ᶠ[nhds point] chart.chart.symm ∘ q := by
    have hn : C.inclusion ⁻¹' chart.chart.source ∈ nhds point :=
      (chart.chart.open_source.preimage C.interior_embedding.continuous).mem_nhds hpoint
    filter_upwards [hn] with y hy
    exact (chart.chart.left_inv hy).symm
  have hcomp : (show E →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion point) =
      (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        chart.chart.symm z) ∘L d :=
    (hlocal.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ × ℂ))).trans
      (mfderiv_comp point (ha.restrictScalars ℝ) hreal)
  have hinj : Function.Injective d := by
    intro left right heq
    apply poincareInclusionDerivative N point
    exact (DFunLike.congr_fun hcomp left).trans ((congrArg _ heq).trans (DFunLike.congr_fun hcomp right).symm)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℂ × ℂ) := by
    rw [smoothDensity_model_finrank N point, Module.finrank_prod, Complex.finrank_real_complex]
  have hsurj : Function.Surjective d :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let equiv := (LinearEquiv.ofBijective d.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨equiv, rfl⟩

noncomputable def shellCrossing_block (first second realPart imagPart : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![first, 0, realPart, imagPart;
    0, first, -imagPart, realPart;
    realPart, -imagPart, second, 0;
    imagPart, realPart, 0, second]

set_option maxHeartbeats 1500000 in
lemma shellCrossing_gram_block (form : LinearMap.BilinForm ℝ (ℂ × ℂ)) (z : ℂ × ℂ)
    (hsymm : ∀ left right, form left right = form right left)
    (hI : ∀ left right, form (Complex.I • left) (Complex.I • right) = form left right) :
    let frame := crossingLogPolarFrame z
    (fun row col ↦ form (frame row) (frame col) : Matrix (Fin 4) (Fin 4) ℝ) =
      shellCrossing_block (form (frame 0) (frame 0)) (form (frame 2) (frame 2))
        (form (frame 0) (frame 2)) (form (frame 0) (frame 3)) := by
  let first : ℂ × ℂ := (z.1, 0)
  let second : ℂ × ℂ := (0, z.2)
  let frame : Fin 4 → ℂ × ℂ := ![first, Complex.I • first, second, Complex.I • second]
  have hframe : crossingLogPolarFrame z = frame := by
    funext index
    fin_cases index <;> simp [crossingLogPolarFrame, frame, first, second, Prod.smul_mk, smul_eq_mul]
  have hskew := shellCrossing_complexInvariant_skew form hI
  have hzero (vec : ℂ × ℂ) : form vec (Complex.I • vec) = 0 := by
    have h := hskew vec vec
    rw [hsymm (Complex.I • vec) vec] at h
    linarith
  change (fun row col ↦ form (crossingLogPolarFrame z row) (crossingLogPolarFrame z col) :
    Matrix (Fin 4) (Fin 4) ℝ) = _
  rw [hframe]
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [frame, shellCrossing_block, hI, hskew, hzero]
  all_goals first
    | exact hsymm _ _
    | rw [hsymm second first]
    | rw [hsymm second (Complex.I • first), hskew] <;> simp
    | simp

lemma shellCrossing_block_weightedInverse {first second realPart imagPart : ℝ}
    (hpos : (shellCrossing_block first second realPart imagPart).PosDef) :
    let gram := shellCrossing_block first second realPart imagPart
    Real.sqrt gram.det • gram⁻¹ = shellCrossing_block second first (-realPart) (-imagPart) := by
  let gram := shellCrossing_block first second realPart imagPart
  let adj := shellCrossing_block second first (-realPart) (-imagPart)
  let delta := first * second - realPart ^ 2 - imagPart ^ 2
  change Real.sqrt gram.det • gram⁻¹ = adj
  have hfirst : 0 < first := by
    simpa [shellCrossing_block] using hpos.diag_pos (i := (0 : Fin 4))
  let vec : Fin 4 → ℝ := ![-realPart, imagPart, first, 0]
  have hvec : vec ≠ 0 := by
    intro heq
    exact hfirst.ne' (by simpa [vec] using congrFun heq (2 : Fin 4))
  have hquad := hpos.dotProduct_mulVec_pos hvec
  have hquad_eq : dotProduct vec (gram.mulVec vec) = first * delta := by
    simp [vec, gram, delta, shellCrossing_block, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
    <;> ring
  change 0 < dotProduct (star vec) (gram.mulVec vec) at hquad
  rw [star_trivial, hquad_eq] at hquad
  have hdelta : 0 < delta := pos_of_mul_pos_right hquad hfirst.le
  have hdet : gram.det = delta ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [gram, delta, shellCrossing_block, Fin.sum_univ_succ, Matrix.det_fin_three,
      Matrix.submatrix_apply, Fin.succAbove]
    <;> ring
  have hmul : gram * adj = delta • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [gram, adj, delta, shellCrossing_block, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply] <;> ring
  have hinv : gram⁻¹ = delta⁻¹ • adj := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hdelta.ne', one_smul])
  rw [hdet, Real.sqrt_sq hdelta.le, hinv, smul_smul, mul_inv_cancel₀ hdelta.ne', one_smul]

lemma shellCrossing_trace_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (form : LinearMap.BilinForm ℝ V) (frame : Module.Basis (Fin 4) ℝ V)
    (hsymm : ∀ v w, form v w = form w v) (hnonneg : ∀ v, 0 ≤ form v v)
    {first second realPart imagPart axisFirst axisSecond error : ℝ} (herr : 0 ≤ error)
    (hgram : Matrix.gram ℝ frame = shellCrossing_block first second realPart imagPart)
    (hfirst : |first - axisFirst| ≤ error) (hsecond : |second - axisSecond| ≤ error)
    (hreal : |realPart| ≤ error) (himag : |imagPart| ≤ error) :
    let diag (index : Fin 4) := form (frame index) (frame index)
    |TauCeti.bilinFormTrace form * Real.sqrt (Matrix.gram ℝ frame).det -
      (axisFirst * (diag 2 + diag 3) + axisSecond * (diag 0 + diag 1))| ≤
      4 * error * ((diag 0 + diag 1) + (diag 2 + diag 3)) := by
  let tensor (row col : Fin 4) := form (frame row) (frame col)
  let diag (index : Fin 4) := tensor index index
  let adj := shellCrossing_block second first (-realPart) (-imagPart)
  let model := Matrix.diagonal (![axisSecond, axisSecond, axisFirst, axisFirst] : Fin 4 → ℝ)
  have hcoeff (row col : Fin 4) : |adj row col - model row col| ≤ error := by
    fin_cases row <;> fin_cases col <;>
      simpa [adj, model, shellCrossing_block, Matrix.diagonal_apply] using
        (by first | exact hfirst | exact hsecond | exact hreal | exact himag | exact herr)
  have hpos := Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) frame.linearIndependent
  rw [hgram] at hpos
  have hweighted := shellCrossing_block_weightedInverse hpos
  have htrace : TauCeti.bilinFormTrace form * Real.sqrt (Matrix.gram ℝ frame).det =
      ∑ row, ∑ col, adj row col * tensor row col := by
    rw [TauCeti.bilinFormTrace_eq_sum_inv_gram form frame, hgram, Finset.sum_mul]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    have heq := congrFun (congrFun hweighted row) col
    change Real.sqrt (shellCrossing_block first second realPart imagPart).det *
      (shellCrossing_block first second realPart imagPart)⁻¹ row col = adj row col at heq
    rw [← heq]
    ring
  have hmodel : (∑ row, ∑ col, model row col * tensor row col) =
      axisFirst * (diag 2 + diag 3) + axisSecond * (diag 0 + diag 1) := by
    simp [model, Matrix.diagonal_apply, Fin.sum_univ_succ, diag]
    ring
  have htensor (row col : Fin 4) : |tensor row col| ≤ (diag row + diag col) / 2 := by
    have hplus := hnonneg (frame row + frame col)
    have hminus := hnonneg (frame row - frame col)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      hsymm (frame col) (frame row)] at hplus hminus
    rw [abs_le]
    dsimp [diag, tensor]
    constructor <;> linarith
  change |TauCeti.bilinFormTrace form * Real.sqrt (Matrix.gram ℝ frame).det - _| ≤
    4 * error * ((diag 0 + diag 1) + (diag 2 + diag 3))
  rw [htrace, ← hmodel, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ row, ∑ col, |(adj row col - model row col) * tensor row col| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ row : Fin 4, ∑ col : Fin 4, error * ((diag row + diag col) / 2) := by
      apply Finset.sum_le_sum
      intro row _
      apply Finset.sum_le_sum
      intro col _
      rw [abs_mul]
      exact mul_le_mul (hcoeff row col) (htensor row col) (abs_nonneg _) herr
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      ring_nf
      rfl

attribute [local instance] IsometryEquiv.instMulAction

variable {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma shellCrossing_density_localDiffeomorph {D Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [EMetricSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ, D) 1 Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)]
    [IsContinuousRiemannianBundle D (fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)]
    [IsRiemannianManifold 𝓘(ℝ, D) Y]
    (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R)
    (_hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius)
    {proj : Y → M} (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, D) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : Y) (u v : TangentSpace 𝓘(ℝ, D) x),
      let d := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v)) :
    let I := 𝓘(ℝ, D)
    let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
    let q := crossingCoordinate N b ∘ proj
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (f : Y → Z) (hf : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) f),
        ∀ᵐ x ∂(riemannianVolume I Y).restrict (proj ⁻¹' U),
          let z := q x
          let d := (show D →L[ℝ] (ℂ × ℂ) from mfderiv I 𝓘(ℝ, ℂ × ℂ) q x).inverse
          let t := (ksPullbackTensor I hf).form x
          let p := t.compl₁₂ d.toLinearMap d.toLinearMap
          let w : Fin 4 → TangentSpace I x := fun i => d (crossingLogPolarFrame z i)
          let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (w i) (w j)
          let e₁ := crossingFirstEnergy p z
          let e₂ := crossingSecondEnergy p z
          |ksEnergyDensity I hf x * Real.sqrt gram.det -
            ((A.density₁ K z.1).toReal * e₂ + (A.density₂ K z.2).toReal * e₁)| ≤
              L * ‖z.1‖ * ‖z.2‖ * (e₁ + e₂) := by
  letI := N.ambientCharts
  let I := 𝓘(ℝ, D)
  let J := 𝓘(ℝ, E)
  let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
  let q := crossingCoordinate N b ∘ proj
  let indices := shellCrossing_otherIndices A
  let regular := shellCrossing_regularForm K b indices
  obtain ⟨bound, hb, hbsize, hbdiff⟩ := shellCrossing_regularForm_bounds K b indices
    (shellCrossing_otherIndices_absent A) _hR
  let factor := bound * max 1 R
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  change ∃ L : ℝ, 0 ≤ L ∧ _
  refine ⟨4 * factor, by positivity, ?_⟩
  intro f hf
  have hU : IsOpen (proj ⁻¹' U) :=
    (crossingBidisk_isOpen (N := N) b R).preimage
      (continuous_iff_continuousAt.mpr fun x ↦ (_hsmooth x).contMDiffAt.continuousAt)
  filter_upwards [ksPullbackTensor_ae_symmetric_nonnegative I hf,
    ae_restrict_mem hU.measurableSet] with x hx hmem
  have happly : C.inclusion (proj x) ∈ (N.crossingChart b).chart.source := hmem.1
  let z := q x
  have hz₁ : 0 < ‖z.1‖ ∧ ‖z.1‖ < R := hmem.2.1
  have hz₂ : 0 < ‖z.2‖ ∧ ‖z.2‖ < R := hmem.2.2
  let first := (z.1, (0 : ℂ))
  let second := ((0 : ℂ), z.2)
  let secondRot := ((0 : ℂ), Complex.I * z.2)
  let closed := Metric.closedBall (0 : ℂ × ℂ) R
  have hmem_closed {point : ℂ × ℂ} (hleft : ‖point.1‖ ≤ R) (hright : ‖point.2‖ ≤ R) : point ∈ closed := by
    change point ∈ Metric.closedBall (0 : ℂ × ℂ) R
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hleft hright
  have hz_closed : z ∈ closed := hmem_closed hz₁.2.le hz₂.2.le
  have hfirst_closed : first ∈ closed := hmem_closed hz₁.2.le (by simpa [first] using A.radius_pos.le)
  have hsecond_closed : second ∈ closed := hmem_closed (by simpa [second] using A.radius_pos.le) hz₂.2.le
  obtain ⟨hcoord, ⟨dcoord, hdcoord⟩, hrotCoord⟩ := shellCrossing_coordinate_diff b happly
  let dproj : D ≃L[ℝ] E := (_hsmooth x).mfderivToContinuousLinearEquiv
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  let equiv : D ≃L[ℝ] (ℂ × ℂ) := dproj.trans dcoord
  have hderiv : (show D →L[ℝ] (ℂ × ℂ) from mfderiv I 𝓘(ℝ, ℂ × ℂ) q x) = equiv := by
    change _ = (dcoord : E →L[ℝ] (ℂ × ℂ)) ∘L (dproj : D →L[ℝ] E)
    rw [hdcoord]
    exact mfderiv_comp x hcoord ((_hsmooth x).mdifferentiableAt (by norm_num))
  have hdinv : (show D →L[ℝ] (ℂ × ℂ) from mfderiv I 𝓘(ℝ, ℂ × ℂ) q x).inverse = equiv.symm := by
    rw [hderiv, ContinuousLinearMap.inverse_equiv]
  let inv : (ℂ × ℂ) →ₗ[ℝ] TangentSpace I x := equiv.symm.toLinearEquiv.toLinearMap
  let g : LinearMap.BilinForm ℝ (ℂ × ℂ) := (innerₗ (TangentSpace I x)).compl₁₂ inv inv
  let ip (left right : TangentSpace I x) := inner ℝ left right
  have hbilin (left right : ℂ × ℂ) : g left right = K.openData.pair.metric.inner (proj x)
      (dcoord.symm left) (dcoord.symm right) := by
    have hp (vec : ℂ × ℂ) : (show E from mfderiv I J proj x (equiv.symm vec)) = dcoord.symm vec := by
      change dproj (equiv.symm vec) = _
      simp [equiv]
    change ip (equiv.symm left) (equiv.symm right) = _
    exact (_hmetric x _ _).trans (congrArg₂ (K.openData.pair.metric.inner (proj x) · ·) (hp left) (hp right))
  have hg_eval (left right : ℂ × ℂ) : g left right = regular z left right +
      shellCrossing_singularWeight P.c₀ z.1 * smoothDensity_complexDot left.1 right.1 +
      shellCrossing_singularWeight P.c₀ z.2 * smoothDensity_complexDot left.2 right.2 := by
    rw [hbilin left right]
    have heval := shellCrossing_metric_eval K A (proj x) happly (dcoord.symm left) (dcoord.symm right)
    let deriv : E →L[ℝ] (ℂ × ℂ) := mfderiv J 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) (proj x)
    change _ = regular z (deriv (dcoord.symm left)) (deriv (dcoord.symm right)) +
      shellCrossing_singularWeight P.c₀ z.1 *
        smoothDensity_complexDot (deriv (dcoord.symm left)).1 (deriv (dcoord.symm right)).1 +
      shellCrossing_singularWeight P.c₀ z.2 *
        smoothDensity_complexDot (deriv (dcoord.symm left)).2 (deriv (dcoord.symm right)).2 at heval
    have hderivEq : deriv = dcoord := hdcoord.symm
    rw [hderivEq] at heval
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using heval
  have hg_symm (left right : ℂ × ℂ) : g left right = g right left := by
    change ip (equiv.symm left) (equiv.symm right) = ip (equiv.symm right) (equiv.symm left)
    exact real_inner_comm (F := TangentSpace I x) _ _
  have hg_rot (left right : ℂ × ℂ) : g (Complex.I • left) (Complex.I • right) = g left right := by
    have hI (vec : ℂ × ℂ) : dcoord.symm (Complex.I • vec) = Complex.I • dcoord.symm vec := by
      apply dcoord.injective
      rw [dcoord.apply_symm_apply]
      let deriv : E →L[ℝ] (ℂ × ℂ) := mfderiv J 𝓘(ℝ, ℂ × ℂ) (crossingCoordinate N b) (proj x)
      have he : deriv (Complex.I • dcoord.symm vec) = Complex.I • deriv (dcoord.symm vec) :=
        hrotCoord (dcoord.symm vec)
      have hdeq : deriv = dcoord := hdcoord.symm
      rw [hdeq] at he
      simpa only [ContinuousLinearEquiv.coe_coe, dcoord.apply_symm_apply] using he.symm
    rw [hbilin, hbilin, hI, hI, K.openData.pair.metric_eq, K.openData.pair.metric_eq]
    have he := K.openData.pair.isKahler.compatible.invariant (proj x)
      (dcoord.symm left) (Complex.I • dcoord.symm right)
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply, poincareTwoFormValue,
      SmoothBundleForm.eval₂] using he
  have haxis₁ : (A.density₁ K z.1).toReal = regular first first first +
      shellCrossing_singularWeight P.c₀ z.1 * ‖z.1‖ ^ 2 := by
    have he := shellCrossing_axis_diagonal K true A.j A.i A.axis_j A.axis_i _hR A.first
      (by simpa [protoOnAxis] using A.first_eq) ⟨z.1, hz₁⟩
    have hindices : (Finset.univ.erase A.j.1).erase A.i.1 = indices := Finset.erase_right_comm
    simpa only [first, regular, CrossingAxisParametrizations.density₁, protoOnAxis,
      if_true, hindices] using he
  have haxis₂ : (A.density₂ K z.2).toReal = regular second second second +
      shellCrossing_singularWeight P.c₀ z.2 * ‖z.2‖ ^ 2 := by
    exact shellCrossing_axis_diagonal K false A.i A.j A.axis_i A.axis_j _hR A.second
      (by simpa [protoOnAxis] using A.second_eq) ⟨z.2, hz₂⟩
  have hdot (vec : ℂ) : smoothDensity_complexDot vec vec = ‖vec‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rfl
  have hnorm_first : ‖first‖ = ‖z.1‖ := shellCrossing_axis_norm true z.1
  have hnorm_second : ‖second‖ = ‖z.2‖ := shellCrossing_axis_norm false z.2
  have hnorm_secondRot : ‖secondRot‖ = ‖z.2‖ := by
    change ‖protoOnAxis false (Complex.I * z.2)‖ = _
    simp [shellCrossing_axis_norm, norm_mul]
  have hdist₁ : dist z first = ‖z.2‖ := by
    rw [dist_eq_norm]
    change ‖(z.1 - z.1, z.2 - 0)‖ = _
    simp [Prod.norm_def, norm_nonneg]
  have hdist₂ : dist z second = ‖z.1‖ := by
    rw [dist_eq_norm]
    change ‖(z.1 - 0, z.2 - z.2)‖ = _
    simp [Prod.norm_def, norm_nonneg]
  let err := factor * ‖z.1‖ * ‖z.2‖
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hfirst : |g first first - (A.density₁ K z.1).toReal| ≤ err := by
    rw [hg_eval, haxis₁]
    simp only [first, hdot, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
      add_sub_add_right_eq_sub]
    refine (hbdiff z hz_closed first hfirst_closed first first).trans ?_
    rw [hdist₁, hnorm_first]
    dsimp [err, factor]
    have hle := hz₁.2.le.trans (le_max_right (1 : ℝ) R)
    calc
      _ = (bound * ‖z.1‖ * ‖z.2‖) * ‖z.1‖ := by ring
      _ ≤ (bound * ‖z.1‖ * ‖z.2‖) * max 1 R := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  have hsecond : |g second second - (A.density₂ K z.2).toReal| ≤ err := by
    rw [hg_eval, haxis₂]
    simp only [second, hdot, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
      add_sub_add_right_eq_sub]
    refine (hbdiff z hz_closed second hsecond_closed second second).trans ?_
    rw [hdist₂, hnorm_second]
    dsimp [err, factor]
    have hle := hz₂.2.le.trans (le_max_right (1 : ℝ) R)
    calc
      _ = (bound * ‖z.1‖ * ‖z.2‖) * ‖z.2‖ := by ring
      _ ≤ (bound * ‖z.1‖ * ‖z.2‖) * max 1 R := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  have hcrossBound (vec : ℂ × ℂ) (hv : vec.1 = 0) (hvnorm : ‖vec‖ = ‖z.2‖) :
      |g first vec| ≤ err := by
    rw [hg_eval, hv]
    simp only [first, smoothDensity_complexDot, Complex.zero_re, Complex.zero_im,
      mul_zero, zero_mul, add_zero]
    refine (hbsize z hz_closed first vec).trans ?_
    rw [hnorm_first, hvnorm]
    dsimp [err, factor]
    calc
      _ = (bound * ‖z.1‖ * ‖z.2‖) * 1 := by ring
      _ ≤ (bound * ‖z.1‖ * ‖z.2‖) * max 1 R :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = _ := by ring
  let frame : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
    (shellCrossing_logBasis z (norm_pos_iff.mp hz₁.1) (norm_pos_iff.mp hz₂.1)).map
    equiv.symm.toLinearEquiv
  have hf_frame (index : Fin 4) : frame index = equiv.symm (crossingLogPolarFrame z index) := by
    change equiv.symm (shellCrossing_logBasis z _ _ index) = _
    rw [shellCrossing_logBasis_apply]
  have hg_gram : Matrix.gram ℝ frame =
      shellCrossing_block (g first first) (g second second) (g first second) (g first secondRot) := by
    have heq : Matrix.gram ℝ frame = (fun row col ↦ g (crossingLogPolarFrame z row) (crossingLogPolarFrame z col)) := by
      ext row col
      rw [Matrix.gram_apply, hf_frame, hf_frame]
      rfl
    rw [heq]
    exact shellCrossing_gram_block g z hg_symm hg_rot
  have hbound := shellCrossing_trace_bound ((ksPullbackTensor I hf).form x) frame hx.1 hx.2 herr
    hg_gram hfirst hsecond (hcrossBound second rfl hnorm_second) (hcrossBound secondRot rfl hnorm_secondRot)
  dsimp only [q, I] at hdinv
  dsimp only
  rw [hdinv]
  let inverse : (ℂ × ℂ) →L[ℝ] D := equiv.symm
  let tensor := (ksPullbackTensor I hf).form x
  let pulled := tensor.compl₁₂ inverse.toLinearMap inverse.toLinearMap
  let innerAt : D → D → ℝ := @inner ℝ (TangentSpace I x) inferInstance
  let gram : Matrix (Fin 4) (Fin 4) ℝ := fun row col ↦
    innerAt (inverse (crossingLogPolarFrame z row)) (inverse (crossingLogPolarFrame z col))
  have hw (index : Fin 4) : inverse (crossingLogPolarFrame z index) = frame index :=
    (hf_frame index).symm
  have hgram : gram = Matrix.gram ℝ frame := by
    ext row col
    change innerAt (inverse (crossingLogPolarFrame z row)) (inverse (crossingLogPolarFrame z col)) = _
    rw [hw, hw, Matrix.gram_apply]
  have hp (index : Fin 4) : pulled (crossingLogPolarFrame z index) (crossingLogPolarFrame z index) =
      tensor (frame index) (frame index) := by
    change tensor (inverse (crossingLogPolarFrame z index)) (inverse (crossingLogPolarFrame z index)) = _
    rw [hw]
  have he₁ : crossingFirstEnergy pulled z = tensor (frame 0) (frame 0) + tensor (frame 1) (frame 1) :=
    congrArg₂ (· + ·) (hp 0) (hp 1)
  have he₂ : crossingSecondEnergy pulled z = tensor (frame 2) (frame 2) + tensor (frame 3) (frame 3) :=
    congrArg₂ (· + ·) (hp 2) (hp 3)
  dsimp only [gram, innerAt, inverse, pulled, tensor, z, q, I] at hgram he₁ he₂
  rw [ksEnergy_mono, hgram, he₁, he₂]
  convert hbound using 1 <;> dsimp [err, z, q] <;> ring

/-- The square root of the lifted logarithmic frame's Gram determinant
converts Riemannian volume to the reference logarithmic polar density. -/
theorem crossingEnergyDensity_estimate (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R)
    (_hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius)
    (_hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v)) :
    let I := 𝓘(ℝ, E)
    let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
    let q := crossingCoordinate N b ∘ proj
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (f : FlatBundleSection ρ X) (hf : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (f : X → Z)),
        ∀ᵐ x ∂(riemannianVolume I X).restrict (proj ⁻¹' U),
          let z := q x
          let d := (show E →L[ℝ] (ℂ × ℂ) from mfderiv I 𝓘(ℝ, ℂ × ℂ) q x).inverse
          let t := (ksPullbackTensor I hf).form x
          let p := t.compl₁₂ d.toLinearMap d.toLinearMap
          let w : Fin 4 → TangentSpace I x := fun i => d (crossingLogPolarFrame z i)
          let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (w i) (w j)
          let e₁ := crossingFirstEnergy p z
          let e₂ := crossingSecondEnergy p z
          |ksEnergyDensity I hf x * Real.sqrt gram.det -
            ((A.density₁ K z.1).toReal * e₂ + (A.density₂ K z.2).toReal * e₁)| ≤
              L * ‖z.1‖ * ‖z.2‖ * (e₁ + e₂) := by
  obtain ⟨L, hL, hbound⟩ := shellCrossing_density_localDiffeomorph (Z := Z) K A _hR _hsmooth _hmetric
  exact ⟨L, hL, fun f hf ↦ hbound f hf⟩

lemma shellCrossing_prototype_logModel {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    {w : ℂ × ℂ} (hfirst : Real.exp (-w.1.re) < R) (hsecond : Real.exp (-w.2.re) < R) :
    let model := V.crossing b
    let coord := (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im)
    proj (model.liftPoint w) ∈ crossingBaseRegion N b (crossingTruncatedBidisk R 0) ∧
      crossingCoordinate N b (proj (model.liftPoint w)) = coord ∧
      prototypeSection N k V (model.liftPoint w) = model.value w := by
  letI := N.ambientCharts
  letI := N.componentCharts A.i.1
  let chart := N.crossingChart b
  let model := V.crossing b
  let coord := (ksLogPolarPoint w.1.re w.1.im, ksLogPolarPoint w.2.re w.2.im)
  let point := proj (model.liftPoint w)
  have hhalfFirst : Real.exp (-w.1.re) < chart.firstRadius / 2 :=
    (hfirst.trans_le hR).trans (V.inner_small.trans (V.model_small_crossing b).1)
  have hhalfSecond : Real.exp (-w.2.re) < chart.secondRadius / 2 :=
    (hsecond.trans_le hR).trans (V.inner_small.trans (V.model_small_crossing b).2)
  have hlogFirst : diskLogRadius chart.firstRadius < w.1.re :=
    (protoAux_logRadius_lt chart.firstRadius_pos).2 (hhalfFirst.trans (by linarith [chart.firstRadius_pos]))
  have hlogSecond : diskLogRadius chart.secondRadius < w.2.re :=
    (protoAux_logRadius_lt chart.secondRadius_pos).2 (hhalfSecond.trans (by linarith [chart.secondRadius_pos]))
  have hproj : C.inclusion point = chart.chart.symm coord := model.projection_eq w hlogFirst hlogSecond
  have hcoord : coord ∈ crossingTruncatedBidisk R 0 := by
    change (0 < ‖coord.1‖ ∧ ‖coord.1‖ < R) ∧ (0 < ‖coord.2‖ ∧ ‖coord.2‖ < R)
    dsimp only [coord]
    simp only [protoAux_logPolar_norm]
    exact ⟨⟨Real.exp_pos _, hfirst⟩, ⟨Real.exp_pos _, hsecond⟩⟩
  have htarget : coord ∈ chart.chart.target := by
    rw [chart.target_eq]
    change coord.1 ∈ Metric.ball 0 chart.firstRadius ∧ coord.2 ∈ Metric.ball 0 chart.secondRadius
    simp only [Metric.mem_ball, dist_zero_right, coord, protoAux_logPolar_norm]
    exact ⟨(protoAux_logRadius_lt chart.firstRadius_pos).mp hlogFirst,
      (protoAux_logRadius_lt chart.secondRadius_pos).mp hlogSecond⟩
  have hsource : C.inclusion point ∈ chart.chart.source := by
    rw [hproj]
    exact chart.chart.map_target htarget
  have hpoint : crossingCoordinate N b point = coord := by
    change chart.chart (C.inclusion point) = coord
    rw [hproj, chart.chart.right_inv htarget]
  have htube : C.inclusion point ∈ (N.tube A.i.1).radiusRegion V.innerRadius := by
    have hsmall : V.innerRadius ≤ 1 :=
      (V.inner_small.le.trans V.model_small).trans (by norm_num [normalTubeCutoffRadius])
    apply (N.crossing_radius b A.i V.innerRadius V.inner_pos hsmall (C.inclusion point) hsource).mpr
    change ‖if chart.axis A.i then (crossingCoordinate N b point).2
      else (crossingCoordinate N b point).1‖ < V.innerRadius
    rw [A.axis_i, hpoint]
    simpa only [if_false, Bool.false_eq_true, coord, protoAux_logPolar_norm] using hfirst.trans_le hR
  have hopenTube : point ∈ N.openTubeUnion V.innerRadius := by
    rw [protoTubeUnion_eq]
    apply Set.mem_iUnion_of_mem A.i.1
    change C.inclusion point ∈ (N.tube A.i.1).openRegionAtRadius V.innerRadius
    obtain ⟨center, witness, hwitness, himage⟩ := Set.mem_iUnion.mp htube
    let tube := N.tube A.i.1
    have hprod : witness ∈ (tube.productChart center).source := by
      rw [tube.source_eq]
      exact ⟨hwitness.1, hwitness.2.1⟩
    have htargetTube : C.inclusion point ∈ (tube.productChart center).target :=
      himage ▸ (tube.productChart center).map_source hprod
    apply Set.mem_iUnion_of_mem center
    refine ⟨htargetTube, ?_⟩
    have hleft : (tube.productChart center).symm (C.inclusion point) = witness :=
      himage ▸ (tube.productChart center).left_inv hprod
    change ‖((tube.productChart center).symm (C.inclusion point)).2‖ < V.innerRadius
    rw [hleft]
    simpa only [Metric.mem_ball, dist_zero_right] using hwitness.2.2
  refine ⟨⟨hsource, ?_⟩, hpoint,
    (prototypeSection_agrees_models V).1 b w hhalfFirst.le hhalfSecond.le hopenTube⟩
  change crossingCoordinate N b point ∈ crossingTruncatedBidisk R 0
  rw [hpoint]
  exact hcoord

open scoped ContDiff in
lemma shellCrossing_coordinate_localDiffeomorph (b : B.crossings) {point : M}
    (hpoint : letI := N.ambientCharts; C.inclusion point ∈ (N.crossingChart b).chart.source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) 1 (crossingCoordinate N b) point := by
  letI := N.ambientCharts
  letI := N.ambientReal
  letI := N.ambientComplex
  let chart := N.crossingChart b
  let source := C.inclusion ⁻¹' chart.chart.source
  have hopen : IsOpen source := chart.chart.open_source.preimage C.interior_embedding.continuous
  have hcoord : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) 1 (crossingCoordinate N b) source :=
    (chart.holo.contMDiffOn chart.chart.open_source).comp
      ((poincareInclusionHolomorphic N).contMDiff.contMDiffOn) (fun _ hx ↦ hx)
  obtain ⟨_, ⟨equiv, hequiv⟩, _⟩ := shellCrossing_coordinate_diff b hpoint
  exact isLocalDiffeomorphAt_of_mfderiv_eq (hcoord.restrictScalars ℝ) hopen hpoint
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E))) le_rfl hequiv

lemma shellCrossing_angular_lipschitz {b : B.crossings}
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ) N b) :
    ∃ L : NNReal, LipschitzWith L H.value := by
  let first := Metric.translationLength (ρ H.meridian₁) / (2 * Real.pi)
  let second := Metric.translationLength (ρ H.meridian₂) / (2 * Real.pi)
  have hfirst : 0 ≤ first := div_nonneg (Metric.translationLength_nonneg _) (by positivity)
  have hsecond : 0 ≤ second := div_nonneg (Metric.translationLength_nonneg _) (by positivity)
  refine ⟨⟨first + second, add_nonneg hfirst hsecond⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro left right
  have hleft : |left.1.im - right.1.im| ≤ dist left right := by
    rw [dist_eq_norm, Prod.norm_def]
    exact (Complex.abs_im_le_norm (left.1 - right.1)).trans (le_max_left _ _)
  have hright : |left.2.im - right.2.im| ≤ dist left right := by
    rw [dist_eq_norm, Prod.norm_def]
    exact (Complex.abs_im_le_norm (left.2 - right.2)).trans (le_max_right _ _)
  calc
    dist (H.value left) (H.value right) ≤
        dist (H.angular (left.1.im, left.2.im)) (H.angular (right.1.im, left.2.im)) +
        dist (H.angular (right.1.im, left.2.im)) (H.angular (right.1.im, right.2.im)) :=
      dist_triangle _ _ _
    _ = first * |left.1.im - right.1.im| + second * |left.2.im - right.2.im| := by
      rw [H.speed₁, H.speed₂]
      dsimp [first, second]
      ring
    _ ≤ _ := by
      change _ ≤ (first + second) * dist left right
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hleft hfirst)
        (mul_le_mul_of_nonneg_left hright hsecond)

noncomputable def shellCrossing_logPolar (point : ℂ × ℂ) : ℂ × ℂ :=
  (ksLogPolarPoint point.1.re point.1.im, ksLogPolarPoint point.2.re point.2.im)

lemma shellCrossing_logPolar_hasFDerivAt (point : ℂ × ℂ) :
    HasFDerivAt shellCrossing_logPolar
      (((ContinuousLinearMap.mul ℝ ℂ (shellCrossing_logPolar point).1).comp
        (-(Complex.conjCLE : ℂ →L[ℝ] ℂ))).prodMap
        ((ContinuousLinearMap.mul ℝ ℂ (shellCrossing_logPolar point).2).comp
          (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)))) point := by
  let reflect : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hreflect (z : ℂ) : reflect z = -(z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [reflect, Complex.conjCLE_apply]
  have hsingle (z : ℂ) :
      HasFDerivAt (fun w : ℂ ↦ ksLogPolarPoint w.re w.im)
        ((ContinuousLinearMap.mul ℝ ℂ (ksLogPolarPoint z.re z.im)).comp reflect) z := by
    have hexp := ((Complex.hasDerivAt_exp (reflect z)).hasFDerivAt.restrictScalars ℝ).comp z
      reflect.hasFDerivAt
    convert hexp using 1
    · ext w
      simp [Function.comp_apply, ksLogPolarPoint, hreflect]
    · ext w
      simp [ksLogPolarPoint, hreflect, mul_comm]
  exact HasFDerivAt.prodMap (p := point) (hsingle point.1) (hsingle point.2)

open scoped ContDiff in
lemma shellCrossing_logPolar_localDiffeomorph (point : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) 1 shellCrossing_logPolar point := by
  have hsingle := protoAux_logPolar_contDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hsmooth : ContDiff ℝ 1 shellCrossing_logPolar :=
    (hsingle.comp contDiff_fst).prodMk (hsingle.comp contDiff_snd)
  apply TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hsmooth.contMDiff.contMDiffOn
    isOpen_univ (Set.mem_univ _) (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ × ℂ)))
    le_rfl _ rfl
  rw [mfderiv_eq_fderiv, (shellCrossing_logPolar_hasFDerivAt point).fderiv]
  intro left right heq
  have hfirst : (shellCrossing_logPolar point).1 ≠ 0 := Complex.exp_ne_zero _
  have hsecond : (shellCrossing_logPolar point).2 ≠ 0 := Complex.exp_ne_zero _
  have hleft : (shellCrossing_logPolar point).1 * (-Complex.conjCLE left.1) =
      (shellCrossing_logPolar point).1 * (-Complex.conjCLE right.1) := congrArg Prod.fst heq
  have hright : (shellCrossing_logPolar point).2 * (-Complex.conjCLE left.2) =
      (shellCrossing_logPolar point).2 * (-Complex.conjCLE right.2) := congrArg Prod.snd heq
  exact Prod.ext (Complex.conjCLE.injective (neg_injective (mul_left_cancel₀ hfirst hleft)))
    (Complex.conjCLE.injective (neg_injective (mul_left_cancel₀ hsecond hright)))

open scoped ContDiff in
lemma shellCrossing_prototype_lift_smooth {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {w : ℂ × ℂ} (hfirst : Real.exp (-w.1.re) < R) (hsecond : Real.exp (-w.2.re) < R) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) 1 (V.crossing b).liftPoint w := by
  letI := N.ambientCharts
  let H := V.crossing b
  let domain : Set (ℂ × ℂ) := {u | Real.exp (-u.1.re) < R ∧ Real.exp (-u.2.re) < R}
  let polar : ℂ × ℂ → ℂ × ℂ := fun u ↦
    (ksLogPolarPoint u.1.re u.1.im, ksLogPolarPoint u.2.re u.2.im)
  let q := crossingCoordinate N b ∘ proj
  have hw : w ∈ domain := ⟨hfirst, hsecond⟩
  have hfirstContinuous : Continuous (fun u : ℂ × ℂ ↦ Real.exp (-u.1.re)) :=
    Real.continuous_exp.comp (Complex.continuous_re.comp continuous_fst).neg
  have hsecondContinuous : Continuous (fun u : ℂ × ℂ ↦ Real.exp (-u.2.re)) :=
    Real.continuous_exp.comp (Complex.continuous_re.comp continuous_snd).neg
  have hopen : IsOpen domain := (isOpen_lt hfirstContinuous continuous_const).inter
    (isOpen_lt hsecondContinuous continuous_const)
  have hsub : domain ⊆ {u : ℂ × ℂ |
      diskLogRadius (N.crossingChart b).firstRadius < u.1.re ∧
      diskLogRadius (N.crossingChart b).secondRadius < u.2.re} := by
    intro u hu
    refine ⟨(protoAux_logRadius_lt (N.crossingChart b).firstRadius_pos).mpr ?_,
      (protoAux_logRadius_lt (N.crossingChart b).secondRadius_pos).mpr ?_⟩
    · calc
        _ < R := hu.1
        _ ≤ V.innerRadius := hR
        _ < V.modelRadius := V.inner_small
        _ < (N.crossingChart b).firstRadius / 2 := (V.model_small_crossing b).1
        _ ≤ _ := by linarith [(N.crossingChart b).firstRadius_pos]
    · calc
        _ < R := hu.2
        _ ≤ V.innerRadius := hR
        _ < V.modelRadius := V.inner_small
        _ < (N.crossingChart b).secondRadius / 2 := (V.model_small_crossing b).2
        _ ≤ _ := by linarith [(N.crossingChart b).secondRadius_pos]
  have hcont : ContinuousAt H.liftPoint w :=
    (H.continuous_lift.mono hsub).continuousAt (hopen.mem_nhds hw)
  have hproj := shellCrossing_prototype_logModel A k V hR hfirst hsecond
  have hpoint : C.inclusion (proj (H.liftPoint w)) ∈ (N.crossingChart b).chart.source :=
    hproj.1.1
  have hq : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) 1 q (H.liftPoint w) :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (hsmooth (H.liftPoint w))
      (shellCrossing_coordinate_localDiffeomorph b hpoint)
  have heq : q ∘ H.liftPoint =ᶠ[nhds w] polar := by
    filter_upwards [hopen.mem_nhds hw] with u hu
    exact (shellCrossing_prototype_logModel A k V hR hu.1 hu.2).2.1
  have hpolar : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) 1 polar w := by
    have hsingle := protoAux_logPolar_contDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact ((hsingle.comp contDiff_fst).prodMk (hsingle.comp contDiff_snd)).contMDiff.contMDiffAt
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) 1 (hq.localInverse ∘ polar) w :=
    hq.contMDiffAt_localInverse.comp_of_eq hpolar (heq.eq_of_nhds.symm)
  apply hinv.congr_of_eventuallyEq
  filter_upwards [heq, hcont.eventually_mem
    (hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target)] with u hu hut
  exact (hq.localInverse_left_inv hut).symm.trans (congrArg hq.localInverse hu)

lemma shellCrossing_prototype_lift_localDiffeomorph {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {point : ℂ × ℂ} (hfirst : Real.exp (-point.1.re) < R)
    (hsecond : Real.exp (-point.2.re) < R) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) 1 (V.crossing b).liftPoint point := by
  let liftPoint := (V.crossing b).liftPoint
  let coord := crossingCoordinate N b ∘ proj
  have hcoord : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) 1 coord (liftPoint point) :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (hsmooth (liftPoint point))
      (shellCrossing_coordinate_localDiffeomorph b
        (shellCrossing_prototype_logModel A k V hR hfirst hsecond).1.1)
  have hfirstContinuous : Continuous (fun nearby : ℂ × ℂ ↦ Real.exp (-nearby.1.re)) :=
    Real.continuous_exp.comp (Complex.continuous_re.comp continuous_fst).neg
  have hsecondContinuous : Continuous (fun nearby : ℂ × ℂ ↦ Real.exp (-nearby.2.re)) :=
    Real.continuous_exp.comp (Complex.continuous_re.comp continuous_snd).neg
  have hneigh : ∀ᶠ nearby in nhds point,
      Real.exp (-nearby.1.re) < R ∧ Real.exp (-nearby.2.re) < R :=
    ((isOpen_lt hfirstContinuous continuous_const).inter
      (isOpen_lt hsecondContinuous continuous_const)).mem_nhds ⟨hfirst, hsecond⟩
  have heq : coord ∘ liftPoint =ᶠ[nhds point] shellCrossing_logPolar :=
    hneigh.mono fun _ hnear ↦ (shellCrossing_prototype_logModel A k V hR hnear.1 hnear.2).2.1
  obtain ⟨localPolar, hpoint, hlocal⟩ := shellCrossing_logPolar_localDiffeomorph point
  obtain ⟨neigh, hagree, hneighOpen, hpointNeigh⟩ := mem_nhds_iff.mp heq
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) 1
      (coord ∘ liftPoint) point :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := localPolar.restrOpen neigh hneighOpen)
      ⟨hpoint, hpointNeigh⟩ (fun y hy ↦ (hagree hy.2).trans (hlocal hy.1))
  exact IsLocalDiffeomorphAt.of_comp_left hcomp hcoord
    (shellCrossing_prototype_lift_smooth A k V hR hsmooth hfirst hsecond).continuousAt

def shellCrossing_logCut (R : ℝ) : Set ℂ :=
  {w | Real.exp (-w.re) < R ∧ w.im ∈ Set.Ioc (-Real.pi) Real.pi}

open scoped ContDiff in
lemma shellCrossing_logCut_bijOn (R : ℝ) :
    Set.BijOn (fun w : ℂ ↦ ksLogPolarPoint w.re w.im) (shellCrossing_logCut R)
      (crossingPuncturedDisk R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    change 0 < ‖ksLogPolarPoint w.re w.im‖ ∧ ‖ksLogPolarPoint w.re w.im‖ < R
    rw [protoAux_logPolar_norm]
    exact ⟨Real.exp_pos _, hw.1⟩
  · intro w hw v hv heq
    let arg (z : ℂ) := -(z.re : ℂ) + (z.im : ℂ) * Complex.I
    have him (z : ℂ) : (arg z).im = z.im := by simp [arg, Complex.mul_im]
    have hre (z : ℂ) : (arg z).re = -z.re := by simp [arg, Complex.mul_re]
    have harg : arg w = arg v := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by rw [him]; exact hw.2.1) (by rw [him]; exact hw.2.2)
      (by rw [him]; exact hv.2.1) (by rw [him]; exact hv.2.2) heq
    exact Complex.ext
      (neg_injective (by simpa only [hre] using congrArg Complex.re harg))
      (by simpa only [him] using congrArg Complex.im harg)
  · intro z hz
    let w : ℂ := ⟨-Real.log ‖z‖, z.arg⟩
    have hpos : 0 < ‖z‖ := hz.1
    have hpolar : ksLogPolarPoint w.re w.im = z := by
      unfold ksLogPolarPoint
      rw [show -(w.re : ℂ) + (w.im : ℂ) * Complex.I = Complex.log z by
        apply Complex.ext <;> simp [w, Complex.log, Complex.mul_re, Complex.mul_im]]
      exact Complex.exp_log (norm_pos_iff.mp hpos)
    have hrad : Real.exp (-w.re) = ‖z‖ := (protoAux_logPolar_norm _ _).symm.trans (congrArg norm hpolar)
    exact ⟨w, ⟨hrad ▸ hz.2, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, hpolar⟩

lemma shellCrossing_prototype_slice {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hproj : IsQuotientCoveringMap proj G) :
    let slice := (V.crossing b).liftPoint '' (shellCrossing_logCut R ×ˢ shellCrossing_logCut R)
    MeasurableSet slice ∧ ∀ x ∈ proj ⁻¹' crossingBaseRegion N b (crossingTruncatedBidisk R 0),
      ∃! g : G, g • x ∈ slice := by
  letI := N.ambientCharts
  letI : IsCancelSMul G X := hproj.isCancelSMul
  let cut := shellCrossing_logCut R ×ˢ shellCrossing_logCut R
  let liftPoint := (V.crossing b).liftPoint
  let slice := liftPoint '' cut
  have hpolar := shellCrossing_logCut_bijOn R
  have hcut : MeasurableSet (shellCrossing_logCut R) := by
    change MeasurableSet ((fun w : ℂ ↦ Real.exp (-w.re)) ⁻¹' Set.Iio R ∩
      Complex.im ⁻¹' Set.Ioc (-Real.pi) Real.pi)
    exact (measurableSet_Iio.preimage (by fun_prop)).inter
      (measurableSet_Ioc.preimage Complex.continuous_im.measurable)
  have hsource {w : ℂ × ℂ} (hw : w ∈ cut) :=
    (shellCrossing_prototype_logModel A k V hR hw.1.1 hw.2.1).1
  have hparam {w : ℂ × ℂ} (hw : w ∈ cut) :=
    (shellCrossing_prototype_logModel A k V hR hw.1.1 hw.2.1).2.1
  have hinj : Set.InjOn (proj ∘ liftPoint) cut := by
    intro w hw v hv heq
    have he := congrArg (crossingCoordinate N b) heq
    change crossingCoordinate N b (proj (liftPoint w)) =
      crossingCoordinate N b (proj (liftPoint v)) at he
    rw [hparam hw, hparam hv] at he
    exact Prod.ext (hpolar.2.1 hw.1 hv.1 (congrArg Prod.fst he))
      (hpolar.2.1 hw.2 hv.2 (congrArg Prod.snd he))
  have hcont : ContinuousOn liftPoint cut := by
    apply (V.crossing b).continuous_lift.mono
    intro w hw
    have hlt := V.inner_small.trans_le (V.model_small_crossing b).1.le
    have hrt := V.inner_small.trans_le (V.model_small_crossing b).2.le
    have hl := (N.crossingChart b).firstRadius_pos
    have hr := (N.crossingChart b).secondRadius_pos
    exact ⟨(protoAux_logRadius_lt hl).mpr ((hw.1.1.trans_le hR).trans (hlt.trans (by linarith))),
      (protoAux_logRadius_lt hr).mpr ((hw.2.1.trans_le hR).trans (hrt.trans (by linarith)))⟩
  refine ⟨(hcut.prod hcut).image_of_continuousOn_injOn hcont
    (fun w hw v hv he ↦ hinj hw hv (congrArg proj he)), ?_⟩
  intro x hx
  let point := crossingCoordinate N b (proj x)
  have hpoint : point ∈ crossingTruncatedBidisk R 0 := hx.2
  obtain ⟨first, hfirst, hfirstEq⟩ := hpolar.2.2 hpoint.1
  obtain ⟨second, hsecond, hsecondEq⟩ := hpolar.2.2 hpoint.2
  let w : ℂ × ℂ := (first, second)
  have hw : w ∈ cut := ⟨hfirst, hsecond⟩
  have hbase : proj (liftPoint w) = proj x := by
    apply C.interior_embedding.injective
    apply (N.crossingChart b).chart.injOn (hsource hw).1 hx.1
    change crossingCoordinate N b (proj (liftPoint w)) = point
    exact (hparam hw).trans (Prod.ext hfirstEq hsecondEq)
  obtain ⟨deck, heq⟩ := hproj.apply_eq_iff_mem_orbit.mp hbase
  change deck • x = liftPoint w at heq
  refine ⟨deck, ⟨w, hw, heq.symm⟩, ?_⟩
  rintro g ⟨v, hv, hvEq⟩
  change liftPoint v = g • x at hvEq
  have hvw : v = w := hinj hv hw (by
    change proj (liftPoint v) = proj (liftPoint w)
    rw [hvEq, hbase, hproj.map_smul])
  exact IsCancelSMul.right_cancel g deck x ((hvEq.symm.trans (congrArg liftPoint hvw)).trans heq.symm)

lemma shellCrossing_deck_diffeomorph (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v))
    (deck : G) : ∃ deckMap : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X X 1,
      (∀ x, deckMap x = deck • x) ∧ ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) deckMap x u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) deckMap x v) = inner ℝ u v := by
  let I := 𝓘(ℝ, E)
  have hdeck_smooth (g : G) : ContMDiff I I 1 (fun x : X ↦ g • x) := by
    intro x
    obtain ⟨sheet, hsheet, hagree⟩ := hsmooth (g • x)
    have hprojSheet : proj x ∈ sheet.target := by
      rw [← hproj.map_smul g (e := x), hagree hsheet]
      exact sheet.toPartialEquiv.map_source hsheet
    have hlocal : (fun x : X ↦ g • x) =ᶠ[nhds x] sheet.invFun ∘ proj := by
      filter_upwards [(hproj.continuous_const_smul g).continuousAt.eventually_mem
        (sheet.open_source.mem_nhds hsheet)] with y hy
      change g • y = sheet.invFun (proj y)
      rw [← hproj.map_smul g (e := y), hagree hy]
      exact (sheet.toPartialEquiv.left_inv hy).symm
    exact ((sheet.contMDiffOn_invFun.contMDiffAt (sheet.open_target.mem_nhds hprojSheet)).comp x
      (hsmooth x).contMDiffAt).congr_of_eventuallyEq hlocal
  let deckMap : Diffeomorph I I X X 1 :=
    { toFun := fun x ↦ deck • x
      invFun := fun x ↦ deck⁻¹ • x
      left_inv := inv_smul_smul deck
      right_inv := smul_inv_smul deck
      contMDiff_toFun := hdeck_smooth deck
      contMDiff_invFun := hdeck_smooth deck⁻¹ }
  refine ⟨deckMap, fun _ ↦ rfl, ?_⟩
  intro x u v
  have hbase (y : X) : proj (deckMap y) = proj y := hproj.map_smul deck
  have hdeck : MDifferentiableAt I I deckMap x :=
    (deckMap.contMDiff x).mdifferentiableAt (by norm_num)
  have hcomp : proj ∘ deckMap = proj := funext hbase
  have hderiv : (show E →L[ℝ] E from mfderiv I I proj (deckMap x)) ∘L
      (show E →L[ℝ] E from mfderiv I I deckMap x) = (show E →L[ℝ] E from mfderiv I I proj x) :=
    (mfderiv_comp x ((hsmooth (deckMap x)).mdifferentiableAt (by norm_num)) hdeck).symm.trans
      (congrArg (fun f : X → M ↦ (show E →L[ℝ] E from mfderiv I I f x)) hcomp)
  calc
    _ = K.openData.pair.metric.inner (proj (deckMap x))
        (mfderiv I I proj (deckMap x) (mfderiv I I deckMap x u))
        (mfderiv I I proj (deckMap x) (mfderiv I I deckMap x v)) := hmetric _ _ _
    _ = K.openData.pair.metric.inner (proj x) (mfderiv I I proj x u) (mfderiv I I proj x v) := by
      rw [show proj (deckMap x) = proj x from hproj.map_smul deck]
      exact congrArg₂ (K.openData.pair.metric.inner (proj x) · ·)
        (DFunLike.congr_fun hderiv u) (DFunLike.congr_fun hderiv v)
    _ = _ := (hmetric x u v).symm

lemma shellCrossing_deck_countable (hproj : IsQuotientCoveringMap proj G) (x : X) : Countable G := by
  have : DiscreteTopology (proj ⁻¹' {proj x}) :=
    ((hproj.isCoveringMap proj G) (proj x)).discreteTopology_fiber
  have : Countable (proj ⁻¹' {proj x}) := countable_of_Lindelof_of_discrete
  exact (hproj.fiberEquivGroup ⟨x, rfl⟩).symm.injective.countable

open Filter in
lemma shellCrossing_circleTwist {Y : Type*} [MetricSpace Y] (isometry : Y ≃ᵢ Y)
    {curve continuousCurve : ℝ → Y} (hcont : Continuous continuousCurve)
    (hcurve : continuousCurve =ᵐ[volume] curve)
    (htwist : ∀ t, curve (t + 2 * Real.pi) = isometry (curve t)) :
    continuousCurve (2 * Real.pi) = isometry (continuousCurve 0) := by
  have hpreserve := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi)
  have hshift := hpreserve.quasiMeasurePreserving.ae_eq_comp hcurve
  have heq : (fun t ↦ continuousCurve (t + 2 * Real.pi)) =ᵐ[volume]
      (fun t ↦ isometry (continuousCurve t)) := by
    filter_upwards [hshift, hcurve] with t h₁ h₂
    exact h₁.trans ((htwist t).trans (congrArg isometry h₂.symm))
  have hpointwise := Measure.eq_of_ae_eq heq
    (hcont.comp (continuous_id.add continuous_const)) (isometry.continuous.comp hcont)
  simpa only [zero_add] using congrFun hpointwise (0 : ℝ)

open Filter in
lemma shellCrossing_circleSpeed {Y : Type*} [MetricSpace Y] (isometry : Y ≃ᵢ Y)
    {curve : ℝ → Y} (hcurve : IsACTwistedCircleMap isometry curve) (density : ℝ → ℝ)
    (hspeed : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi)),
      Tendsto (fun h : ℝ ↦ dist (curve (t + h)) (curve t) / |h|) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (density t)))) :
    ENNReal.ofReal (circleEnergy isometry) ≤
      ∫⁻ t in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (density t) := by
  refine (circleEnergy_le_twistedCircleMapEnergy isometry hcurve).trans ?_
  unfold twistedCircleMapEnergy
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply lintegral_mono_ae
  filter_upwards [hspeed, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hmem
  have hsub : Tendsto (fun s : ℝ ↦ s - t) (𝓝[≠] t) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ s - t) := continuous_id.sub continuous_const
      have htendsto : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 (t - t)) := hc.continuousAt
      simpa only [sub_self] using htendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := ({t} : Set ℝ)ᶜ)] with s hs
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_ne_zero] using hs
  have hend : Tendsto (fun s ↦ edist (curve s) (curve t) / edist s t) (𝓝[≠] t)
      (𝓝 (ENNReal.ofReal (Real.sqrt (density t)))) := by
    refine (((ENNReal.continuous_ofReal.continuousAt.tendsto).comp ht).comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := t) (s := ({t} : Set ℝ)ᶜ)] with s hs
    have hdiff : s ≠ t := hs
    simp only [Function.comp_apply, edist_dist, Real.dist_eq]
    rw [show t + (s - t) = s by ring, ENNReal.ofReal_div_of_pos (abs_pos.mpr (sub_ne_zero.mpr hdiff))]
  have hfilter : 𝓝[Set.Icc (0 : ℝ) (2 * Real.pi) \ {t}] t = 𝓝[≠] t := by
    rw [Set.sdiff_eq, nhdsWithin_inter_of_mem]
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)
  rw [hfilter, hend.limsup_eq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt']
  rcases le_total 0 (density t) with hpos | hneg
  · simp [max_eq_left hpos]
  · simp [max_eq_right hneg, ENNReal.ofReal_eq_zero.mpr hneg]

section
open TopologicalSpace Filter

variable {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y W : Type*} [EMetricSpace Y] [EMetricSpace W] [ChartedSpace A Y] [ChartedSpace D W]
  [RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, A) y)]
  [RiemannianBundle (fun w : W ↦ TangentSpace 𝓘(ℝ, D) w)]

lemma shellCrossing_c1_diffeomorph_distance (φ : Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, D) Y W 1)
    (hmetric : ∀ (point : Y) (left right : TangentSpace 𝓘(ℝ, A) point),
      inner ℝ (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point left)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point right) = inner ℝ left right)
    (left right : Y) : riemannianEDist 𝓘(ℝ, D) (φ left) (φ right) =
      riemannianEDist 𝓘(ℝ, A) left right := by
  have hnorm (point : Y) (vec : TangentSpace 𝓘(ℝ, A) point) :
      ‖mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point vec‖ = ‖vec‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hmetric]
  have hinv (point : W) (vec : TangentSpace 𝓘(ℝ, D) point) :
      ‖mfderiv 𝓘(ℝ, D) 𝓘(ℝ, A) φ.symm point vec‖ = ‖vec‖ := by
    obtain ⟨point, rfl⟩ := φ.surjective point
    let inverseVec : A := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, A) φ.symm (φ point) vec
    let normAt (y : Y) : A → ℝ := @norm (TangentSpace 𝓘(ℝ, A) y) inferInstance
    change normAt (φ.symm (φ point)) inverseVec = _
    rw [φ.symm_apply_apply]
    calc
      _ = ‖mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point inverseVec‖ := (hnorm point _).symm
      _ = _ := by
        dsimp only [inverseVec]
        rw [Diffeomorph.mfderiv_apply_mfderiv_symm_apply φ (by norm_num)]
  have hforward := TauCeti.Manifold.riemannianEDist_le_mul φ.contMDiff
    (C := 1) one_ne_zero (fun point vec ↦ by rw [hnorm, NNReal.coe_one, one_mul]) left right
  have hbackward := TauCeti.Manifold.riemannianEDist_le_mul φ.symm.contMDiff
    (C := 1) one_ne_zero (fun point vec ↦ by rw [hinv, NNReal.coe_one, one_mul]) (φ left) (φ right)
  simp only [ENNReal.coe_one, one_mul, φ.symm_apply_apply] at hforward hbackward
  exact le_antisymm hforward hbackward

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace in
set_option maxHeartbeats 1000000 in
lemma shellCrossing_chart_lipschitz [IsManifold 𝓘(ℝ, A) 1 Y]
    [IsContinuousRiemannianBundle A (fun y : Y ↦ TangentSpace 𝓘(ℝ, A) y)]
    [IsRiemannianManifold 𝓘(ℝ, A) Y] (point : Y) :
    ∃ U : Set Y, IsOpen U ∧ point ∈ U ∧ U ⊆ (chartAt A point).source ∧
      ∃ L : NNReal, LipschitzOnWith L (extChartAt 𝓘(ℝ, A) point : Y → A) U := by
  let I := 𝓘(ℝ, A)
  let coord : Y → A := extChartAt I point
  obtain ⟨bound, _, hbound⟩ := eventually_eNorm_mfderiv_extChartAt_lt I point
  let differential (y : Y) : TangentSpace I y →L[ℝ] A := mfderiv I I coord y
  let good := {y | ‖differential y‖ₑ < (bound : ℝ≥0∞)} ∩
    (chartAt A point).source
  have hgood : good ∈ 𝓝 point := inter_mem hbound (chart_source_mem_nhds A point)
  obtain ⟨radius, hradius, hrad⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hgood
  let small : ℝ≥0∞ := (radius : ℝ≥0∞) / 8
  have hsmall : 0 < small := ENNReal.div_pos (by exact_mod_cast hradius.ne') (by norm_num)
  have hsmallSize : 8 * small = (radius : ℝ≥0∞) := by
    exact ENNReal.mul_div_cancel' (by simp) (by simp)
  have hsmallLt : small < (radius : ℝ≥0∞) := by
    apply (ENNReal.div_lt_iff (Or.inl (by norm_num : (8 : ℝ≥0∞) ≠ 0)) (Or.inl (by norm_num))).2
    simpa only [mul_one] using ENNReal.mul_lt_mul_right
      (by exact_mod_cast hradius.ne' : (radius : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
      (by norm_num : (1 : ℝ≥0∞) < 8)
  let U := Metric.eball point small
  have hU : U ⊆ (chartAt A point).source := by
    intro y hy
    exact (hrad (by simpa only [Set.mem_setOf_eq, IsRiemannianManifold.out (I := I)] using
      (Metric.mem_eball'.mp hy).trans hsmallLt)).2
  refine ⟨U, Metric.isOpen_eball, Metric.mem_eball_self hsmall, hU, 2 * bound, ?_⟩
  intro left hl right hr
  by_cases heq : left = right
  · simp [heq]
  have hleft := Metric.mem_eball'.mp hl
  have hright := Metric.mem_eball'.mp hr
  have hdist : edist left right < small + small :=
    (edist_triangle left point right).trans_lt (ENNReal.add_lt_add
      (by simpa only [edist_comm left] using hleft) hright)
  have hfinite : edist left right ≠ ⊤ := hdist.ne_top
  have hpos : edist left right ≠ 0 := fun hzero ↦ heq (edist_eq_zero.mp hzero)
  have hshort : riemannianEDist I left right < 2 * edist left right := by
    rw [← IsRiemannianManifold.out (I := I)]
    simpa only [one_mul] using ENNReal.mul_lt_mul_left hpos hfinite (by norm_num : (1 : ℝ≥0∞) < 2)
  obtain ⟨path, hstart, hend, hpath, hlength⟩ := exists_lt_of_riemannianEDist_lt hshort
  have hpathGood (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : path t ∈ good := by
    apply hrad
    change riemannianEDist I point (path t) < (radius : ℝ≥0∞)
    rw [← IsRiemannianManifold.out (I := I)]
    have hlength' : edist left (path t) ≤ pathELength I path 0 1 := by
      rw [← hstart]
      exact (TauCeti.IsRiemannianManifold.edist_le_pathELength
        (hpath.mono (Set.Icc_subset_Icc_right ht.2)) ht.1).trans
          (pathELength_mono le_rfl ht.2)
    calc
      _ ≤ edist point left + pathELength I path 0 1 := (edist_triangle _ left _).trans
        (by gcongr)
      _ < small + 2 * edist left right := ENNReal.add_lt_add
        (by simpa only [edist_comm point left] using hleft) hlength
      _ ≤ 8 * small := by
        calc
          _ ≤ small + 2 * (small + small) := by gcongr
          _ = 5 * small := by ring
          _ ≤ _ := by gcongr; norm_num
      _ = (radius : ℝ≥0∞) := hsmallSize
  have hsmooth : ContMDiffOn I I 1 coord (chartAt A point).source := contMDiffOn_extChartAt
  have hcomp : ContDiffOn ℝ 1 (coord ∘ path) (Set.Icc (0 : ℝ) 1) :=
    contMDiffOn_iff_contDiffOn.mp (hsmooth.comp hpath (fun t ht ↦ (hpathGood t ht).2))
  have hsub := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hcomp zero_le_one
  simp only [Function.comp_apply, hstart, hend] at hsub
  rw [← restrict_Ioo_eq_restrict_Icc] at hsub
  have hest : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖derivWithin (coord ∘ path) (Set.Icc 0 1) t‖ₑ) ≤
      (bound : ℝ≥0∞) * pathELength I path 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hcompDeriv : (fderiv ℝ (coord ∘ path) t) 1 =
        (mfderiv I I coord (path t)) (mfderiv 𝓘(ℝ, ℝ) I path t 1) := by
      have hchain := mfderiv_comp t (mdifferentiableAt_extChartAt (hpathGood t ⟨ht.1.le, ht.2.le⟩).2)
        ((hpath.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)
      exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := coord ∘ path) (x := t)) 1).symm.trans
        (DFunLike.congr_fun hchain 1)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), ← fderiv_apply_one_eq_deriv, hcompDeriv]
    exact (ContinuousLinearMap.le_opENorm
      (mfderiv I I coord (path t) : TangentSpace I (path t) →L[ℝ] A) _).trans
      (by
        have hh := (hpathGood t ⟨ht.1.le, ht.2.le⟩).1
        change ‖differential (path t)‖ₑ < _ at hh
        gcongr <;> exact hh.le)
  calc
    edist (coord left) (coord right) = ‖coord right - coord left‖ₑ := by
      rw [edist_comm, eDist_eq_eNorm_sub]
    _ ≤ (bound : ℝ≥0∞) * pathELength I path 0 1 := hsub.trans hest
    _ ≤ (↑(2 * bound) : ℝ≥0∞) * edist left right := by
      push_cast
      rw [mul_comm (2 : ℝ≥0∞) (bound : ℝ≥0∞), mul_assoc]
      gcongr

open scoped TauCeti in
lemma shellCrossing_smallBall_subtype [IsRiemannianManifold 𝓘(ℝ, A) Y] (U : TopologicalSpace.Opens Y)
    (left right : U) {radius : ℝ≥0∞} (hball : Metric.eball (left : Y) radius ⊆ U) :
    riemannianEDist 𝓘(ℝ, A) left right < radius ↔ edist (left : Y) right < radius := by
  constructor
  · intro h
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, A)) (M := Y)]
    exact (U.riemannianEDist_le_riemannianEDist_subtype left right).trans_lt h
  · intro h
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, A)) (M := Y)] at h
    obtain ⟨path, hstart, hend, hpath, hlength⟩ := exists_lt_of_riemannianEDist_lt h
    have hmapped (time : ℝ) (htime : time ∈ Set.Icc (0 : ℝ) 1) : path time ∈ U := by
      apply hball
      rw [Metric.mem_eball, ← hstart, edist_comm]
      have hshort := hpath.mono (Set.Icc_subset_Icc_right htime.2)
      exact ((TauCeti.IsRiemannianManifold.edist_le_pathELength hshort htime.1).trans
        (pathELength_mono (le_refl _) htime.2)).trans_lt hlength
    let lifted : ℝ → U := fun time ↦ if ht : time ∈ Set.Icc (0 : ℝ) 1 then
      ⟨path time, hmapped time ht⟩ else left
    have heq : Set.EqOn ((Subtype.val : U → Y) ∘ lifted) path (Set.Icc 0 1) := by
      intro time ht
      simp only [Function.comp_apply, lifted, ht, ↓reduceDIte]
    have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, A) 1 lifted (Set.Icc 0 1) := fun time ht ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp
        ((hpath time ht).congr_of_mem heq ht)
    have hstart' : lifted 0 = left := Subtype.ext ((heq (by simp : (0 : ℝ) ∈ Set.Icc 0 1)).trans hstart)
    have hend' : lifted 1 = right := Subtype.ext ((heq (by simp : (1 : ℝ) ∈ Set.Icc 0 1)).trans hend)
    refine (riemannianEDist_le_pathELength hsmooth hstart' hend' zero_le_one).trans_lt ?_
    rw [TauCeti.Manifold.pathELength_subtypeVal_comp, pathELength_congr heq]
    exact hlength

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ, A) 1 Y] [IsRiemannianManifold 𝓘(ℝ, A) Y]
  [IsContinuousRiemannianBundle A (fun y : Y ↦ TangentSpace 𝓘(ℝ, A) y)]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
  [IsManifold 𝓘(ℝ, D) 1 W] [IsRiemannianManifold 𝓘(ℝ, D) W]
  [IsContinuousRiemannianBundle D (fun w : W ↦ TangentSpace 𝓘(ℝ, D) w)]

lemma shellCrossing_volume_openSubtype (U : TopologicalSpace.Opens Y) :
    MeasurePreserving (Subtype.val : U → Y) (riemannianVolume 𝓘(ℝ, A) U)
      ((riemannianVolume 𝓘(ℝ, A) Y).restrict U) := by
  let I := 𝓘(ℝ, A)
  have hmeas : MeasurableEmbedding (Subtype.val : U → Y) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  refine ⟨hmeas.measurable, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply hmeas.measurable hT, Measure.restrict_apply hT,
    ← riemannianVolume_image_of_inner_mfderiv (I := I) (I' := I)
      (hmeas.measurable hT) Subtype.val_injective.injOn]
  · congr 1
    exact Set.image_preimage_eq_inter_range.trans (by rw [Subtype.range_coe])
  · intro y _ left right
    exact ((inferInstance : RiemannianBundle (fun y : Y ↦ TangentSpace I y)).g
      |>.restrictOpenTangentSpace_inner_mfderiv_subtype_val U y left right).symm

open scoped TauCeti in
lemma shellCrossing_approx_openSubtype {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    (U : TopologicalSpace.Opens Y) {V : Set Y} (hV : MeasurableSet V) (f : Y → Q)
    (point : U) (r : NNReal) (hball : Metric.eball (point : Y) (r : ℝ≥0∞) ⊆ U) :
    ksApproxEnergyDensity 𝓘(ℝ, A) (Subtype.val ⁻¹' V) (f ∘ Subtype.val : U → Q) r point =
      ksApproxEnergyDensity 𝓘(ℝ, A) V f r (point : Y) := by
  let I := 𝓘(ℝ, A)
  let val : U → Y := Subtype.val
  let ball := Metric.eball (point : Y) (r : ℝ≥0∞) ∩ V
  have hmeas : MeasurableSet ball := Metric.isOpen_eball.measurableSet.inter hV
  have hembed : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have hpreserve := (shellCrossing_volume_openSubtype (A := A) U).restrict_preimage hmeas
  have hrestrict : ((riemannianVolume I Y).restrict U).restrict ball =
      (riemannianVolume I Y).restrict ball :=
    Measure.restrict_restrict_of_subset (Set.inter_subset_left.trans hball)
  change MeasurePreserving val ((riemannianVolume I U).restrict (val ⁻¹' ball)) _ at hpreserve
  rw [hrestrict] at hpreserve
  have hint := hpreserve.lintegral_comp_emb hembed (fun w ↦ edist (f (point : Y)) (f w) ^ 2)
  have hmass := hpreserve.measure_preimage (MeasurableSet.univ : MeasurableSet (Set.univ : Set Y)).nullMeasurableSet
  simp only [Set.preimage_univ, Measure.restrict_apply_univ] at hmass
  have hpre : val ⁻¹' ball = {y | riemannianEDist I point y < (r : ℝ≥0∞)} ∩ val ⁻¹' V := by
    ext y
    change (edist (y : Y) point < (r : ℝ≥0∞) ∧ val y ∈ V) ↔
      (riemannianEDist I point y < (r : ℝ≥0∞) ∧ val y ∈ V)
    rw [edist_comm (y : Y), shellCrossing_smallBall_subtype U point y hball]
  have hb : ball = {y | riemannianEDist I (point : Y) y < (r : ℝ≥0∞)} ∩ V := by
    ext y
    change (edist y (point : Y) < (r : ℝ≥0∞) ∧ y ∈ V) ↔
      (riemannianEDist I (point : Y) y < (r : ℝ≥0∞) ∧ y ∈ V)
    rw [edist_comm y, IsRiemannianManifold.out (I := I)]
  rw [hpre, hb] at hmass hint
  unfold ksApproxEnergyDensity
  dsimp only [val, I] at hmass hint
  simp only [Function.comp_apply]
  rw [hmass, hint]

lemma shellCrossing_approx_changeOfVariables {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    {T : Set W} {f : W → Q} {point : Y} {r : NNReal} {φ : Y → W}
    (hembed : MeasurableEmbedding φ)
    (hfinrank : Module.finrank ℝ A = Module.finrank ℝ D)
    (hball : φ ⁻¹' {w | riemannianEDist 𝓘(ℝ, D) (φ point) w < (r : ℝ≥0∞)} =
      {y | riemannianEDist 𝓘(ℝ, A) point y < (r : ℝ≥0∞)})
    (hT : MeasurableSet T)
    (hvolume : MeasurePreserving φ (riemannianVolume 𝓘(ℝ, A) Y)
      (riemannianVolume 𝓘(ℝ, D) W)) :
    ksApproxEnergyDensity 𝓘(ℝ, A) (φ ⁻¹' T) (f ∘ φ) r point =
      ksApproxEnergyDensity 𝓘(ℝ, D) T f r (φ point) := by
  let ballW := {w : W | riemannianEDist 𝓘(ℝ, D) (φ point) w < (r : ℝ≥0∞)} ∩ T
  have hmeas : MeasurableSet ballW := by
    change MeasurableSet ({w | riemannianEDist 𝓘(ℝ, D) (φ point) w < (r : ℝ≥0∞)} ∩ T)
    have heq : {w | riemannianEDist 𝓘(ℝ, D) (φ point) w < (r : ℝ≥0∞)} =
        Metric.eball (φ point) (r : ℝ≥0∞) := by
      ext w
      rw [Set.mem_ofPred_eq, Metric.mem_eball', IsRiemannianManifold.out (I := 𝓘(ℝ, D))]
    rw [heq]
    exact Metric.isOpen_eball.measurableSet.inter hT
  have hrestrict := hvolume.restrict_preimage hmeas
  have hmass : riemannianVolume 𝓘(ℝ, A) Y (φ ⁻¹' ballW) =
      riemannianVolume 𝓘(ℝ, D) W ballW := hvolume.measure_preimage hmeas.nullMeasurableSet
  have hint := hrestrict.lintegral_comp_emb hembed (fun w ↦ edist (f (φ point)) (f w) ^ 2)
  have hballY : φ ⁻¹' ballW =
      {y | riemannianEDist 𝓘(ℝ, A) point y < (r : ℝ≥0∞)} ∩ φ ⁻¹' T := by
    change φ ⁻¹' ({w | riemannianEDist 𝓘(ℝ, D) (φ point) w < (r : ℝ≥0∞)} ∩ T) = _
    rw [Set.preimage_inter, hball]
  rw [hballY] at hmass hint
  unfold ksApproxEnergyDensity
  simp only [Function.comp_apply, hfinrank]
  rw [hmass, hint]

lemma shellCrossing_locallyFinite_comp_of_approx {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    {U : Set Y} {V : Set W} {f : W → Q} {φ : Y → W} (hU : IsOpen U)
    (hembed : MeasurableEmbedding φ) (hcont : ContinuousOn φ U) (hUV : Set.MapsTo φ U V)
    (hmap : MeasurePreserving φ ((riemannianVolume 𝓘(ℝ, A) Y).restrict U)
      ((riemannianVolume 𝓘(ℝ, D) W).restrict V))
    (hfinrank : Module.finrank ℝ A = Module.finrank ℝ D)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, D) V f)
    (happrox : ∀ K : Set Y, IsCompact K → K ⊆ U → ∃ δ : NNReal, 0 < δ ∧
      ∀ r : NNReal, 0 < r → r < δ → ∀ point ∈ K,
        ksApproxEnergyDensity 𝓘(ℝ, A) U (f ∘ φ) r point =
          ksApproxEnergyDensity 𝓘(ℝ, D) V f r (φ point)) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, A) U (f ∘ φ) := by
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, D)
  let μ := riemannianVolume I Y
  let ν := riemannianVolume J W
  refine ⟨hU, (hmap.aestronglyMeasurable_comp_iff hembed).mpr hf.2.1, ?_⟩
  intro K hK hKU
  have hφK : φ '' K ⊆ V := Set.image_subset_iff.mpr (hKU.trans hUV)
  have hKmap := hmap.restrict_image_emb hembed K
  rw [Measure.restrict_restrict_of_subset hKU, Measure.restrict_restrict_of_subset hφK] at hKmap
  obtain ⟨hL2, bound, hbound, ε, hε, henergy⟩ :=
    hf.2.2 (φ '' K) (hK.image_of_continuousOn (hcont.mono hKU)) hφK
  refine ⟨fun target ↦ (hKmap.lintegral_comp_emb hembed (fun point ↦ edist (f point) target ^ 2)).trans_lt
    (hL2 target), ?_⟩
  obtain ⟨δ, hδ, hapeq⟩ := happrox K hK hKU
  refine ⟨bound, hbound, min ε δ, lt_min hε hδ, fun r hr hlt ↦ ?_⟩
  let rawY (point : Y) :=
    let ball := {y | riemannianEDist I point y < (r : ℝ≥0∞)} ∩ U
    (∫⁻ y in ball, edist (f (φ point)) (f (φ y)) ^ 2 ∂μ) / ((r : ℝ≥0∞) ^ 2 * μ ball)
  let rawW (point : W) :=
    let ball := {w | riemannianEDist J point w < (r : ℝ≥0∞)} ∩ V
    (∫⁻ w in ball, edist (f point) (f w) ^ 2 ∂ν) / ((r : ℝ≥0∞) ^ 2 * ν ball)
  have heq : Set.EqOn rawY (rawW ∘ φ) K := by
    intro point hpoint
    have he := hapeq r hr (hlt.trans_le (min_le_right _ _)) point hpoint
    unfold ksApproxEnergyDensity at he
    rw [hfinrank] at he
    exact (ENNReal.mul_right_inj (by positivity : (Module.finrank ℝ D : ℝ≥0∞) + 2 ≠ 0)
      (by finiteness)).mp he
  change (∫⁻ point in K, rawY point ∂μ) ≤ bound
  rw [setLIntegral_congr_fun hK.measurableSet heq]
  exact (hKmap.lintegral_comp_emb hembed rawW).trans_le
    (henergy r hr (hlt.trans_le (min_le_left _ _)))

lemma shellCrossing_weakLimitLocal {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    [IsCATZeroSpace Q] [Nonempty Q] [LocallyCompactSpace Y]
    {U : Set Y} {f : Y → Q} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) U f)
    {test : Y → ℝ} (htest : Continuous test) (htestc : HasCompactSupport test)
    (hsupp : tsupport test ⊆ U) :
    Tendsto (fun r : NNReal ↦ ∫ x, test x ∂(((riemannianVolume 𝓘(ℝ, A) Y).restrict U).withDensity
        (ksApproxEnergyDensity 𝓘(ℝ, A) U f r))) (𝓝[>] (0 : NNReal))
      (𝓝 (∫ x, test x ∂(((riemannianVolume 𝓘(ℝ, A) Y).restrict U).withDensity
        (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, A) hf x))))) := by
  let I := 𝓘(ℝ, A)
  let μ := riemannianVolume I Y
  let support := tsupport test
  have hsc : IsCompact support := htestc
  have hsm : MeasurableSet support := by
    change MeasurableSet (closure (Function.support test))
    exact isClosed_closure.measurableSet
  obtain ⟨neigh, hneigh, hsubn, hnc⟩ := exists_isOpen_superset_and_isCompact_closure hsc
  obtain ⟨V, hV, hsV, hVc⟩ := hsc.exists_isOpen_closure_subset
    ((hneigh.inter hf.1).mem_nhdsSet.mpr (Set.subset_inter hsubn hsupp))
  have hVU : closure V ⊆ U := hVc.trans Set.inter_subset_right
  have hcompact : IsCompact (closure V) := hnc.of_isClosed_subset isClosed_closure
    (hVc.trans (Set.inter_subset_left.trans subset_closure))
  have hlocal : HasLocallyFiniteKSEnergy I V f :=
    HasLocallyFiniteKSEnergy.restrict I hf hV (subset_closure.trans hVU)
  have habout := ksEnergyDensity_restrict I hf hV (subset_closure.trans hVU)
  have hfinite : HasFiniteKSEnergy I V f := by
    refine ⟨hlocal, ?_, ?_⟩
    · have heq : ksEnergy I hlocal V = ksEnergy I hf V := by
        apply lintegral_congr_ae
        filter_upwards [habout] with x hx
        exact congrArg ENNReal.ofReal hx
      rw [heq]
      exact ksEnergy_lt_top_of_locallyFinite I hf hV hcompact hVU
    · obtain ⟨target⟩ := ‹Nonempty Q›
      exact ⟨target, (lintegral_mono_set subset_closure).trans_lt ((hf.2.2 _ hcompact hVU).1 target)⟩
  have hcut (weight : Y → ℝ≥0∞) (T : Set Y) (hST : support ⊆ T) :
      (∫ x, test x ∂((μ.restrict T).withDensity weight)) =
        ∫ x, test x ∂((μ.restrict support).withDensity weight) := by
    calc
      _ = ∫ x in support, test x ∂((μ.restrict T).withDensity weight) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport hx).symm
      _ = _ := by rw [restrict_withDensity hsm, Measure.restrict_restrict_of_subset hST]
  have hlimit := ksEnergyDensity_weakLimit I hfinite test htest htestc hsV
  have hwhere : (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hfinite.localEnergy x)) =ᵐ[μ.restrict support]
      (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hf x)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsV habout] with x hx
    exact congrArg ENNReal.ofReal hx
  have heq : (∫ x, test x ∂((μ.restrict V).withDensity (fun x ↦ ENNReal.ofReal
      (ksEnergyDensity I hfinite.localEnergy x)))) =
      ∫ x, test x ∂((μ.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hf x))) := by
    rw [hcut _ V hsV, hcut _ U hsupp, withDensity_congr_ae hwhere]
  rw [heq] at hlimit
  refine hlimit.congr' ?_
  obtain ⟨δ, hδ, hδV⟩ := hsc.exists_thickening_subset_open hV hsV
  have hδpos : 0 < δ.toNNReal := Real.toNNReal_pos.mpr hδ
  filter_upwards [self_mem_nhdsWithin (a := (0 : NNReal)) (s := Set.Ioi 0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδpos)] with r hr hrδ
  rw [hcut _ V hsV, hcut _ U hsupp]
  have happr : ksApproxEnergyDensity I V f r =ᵐ[μ.restrict support]
      ksApproxEnergyDensity I U f r := by
    filter_upwards [ae_restrict_mem (μ := μ) hsm] with point hpoint
    have hball : {y | riemannianEDist I point y < (r : ℝ≥0∞)} ⊆ V := by
      intro y hy
      apply hδV
      refine (Metric.mem_thickening_iff_exists_edist_lt support y).mpr ⟨point, hpoint, ?_⟩
      rw [edist_comm, IsRiemannianManifold.out (I := I)]
      change riemannianEDist I point y < (δ.toNNReal : ℝ≥0∞)
      exact (show riemannianEDist I point y < (r : ℝ≥0∞) from hy).trans
        (ENNReal.coe_lt_coe.mpr hrδ)
    exact ksApproxEnergyDensity_eq_of_eqOn_ball I hr hball
      (hball.trans (subset_closure.trans hVU)) (fun _ _ ↦ rfl)
  rw [withDensity_congr_ae happr]

end

open Filter in
lemma shellCrossing_measure_eq_on_open {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    {μ ν : Measure Y} {U : Set Y} (hU : IsOpen U)
    (hμ : ∀ K, IsCompact K → K ⊆ U → μ K < ⊤)
    (hν : ∀ K, IsCompact K → K ⊆ U → ν K < ⊤)
    (htest : ∀ test : Y → ℝ, Continuous test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, test x ∂μ) = ∫ x, test x ∂ν) : μ.restrict U = ν.restrict U := by
  let val : U → Y := Subtype.val
  letI : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  letI : IsFiniteMeasureOnCompacts (μ.comap val) := ⟨fun K hK ↦ by
    rw [(MeasurableEmbedding.subtype_coe hU.measurableSet).comap_apply]
    exact hμ _ (hK.image continuous_subtype_val) (Subtype.coe_image_subset U _)⟩
  letI : IsFiniteMeasureOnCompacts (ν.comap val) := ⟨fun K hK ↦ by
    rw [(MeasurableEmbedding.subtype_coe hU.measurableSet).comap_apply]
    exact hν _ (hK.image continuous_subtype_val) (Subtype.coe_image_subset U _)⟩
  have heq : μ.comap val = ν.comap val := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun test ↦ ?_
    let extension : Y → ℝ := val.extend test 0
    let compact := val '' tsupport (test : U → ℝ)
    have hcompact : IsCompact compact := test.hasCompactSupport.image continuous_subtype_val
    have hsub : compact ⊆ U := Subtype.coe_image_subset U _
    have happly (x : U) : extension (val x) = test x := Subtype.val_injective.extend_apply _ _ _
    have hzero (x : Y) (hx : x ∉ compact) : extension x = 0 := by
      by_cases h : x ∈ U
      · change extension (val ⟨x, h⟩) = 0
        rw [happly]
        exact image_eq_zero_of_notMem_tsupport fun ht ↦ hx ⟨⟨x, h⟩, ht, rfl⟩
      · exact Function.extend_apply' _ _ _ (fun ⟨point, hpoint⟩ ↦ h (hpoint ▸ point.property))
    have hcont : Continuous extension := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ U
      · rw [ContinuousAt, ← hU.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩,
          tendsto_map'_iff]
        change Tendsto (extension ∘ val) (𝓝 (⟨x, hx⟩ : U)) (𝓝 (extension (val ⟨x, hx⟩)))
        rw [show extension ∘ val = test from funext happly, happly]
        exact test.continuous.continuousAt
      · have hz : extension =ᶠ[𝓝 x] (fun _ ↦ 0) := by
          have hx' : x ∉ compact := fun ht ↦ hx (hsub ht)
          filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds hx']
            with y hy
          exact hzero y hy
        exact continuousAt_const.congr hz.symm
    have hsupp : tsupport extension ⊆ compact := by
      apply closure_minimal _ hcompact.isClosed
      intro x hx
      by_contra hn
      exact hx (hzero x hn)
    have hlocal := htest extension hcont (hcompact.of_isClosed_subset isClosed_closure hsupp)
      (hsupp.trans hsub)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (fun x hx ↦ hzero x (fun ht ↦ hx (hsub ht))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (μ := ν)
        (fun x hx ↦ hzero x (fun ht ↦ hx (hsub ht))),
      ← integral_subtype_comap hU.measurableSet, ← integral_subtype_comap hU.measurableSet] at hlocal
    change (∫ x : U, extension (val x) ∂μ.comap val) =
      (∫ x : U, extension (val x) ∂ν.comap val) at hlocal
    simpa only [happly] using hlocal
  rw [← map_comap_subtype_coe hU.measurableSet, ← map_comap_subtype_coe hU.measurableSet, heq]

lemma shellCrossing_map_withDensity {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure Y} {ν : Measure W} {φ : Y → W}
    (hembed : MeasurableEmbedding φ) (hmap : MeasurePreserving φ μ ν)
    (weight : W → ℝ≥0∞) : Measure.map φ (μ.withDensity (weight ∘ φ)) = ν.withDensity weight := by
  ext T hT
  rw [Measure.map_apply hembed.measurable hT, withDensity_apply _ (hembed.measurable hT),
    withDensity_apply _ hT]
  exact (hmap.restrict_preimage hT).lintegral_comp_emb hembed weight

section
open Filter

variable {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y W : Type*} [EMetricSpace Y] [EMetricSpace W]
  [LocallyCompactSpace Y] [LocallyCompactSpace W]
  [ChartedSpace A Y] [ChartedSpace D W]
  [RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, A) y)]
  [RiemannianBundle (fun w : W ↦ TangentSpace 𝓘(ℝ, D) w)]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ, A) 1 Y] [IsRiemannianManifold 𝓘(ℝ, A) Y]
  [IsContinuousRiemannianBundle A (fun y : Y ↦ TangentSpace 𝓘(ℝ, A) y)]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
  [IsManifold 𝓘(ℝ, D) 1 W] [IsRiemannianManifold 𝓘(ℝ, D) W]
  [IsContinuousRiemannianBundle D (fun w : W ↦ TangentSpace 𝓘(ℝ, D) w)]
  {Q : Type*} [MetricSpace Q] [CompleteSpace Q] [IsCATZeroSpace Q]

lemma shellCrossing_ksEnergyMeasure_finiteOn {U : Set Y} {f : Y → Q}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) U f) {T : Set Y} (hT : IsCompact T) (hTU : T ⊆ U) :
    (((riemannianVolume 𝓘(ℝ, A) Y).restrict U).withDensity
      (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, A) hf x))) T < ⊤ := by
  let I := 𝓘(ℝ, A)
  obtain ⟨V, hV, hTV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hT
  obtain ⟨O, hO, hTO, hOU⟩ := hT.exists_isOpen_closure_subset
    ((hV.inter hf.1).mem_nhdsSet.mpr (Set.subset_inter hTV hTU))
  have hcompact : IsCompact (closure O) := hVc.of_isClosed_subset isClosed_closure
    (hOU.trans (Set.inter_subset_left.trans subset_closure))
  rw [withDensity_apply _ hT.measurableSet, Measure.restrict_restrict_of_subset hTU]
  exact (lintegral_mono_set hTO).trans_lt
    (ksEnergy_lt_top_of_locallyFinite I hf hO hcompact (hOU.trans Set.inter_subset_right))

lemma shellCrossing_energyMeasure_map_of_localApprox [Nonempty Q]
    {U : Set Y} {V : Set W} {f : W → Q} {φ : Y → W}
    (hembed : MeasurableEmbedding φ) (hcont : Continuous φ) (hUV : Set.MapsTo φ U V)
    (hcompact : ∀ K : Set W, IsCompact K → K ⊆ V → IsCompact (φ ⁻¹' K))
    (hpre : φ ⁻¹' V ⊆ U)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, D) V f)
    (hcomp : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) U (f ∘ φ))
    (hmap : MeasurePreserving φ ((riemannianVolume 𝓘(ℝ, A) Y).restrict U)
      ((riemannianVolume 𝓘(ℝ, D) W).restrict V))
    (happrox : ∀ K : Set Y, IsCompact K → K ⊆ U → ∃ δ : NNReal, 0 < δ ∧
      ∀ r : NNReal, 0 < r → r < δ → ∀ point ∈ K,
        ksApproxEnergyDensity 𝓘(ℝ, A) U (f ∘ φ) r point =
          ksApproxEnergyDensity 𝓘(ℝ, D) V f r (φ point)) :
    Measure.map φ (((riemannianVolume 𝓘(ℝ, A) Y).restrict U).withDensity
      (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, A) hcomp x))) =
      ((riemannianVolume 𝓘(ℝ, D) W).restrict V).withDensity
        (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, D) hf x)) := by
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, D)
  let μ := (riemannianVolume I Y).restrict U
  let ν := (riemannianVolume J W).restrict V
  let energyY := μ.withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hcomp x))
  let energyW := ν.withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity J hf x))
  change Measure.map φ energyY = energyW
  have hY : (Measure.map φ energyY).restrict V = Measure.map φ energyY := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change Measure.map φ energyY Vᶜ = 0
    rw [Measure.map_apply hembed.measurable hf.1.measurableSet.compl]
    refine withDensity_absolutelyContinuous _ _ ?_
    have hdis : Disjoint (φ ⁻¹' Vᶜ) U :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hx (hUV hy)
    rw [Measure.restrict_apply (hembed.measurable hf.1.measurableSet.compl), hdis.inter_eq,
      measure_empty]
  have hW : energyW.restrict V = energyW := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hf.1.measurableSet)
  rw [← hY, ← hW]
  refine shellCrossing_measure_eq_on_open hf.1 (fun K hK hKV ↦ ?_) (fun K hK hKV ↦ ?_) ?_
  · rw [Measure.map_apply hembed.measurable hK.measurableSet]
    exact shellCrossing_ksEnergyMeasure_finiteOn hcomp (hcompact K hK hKV)
      ((Set.preimage_mono hKV).trans hpre)
  · exact shellCrossing_ksEnergyMeasure_finiteOn hf hK hKV
  · intro test htest htestc htestV
    let K := tsupport test
    have hK : IsCompact K := htestc
    have hKm : MeasurableSet K := isClosed_closure.measurableSet
    have hsource := hcompact K hK htestV
    have hsub := (Set.preimage_mono htestV).trans hpre
    have hsupp : tsupport (test ∘ φ) ⊆ φ ⁻¹' K := by
      apply closure_minimal _ (isClosed_closure.preimage hcont)
      intro point hp
      exact subset_closure hp
    have hlimY := shellCrossing_weakLimitLocal hcomp (htest.comp hcont)
      (hsource.of_isClosed_subset isClosed_closure hsupp) (hsupp.trans hsub)
    have hlimW := shellCrossing_weakLimitLocal hf htest htestc htestV
    simp only [Function.comp_apply] at hlimY
    rw [← hembed.integral_map test] at hlimY
    apply tendsto_nhds_unique_of_eventuallyEq hlimY hlimW
    obtain ⟨δ, hδ, hδapp⟩ := happrox (φ ⁻¹' K) hsource hsub
    filter_upwards [self_mem_nhdsWithin (a := (0 : NNReal)) (s := Set.Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr hrδ
    let weight := ksApproxEnergyDensity J V f r
    let weightY := ksApproxEnergyDensity I U (f ∘ φ) r
    have hzero (point : W) (hp : point ∉ K) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport hp
    change (∫ point, test (φ point) ∂μ.withDensity weightY) =
      ∫ point, test point ∂ν.withDensity weight
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ ⁻¹' K)
      (fun point hp ↦ hzero (φ point) hp),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) hzero,
      restrict_withDensity (hembed.measurable hKm), restrict_withDensity hKm]
    have hweight : weightY =ᵐ[μ.restrict (φ ⁻¹' K)] weight ∘ φ := by
      filter_upwards [ae_restrict_mem (μ := μ) (hembed.measurable hKm)] with point hp
      exact hδapp r hr hrδ point hp
    rw [withDensity_congr_ae hweight, ← hembed.integral_map test,
      shellCrossing_map_withDensity hembed (hmap.restrict_preimage hKm) weight]

open scoped TauCeti in
set_option maxHeartbeats 3000000 in
lemma shellCrossing_ksEnergy_openSubtype [Nonempty Q]
    (S : TopologicalSpace.Opens Y) {U : Set Y} {f : Y → Q}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) U f) (hSU : (S : Set Y) ⊆ U) :
    letI : EMetricSpace S := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, A) S
    ∃ hsub : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) (Set.univ : Set S) (f ∘ Subtype.val),
      ∀ T : Set S, MeasurableSet T →
        ksEnergy 𝓘(ℝ, A) hsub T = ksEnergy 𝓘(ℝ, A) hf ((Subtype.val : S → Y) '' T) := by
  let I := 𝓘(ℝ, A)
  letI : EMetricSpace S := EMetricSpace.ofRiemannianMetric I S
  change ∃ hsub : HasLocallyFiniteKSEnergy I (Set.univ : Set S) (f ∘ Subtype.val), _
  let val : S → Y := Subtype.val
  have hpre : val ⁻¹' (S : Set Y) = Set.univ := Set.eq_univ_of_forall fun x ↦ x.2
  let hlocal : HasLocallyFiniteKSEnergy I (S : Set Y) f := hf.restrict I S.isOpen hSU
  have hembed : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe S.isOpen.measurableSet
  have hmap : MeasurePreserving val ((riemannianVolume I S).restrict Set.univ)
      ((riemannianVolume I Y).restrict S) := by
    simpa only [Measure.restrict_univ] using shellCrossing_volume_openSubtype (A := A) S
  have happrox (K : Set S) (hK : IsCompact K) (_ : K ⊆ Set.univ) :
      ∃ δ : NNReal, 0 < δ ∧ ∀ r : NNReal, 0 < r → r < δ → ∀ point ∈ K,
        ksApproxEnergyDensity I Set.univ (f ∘ val) r point =
          ksApproxEnergyDensity I (S : Set Y) f r (val point) := by
    obtain ⟨δ, hδ, hthick⟩ := (hK.image continuous_subtype_val).exists_thickening_subset_open
      S.isOpen (Subtype.coe_image_subset (S : Set Y) K)
    refine ⟨δ.toNNReal, Real.toNNReal_pos.mpr hδ, fun r _ hr point hp ↦ ?_⟩
    have hball : Metric.eball (val point) (r : ℝ≥0∞) ⊆ S := by
      intro y hy
      apply hthick
      exact (Metric.mem_thickening_iff_exists_edist_lt (val '' K) y).mpr
        ⟨val point, ⟨point, hp, rfl⟩, (Metric.mem_eball.mp hy).trans
          (ENNReal.coe_lt_coe.mpr hr)⟩
    have heq := shellCrossing_approx_openSubtype (A := A) S S.isOpen.measurableSet f point r hball
    change ksApproxEnergyDensity I (val ⁻¹' (S : Set Y)) (f ∘ val) r point = _ at heq
    rwa [hpre] at heq
  have hsub := shellCrossing_locallyFinite_comp_of_approx isOpen_univ hembed
    continuous_subtype_val.continuousOn (fun x _ ↦ x.2) hmap rfl hlocal happrox
  letI : LocallyCompactSpace S := S.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hmeasure := shellCrossing_energyMeasure_map_of_localApprox hembed continuous_subtype_val
    (fun x _ ↦ x.2) (fun _ hK hKS ↦
      Topology.IsInducing.subtypeVal.isCompact_preimage' hK
        (hKS.trans (by rw [Subtype.range_coe])))
    (Set.subset_univ _) hlocal hsub hmap happrox
  refine ⟨hsub, fun T hT ↦ ?_⟩
  have hvalT : MeasurableSet (val '' T) := hembed.measurableSet_image.mpr hT
  have hTS : val '' T ⊆ (S : Set Y) := Subtype.coe_image_subset (S : Set Y) T
  have heq := congrArg (fun μ : Measure Y ↦ μ (val '' T)) hmeasure
  rw [Measure.map_apply hembed.measurable hvalT, Set.preimage_image_eq _ hembed.injective,
    withDensity_apply _ hT, withDensity_apply _ hvalT, Measure.restrict_univ,
    Measure.restrict_restrict_of_subset hTS] at heq
  refine heq.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_mono (Measure.restrict_mono hTS (le_refl _))
    (ksEnergyDensity_restrict I hf S.isOpen hSU)] with point hpoint
  exact congrArg ENNReal.ofReal hpoint

open scoped TauCeti in
set_option maxHeartbeats 1000000 in
lemma shellCrossing_locallyFinite_of_openSubtype (S : TopologicalSpace.Opens Y) (f : Y → Q) :
    letI : EMetricSpace S := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, A) S
    HasLocallyFiniteKSEnergy 𝓘(ℝ, A) (Set.univ : Set S) (f ∘ Subtype.val) →
      HasLocallyFiniteKSEnergy 𝓘(ℝ, A) (S : Set Y) f := by
  let I := 𝓘(ℝ, A)
  letI : EMetricSpace S := EMetricSpace.ofRiemannianMetric I S
  change HasLocallyFiniteKSEnergy I (Set.univ : Set S) (f ∘ Subtype.val) → _
  intro hf
  let val : S → Y := Subtype.val
  let μ := riemannianVolume I Y
  let ν := riemannianVolume I S
  have hpre : val ⁻¹' (S : Set Y) = Set.univ := Set.eq_univ_of_forall fun x ↦ x.2
  have hembed : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe S.isOpen.measurableSet
  have hmap : MeasurePreserving val ν (μ.restrict S) := shellCrossing_volume_openSubtype (A := A) S
  have hfmeas := hf.2.1
  rw [Measure.restrict_univ] at hfmeas
  refine ⟨S.isOpen, (hmap.aestronglyMeasurable_comp_iff hembed).mp hfmeas, ?_⟩
  intro K hK hKS
  have hKpre : IsCompact (val ⁻¹' K) := Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (hKS.trans (by rw [Subtype.range_coe]))
  have hmapK := hmap.restrict_preimage hK.measurableSet
  rw [Measure.restrict_restrict_of_subset hKS] at hmapK
  obtain ⟨hL2, bound, hbound, ε, hε, henergy⟩ :=
    hf.2.2 (val ⁻¹' K) hKpre (Set.subset_univ _)
  refine ⟨fun target ↦ (hmapK.lintegral_comp_emb hembed
    (fun point ↦ edist (f point) target ^ 2)).symm.trans_lt (hL2 target), ?_⟩
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open S.isOpen hKS
  refine ⟨bound, hbound, min ε δ.toNNReal, lt_min hε (Real.toNNReal_pos.mpr hδ), fun r hr hrδ ↦ ?_⟩
  let rawY (point : Y) :=
    let ball := {y | riemannianEDist I point y < (r : ℝ≥0∞)} ∩ (S : Set Y)
    (∫⁻ y in ball, edist (f point) (f y) ^ 2 ∂μ) / ((r : ℝ≥0∞) ^ 2 * μ ball)
  let rawS (point : S) :=
    let ball := {y : S | riemannianEDist I point y < (r : ℝ≥0∞)} ∩ Set.univ
    (∫⁻ y in ball, edist (f (val point)) (f (val y)) ^ 2 ∂ν) / ((r : ℝ≥0∞) ^ 2 * ν ball)
  have heq : Set.EqOn (rawY ∘ val) rawS (val ⁻¹' K) := by
    intro point hp
    have hball : Metric.eball (val point) (r : ℝ≥0∞) ⊆ S := by
      intro y hy
      apply hthick
      exact (Metric.mem_thickening_iff_exists_edist_lt K y).mpr
        ⟨val point, hp, (Metric.mem_eball.mp hy).trans
          (ENNReal.coe_lt_coe.mpr (hrδ.trans_le (min_le_right _ _)))⟩
    have happ := shellCrossing_approx_openSubtype (A := A) S S.isOpen.measurableSet f point r hball
    rw [hpre] at happ
    exact ((ENNReal.mul_right_inj (by positivity : (Module.finrank ℝ A : ℝ≥0∞) + 2 ≠ 0)
      (by finiteness)).mp happ).symm
  change (∫⁻ point in K, rawY point ∂μ) ≤ bound
  rw [← hmapK.lintegral_comp_emb hembed rawY]
  change (∫⁻ point in val ⁻¹' K, (rawY ∘ val) point ∂ν) ≤ bound
  rw [setLIntegral_congr_fun (hembed.measurable hK.measurableSet) heq]
  exact henergy r hr (hrδ.trans_le (min_le_left _ _))

set_option maxHeartbeats 1000000 in
lemma shellCrossing_diffeomorph_preservesVolume
    (φ : Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, D) Y W 1)
    (hfinrank : Module.finrank ℝ A = Module.finrank ℝ D)
    (hmetric : ∀ (point : Y) (left right : TangentSpace 𝓘(ℝ, A) point),
      inner ℝ (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point left)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point right) = inner ℝ left right) :
    MeasurePreserving (φ : Y → W) (riemannianVolume 𝓘(ℝ, A) Y) (riemannianVolume 𝓘(ℝ, D) W) := by
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, D)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace D := borel D
  letI : BorelSpace D := ⟨rfl⟩
  let basis := Module.finBasis ℝ A
  let index := finCongr hfinrank.symm
  have hlocal (point : Y) (T : Set Y) (hT : MeasurableSet T)
      (hsub : T ⊆ (chartAt A point).source) :
      riemannianVolume J W (φ '' T) = riemannianVolume I Y T := by
    let chart := chartAt A point
    let region := chart '' T
    have hregion : MeasurableSet region := hT.image_of_continuousOn_injOn_chartedSpace A A
      (chart.continuousOn.mono hsub) (chart.injOn.mono hsub)
    have htarget : region ⊆ chart.target := fun _ ⟨y, hy, heq⟩ ↦ heq ▸ chart.map_source (hsub hy)
    have himage : chart.symm '' region = T := chart.symm_image_image_of_subset_source hsub
    have hdiff (y : A) (hy : y ∈ region) : MDifferentiableAt I I chart.symm y := by
      have hh : (extChartAt I point).target ∈ 𝓝 y := by
        rw [extChartAt_target, ModelWithCorners.range_eq_univ, Set.inter_univ]
        exact chart.open_target.mem_nhds (htarget hy)
      exact (mdifferentiableOn_extChartAt_symm (I := I) (x := point)).mdifferentiableAt hh
    have hvol := smoothDensity_volume_image_basis (f := (φ : Y → W) ∘ chart.symm)
      basis index hregion (φ.injective.comp_injOn (chart.symm.injOn.mono htarget))
      (fun y hy ↦ (φ.contMDiff.mdifferentiableAt one_ne_zero).comp y (hdiff y hy))
    rw [Set.image_comp (φ : Y → W) (chart.symm : A → Y) region, himage] at hvol
    rw [hvol, ← himage,
      smoothDensity_volume_image_basis basis (Equiv.refl _) hregion
        (chart.symm.injOn.mono htarget) hdiff]
    refine setLIntegral_congr_fun hregion fun y hy ↦ ?_
    have hgram : Matrix.gram ℝ (fun index ↦ mfderiv I J ((φ : Y → W) ∘ chart.symm) y
          (basis index)) =
        Matrix.gram ℝ (fun index ↦ mfderiv I I chart.symm y (basis index)) := by
      ext row col
      simp only [Matrix.gram_apply]
      let innerAt (w : W) (u v : D) : ℝ := @inner ℝ (TangentSpace J w) _ u v
      let lhs : A →L[ℝ] D := mfderiv I J ((φ : Y → W) ∘ chart.symm) y
      let mid : A →L[ℝ] A := mfderiv I I chart.symm y
      let rhs : A →L[ℝ] D := (mfderiv I J (φ : Y → W) (chart.symm y)).comp mid
      have hchain : lhs = rhs := mfderiv_comp y
        (show MDifferentiableAt I J (φ : Y → W) (chart.symm y) from
          φ.contMDiff.mdifferentiableAt one_ne_zero) (hdiff y hy)
      change innerAt (φ (chart.symm y)) (lhs (basis row)) (lhs (basis col)) = _
      rw [hchain]
      exact hmetric (chart.symm y) _ _
    exact congrArg (fun gram ↦ ENNReal.ofReal (Real.sqrt (Matrix.det gram))) hgram
  refine ⟨φ.continuous.measurable, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply φ.continuous.measurable hT]
  set source := (φ : Y → W) ⁻¹' T with hsource
  have hm : MeasurableSet source := hT.preimage φ.continuous.measurable
  by_cases hempty : source = ∅
  · have hT' : T = ∅ := by rw [← φ.toEquiv.image_preimage T]; simp [← hsource, hempty]
    simp [hempty, hT']
  haveI : Nonempty Y := (Set.nonempty_iff_ne_empty.mpr hempty).to_subtype.map Subtype.val
  obtain ⟨point, hcover⟩ := (HereditarilyLindelofSpace.isLindelof (Set.univ : Set Y)).indexed_countable_subcover
    (fun point : Y ↦ (chartAt A point).source) (fun point ↦ (chartAt A point).open_source)
    (fun point _ ↦ Set.mem_iUnion.mpr ⟨point, mem_chart_source A point⟩)
  let part (n : ℕ) := disjointed (fun n ↦ source ∩ (chartAt A (point n)).source) n
  have hpart (n : ℕ) : MeasurableSet (part n) := MeasurableSet.disjointed
    (fun n ↦ hm.inter (chartAt A (point n)).open_source.measurableSet) n
  have hpart' (n : ℕ) : MeasurableSet (φ '' part n) :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (hpart n)
  have hunion : (⋃ n, part n) = source := by
    dsimp only [part]
    rw [iUnion_disjointed, ← Set.inter_iUnion, Set.eq_univ_of_univ_subset hcover, Set.inter_univ]
  have hdis : Pairwise (fun i j ↦ Disjoint (part i) (part j)) := disjoint_disjointed _
  have hdis' : Pairwise (fun i j ↦ Disjoint (φ '' part i) (φ '' part j)) :=
    fun _ _ hij ↦ (hdis hij).image (φ.injective.injOn (s := Set.univ))
      (Set.subset_univ _) (Set.subset_univ _)
  have hwhole : (φ : Y → W) '' source = T := φ.toEquiv.image_preimage T
  rw [← hwhole]
  rw [← hunion, Set.image_iUnion, measure_iUnion hdis hpart, measure_iUnion hdis' hpart']
  exact tsum_congr fun n ↦ (hlocal (point n) _ (hpart n)
    ((disjointed_subset _ _).trans Set.inter_subset_right)).symm

set_option maxHeartbeats 1000000 in
lemma shellCrossing_ksEnergy_diffeomorph [Nonempty Q]
    (φ : Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, D) Y W 1)
    (hfinrank : Module.finrank ℝ A = Module.finrank ℝ D)
    (hmetric : ∀ (point : Y) (left right : TangentSpace 𝓘(ℝ, A) point),
      inner ℝ (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point left)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) φ point right) = inner ℝ left right)
    {f : W → Q} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, D) Set.univ f) :
    ∃ hcomp : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) Set.univ (f ∘ φ),
      ∀ T : Set Y, MeasurableSet T →
        ksEnergy 𝓘(ℝ, A) hcomp T = ksEnergy 𝓘(ℝ, D) hf (φ '' T) := by
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, D)
  let e := φ.toHomeomorph
  have hembed : MeasurableEmbedding (φ : Y → W) := e.toMeasurableEquiv.measurableEmbedding
  have hvol : MeasurePreserving (φ : Y → W) (riemannianVolume I Y) (riemannianVolume J W) :=
    shellCrossing_diffeomorph_preservesVolume φ hfinrank hmetric
  have happrox (K : Set Y) (_ : IsCompact K) (_ : K ⊆ Set.univ) :
      ∃ δ : NNReal, 0 < δ ∧ ∀ r : NNReal, 0 < r → r < δ → ∀ point ∈ K,
        ksApproxEnergyDensity I Set.univ (f ∘ φ) r point =
          ksApproxEnergyDensity J Set.univ f r (φ point) := by
    refine ⟨1, zero_lt_one, fun r _ _ point _ ↦ ?_⟩
    have hball : (φ : Y → W) ⁻¹' {w | riemannianEDist J (φ point) w < (r : ℝ≥0∞)} =
        {y | riemannianEDist I point y < (r : ℝ≥0∞)} := by
      ext y
      change riemannianEDist J (φ point) (φ y) < _ ↔ riemannianEDist I point y < _
      rw [shellCrossing_c1_diffeomorph_distance φ hmetric point y]
    simpa only [Set.preimage_univ] using shellCrossing_approx_changeOfVariables hembed hfinrank
      hball MeasurableSet.univ hvol (f := f)
  have hmap : MeasurePreserving (φ : Y → W) ((riemannianVolume I Y).restrict Set.univ)
      ((riemannianVolume J W).restrict Set.univ) := by simpa only [Measure.restrict_univ] using hvol
  have hcomp := shellCrossing_locallyFinite_comp_of_approx isOpen_univ hembed
    e.continuous.continuousOn (Set.mapsTo_univ _ _) hmap hfinrank hf happrox
  have hmeasure := shellCrossing_energyMeasure_map_of_localApprox hembed e.continuous
    (Set.mapsTo_univ _ _) (fun _ hK _ ↦ e.isCompact_preimage.mpr hK)
    (Set.subset_univ _) hf hcomp hmap happrox
  refine ⟨hcomp, fun T hT ↦ ?_⟩
  have himage := hembed.measurableSet_image.mpr hT
  have heq := congrArg (fun μ : Measure W ↦ μ (φ '' T)) hmeasure
  rw [Measure.map_apply hembed.measurable himage, Set.preimage_image_eq _ hembed.injective,
    withDensity_apply _ hT, withDensity_apply _ himage, Measure.restrict_univ,
    Measure.restrict_univ] at heq
  exact heq

open scoped TauCeti in
set_option maxHeartbeats 2000000 in
lemma shellCrossing_ksEnergy_localDiffeomorphAt [Nonempty Q]
    {mapPoint : Y → W} {U : Set Y} {V : Set W} {f : W → Q}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, D) V f) (hU : IsOpen U)
    (hmap : Set.MapsTo mapPoint U V) (hfinrank : Module.finrank ℝ A = Module.finrank ℝ D)
    (hmetric : ∀ point ∈ U, ∀ left right : TangentSpace 𝓘(ℝ, A) point,
      inner ℝ (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) mapPoint point left)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) mapPoint point right) = inner ℝ left right)
    {point : Y} (hpoint : point ∈ U)
    (hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, D) 1 mapPoint point) :
    ∃ S : TopologicalSpace.Opens Y, point ∈ S ∧ (S : Set Y) ⊆ U ∧
      ∃ hS : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) (S : Set Y) (f ∘ mapPoint),
        ∀ T : Set Y, MeasurableSet T → T ⊆ (S : Set Y) →
          MeasurableSet (mapPoint '' T) ∧
          ksEnergy 𝓘(ℝ, A) hS T = ksEnergy 𝓘(ℝ, D) hf (mapPoint '' T) := by
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, D)
  obtain ⟨chart, hpointChart, hchart⟩ := hlocal
  let chart' := chart.restrOpen U hU
  let S : TopologicalSpace.Opens Y := ⟨chart'.source, chart'.open_source⟩
  let T : TopologicalSpace.Opens W := ⟨chart'.target, chart'.open_target⟩
  letI : EMetricSpace S := EMetricSpace.ofRiemannianMetric I S
  letI : EMetricSpace T := EMetricSpace.ofRiemannianMetric J T
  letI : LocallyCompactSpace S := S.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  letI : LocallyCompactSpace T := T.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let e : Diffeomorph I J S T 1 := chart'.toDiffeomorphSourceTarget
  let valS : S → Y := Subtype.val
  let valT : T → W := Subtype.val
  have hpointS : point ∈ S := ⟨hpointChart, hpoint⟩
  have hSU : (S : Set Y) ⊆ U := Set.inter_subset_right
  have he (y : S) : valT (e y) = mapPoint (valS y) := (hchart y.2.1).symm
  have hTV : (T : Set W) ⊆ V := by
    intro y hy
    obtain ⟨x, hx⟩ := e.surjective (⟨y, hy⟩ : T)
    rw [← show valT (e x) = y from congrArg valT hx, he]
    exact hmap (hSU x.2)
  obtain ⟨hfT, henergyT⟩ := shellCrossing_ksEnergy_openSubtype T hf hTV
  have hmetric' (x : S) (left right : TangentSpace I x) :
      inner ℝ (mfderiv I J e x left) (mfderiv I J e x right) = inner ℝ left right := by
    have heq : valT ∘ e = mapPoint ∘ valS := funext he
    have hdiff : MDifferentiableAt I J mapPoint (valS x) := by
      have hagree : mapPoint =ᶠ[nhds (valS x)] chart :=
        Filter.Eventually.mono (chart.open_source.mem_nhds x.2.1) hchart
      exact ((chart.contMDiffOn x x.2.1).contMDiffAt
        (chart.open_source.mem_nhds x.2.1)).mdifferentiableAt (by norm_num)
          |>.congr_of_eventuallyEq hagree
    have hderiv : (mfderiv J J valT (e x)).comp (mfderiv I J e x) =
        (mfderiv I J mapPoint (valS x)).comp (mfderiv I I valS x) := by
      let deriv (f : S → W) : A →L[ℝ] D := mfderiv I J f x
      have hmiddle := congrArg deriv heq
      have hleft := mfderiv_comp x
        (contMDiff_subtype_val (n := 1) (I := J) (U := T) |>.mdifferentiableAt one_ne_zero)
        (e.contMDiff.mdifferentiableAt one_ne_zero)
      have hright := mfderiv_comp x hdiff
        (contMDiff_subtype_val (n := 1) (I := I) (U := S) |>.mdifferentiableAt one_ne_zero)
      refine Eq.trans (α := A →L[ℝ] D) ?_ (hmiddle.trans ?_)
      · exact hleft.symm
      · exact hright
    have hvector (v : TangentSpace I x) :
        mfderiv J J valT (e x) (mfderiv I J e x v) =
          mfderiv I J mapPoint (valS x) (mfderiv I I valS x v) :=
      DFunLike.congr_fun hderiv v
    calc
      _ = inner ℝ (mfderiv J J valT (e x) (mfderiv I J e x left))
          (mfderiv J J valT (e x) (mfderiv I J e x right)) :=
        (inferInstance : RiemannianBundle (fun y : W ↦ TangentSpace J y)).g
          |>.restrictOpenTangentSpace_inner_mfderiv_subtype_val T (e x) _ _
      _ = inner ℝ (mfderiv I I valS x left) (mfderiv I I valS x right) := by
        let innerAt (y : W) (v w : D) : ℝ := @inner ℝ (TangentSpace J y) _ v w
        let src (v : TangentSpace I x) : D := mfderiv J J valT (e x) (mfderiv I J e x v)
        let dst (v : TangentSpace I x) : D :=
          mfderiv I J mapPoint (valS x) (mfderiv I I valS x v)
        change innerAt (valT (e x)) (src left) (src right) = _
        calc
          _ = innerAt (mapPoint (valS x)) (src left) (src right) :=
            congrArg (fun y ↦ innerAt y (src left) (src right)) (he x)
          _ = innerAt (mapPoint (valS x)) (dst left) (dst right) :=
            congrArg₂ (innerAt (mapPoint (valS x))) (hvector left) (hvector right)
          _ = _ := hmetric _ (hSU x.2) _ _
      _ = _ := ((inferInstance : RiemannianBundle (fun y : Y ↦ TangentSpace I y)).g
        |>.restrictOpenTangentSpace_inner_mfderiv_subtype_val S x left right).symm
  obtain ⟨hcomp, henergyComp⟩ := shellCrossing_ksEnergy_diffeomorph e hfinrank hmetric' hfT
  have heqFun : (f ∘ valT) ∘ e = (f ∘ mapPoint) ∘ valS :=
    funext fun y ↦ congrArg f (he y)
  have hcomp' : HasLocallyFiniteKSEnergy I (Set.univ : Set S) ((f ∘ mapPoint) ∘ valS) :=
    heqFun ▸ hcomp
  have hS := shellCrossing_locallyFinite_of_openSubtype S (f ∘ mapPoint) hcomp'
  obtain ⟨hsub, henergyS⟩ := shellCrossing_ksEnergy_openSubtype (Q := Q) S hS (Set.Subset.rfl :
    (S : Set Y) ⊆ S)
  refine ⟨S, hpointS, hSU, hS, fun Dreg hDreg hDregS ↦ ?_⟩
  let lifted := valS ⁻¹' Dreg
  have hlifted : MeasurableSet lifted := hDreg.preimage measurable_subtype_coe
  have himage : valS '' lifted = Dreg := Set.image_preimage_eq_of_subset
    (hDregS.trans (by rw [Subtype.range_coe]))
  have himage' : valT '' (e '' lifted) = mapPoint '' Dreg := by
    rw [Set.image_image, funext he, ← Set.image_image, himage]
  have hliftedE : MeasurableSet (e '' lifted) := e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hlifted
  refine ⟨himage' ▸ (MeasurableEmbedding.subtype_coe T.isOpen.measurableSet).measurableSet_image.mpr
    hliftedE, ?_⟩
  rw [← himage, ← henergyS lifted hlifted, himage, ← himage', ← henergyT _ hliftedE]
  unfold ksEnergy
  rw [← ksEnergyDensity_congr_region_map I rfl heqFun hcomp hsub]
  exact henergyComp lifted hlifted

lemma shellCrossing_ksEnergy_localDiffeomorph [Nonempty Q]
    {mapPoint : Y → W} {U : Set Y} {V : Set W} {f : W → Q}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, D) V f) (hU : IsOpen U)
    (hmap : Set.MapsTo mapPoint U V) (hfinrank : Module.finrank ℝ A = Module.finrank ℝ D)
    (hmetric : ∀ point ∈ U, ∀ left right : TangentSpace 𝓘(ℝ, A) point,
      inner ℝ (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) mapPoint point left)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, D) mapPoint point right) = inner ℝ left right)
    (hlocal : ∀ point ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, D) 1 mapPoint point) :
    ∃ hcomp : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) U (f ∘ mapPoint),
      ∀ T : Set Y, MeasurableSet T → T ⊆ U → Set.InjOn mapPoint T →
        MeasurableSet (mapPoint '' T) ∧
        ksEnergy 𝓘(ℝ, A) hcomp T = ksEnergy 𝓘(ℝ, D) hf (mapPoint '' T) := by
  classical
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, D)
  have hcovered (point : U) := shellCrossing_ksEnergy_localDiffeomorphAt hf hU hmap hfinrank
    hmetric point.2 (hlocal point point.2)
  choose S hmem hsubset hS henergy using hcovered
  let patch (point : U) : Set Y := S point
  have hunion : U = ⋃ point : U, patch point := by
    refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩) ?_
    exact Set.iUnion_subset hsubset
  let hcomp := hasLocallyFiniteKSEnergy_of_openCover I patch (fun point ↦ (S point).isOpen)
    hunion hS
  refine ⟨hcomp, fun T hT hTU hinj ↦ ?_⟩
  by_cases hTempty : T = ∅
  · simp [hTempty, ksEnergy]
  haveI : Nonempty U := ((Set.nonempty_iff_ne_empty.mpr hTempty).mono hTU).to_subtype
  obtain ⟨index, hcover'⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    patch (fun point ↦ (S point).isOpen) hunion.le
  let part (n : ℕ) : Set Y := disjointed (fun n ↦ T ∩ patch (index n)) n
  have hpartT (n : ℕ) : part n ⊆ T := (disjointed_subset _ _).trans Set.inter_subset_left
  have hpartS (n : ℕ) : part n ⊆ patch (index n) :=
    (disjointed_subset _ _).trans Set.inter_subset_right
  have hpartM (n : ℕ) : MeasurableSet (part n) :=
    MeasurableSet.disjointed (fun n ↦ hT.inter (S (index n)).isOpen.measurableSet) n
  have hdis : Pairwise (fun i j ↦ Disjoint (part i) (part j)) := disjoint_disjointed _
  have hpartUnion : (⋃ n, part n) = T := by
    dsimp only [part]
    rw [iUnion_disjointed, ← Set.inter_iUnion, Set.inter_eq_left.mpr (hTU.trans hcover')]
  have himageM (n : ℕ) : MeasurableSet (mapPoint '' part n) :=
    (henergy (index n) _ (hpartM n) (hpartS n)).1
  have himageUnion : (⋃ n, mapPoint '' part n) = mapPoint '' T := by
    rw [← Set.image_iUnion, hpartUnion]
  refine ⟨himageUnion ▸ MeasurableSet.iUnion himageM, ?_⟩
  have himageDis : Pairwise (fun i j ↦ Disjoint (mapPoint '' part i) (mapPoint '' part j)) := by
    intro left right hlr
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact Set.disjoint_left.mp (hdis hlr) hx ((hinj (hpartT right hy) (hpartT left hx) heq) ▸ hy)
  let μ := (riemannianVolume I Y).withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hcomp x))
  let ν := (riemannianVolume J W).withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity J hf x))
  have hμ {Dreg} (hDreg : MeasurableSet Dreg) : μ Dreg = ksEnergy I hcomp Dreg :=
    withDensity_apply _ hDreg
  have hν {Dreg} (hDreg : MeasurableSet Dreg) : ν Dreg = ksEnergy J hf Dreg :=
    withDensity_apply _ hDreg
  rw [← hμ hT, ← hν (himageUnion ▸ MeasurableSet.iUnion himageM), ← hpartUnion,
    Set.image_iUnion, measure_iUnion hdis hpartM, measure_iUnion himageDis himageM]
  apply tsum_congr
  intro n
  rw [hμ (hpartM n), hν (himageM n), ← (henergy (index n) _ (hpartM n) (hpartS n)).2]
  apply lintegral_congr_ae
  have hloc := ksEnergyDensity_restrict I hcomp (S (index n)).isOpen (hsubset (index n))
  filter_upwards [ae_mono (Measure.restrict_mono (hpartS n) (le_refl _)) hloc] with x hx
  exact congrArg ENNReal.ofReal hx.symm

lemma shellCrossing_energyMeasure_map_of_approx [Nonempty Q]
    {U : Set W} {f : Y → Q} {g : W → Q} (φ : Y ≃ₜ W)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, A) (φ ⁻¹' U) f)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, D) U g)
    (happrox : ∀ᶠ r : NNReal in 𝓝[>] 0,
      Measure.map φ (((riemannianVolume 𝓘(ℝ, A) Y).restrict (φ ⁻¹' U)).withDensity
        (ksApproxEnergyDensity 𝓘(ℝ, A) (φ ⁻¹' U) f r)) =
      ((riemannianVolume 𝓘(ℝ, D) W).restrict U).withDensity
        (ksApproxEnergyDensity 𝓘(ℝ, D) U g r)) :
    Measure.map φ (((riemannianVolume 𝓘(ℝ, A) Y).restrict (φ ⁻¹' U)).withDensity
      (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, A) hf x))) =
      ((riemannianVolume 𝓘(ℝ, D) W).restrict U).withDensity
        (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, D) hg x)) := by
  let energyY := ((riemannianVolume 𝓘(ℝ, A) Y).restrict (φ ⁻¹' U)).withDensity
    (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, A) hf x))
  let energyW := ((riemannianVolume 𝓘(ℝ, D) W).restrict U).withDensity
    (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, D) hg x))
  have hmap : MeasurableEmbedding (φ : Y → W) := φ.toMeasurableEquiv.measurableEmbedding
  change Measure.map φ energyY = energyW
  have hY : (Measure.map φ energyY).restrict U = Measure.map φ energyY := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change Measure.map φ energyY Uᶜ = 0
    rw [Measure.map_apply φ.measurable hg.1.measurableSet.compl]
    apply withDensity_absolutelyContinuous
    rw [Set.preimage_compl, Measure.restrict_apply (hf.1.measurableSet.compl)]
    simp
  have hW : energyW.restrict U = energyW := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hg.1.measurableSet)
  rw [← hY, ← hW]
  refine shellCrossing_measure_eq_on_open hg.1 (fun K hK hKU ↦ ?_) (fun K hK hKU ↦ ?_) ?_
  · rw [Measure.map_apply φ.measurable hK.measurableSet]
    exact shellCrossing_ksEnergyMeasure_finiteOn hf (φ.isCompact_preimage.mpr hK) (Set.preimage_mono hKU)
  · exact shellCrossing_ksEnergyMeasure_finiteOn hg hK hKU
  · intro test htest hcompact hsub
    have hs : tsupport (test ∘ φ) ⊆ φ ⁻¹' U := by
      rw [tsupport_comp_eq_preimage test φ]
      exact Set.preimage_mono hsub
    have hlimY := shellCrossing_weakLimitLocal hf (htest.comp φ.continuous)
      (hcompact.comp_homeomorph φ) hs
    have hlimW := shellCrossing_weakLimitLocal hg htest hcompact hsub
    simp only [Function.comp_apply] at hlimY
    rw [← hmap.integral_map test] at hlimY
    apply tendsto_nhds_unique_of_eventuallyEq hlimY hlimW
    filter_upwards [happrox] with r hr
    rw [← hmap.integral_map test, hr]

end

section
variable {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ, D) 1 Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)]
    [IsContinuousRiemannianBundle D (fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)]

def shellCrossing_continuousMetric : ContMDiffRiemannianMetric 𝓘(ℝ, D) 0 D
    (fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y) := by
  let g := (IsContinuousRiemannianBundle.exists_continuous
    (F := D) (E := fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)).choose
  have hg := (IsContinuousRiemannianBundle.exists_continuous
    (F := D) (E := fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)).choose_spec
  have hinner (y : Y) (left right : TangentSpace 𝓘(ℝ, D) y) :
      inner ℝ left right = g y left right := hg.2 y left right
  refine { inner := g
           symm := fun y left right ↦ by
             rw [← hinner, ← hinner, real_inner_comm]
           pos := fun y v hv ↦ by
             rw [← hinner, real_inner_self_eq_norm_sq]
             exact sq_pos_of_pos (norm_pos_iff.mpr hv)
           isVonNBounded := fun y ↦ ?_
           contMDiff := contMDiff_zero_iff.mpr hg.1 }
  let old := (inferInstance : RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)).g
  convert old.isVonNBounded y using 1
  ext v
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, ← hinner]
  rfl

lemma shellCrossing_continuousMetric_inner (y : Y) (left right : TangentSpace 𝓘(ℝ, D) y) :
    (shellCrossing_continuousMetric (D := D) (Y := Y)).inner y left right = inner ℝ left right :=
  ((IsContinuousRiemannianBundle.exists_continuous
    (F := D) (E := fun y : Y ↦ TangentSpace 𝓘(ℝ, D) y)).choose_spec.2 y left right).symm
end

section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : TopologicalSpace.Opens D}

lemma shellCrossing_metric_continuous
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, D) 0 D (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point)) :
    letI : RiemannianBundle (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point) := ⟨g.toRiemannianMetric⟩
    IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point) := by
  letI : RiemannianBundle (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point) := ⟨g.toRiemannianMetric⟩
  change IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point)
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩

lemma shellCrossing_metric_riemannian
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, D) 0 D (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point)) :
    letI : RiemannianBundle (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point) :=
      shellCrossing_metric_continuous g
    letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, D) U
    IsRiemannianManifold 𝓘(ℝ, D) U := by
  letI : RiemannianBundle (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point) := ⟨g.toRiemannianMetric⟩
  letI := shellCrossing_metric_continuous g
  letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, D) U
  change IsRiemannianManifold 𝓘(ℝ, D) U
  exact ⟨fun _ _ ↦ rfl⟩

end

open Filter in
lemma shellCrossing_deck_preservesEnergyMeasure (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v))
    [Nonempty Z] {U : Set M} (f : FlatBundleSection ρ X)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) (proj ⁻¹' U) (f : X → Z)) (deck : G) :
    let measure := ((riemannianVolume 𝓘(ℝ, E) X).restrict (proj ⁻¹' U)).withDensity
      (fun x ↦ ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf x))
    MeasurePreserving (fun x : X ↦ deck • x) measure measure := by
  let I := 𝓘(ℝ, E)
  let unlifted := proj ⁻¹' U
  let μ := riemannianVolume I X
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨deckMap, hdeckMap, hinner⟩ := shellCrossing_deck_diffeomorph K hproj hsmooth hmetric deck
  let φ := deckMap.toHomeomorph
  have hembed : MeasurableEmbedding (φ : X → X) := φ.toMeasurableEquiv.measurableEmbedding
  have hφ (x : X) : φ x = deck • x := hdeckMap x
  have hstable : φ ⁻¹' unlifted = unlifted := by
    ext x
    change proj (φ x) ∈ U ↔ proj x ∈ U
    rw [hφ, hproj.map_smul]
  have hpreserve : MeasurePreserving φ μ μ := φ.measurePreserving_riemannianVolume hinner
  have hu : MeasurableSet unlifted := hf.1.measurableSet
  have hpreserve' : MeasurePreserving φ (μ.restrict unlifted) (μ.restrict unlifted) := by
    simpa only [hstable] using hpreserve.restrict_preimage hu
  have hApprox (r : NNReal) : ksApproxEnergyDensity I unlifted f r =
      (ksApproxEnergyDensity I unlifted f r) ∘ φ := by
    funext point
    have hball : φ ⁻¹' {y | riemannianEDist I (φ point) y < (r : ℝ≥0∞)} =
        {y | riemannianEDist I point y < (r : ℝ≥0∞)} := by
      ext y
      change riemannianEDist I (deckMap point) (deckMap y) < (r : ℝ≥0∞) ↔
        riemannianEDist I point y < (r : ℝ≥0∞)
      rw [shellCrossing_c1_diffeomorph_distance deckMap hinner point y]
    have he := shellCrossing_approx_changeOfVariables (T := unlifted) (f := (f : X → Z))
      hembed rfl hball hf.1.measurableSet hpreserve
    rw [hstable] at he
    change _ = ksApproxEnergyDensity I unlifted f r (φ point)
    rw [← he]
    have hfdeck (x : X) : (f : X → Z) (deck • x) = (ρ deck) (f x) := f.map_smul' deck x
    have hdist (y : X) : edist (f (φ point)) (f (φ y)) = edist (f point) (f y) := by
      rw [hφ, hφ, hfdeck, hfdeck]
      exact (ρ deck).edist_eq _ _
    unfold ksApproxEnergyDensity
    simp only [Function.comp_apply, hdist, I]
  have hf' : HasLocallyFiniteKSEnergy I (φ ⁻¹' unlifted) (f : X → Z) := by
    rw [hstable]
    exact hf
  have hmeasure : Measure.map φ ((μ.restrict unlifted).withDensity
      (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hf x))) =
      (μ.restrict unlifted).withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hf x)) := by
    have he := shellCrossing_energyMeasure_map_of_approx φ hf' hf (Eventually.of_forall fun r ↦ by
      rw [hstable]
      exact (congrArg (fun density ↦ Measure.map φ ((μ.restrict unlifted).withDensity density))
        (hApprox r)).trans
        (shellCrossing_map_withDensity hembed hpreserve' _))
    simpa only [hstable] using he
  exact (funext hφ) ▸ (show MeasurePreserving φ _ _ from ⟨φ.measurable, hmeasure⟩)

open scoped Pointwise in
lemma shellCrossing_measure_on_slice {Y H : Type*} [MeasurableSpace Y] [Group H]
    [MulAction H Y] [Countable H] {μ ν : Measure Y} {F W T : Set Y}
    (hF : IsFundamentalDomain H F μ) (hac : ν ≪ μ) (hW : MeasurableSet W)
    (hT : MeasurableSet T) (hstable : ∀ g : H, (fun x : Y ↦ g • x) ⁻¹' W = W)
    (hmap : ∀ g : H, MeasurePreserving (fun x : Y ↦ g • x) ν ν)
    (hslice : ∀ x ∈ W, ∃! g : H, g • x ∈ T) :
    ν (F ∩ W) = ν (T ∩ W) := by
  letI : MeasurableConstSMul H Y := ⟨fun g ↦ (hmap g).measurable⟩
  have hrestrict (g : H) : MeasurePreserving (fun x : Y ↦ g • x) (ν.restrict W) (ν.restrict W) := by
    simpa only [hstable g] using (hmap g).restrict_preimage hW
  letI : SMulInvariantMeasure H Y (ν.restrict W) := ⟨fun g _ hs ↦
    (hrestrict g).measure_preimage hs.nullMeasurableSet⟩
  have hF' : IsFundamentalDomain H F (ν.restrict W) :=
    hF.mono (Measure.restrict_le_self.absolutelyContinuous.trans hac)
  have hT' : IsFundamentalDomain H T (ν.restrict W) := by
    refine ⟨hT.nullMeasurableSet,
      (ae_restrict_mem hW).mono fun x hx ↦ (hslice x hx).exists, ?_⟩
    intro g k hgk
    change (ν.restrict W) (g • T ∩ k • T) = 0
    rw [Measure.restrict_apply ((hT.const_smul g).inter (hT.const_smul k))]
    have hempty : (g • T ∩ k • T) ∩ W = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hfirst := Set.mem_smul_set_iff_inv_smul_mem.mp hx.1.1
      have hsecond := Set.mem_smul_set_iff_inv_smul_mem.mp hx.1.2
      exact hgk (inv_injective ((hslice x hx.2).unique hfirst hsecond))
    rw [hempty, measure_empty]
  simpa only [Measure.restrict_apply₀ hF'.nullMeasurableSet,
    Measure.restrict_apply hT] using hF'.measure_eq hT'

lemma shellCrossing_sectionEnergy_slice (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v))
    [Nonempty Z] [Countable G] {U W : Set M} (hU : IsOpen U) (hWU : W ⊆ U)
    (hW : MeasurableSet (proj ⁻¹' W)) (f : FlatBundleSection ρ X)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) (proj ⁻¹' U) (f : X → Z))
    {F T : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (hT : MeasurableSet T) (hslice : ∀ x ∈ proj ⁻¹' W, ∃! g : G, g • x ∈ T) :
    sectionEnergyOpen 𝓘(ℝ, E) proj hU (ρ := ρ) (fun g x _ ↦ f.map_smul' g x) hf hF W =
      ksEnergy 𝓘(ℝ, E) hf (T ∩ proj ⁻¹' W) := by
  let I := 𝓘(ℝ, E)
  let μ := riemannianVolume I X
  let ν := (μ.restrict (proj ⁻¹' U)).withDensity (fun x ↦ ENNReal.ofReal (ksEnergyDensity I hf x))
  have hac : ν ≪ μ := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hstable (g : G) : (fun x : X ↦ g • x) ⁻¹' (proj ⁻¹' W) = proj ⁻¹' W := by
    ext x
    change proj (g • x) ∈ W ↔ proj x ∈ W
    rw [hproj.map_smul]
  have hmap (g : G) : MeasurePreserving (fun x : X ↦ g • x) ν ν :=
    shellCrossing_deck_preservesEnergyMeasure K hproj hsmooth hmetric f hf g
  have heq := shellCrossing_measure_on_slice hF hac hW hT hstable hmap hslice
  rw [sectionEnergyOpen_eq_ksEnergy _ _ _ _ _ _ hWU, Set.inter_comm (proj ⁻¹' W) F]
  have hsubset {S : Set X} : S ∩ proj ⁻¹' W ⊆ proj ⁻¹' U :=
    Set.inter_subset_right.trans (Set.preimage_mono hWU)
  have hleft : ν (F ∩ proj ⁻¹' W) = ksEnergy I hf (F ∩ proj ⁻¹' W) := by
    have hn : NullMeasurableSet (F ∩ proj ⁻¹' W) (μ.restrict (proj ⁻¹' U)) :=
      (hF.nullMeasurableSet.inter hW.nullMeasurableSet).mono_ac
        Measure.restrict_le_self.absolutelyContinuous
    rw [withDensity_apply₀ _ hn, Measure.restrict_restrict_of_subset hsubset]
    rfl
  have hright : ν (T ∩ proj ⁻¹' W) = ksEnergy I hf (T ∩ proj ⁻¹' W) := by
    rw [withDensity_apply _ (hT.inter hW), Measure.restrict_restrict_of_subset hsubset]
    rfl
  exact hleft.symm.trans (heq.trans hright)

def shellCrossing_logDomain (R : ℝ) : TopologicalSpace.Opens (ℂ × ℂ) where
  carrier := {point | Real.exp (-point.1.re) < R ∧ Real.exp (-point.2.re) < R}
  is_open' := (isOpen_lt (f := fun point : ℂ × ℂ ↦ Real.exp (-point.1.re))
    (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun point : ℂ × ℂ ↦ Real.exp (-point.2.re)) (by fun_prop) continuous_const)

lemma shellCrossing_logLift_local {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) 1
      (fun point : shellCrossing_logDomain R ↦ (V.crossing b).liftPoint point.1) := by
  intro point
  have hp : Real.exp (-point.1.1.re) < R ∧ Real.exp (-point.1.2.re) < R := point.2
  exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) X
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ × ℂ)) (n := 1) point)
    (shellCrossing_prototype_lift_localDiffeomorph A k V hR hsmooth hp.1 hp.2)

def shellCrossing_logMetric {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ × ℂ) 0 (ℂ × ℂ)
      (fun point : shellCrossing_logDomain R ↦ TangentSpace 𝓘(ℝ, ℂ × ℂ) point) :=
  let hlocal := shellCrossing_logLift_local A k V hR hsmooth
  shellCrossing_continuousMetric.pullback _ (fun point ↦ (hlocal point).contMDiffAt)
    (fun point ↦ ((hlocal point).mfderivToContinuousLinearEquiv one_ne_zero).injective)

lemma shellCrossing_logMetric_inner {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (point : shellCrossing_logDomain R) (left right : TangentSpace 𝓘(ℝ, ℂ × ℂ) point) :
    let lift := fun point : shellCrossing_logDomain R ↦ (V.crossing b).liftPoint point.1
    let derivative := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) lift point
    (shellCrossing_logMetric A k V hR hsmooth).inner point left right =
      inner ℝ (derivative left) (derivative right) :=
  shellCrossing_continuousMetric_inner _ _ _

open Filter in
lemma shellCrossing_contMDiff_locallyLipschitz {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : X → D} {point : X} (ha : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) 1 a point) :
    ∃ U : Set X, IsOpen U ∧ point ∈ U ∧ ∃ L : NNReal, LipschitzOnWith L a U := by
  let chart := extChartAt 𝓘(ℝ, E) point
  have hd : ContDiffAt ℝ 1 (a ∘ chart.symm) (chart point) := by
    have hh := contMDiffAt_iff_source.mp ha
    rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at hh
    exact hh.contDiffAt
  obtain ⟨bound, T, hT, hLip⟩ := hd.exists_lipschitzOnWith
  obtain ⟨V, hVT, hV, hpointV⟩ := mem_nhds_iff.mp hT
  obtain ⟨U, hU, hpointU, hsource, Λ, hchart⟩ := shellCrossing_chart_lipschitz (A := E) point
  have hsource' : U ⊆ chart.source := by simp only [chart, extChartAt_source, hsource]
  refine ⟨U ∩ chart ⁻¹' V, ?_, ⟨hpointU, hpointV⟩, bound * Λ, ?_⟩
  · exact hchart.continuousOn.isOpen_inter_preimage hU hV
  · have hcomp : LipschitzOnWith (bound * Λ) ((a ∘ chart.symm) ∘ chart) (U ∩ chart ⁻¹' V) :=
      hLip.comp (hchart.mono Set.inter_subset_left) (fun y hy ↦ hVT hy.2)
    intro left hl right hr
    simpa only [Function.comp_apply, chart.left_inv (hsource' hl.1),
      chart.left_inv (hsource' hr.1)] using hcomp hl hr

open Filter in
set_option maxHeartbeats 1000000 in
lemma shellCrossing_prototype_energy (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v)) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, E) (proj ⁻¹' crossingBaseRegion N b (crossingTruncatedBidisk R 0))
      (prototypeSection N k V : X → Z) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, ℂ × ℂ)
  let H := V.crossing b
  let v := prototypeSection N k V
  let U := proj ⁻¹' crossingBaseRegion N b (crossingTruncatedBidisk R 0)
  have hU : IsOpen U := (crossingBidisk_isOpen (N := N) b R).preimage
    hproj.toIsQuotientMap.continuous
  apply hasLocallyFiniteKSEnergy_of_locallyLipschitzOn I hU
  intro x hx
  obtain ⟨deck, hdeck, -⟩ := (shellCrossing_prototype_slice A k V hR hproj).2 x hx
  obtain ⟨w, hw, hwx⟩ := hdeck
  have hw' : w ∈ (shellCrossing_logDomain R : Set (ℂ × ℂ)) := ⟨hw.1.1, hw.2.1⟩
  obtain ⟨φ, hφ, -⟩ := shellCrossing_deck_diffeomorph K hproj hsmooth hmetric deck
  have hpoint : φ x = H.liftPoint w := (hφ x).trans hwx.symm
  have hd := shellCrossing_prototype_lift_localDiffeomorph A k V hR hsmooth hw.1.1 hw.2.1
  let coord : X → ℂ × ℂ := hd.localInverse ∘ φ
  have hcoord : ContMDiffAt I J 1 coord x :=
    hd.contMDiffAt_localInverse.comp_of_eq (φ.contMDiff x) hpoint
  have hcoordx : coord x = w := by
    change hd.localInverse (φ x) = w
    rw [hpoint]
    exact hd.localInverse_left_inv hd.localInverse_mem_target
  have hloc : ∀ᶠ y in 𝓝 x, coord y ∈ (shellCrossing_logDomain R : Set (ℂ × ℂ)) :=
    hcoord.continuousAt.eventually_mem ((shellCrossing_logDomain R).isOpen.mem_nhds (hcoordx ▸ hw'))
  have hbase : ∀ᶠ y in 𝓝 x, φ y ∈ hd.localInverse.source :=
    (φ.continuous.continuousAt (x := x)).eventually_mem
      (hd.localInverse_open_source.mem_nhds (hpoint.symm ▸ hd.localInverse_mem_source))
  have heq : v =ᶠ[𝓝 x] (ρ deck⁻¹) ∘ H.value ∘ coord := by
    filter_upwards [hloc, hbase] with y hy hy'
    have hrad : Real.exp (-(coord y).1.re) < R ∧ Real.exp (-(coord y).2.re) < R := hy
    have hmodel := (shellCrossing_prototype_logModel A k V hR hrad.1 hrad.2).2.2
    have hlift : H.liftPoint (coord y) = deck • y := (hd.localInverse_right_inv hy').trans (hφ y)
    change v (H.liftPoint (coord y)) = H.value (coord y) at hmodel
    rw [hlift] at hmodel
    have he : v (deck • y) = ρ deck (v y) := v.map_smul' deck y
    rw [he] at hmodel
    change v y = (ρ deck⁻¹) (H.value (coord y))
    rw [← hmodel, map_inv, IsometryEquiv.inv_apply_self]
  obtain ⟨W, hWopen, hWpoint, L, hW⟩ := shellCrossing_contMDiff_locallyLipschitz hcoord
  obtain ⟨T, hT, hTopen, hTpoint⟩ := mem_nhds_iff.mp heq
  obtain ⟨Λ, hΛ⟩ := shellCrossing_angular_lipschitz H
  refine ⟨W ∩ T ∩ U, (1 * Λ) * L, (hWopen.inter hTopen).inter hU,
    ⟨⟨hWpoint, hTpoint⟩, hx⟩, ?_, ?_⟩
  · exact Set.inter_subset_right
  · have hcomp : LipschitzOnWith ((1 * Λ) * L) ((ρ deck⁻¹) ∘ H.value ∘ coord) (W ∩ T ∩ U) :=
      ((ρ deck⁻¹).isometry.lipschitzWith.comp hΛ).comp_lipschitzOnWith
        (hW.mono (Set.inter_subset_left.trans Set.inter_subset_left))
    intro left hl right hr
    have hleft : v left = ((ρ deck⁻¹) ∘ H.value ∘ coord) left := hT hl.1.2
    have hright : v right = ((ρ deck⁻¹) ∘ H.value ∘ coord) right := hT hr.1.2
    change edist (v left) (v right) ≤ _
    rw [hleft, hright]
    exact hcomp hl hr

def shellCrossing_logShellSet (R : ℝ) (D : Set (ℂ × ℂ)) : Set (shellCrossing_logDomain R) :=
  Subtype.val ⁻¹' ((shellCrossing_logCut R ×ˢ shellCrossing_logCut R) ∩
    shellCrossing_logPolar ⁻¹' D)

lemma shellCrossing_logShell_set_data {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    {D : Set (ℂ × ℂ)} (hD : MeasurableSet D) :
    let lift : shellCrossing_logDomain R → X := fun point ↦ (V.crossing b).liftPoint point.1
    MeasurableSet (shellCrossing_logShellSet R D) ∧
      Set.InjOn lift (shellCrossing_logShellSet R D) ∧
      lift '' shellCrossing_logShellSet R D =
        ((V.crossing b).liftPoint '' (shellCrossing_logCut R ×ˢ shellCrossing_logCut R)) ∩
          proj ⁻¹' crossingBaseRegion N b D := by
  let cut := shellCrossing_logCut R ×ˢ shellCrossing_logCut R
  let H := V.crossing b
  let lift : shellCrossing_logDomain R → X := fun point ↦ H.liftPoint point.1
  have hcut : MeasurableSet (shellCrossing_logCut R) :=
    (measurableSet_Iio.preimage (f := fun w : ℂ ↦ Real.exp (-w.re)) (by fun_prop)).inter
      (measurableSet_Ioc.preimage Complex.continuous_im.measurable)
  have hpolar : Continuous shellCrossing_logPolar :=
    continuous_iff_continuousAt.mpr (fun p ↦ (shellCrossing_logPolar_hasFDerivAt p).continuousAt)
  have hparam {w : ℂ × ℂ} (hw : w ∈ cut) :
      proj (H.liftPoint w) ∈ crossingBaseRegion N b (crossingTruncatedBidisk R 0) ∧
        crossingCoordinate N b (proj (H.liftPoint w)) = shellCrossing_logPolar w :=
    let hh := shellCrossing_prototype_logModel A k V hR hw.1.1 hw.2.1
    ⟨hh.1, hh.2.1⟩
  have hmap {w : ℂ × ℂ} (hw : w ∈ cut) :
      proj (H.liftPoint w) ∈ crossingBaseRegion N b D ↔ shellCrossing_logPolar w ∈ D := by
    change (_ ∧ crossingCoordinate N b (proj (H.liftPoint w)) ∈ D) ↔ _
    rw [(hparam hw).2, and_iff_right (hparam hw).1.1]
  refine ⟨((hcut.prod hcut).inter (hD.preimage hpolar.measurable)).preimage measurable_subtype_coe,
    ?_, ?_⟩
  · intro left hl right hr heq
    have hh := congrArg (crossingCoordinate N b ∘ proj) heq
    change crossingCoordinate N b (proj (H.liftPoint left.1)) =
      crossingCoordinate N b (proj (H.liftPoint right.1)) at hh
    have hl' : left.1 ∈ cut := hl.1
    have hr' : right.1 ∈ cut := hr.1
    rw [(hparam hl').2, (hparam hr').2] at hh
    exact Subtype.ext (Prod.ext
      ((shellCrossing_logCut_bijOn R).2.1 hl'.1 hr'.1 (congrArg Prod.fst hh))
      ((shellCrossing_logCut_bijOn R).2.1 hl'.2 hr'.2 (congrArg Prod.snd hh)))
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.1, hw.1, rfl⟩, (hmap hw.1).mpr hw.2⟩
    · rintro ⟨⟨w, hw, rfl⟩, hx⟩
      exact ⟨⟨w, ⟨hw.1.1, hw.2.1⟩⟩, ⟨hw, (hmap hw).mp hx⟩, rfl⟩

lemma shellCrossing_baseRegion_measurable {b : B.crossings} {D : Set (ℂ × ℂ)}
    [MeasurableSpace M] [BorelSpace M] (hD : MeasurableSet D) :
    MeasurableSet (crossingBaseRegion N b D) := by
  letI := N.ambientCharts
  let chart := (N.crossingChart b).chart
  have hsource : IsOpen (C.inclusion ⁻¹' chart.source) :=
    chart.open_source.preimage C.interior_embedding.continuous
  have hcont : ContinuousOn (crossingCoordinate N b) (C.inclusion ⁻¹' chart.source) :=
    chart.continuousOn.comp C.interior_embedding.continuous.continuousOn (fun _ h ↦ h)
  let val : (C.inclusion ⁻¹' chart.source : Set M) → M := Subtype.val
  have hmeas : Measurable (crossingCoordinate N b ∘ val) :=
    (continuousOn_iff_continuous_restrict.mp hcont).measurable
  have hset : crossingBaseRegion N b D = val '' ((crossingCoordinate N b ∘ val) ⁻¹' D) := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩⟩
  rw [hset]
  exact (MeasurableEmbedding.subtype_coe hsource.measurableSet).measurableSet_image.mpr
    (hD.preimage hmeas)

set_option maxHeartbeats 1500000 in
lemma shellCrossing_sectionEnergy_log (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v))
    (f : FlatBundleSection ρ X) {F : Set X}
    (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X)) :
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, ℂ × ℂ)
    let Y := shellCrossing_logDomain R
    letI : ChartedSpace (ℂ × ℂ) Y := Y.instChartedSpace
    let g := shellCrossing_logMetric A k V hR hsmooth
    letI : RiemannianBundle (fun point : Y ↦ TangentSpace J point) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℂ × ℂ) (fun point : Y ↦ TangentSpace J point) :=
      shellCrossing_metric_continuous g
    letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric J Y
    letI : PseudoEMetricSpace Y := PseudoEMetricSpace.ofRiemannianMetric J Y
    letI : IsRiemannianManifold J Y := shellCrossing_metric_riemannian g
    let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
    let hU := crossingBidisk_isOpen (N := N) b R
    let lift : Y → X := fun point ↦ (V.crossing b).liftPoint point.1
    ∀ hf : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (f : X → Z),
      ∃ hlog : HasLocallyFiniteKSEnergy J Set.univ ((f : X → Z) ∘ lift),
        ∀ D : Set (ℂ × ℂ), MeasurableSet D → D ⊆ crossingTruncatedBidisk R 0 →
          sectionEnergyOpen I proj hU (ρ := ρ) (fun deck x _ ↦ f.map_smul' deck x) hf hF
            (crossingBaseRegion N b D) = ksEnergy J hlog (shellCrossing_logShellSet R D) := by
  dsimp only
  intro hf
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, ℂ × ℂ)
  let Y := shellCrossing_logDomain R
  letI : ChartedSpace (ℂ × ℂ) Y := Y.instChartedSpace
  let g := shellCrossing_logMetric A k V hR hsmooth
  letI : RiemannianBundle (fun point : Y ↦ TangentSpace J point) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (ℂ × ℂ) (fun point : Y ↦ TangentSpace J point) :=
    shellCrossing_metric_continuous g
  letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric J Y
  letI : PseudoEMetricSpace Y := PseudoEMetricSpace.ofRiemannianMetric J Y
  letI : IsRiemannianManifold J Y := shellCrossing_metric_riemannian g
  letI : LocallyCompactSpace Y := Y.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let lift : Y → X := fun point ↦ (V.crossing b).liftPoint point.1
  let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
  let x₀ := (V.crossing b).liftPoint 0
  haveI : Nonempty Z := ⟨f x₀⟩
  haveI : Countable G := shellCrossing_deck_countable hproj x₀
  have hlocal : IsLocalDiffeomorph J I 1 lift := shellCrossing_logLift_local A k V hR hsmooth
  have hmap : Set.MapsTo lift Set.univ (proj ⁻¹' U) := by
    intro point _
    have hp : Real.exp (-point.1.1.re) < R ∧ Real.exp (-point.1.2.re) < R := point.2
    exact (shellCrossing_prototype_logModel A k V hR hp.1 hp.2).1
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ E := by
    rw [smoothDensity_model_finrank N (proj x₀), Module.finrank_prod, Complex.finrank_real_complex]
  have hiso : ∀ point ∈ (Set.univ : Set Y), ∀ left right : TangentSpace J point,
      inner ℝ (mfderiv J I lift point left) (mfderiv J I lift point right) = inner ℝ left right :=
    fun point _ left right ↦ (shellCrossing_logMetric_inner A k V hR hsmooth point left right).symm
  obtain ⟨hlog, henergy⟩ := shellCrossing_ksEnergy_localDiffeomorph hf isOpen_univ hmap hdim hiso
    (fun point _ ↦ hlocal point)
  refine ⟨hlog, fun D hD hDU ↦ ?_⟩
  let W := crossingBaseRegion N b D
  have hWU : W ⊆ U := Set.inter_subset_inter_right _ (Set.preimage_mono hDU)
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have hW : MeasurableSet (proj ⁻¹' W) :=
    (shellCrossing_baseRegion_measurable (b := b) hD).preimage hproj.toIsQuotientMap.continuous.measurable
  obtain ⟨hT, hslice⟩ := shellCrossing_prototype_slice A k V hR hproj
  obtain ⟨hDlog, hinj, himage⟩ := shellCrossing_logShell_set_data A k V hR (D := D) hD
  rw [shellCrossing_sectionEnergy_slice K hproj hsmooth hmetric _ hWU hW f hf hF hT
    (fun x hx ↦ hslice x (hWU hx)), ← himage]
  exact (henergy _ hDlog (Set.subset_univ _) hinj).2.symm

noncomputable def shellCrossing_signedAxisBasis : OrthonormalBasis (Fin 2) ℝ ℂ :=
  Complex.orthonormalBasisOneI.map (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ))

noncomputable def shellCrossing_signedBasis : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (shellCrossing_signedAxisBasis.toBasis.prod shellCrossing_signedAxisBasis.toBasis).reindex
    finSumFinEquiv

lemma shellCrossing_signedBasis_volume : shellCrossing_signedBasis.addHaar =
    (volume : Measure (ℂ × ℂ)) := by
  rw [shellCrossing_signedBasis, Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar,
    OrthonormalBasis.addHaar_eq_volume, Measure.volume_eq_prod]

lemma shellCrossing_signedBasis_apply (index : Fin 4) : shellCrossing_signedBasis index =
    (![(-1, 0), (Complex.I, 0), (0, -1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) index := by
  fin_cases index <;> apply Prod.ext <;>
    simp [shellCrossing_signedBasis, shellCrossing_signedAxisBasis, finSumFinEquiv, Fin.addCases,
      Module.Basis.reindex_apply, OrthonormalBasis.map_apply, Complex.toBasis_orthonormalBasisOneI]

section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {U : TopologicalSpace.Opens D}

lemma shellCrossing_subtype_chart_source (center : U) :
    (extChartAt 𝓘(ℝ, D) center).source = Set.univ := by
  rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
  simp

lemma shellCrossing_subtype_chart_target (center : U) :
    (extChartAt 𝓘(ℝ, D) center).target = (U : Set D) := by
  rw [U.extChartAt_target_eq, extChartAt_model_space_eq_id]
  simp

lemma shellCrossing_subtype_chart_val (center : U) {point : D} (hp : point ∈ U) :
    ((extChartAt 𝓘(ℝ, D) center).symm point : D) = point := by
  rw [U.coe_extChartAt_symm_apply center (by rwa [shellCrossing_subtype_chart_target]),
    extChartAt_model_space_eq_id]
  rfl

lemma shellCrossing_subtype_chart_apply (center point : U) :
    extChartAt 𝓘(ℝ, D) center point = point.1 := by
  let e := extChartAt 𝓘(ℝ, D) center
  have hp : point ∈ e.source := by
    rw [show e.source = Set.univ from shellCrossing_subtype_chart_source center]
    exact Set.mem_univ _
  have htarget : e point ∈ (U : Set D) := by
    rw [← shellCrossing_subtype_chart_target center]
    exact e.map_source hp
  exact (shellCrossing_subtype_chart_val center htarget).symm.trans
    (congrArg Subtype.val (e.left_inv hp))

lemma shellCrossing_subtype_chart_deriv (center : U) {point : D} (hp : point ∈ U) (vec : D) :
    (show D from mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (extChartAt 𝓘(ℝ, D) center).symm point vec) = vec := by
  let I := 𝓘(ℝ, D)
  let e := extChartAt I center
  let val : U → D := Subtype.val
  have heq : val ∘ e.symm =ᶠ[nhds point] id :=
    Filter.Eventually.mono (U.isOpen.mem_nhds hp) (fun _ hy ↦ shellCrossing_subtype_chart_val center hy)
  have hdiff : MDifferentiableAt I I e.symm point := by
    apply mdifferentiableOn_extChartAt_symm.mdifferentiableAt
    rw [shellCrossing_subtype_chart_target]
    exact U.isOpen.mem_nhds hp
  have hid : (mfderiv I I (val ∘ e.symm) point : D →L[ℝ] D) = ContinuousLinearMap.id ℝ D := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (val ∘ e.symm) point = _
    exact ((hasFDerivAt_id point).congr_of_eventuallyEq heq).fderiv
  have hval (w : D) : (mfderiv I I val (e.symm point) : D →L[ℝ] D) w = w :=
    DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := I) (e.symm point)) w
  have h : (mfderiv I I (val ∘ e.symm) point : D →L[ℝ] D) vec =
      (mfderiv I I val (e.symm point) : D →L[ℝ] D)
        (mfderiv I I e.symm point vec) := mfderiv_comp_apply point
    (contMDiff_subtype_val (I := I) (n := 1) (U := U) |>.mdifferentiableAt one_ne_zero) hdiff vec
  exact (hval _).symm.trans (h.symm.trans (congrArg (fun map : D →L[ℝ] D ↦ map vec) hid))

variable [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, D) x)]
  [IsContinuousRiemannianBundle D (fun x : U ↦ TangentSpace 𝓘(ℝ, D) x)]

lemma shellCrossing_subtype_ae_chart (center : U) {μ : Measure D} [μ.IsAddHaarMeasure]
    {property : U → Prop} (h : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, D) U, property x) :
    ∀ᵐ point ∂μ.restrict U, property ((extChartAt 𝓘(ℝ, D) center).symm point) := by
  let e := extChartAt 𝓘(ℝ, D) center
  have hsub : {x | ¬ property x} ⊆ e.source := by
    rw [shellCrossing_subtype_chart_source]; exact Set.subset_univ _
  have hzero := (riemannianVolume_eq_zero_iff_image_of_subset hsub μ).mp (ae_iff.mp h)
  rw [ae_iff, Measure.restrict_apply' U.isOpen.measurableSet]
  refine measure_mono_null (fun point hp ↦ ?_) hzero
  have hpt : point ∈ e.target := by rw [shellCrossing_subtype_chart_target]; exact hp.2
  exact ⟨e.symm point, hp.1, e.right_inv hpt⟩

set_option maxHeartbeats 1000000 in
lemma shellCrossing_subtype_lintegral_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : Module.Basis ι ℝ D) (index : Fin (Module.finrank ℝ D) ≃ ι)
    (center : U) {T : Set D} (hT : MeasurableSet T) (hTU : T ⊆ U) (weight : U → ℝ≥0∞) :
    let I := 𝓘(ℝ, D)
    let e := extChartAt I center
    let gram (point : U) : Matrix ι ι ℝ :=
      Matrix.gram ℝ (fun i ↦ (show TangentSpace I point from basis i))
    (∫⁻ x in Subtype.val ⁻¹' T, weight x ∂riemannianVolume I U) =
      ∫⁻ y in T, ENNReal.ofReal (Real.sqrt (gram (e.symm y)).det) * weight (e.symm y) ∂basis.addHaar := by
  classical
  let I := 𝓘(ℝ, D)
  let e := extChartAt I center
  let val : U → D := Subtype.val
  let μ := riemannianVolume I U
  let jac (point : D) := ENNReal.ofReal (smoothDensity_jacobian D basis e.symm point)
  let gram (point : U) : Matrix ι ι ℝ :=
    Matrix.gram ℝ (fun i ↦ (show TangentSpace I point from basis i))
  change (∫⁻ x in val ⁻¹' T, weight x ∂μ) =
    ∫⁻ y in T, ENNReal.ofReal (Real.sqrt (gram (e.symm y)).det) * weight (e.symm y) ∂basis.addHaar
  have htarget : e.target = (U : Set D) := shellCrossing_subtype_chart_target center
  have hreg : ContMDiffOn I I 1 e.symm (U : Set D) := by
    rw [← htarget]
    exact contMDiffOn_extChartAt_symm center
  have hvec (vec : D) : ContinuousOn
      (fun point : D ↦ (⟨e.symm point, mfderiv I I e.symm point vec⟩ : TangentBundle I U)) U := by
    let lift (point : D) := (tangentBundleModelSpaceHomeomorph I).symm (point, vec)
    have hcont : Continuous lift := (tangentBundleModelSpaceHomeomorph I).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    have h := (hreg.continuousOn_tangentMapWithin le_rfl U.isOpen.uniqueMDiffOn).comp
      hcont.continuousOn (show Set.MapsTo lift U (Bundle.TotalSpace.proj ⁻¹' (U : Set D)) from
        fun point hp ↦ hp)
    refine h.congr fun point hp ↦ ?_
    have hv := mfderivWithin_of_mem_nhds (I := I) (I' := I) (f := (e.symm : D → U))
      (U.isOpen.mem_nhds hp)
    change _ = (⟨e.symm point, mfderivWithin I I e.symm U point vec⟩ : TangentBundle I U)
    rw [hv]
  have hjac : ContinuousOn jac (U : Set D) := by
    have hgram : ContinuousOn
        (fun point : D ↦ Matrix.gram ℝ (fun i ↦ mfderiv I I e.symm point (basis i))) U := by
      apply continuousOn_pi.mpr
      intro row
      apply continuousOn_pi.mpr
      intro col
      simpa only [Matrix.gram_apply] using (hvec (basis row)).inner_bundle (hvec (basis col))
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hgram))
  have hembed : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have hmap : Measure.map val μ = (basis.addHaar.restrict U).withDensity jac := by
    ext S hS
    rw [Measure.map_apply hembed.measurable hS, withDensity_apply _ hS, Measure.restrict_restrict hS]
    have hinj : Set.InjOn e.symm (S ∩ (U : Set D)) := e.symm.injOn.mono (by
      change S ∩ (U : Set D) ⊆ e.target
      rw [htarget]; exact Set.inter_subset_right)
    have himage : e.symm '' (S ∩ (U : Set D)) = val ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change (e.symm p).val ∈ S
        rw [shellCrossing_subtype_chart_val center hp.2]
        exact hp.1
      · intro hx
        refine ⟨val x, ⟨hx, x.2⟩, ?_⟩
        exact Subtype.ext (shellCrossing_subtype_chart_val center x.2)
    rw [← himage]
    exact smoothDensity_volume_image_basis basis index (hS.inter U.isOpen.measurableSet) hinj
      (fun point hp ↦ (hreg.contMDiffAt (U.isOpen.mem_nhds hp.2)).mdifferentiableAt one_ne_zero)
  have hmeasPres : MeasurePreserving val μ ((basis.addHaar.restrict U).withDensity jac) :=
    ⟨hembed.measurable, hmap⟩
  have hchange := (hmeasPres.restrict_preimage hT).lintegral_comp_emb hembed (weight ∘ e.symm)
  have hval (point : U) : e.symm (val point) = point :=
    Subtype.ext (shellCrossing_subtype_chart_val center point.2)
  simp only [Function.comp_apply, hval] at hchange
  rw [hchange, restrict_withDensity hT, Measure.restrict_restrict_of_subset hTU,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      ((hjac.aemeasurable U.isOpen.measurableSet).mono_ac
        (Measure.restrict_mono hTU le_rfl).absolutelyContinuous)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hT fun point hp ↦ ?_
  have heq : (fun i ↦ mfderiv I I e.symm point (basis i)) =
      (fun i ↦ (show TangentSpace I (e.symm point) from basis i)) :=
    funext (fun i ↦ shellCrossing_subtype_chart_deriv center (hTU hp) (basis i))
  simp only [Pi.mul_apply, jac, smoothDensity_jacobian, gram, mul_comm]
  exact congrArg (fun matrix : Matrix ι ι ℝ ↦
    weight (e.symm point) * ENNReal.ofReal (Real.sqrt matrix.det)) (congrArg (Matrix.gram ℝ) heq)

end

lemma shellCrossing_logPolar_measurePreserving {R : ℝ} (hR : 0 < R) :
    MeasurePreserving shellCrossing_logPolar
      (volume.restrict (shellCrossing_logCut R ×ˢ shellCrossing_logCut R))
      (crossingReferenceMeasure.restrict (crossingTruncatedBidisk R 0)) := by
  let interval := Set.Ioi (diskLogRadius R) ×ˢ Set.Ioc (-Real.pi) Real.pi
  let coordinates := Complex.measurableEquivRealProd
  have hpre : coordinates ⁻¹' interval = shellCrossing_logCut R := by
    ext point
    exact and_congr_left' (protoAux_logRadius_lt hR)
  have hchange := Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_Ioi.prod measurableSet_Ioc : MeasurableSet interval)
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ioc] at hchange
  have hsingle := (shellCrossing_logReferenceMap hR).comp hchange
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  letI : SFinite crossingLogPolarMeasure := by unfold crossingLogPolarMeasure; infer_instance
  change MeasurePreserving _ _
    ((crossingLogPolarMeasure.prod crossingLogPolarMeasure).restrict
      (complexAnnulus 0 R ×ˢ complexAnnulus 0 R))
  rw [← Measure.prod_restrict]
  exact hsingle.prod hsingle

lemma shellCrossing_logPolar_frame (point : ℂ × ℂ) (index : Fin 4) :
    (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) shellCrossing_logPolar point)
      (shellCrossing_signedBasis index) = crossingLogPolarFrame (shellCrossing_logPolar point) index := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ shellCrossing_logPolar point) (shellCrossing_signedBasis index) = _
  rw [(shellCrossing_logPolar_hasFDerivAt point).fderiv, shellCrossing_signedBasis_apply]
  fin_cases index <;> simp [crossingLogPolarFrame, Complex.conjCLE_apply, mul_comm]

noncomputable def shellCrossing_angleCoordinates (first : Bool) :
    ((ℂ × ℝ) × ℝ) ≃L[ℝ] (ℂ × ℂ) :=
  let second := (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.equivRealProdCLM.symm)
  if first then second.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ) else second

lemma shellCrossing_angleCoordinates_apply (first : Bool) (point : ℂ × ℝ) (angle : ℝ) :
    shellCrossing_angleCoordinates first (point, angle) =
      if first then (⟨point.2, angle⟩, point.1) else (point.1, ⟨point.2, angle⟩) := by
  cases first <;> rfl

lemma shellCrossing_angleCoordinates_preserving (first : Bool) :
    MeasurePreserving (shellCrossing_angleCoordinates first) := by
  have hassoc : MeasurePreserving (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℝ) :=
    volume_preserving_prodAssoc
  have hprod : MeasurePreserving
      ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.equivRealProdCLM.symm) :=
    (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_real_prod.symm
  cases first
  · exact hprod.comp hassoc
  · exact (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))).comp
      (hprod.comp hassoc)

section
open Filter TopologicalSpace

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  {U : TopologicalSpace.Opens D}

lemma shellCrossing_subtype_chart_fwd_deriv (center point : U) (vec : D) :
    (show D from mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (extChartAt 𝓘(ℝ, D) center) point vec) = vec := by
  have heq : (extChartAt 𝓘(ℝ, D) center : U → D) = Subtype.val :=
    funext (shellCrossing_subtype_chart_apply center)
  have h := congrArg (fun map : U → D ↦
    (show D →L[ℝ] D from mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) map point) vec) heq
  exact h.trans (DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, D)) point) vec)

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, D) 0 D
  (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point))
variable {Q : Type*} [MetricSpace Q] [CompleteSpace Q] [IsCATZeroSpace Q] {f : U → Q}

lemma shellCrossing_subtype_directional_measurable (vec : D) :
    let I := 𝓘(ℝ, D)
    letI : RiemannianBundle (fun point : U ↦ TangentSpace I point) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace I point) :=
      shellCrossing_metric_continuous g
    letI : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
    letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric I U
    letI : IsRiemannianManifold I U := shellCrossing_metric_riemannian g
    ∀ hf : HasLocallyFiniteKSEnergy I Set.univ f,
    AEMeasurable (fun x : U ↦ ksDirectionalEnergy ((ksPullbackTensor I hf).form x) vec)
      (riemannianVolume I U) := by
  let I := 𝓘(ℝ, D)
  letI : RiemannianBundle (fun point : U ↦ TangentSpace I point) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace I point) :=
    shellCrossing_metric_continuous g
  letI : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
  letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric I U
  letI : IsRiemannianManifold I U := shellCrossing_metric_riemannian g
  change ∀ hf : HasLocallyFiniteKSEnergy I Set.univ f,
    AEMeasurable (fun x : U ↦ ksDirectionalEnergy ((ksPullbackTensor I hf).form x) vec)
      (riemannianVolume I U)
  intro hf
  let field : (x : U) → TangentSpace I x := fun _ ↦ vec
  have hfield : IsLocallyLipschitzKSVectorField I Set.univ field := by
    intro center
    dsimp only
    intro point hp
    refine ⟨_, self_mem_nhdsWithin, 0, ?_⟩
    intro left _ right _
    have hconst (y : D) : ksVectorFieldInChart I center field y = vec :=
      shellCrossing_subtype_chart_fwd_deriv center ((extChartAt I center).symm y) vec
    rw [hconst, hconst, edist_self]
    exact zero_le
  letI : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let μ := riemannianVolume I U
  have hμ : μ.restrict (⋃ index, compactCovering U index) = μ := by
    rw [iUnion_compactCovering, Measure.restrict_univ]
  change AEMeasurable (fun x : U ↦ (ksPullbackTensor I hf).form x (field x) (field x)) μ
  rw [← hμ, aemeasurable_iUnion_iff]
  intro index
  exact (ksPullbackTensor_integrableOn_compact I hf field field hfield hfield
    (isCompact_compactCovering U index) (Set.subset_univ _)).aemeasurable

set_option maxHeartbeats 800000 in
lemma shellCrossing_subtype_directional_const (center : U) (vec : D) (energy : ℝ)
    (hquot : ∀ (x y : U) (time : ℝ), 0 < time → y.1 = x.1 + time • vec →
      dist (f y) (f x) ^ 2 / time ^ 2 = energy) :
    let I := 𝓘(ℝ, D)
    letI : RiemannianBundle (fun point : U ↦ TangentSpace I point) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace I point) :=
      shellCrossing_metric_continuous g
    letI : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
    letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric I U
    letI : IsRiemannianManifold I U := shellCrossing_metric_riemannian g
    ∀ hf : HasLocallyFiniteKSEnergy I Set.univ f,
    ∀ᵐ x ∂riemannianVolume I U, ksDirectionalEnergy ((ksPullbackTensor I hf).form x) vec = energy := by
  let I := 𝓘(ℝ, D)
  letI : RiemannianBundle (fun point : U ↦ TangentSpace I point) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace I point) :=
    shellCrossing_metric_continuous g
  letI : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
  letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric I U
  letI : IsRiemannianManifold I U := shellCrossing_metric_riemannian g
  change ∀ hf : HasLocallyFiniteKSEnergy I Set.univ f,
    ∀ᵐ x ∂riemannianVolume I U, ksDirectionalEnergy ((ksPullbackTensor I hf).form x) vec = energy
  intro hf
  let e := extChartAt I center
  let μ := riemannianVolume I U
  let density := fun x : U ↦ ksDirectionalEnergy ((ksPullbackTensor I hf).form x) vec
  have hmeas : AEMeasurable density μ := shellCrossing_subtype_directional_measurable g vec hf
  letI : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hμ : μ.restrict (⋃ index, compactCovering U index) = μ := by
    rw [iUnion_compactCovering, Measure.restrict_univ]
  change ∀ᵐ x ∂μ, density x = energy
  rw [← hμ, ae_restrict_iUnion_iff]
  intro index
  let K := compactCovering U index
  have hK : IsCompact K := isCompact_compactCovering U index
  have hsource : e.source = Set.univ := shellCrossing_subtype_chart_source center
  have htarget : e.target = (U : Set D) := shellCrossing_subtype_chart_target center
  have hcompact : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  obtain ⟨δ, hδ, hthin⟩ := hcompact.exists_thickening_subset_open U.isOpen (Subtype.coe_image_subset _ _)
  have hlimit := (ksPullbackTensor I hf).directional_limit center vec K hK (by
    rw [show (extChartAt I center).source = Set.univ from hsource,
      show (extChartAt I center).target = (U : Set D) from htarget, U.isOpen.interior_eq]
    intro x _
    refine ⟨trivial, trivial, ?_⟩
    change extChartAt I center x ∈ (U : Set D)
    rw [shellCrossing_subtype_chart_apply]
    exact x.2)
  have hsmall : ∀ᶠ time : ℝ in 𝓝[>] 0, 0 < time ∧ ‖time‖ * ‖vec‖ < δ := by
    have hpos : ∀ᶠ time : ℝ in 𝓝[>] 0, 0 < time := self_mem_nhdsWithin
    refine hpos.and (mem_nhdsWithin_of_mem_nhds ?_)
    exact (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds (by simpa)
  have hevent := hlimit.congr' (show _ =ᶠ[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ ∫⁻ x in K, ENNReal.ofReal |energy - density x| ∂μ) from by
    filter_upwards [hsmall] with time ht
    refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
    have hxchart : e x = x.1 := shellCrossing_subtype_chart_apply center x
    have hpoint : e x + time • vec ∈ (U : Set D) := hthin <| (Metric.mem_thickening_iff).mpr
      ⟨x.1, ⟨x, hx, rfl⟩, by rw [hxchart, dist_eq_norm, add_sub_cancel_left, norm_smul]; exact ht.2⟩
    have hnew := shellCrossing_subtype_chart_val center hpoint
    have hderiv := shellCrossing_subtype_chart_deriv center
      (show e x ∈ (U : Set D) from hxchart.symm ▸ x.2) vec
    change ENNReal.ofReal |dist (f (e.symm (e x + time • vec))) (f x) ^ 2 / time ^ 2 -
      (ksPullbackTensor I hf).form x (mfderiv I I e.symm (e x) vec)
        (mfderiv I I e.symm (e x) vec)| = _
    rw [hquot x _ time ht.1 (hnew.trans (congrArg (· + time • vec) hxchart))]
    exact congrArg (fun dir : D ↦ ENNReal.ofReal |energy - (ksPullbackTensor I hf).form x dir dir|) hderiv)
  have hzero := tendsto_nhds_unique hevent tendsto_const_nhds
  have haemeas : AEMeasurable (fun x : U ↦ ENNReal.ofReal |energy - density x|) (μ.restrict K) :=
    ((aemeasurable_const.sub (hmeas.mono_measure Measure.restrict_le_self)).abs).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' haemeas).mp hzero.symm] with x hx
  have habs : |energy - density x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))) |>.symm

end

open Filter Set in
lemma shellCrossing_continuous_of_interval_control {Q : Type*} [MetricSpace Q] (curve : ℝ → Q)
    (hcontrol : ∀ lower upper : ℝ, lower ≤ upper → ∃ control : ℝ → ℝ,
      IntegrableOn control (Icc lower upper) ∧
      ∀ left ∈ Icc lower upper, ∀ right ∈ Icc lower upper,
        left ≤ right → dist (curve left) (curve right) ≤ ∫ time in Icc left right, control time) :
    Continuous curve := by
  apply continuous_iff_continuousAt.mpr
  intro time
  let lower := time - 1
  let upper := time + 1
  have ht : time ∈ Ioo lower upper := ⟨by dsimp [lower]; linarith, by dsimp [upper]; linarith⟩
  obtain ⟨control, hint, hbound⟩ := hcontrol lower upper (ht.1.trans ht.2).le
  let primitive := fun s ↦ ∫ t in lower..s, control t
  have hc : ContinuousOn primitive (Icc lower upper) := by
    rw [← uIcc_of_le (ht.1.trans ht.2).le] at hint ⊢
    exact intervalIntegral.continuousOn_primitive_interval hint
  have hle (left right : ℝ) (hl : left ∈ Icc lower upper) (hr : right ∈ Icc lower upper)
      (hle : left ≤ right) : dist (curve left) (curve right) ≤ primitive right - primitive left := by
    have hli : IntervalIntegrable control volume lower left :=
      (show IntegrableOn control (uIcc lower left) from
        uIcc_of_le hl.1 ▸ hint.mono_set (Icc_subset_Icc_right hl.2)).intervalIntegrable
    have hri : IntervalIntegrable control volume lower right :=
      (show IntegrableOn control (uIcc lower right) from
        uIcc_of_le hr.1 ▸ hint.mono_set (Icc_subset_Icc_right hr.2)).intervalIntegrable
    rw [show primitive right - primitive left = _ from intervalIntegral.integral_interval_sub_left hri hli,
      intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    exact hbound left hl right hr hle
  have ht' : time ∈ Icc lower upper := Ioo_subset_Icc_self ht
  have hnhds : Icc lower upper ∈ 𝓝 time := Icc_mem_nhds ht.1 ht.2
  have hlim : Tendsto (fun point ↦ |primitive point - primitive time|) (𝓝 time) (𝓝 0) := by
    have h := (hc.continuousAt hnhds).sub (continuousAt_const (x := time) (y := primitive time))
    simpa only [Pi.sub_apply, sub_self, abs_zero] using h.abs.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [hnhds] with point hp
  rcases le_total point time with hpt | htp
  · calc
      _ ≤ primitive time - primitive point := hle point time hp ht' hpt
      _ = -(primitive point - primitive time) := by ring
      _ ≤ _ := neg_le_abs _
  · rw [dist_comm]
    exact (hle time point ht' hp htp).trans (le_abs_self _)

open Filter Set in
lemma shellCrossing_shifted_circle_speed {Q : Type*} [MetricSpace Q] (isometry : Q ≃ᵢ Q)
    (curve representative : ℝ → Q) (heq : representative =ᵐ[volume] curve)
    (htwist : ∀ angle, curve (angle + 2 * Real.pi) = isometry (curve angle))
    (hcontrol : ∀ lower upper : ℝ, lower ≤ upper → ∃ control : ℝ → ℝ,
      IntegrableOn control (Icc lower upper) ∧
      ∀ left ∈ Icc lower upper, ∀ right ∈ Icc lower upper,
        left ≤ right → dist (representative left) (representative right) ≤
          ∫ time in Icc left right, control time)
    (density : ℝ → ℝ) (hspeed : ∀ᵐ angle ∂(volume : Measure ℝ),
      Tendsto (fun h : ℝ ↦ dist (representative (angle + h)) (representative angle) / |h|)
        (𝓝[≠] 0) (𝓝 (Real.sqrt (density angle)))) :
    ENNReal.ofReal (circleEnergy isometry) ≤
      ∫⁻ angle in Ioc (-Real.pi) Real.pi, ENNReal.ofReal (density angle) := by
  let shift : ℝ → ℝ := fun t ↦ t + (-Real.pi)
  have hpres : MeasurePreserving shift := measurePreserving_add_right volume (-Real.pi)
  have hemb : MeasurableEmbedding shift := (Homeomorph.addRight (-Real.pi)).measurableEmbedding
  have hcont := shellCrossing_continuous_of_interval_control representative hcontrol
  have hshifteq := hpres.quasiMeasurePreserving.ae_eq_comp heq
  have hshiftcont : Continuous (representative ∘ shift) := hcont.comp (continuous_id.add continuous_const)
  have hshifttwist (angle : ℝ) :
      (curve ∘ shift) (angle + 2 * Real.pi) = isometry ((curve ∘ shift) angle) := by
    simpa [shift, add_right_comm] using htwist (shift angle)
  have hpre (left right : ℝ) : shift ⁻¹' Icc (shift left) (shift right) = Icc left right := by
    ext t
    simp [shift]
  obtain ⟨control, hint, hbound⟩ := hcontrol (shift 0) (shift (2 * Real.pi)) (by
    dsimp [shift]; linarith [Real.pi_pos])
  have hint' : IntegrableOn (control ∘ shift) (Icc 0 (2 * Real.pi)) := by
    have h := hpres.restrict_preimage (measurableSet_Icc (a := shift 0) (b := shift (2 * Real.pi)))
    rw [hpre] at h
    exact (h.integrable_comp_emb hemb).mpr hint
  have hACT : IsACTwistedCircleMap isometry (representative ∘ shift) := by
    refine ⟨shellCrossing_circleTwist isometry hshiftcont hshifteq hshifttwist,
      control ∘ shift, hint', ?_⟩
    intro left hl right hr hle
    have h := hpres.restrict_preimage (measurableSet_Icc (a := shift left) (b := shift right))
    rw [hpre] at h
    have hins (point : ℝ) (hp : point ∈ Icc 0 (2 * Real.pi)) :
        shift point ∈ Icc (shift 0) (shift (2 * Real.pi)) := by
      rw [← Set.mem_preimage, hpre]; exact hp
    rw [show (∫ u in Icc left right, (control ∘ shift) u) = _ from h.integral_comp hemb control]
    exact hbound _ (hins left hl) _ (hins right hr) (add_le_add_left hle _)
  have hspeed' : ∀ᵐ angle ∂(volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)),
      Tendsto (fun h : ℝ ↦ dist ((representative ∘ shift) (angle + h))
        ((representative ∘ shift) angle) / |h|) (𝓝[≠] 0) (𝓝 (Real.sqrt ((density ∘ shift) angle))) := by
    refine ae_mono Measure.restrict_le_self ?_
    filter_upwards [hpres.quasiMeasurePreserving.ae hspeed] with angle hangle
    simpa [Function.comp_apply, shift, add_right_comm] using hangle
  have h := shellCrossing_circleSpeed isometry hACT (density ∘ shift) hspeed'
  have hpre' : shift ⁻¹' Ioo (-Real.pi) Real.pi = Ioo 0 (2 * Real.pi) := by
    ext t
    change (-Real.pi < shift t ∧ shift t < Real.pi) ↔ (0 < t ∧ t < 2 * Real.pi)
    dsimp [shift]
    constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  have hcut := hpres.restrict_preimage (measurableSet_Ioo (a := -Real.pi) (b := Real.pi))
  rw [hpre'] at hcut
  rw [← restrict_Ioo_eq_restrict_Ioc, ← hcut.lintegral_comp_emb hemb]
  exact h

section
open Filter TopologicalSpace

variable {D F₀ Q : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasureSpace D] [BorelSpace D] [(volume : Measure D).IsAddHaarMeasure] [SecondCountableTopology D]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [MeasureSpace F₀] [BorelSpace F₀] [(volume : Measure F₀).IsAddHaarMeasure]
  [MetricSpace Q] [CompleteSpace Q] [IsCATZeroSpace Q] {U : TopologicalSpace.Opens D}

set_option maxHeartbeats 1000000 in
lemma shellCrossing_subtype_circle_integral
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, D) 0 D (fun point : U ↦ TangentSpace 𝓘(ℝ, D) point))
    (center : U) (coordinates : (F₀ × ℝ) ≃L[ℝ] D) (hvol : MeasurePreserving coordinates)
    (base : Set F₀) (hbase : IsOpen base) (hpre : coordinates ⁻¹' (U : Set D) = base ×ˢ Set.univ)
    (isometry : Q ≃ᵢ Q) (f : U → Q)
    (htwist : ∀ point ∈ base, ∀ angle,
      f ((extChartAt 𝓘(ℝ, D) center).symm (coordinates (point, angle + 2 * Real.pi))) =
        isometry (f ((extChartAt 𝓘(ℝ, D) center).symm (coordinates (point, angle))))) :
    let I := 𝓘(ℝ, D)
    letI : RiemannianBundle (fun point : U ↦ TangentSpace I point) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace I point) :=
      shellCrossing_metric_continuous g
    letI : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
    letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric I U
    letI : IsRiemannianManifold I U := shellCrossing_metric_riemannian g
    ∀ hf : HasLocallyFiniteKSEnergy I Set.univ f,
      ∀ᵐ point ∂(volume : Measure F₀).restrict base,
        ENNReal.ofReal (circleEnergy isometry) ≤
          ∫⁻ angle in Set.Ioc (-Real.pi) Real.pi,
            let x := (extChartAt I center).symm (coordinates (point, angle))
            ENNReal.ofReal (ksDirectionalEnergy ((ksPullbackTensor I hf).form x) (coordinates (0, 1))) := by
  let I := 𝓘(ℝ, D)
  letI : RiemannianBundle (fun point : U ↦ TangentSpace I point) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle D (fun point : U ↦ TangentSpace I point) :=
    shellCrossing_metric_continuous g
  letI : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
  letI : PseudoEMetricSpace U := PseudoEMetricSpace.ofRiemannianMetric I U
  letI : IsRiemannianManifold I U := shellCrossing_metric_riemannian g
  let e := extChartAt I center
  change ∀ hf : HasLocallyFiniteKSEnergy I Set.univ f, _
  intro hf
  have hchart : coordinates '' (base ×ˢ Set.univ) ⊆ interior e.target ∩ e.symm ⁻¹' Set.univ := by
    rw [show e.target = (U : Set D) from shellCrossing_subtype_chart_target center,
      U.isOpen.interior_eq, Set.preimage_univ, Set.inter_univ, ← hpre]
    exact Set.image_preimage_subset _ _
  obtain ⟨representative, hrep, _, hlines⟩ := ks_absolutelyContinuous_coordinateLines I hf
    center coordinates base Set.univ hbase isOpen_univ inferInstance hchart
  rw [Measure.restrict_univ] at hrep
  have hrepChart := shellCrossing_subtype_ae_chart (μ := volume) center hrep
  have hprod := hvol.restrict_preimage U.isOpen.measurableSet
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hprod
  have hrepProd := hprod.quasiMeasurePreserving.ae hrepChart
  filter_upwards [hlines, Measure.ae_ae_of_ae_prod hrepProd, ae_restrict_mem hbase.measurableSet]
    with point hline heq hp
  dsimp only at hline
  have hcontrol := fun left right hle ↦ hline.1 left right hle (Set.subset_univ _)
  have hspeed := hline.2
  rw [Measure.restrict_univ] at hspeed
  refine shellCrossing_shifted_circle_speed isometry
    (fun angle ↦ f (e.symm (coordinates (point, angle))))
    (fun angle ↦ representative (e.symm (coordinates (point, angle)))) heq (htwist point hp)
    hcontrol _ ?_
  filter_upwards [hspeed] with angle hangle
  have hmem (angle : ℝ) : coordinates (point, angle) ∈ (U : Set D) := by
    change (point, angle) ∈ coordinates ⁻¹' (U : Set D)
    rw [hpre]
    exact ⟨hp, trivial⟩
  have hder := shellCrossing_subtype_chart_deriv center (hmem angle) (coordinates (0, 1))
  convert hangle using 1
  exact congrArg (fun vec : D ↦ 𝓝 (Real.sqrt
    (ksDirectionalEnergy ((ksPullbackTensor I hf).form (e.symm (coordinates (point, angle)))) vec)))
    hder.symm

end

set_option maxHeartbeats 1400000 in
lemma shellCrossing_logDensity (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v)) :
    let J := 𝓘(ℝ, ℂ × ℂ)
    let Y := shellCrossing_logDomain R
    letI : ChartedSpace (ℂ × ℂ) Y := Y.instChartedSpace
    let g := shellCrossing_logMetric A k V hR hsmooth
    letI : RiemannianBundle (fun point : Y ↦ TangentSpace J point) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℂ × ℂ) (fun point : Y ↦ TangentSpace J point) :=
      shellCrossing_metric_continuous g
    letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric J Y
    letI : PseudoEMetricSpace Y := PseudoEMetricSpace.ofRiemannianMetric J Y
    letI : IsRiemannianManifold J Y := shellCrossing_metric_riemannian g
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : Y → Z) (hf : HasLocallyFiniteKSEnergy J Set.univ f),
      ∀ᵐ point ∂riemannianVolume J Y,
        let z := shellCrossing_logPolar point.1
        let gram := Matrix.gram ℝ (fun i ↦ (show TangentSpace J point from shellCrossing_signedBasis i))
        let diagonal := fun i ↦ ksDirectionalEnergy ((ksPullbackTensor J hf).form point)
          (shellCrossing_signedBasis i)
        let first := diagonal 0 + diagonal 1
        let second := diagonal 2 + diagonal 3
        |ksEnergyDensity J hf point * Real.sqrt gram.det -
          ((A.density₁ K z.1).toReal * second + (A.density₂ K z.2).toReal * first)| ≤
          L * ‖z.1‖ * ‖z.2‖ * (first + second) := by
  letI := N.ambientCharts
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, ℂ × ℂ)
  let Y := shellCrossing_logDomain R
  letI : ChartedSpace (ℂ × ℂ) Y := Y.instChartedSpace
  let g := shellCrossing_logMetric A k V hR hsmooth
  letI : RiemannianBundle (fun point : Y ↦ TangentSpace J point) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (ℂ × ℂ) (fun point : Y ↦ TangentSpace J point) :=
    shellCrossing_metric_continuous g
  letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric J Y
  letI : PseudoEMetricSpace Y := PseudoEMetricSpace.ofRiemannianMetric J Y
  letI : IsRiemannianManifold J Y := shellCrossing_metric_riemannian g
  let model := V.crossing b
  let lift : Y → X := fun point ↦ model.liftPoint point.1
  let base := proj ∘ lift
  let q := crossingCoordinate N b ∘ base
  let region := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
  have hRstrict : R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius :=
    ⟨hR.trans_lt (V.inner_small.trans ((V.model_small_crossing b).1.trans_le (by
      linarith [(N.crossingChart b).firstRadius_pos]))),
     hR.trans_lt (V.inner_small.trans ((V.model_small_crossing b).2.trans_le (by
      linarith [(N.crossingChart b).secondRadius_pos])))⟩
  have hpoint (point : Y) : base point ∈ region ∧ q point = shellCrossing_logPolar point.1 :=
    let hh := shellCrossing_prototype_logModel A k V hR point.2.1 point.2.2
    ⟨hh.1, hh.2.1⟩
  have hpre : base ⁻¹' region = Set.univ := Set.eq_univ_of_forall (fun point ↦ (hpoint point).1)
  have hlift : IsLocalDiffeomorph J I 1 lift := shellCrossing_logLift_local A k V hR hsmooth
  have hbase : IsLocalDiffeomorph J I 1 base := fun point ↦
    IsLocalDiffeomorphAt.comp I M (hlift point) (hsmooth (lift point))
  have hm (point : Y) (left right : TangentSpace J point) :
      let d := mfderiv J I base point
      inner ℝ left right = K.openData.pair.metric.inner (base point) (d left) (d right) := by
    dsimp only
    have hd := mfderiv_comp point ((hsmooth (lift point)).mdifferentiableAt one_ne_zero)
      ((hlift point).mdifferentiableAt one_ne_zero)
    have he (vec : TangentSpace J point) := DFunLike.congr_fun hd vec
    have hl := shellCrossing_logMetric_inner A k V hR hsmooth point left right
    change inner ℝ left right = _ at hl
    exact hl.trans ((hmetric (lift point) _ _).trans
      (congrArg₂ (K.openData.pair.metric.inner (base point) · ·) (he left).symm (he right).symm))
  obtain ⟨L, hL, hbound⟩ := shellCrossing_density_localDiffeomorph (Z := Z) K A hRstrict hbase hm
  change ∃ L : ℝ, 0 ≤ L ∧ _
  refine ⟨L, hL, fun f hf ↦ ?_⟩
  have ha := (show ∀ (f : Y → Z) (hf : HasLocallyFiniteKSEnergy J (base ⁻¹' region) f), _ from hbound)
  rw [hpre] at ha
  have haqq := ha f hf
  rw [Measure.restrict_univ] at haqq
  filter_upwards [haqq] with point hp
  let val : Y → ℂ × ℂ := Subtype.val
  let derivative : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv J J q point
  let hpcoord := shellCrossing_coordinate_localDiffeomorph b (hpoint point).1.1
  let hq := IsLocalDiffeomorphAt.comp J (ℂ × ℂ) (hbase point) hpcoord
  let equiv : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := hq.mfderivToContinuousLinearEquiv one_ne_zero
  have hequiv : derivative = equiv := rfl
  have hqeq : q = shellCrossing_logPolar ∘ val := funext (fun x ↦ (hpoint x).2)
  have hderiv (index : Fin 4) :
      derivative (shellCrossing_signedBasis index) = crossingLogPolarFrame (q point) index := by
    have hd := mfderiv_comp_apply point
      ((shellCrossing_logPolar_localDiffeomorph (val point)).mdifferentiableAt one_ne_zero)
      ((TauCeti.isLocalDiffeomorph_subtype_val (I := J) (n := 1) point).mdifferentiableAt one_ne_zero)
      (shellCrossing_signedBasis index)
    change (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv J J (shellCrossing_logPolar ∘ val) point)
      (shellCrossing_signedBasis index) = _ at hd
    rw [← hqeq] at hd
    have hval : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv J J val point)
        (shellCrossing_signedBasis index) = shellCrossing_signedBasis index :=
      DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := J) point) _
    let logD : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv J J shellCrossing_logPolar (val point)
    have hstep := congrArg logD hval
    exact hd.trans (hstep.trans ((shellCrossing_logPolar_frame (val point) index).trans
      (congrArg (fun z ↦ crossingLogPolarFrame z index) (hpoint point).2.symm)))
  have hinv (index : Fin 4) : derivative.inverse (crossingLogPolarFrame (q point) index) =
      shellCrossing_signedBasis index := by
    rw [← hderiv, hequiv, ContinuousLinearMap.inverse_equiv]
    exact equiv.symm_apply_apply _
  let tensor := (ksPullbackTensor J hf).form point
  let p := tensor.compl₁₂ derivative.inverse.toLinearMap derivative.inverse.toLinearMap
  let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦
    inner ℝ (show TangentSpace J point from derivative.inverse (crossingLogPolarFrame (q point) i))
      (show TangentSpace J point from derivative.inverse (crossingLogPolarFrame (q point) j))
  have hgram : gram = Matrix.gram ℝ (fun i ↦ (show TangentSpace J point from shellCrossing_signedBasis i)) := by
    ext row col
    let ip (left right : ℂ × ℂ) := @inner ℝ (TangentSpace J point) inferInstance left right
    change ip (derivative.inverse (crossingLogPolarFrame (q point) row))
      (derivative.inverse (crossingLogPolarFrame (q point) col)) =
      ip (shellCrossing_signedBasis row) (shellCrossing_signedBasis col)
    rw [hinv, hinv]
  have hdiag (index : Fin 4) : ksDirectionalEnergy p (crossingLogPolarFrame (q point) index) =
      ksDirectionalEnergy tensor (shellCrossing_signedBasis index) := by
    change tensor (derivative.inverse (crossingLogPolarFrame (q point) index))
      (derivative.inverse (crossingLogPolarFrame (q point) index)) = _
    rw [hinv]
    rfl
  let diagonal := fun i ↦ ksDirectionalEnergy tensor (shellCrossing_signedBasis i)
  have hfirst : crossingFirstEnergy p (q point) = diagonal 0 + diagonal 1 :=
    congrArg₂ (· + ·) (hdiag 0) (hdiag 1)
  have hsecond : crossingSecondEnergy p (q point) = diagonal 2 + diagonal 3 :=
    congrArg₂ (· + ·) (hdiag 2) (hdiag 3)
  change |ksEnergyDensity J hf point * Real.sqrt gram.det -
    ((A.density₁ K (q point).1).toReal * crossingSecondEnergy p (q point) +
      (A.density₂ K (q point).2).toReal * crossingFirstEnergy p (q point))| ≤
    L * ‖(q point).1‖ * ‖(q point).2‖ * (crossingFirstEnergy p (q point) + crossingSecondEnergy p (q point)) at hp
  rw [hgram, hfirst, hsecond, (hpoint point).2] at hp
  exact hp

open scoped ContDiff in
lemma shellCrossing_axis_extension {b : B.crossings} {R : ℝ} (axis : Bool)
    (along : {index : Fin B.numComponents // b.1 ∈ B.component index})
    (halong : letI := N.ambientCharts; (N.crossingChart b).axis along = axis)
    (hR : letI := N.ambientCharts;
      R ≤ (N.crossingChart b).firstRadius ∧ R ≤ (N.crossingChart b).secondRadius) :
    letI := N.ambientCharts
    ∃ param : crossingPuncturedDisk R → B.smoothComponent along.1,
      ∀ z, B.smoothComponentInclusion along.1 (param z) =
        (N.crossingChart b).chart.symm (protoOnAxis axis z.1) := by
  letI := N.ambientCharts
  let chart := N.crossingChart b
  have htarget (z : crossingPuncturedDisk R) : protoOnAxis axis z.1 ∈ chart.chart.target := by
    have hfirst := z.2.2.trans_le hR.1
    have hsecond := z.2.2.trans_le hR.2
    rw [chart.target_eq]
    cases axis
    · simpa [protoOnAxis, Metric.mem_ball] using And.intro chart.firstRadius_pos hsecond
    · simpa [protoOnAxis, Metric.mem_ball] using And.intro hfirst chart.secondRadius_pos
  let point (z : crossingPuncturedDisk R) := chart.chart.symm (protoOnAxis axis z.1)
  have hsource (z : crossingPuncturedDisk R) : point z ∈ chart.chart.source :=
    chart.chart.map_target (htarget z)
  have hcoord (z : crossingPuncturedDisk R) : chart.chart (point z) = protoOnAxis axis z.1 :=
    chart.chart.right_inv (htarget z)
  have hmem (z : crossingPuncturedDisk R) : point z ∈ B.component along.1 := by
    apply (chart.component_eq along ⟨point z, hsource z⟩).mpr
    change protoNrm (chart.axis along) (chart.chart (point z)) = 0
    rw [halong, hcoord]
    cases axis <;> rfl
  refine ⟨fun z ↦ ⟨⟨point z, hmem z⟩, ?_⟩, fun _ ↦ rfl⟩
  rw [QPCompactification.SNCBoundary.smoothComponent, TopologicalSpace.Opens.mem_mk,
    Set.mem_compl_iff, Set.mem_iUnion]
  rintro ⟨⟨index, hne⟩, hmemIndex⟩
  change point z ∈ B.component index at hmemIndex
  by_cases hincident : b.1 ∈ B.component index
  · let another : {index : Fin B.numComponents // b.1 ∈ B.component index} := ⟨index, hincident⟩
    have hneq : chart.axis another ≠ axis := fun heq ↦ hne
      (congrArg Subtype.val (chart.axis.injective (heq.trans halong.symm)))
    have hind : chart.axis another = !axis := by
      cases axis <;> cases hval : chart.axis another <;> simp [hval] at hneq ⊢
    have hzero := (chart.component_eq another ⟨point z, hsource z⟩).mp hmemIndex
    change protoNrm (chart.axis another) (chart.chart (point z)) = 0 at hzero
    rw [hind, hcoord] at hzero
    apply (norm_pos_iff.mp z.2.1)
    cases axis <;> exact hzero
  · exact Set.disjoint_left.mp (chart.absent index hincident) hmemIndex (hsource z)

open scoped ContDiff in
lemma shellCrossing_axis_density_pos (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (axis : Bool) (along : Fin B.numComponents)
    (hR : letI := N.ambientCharts;
      R ≤ (N.crossingChart b).firstRadius ∧ R ≤ (N.crossingChart b).secondRadius)
    (param : crossingPuncturedDisk R → B.smoothComponent along)
    (hparam : letI := N.ambientCharts; ∀ z, B.smoothComponentInclusion along (param z) =
      (N.crossingChart b).chart.symm (protoOnAxis axis z.1)) (z : crossingPuncturedDisk R) :
    0 < (crossingComponentDensity K along param z.1).toReal := by
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI := N.componentCharts along
  letI := N.componentComplex along
  letI := N.componentReal along
  let chart := N.crossingChart b
  let axisMap := shellCrossing_axisLinear axis
  let ambient := chart.chart.symm ∘ axisMap
  let inclusion := B.smoothComponentInclusion along
  let axisProj : (ℂ × ℂ) →L[ℂ] ℂ := if axis then ContinuousLinearMap.fst ℂ ℂ ℂ
    else ContinuousLinearMap.snd ℂ ℂ ℂ
  have htarget (w : crossingPuncturedDisk R) : axisMap w.1 ∈ chart.chart.target := by
    rw [shellCrossing_axisLinear_apply, chart.target_eq]
    have hfirst := w.2.2.trans_le hR.1
    have hsecond := w.2.2.trans_le hR.2
    cases axis
    · simpa [protoOnAxis, Metric.mem_ball] using And.intro chart.firstRadius_pos hsecond
    · simpa [protoOnAxis, Metric.mem_ball] using And.intro hfirst chart.secondRadius_pos
  have hsmooth : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 2 ambient (crossingPuncturedDisk R) :=
    (chart.holo_inv.contMDiffOn chart.chart.open_target).comp
      axisMap.contDiff.contMDiff.contMDiffOn (fun w hw ↦ htarget ⟨w, hw⟩)
  have hpar (w : crossingPuncturedDisk R) : inclusion (param w) = ambient w.1 := by
    exact (hparam w).trans (congrArg chart.chart.symm (shellCrossing_axisLinear_apply axis w.1).symm)
  have hparamDiff := shellCrossing_axisParam_smooth along param ambient hsmooth hpar
  let decode := axisProj ∘ chart.chart ∘ inclusion
  have hdecode : decode ∘ param = Subtype.val := by
    funext w
    change axisProj (chart.chart (inclusion (param w))) = w.1
    rw [hpar]
    change axisProj (chart.chart (chart.chart.symm (axisMap w.1))) = _
    rw [chart.chart.right_inv (htarget w)]
    cases axis <;> rfl
  have hsrc : inclusion (param z) ∈ chart.chart.source := hpar z ▸ chart.chart.map_target (htarget z)
  have hprojDiff : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (axisProj : (ℂ × ℂ) → ℂ) :=
    axisProj.differentiable.mdifferentiable
  have hdd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) decode (param z) :=
    (hprojDiff _).comp (param z)
      ((chart.holo.mdifferentiableAt (chart.chart.open_source.mem_nhds hsrc)).comp (param z)
        (poincareCurveHolomorphic N along (param z)))
  have hddReal := hdd.restrictScalars ℝ
  let deriv : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) param z
  have hnonzero : deriv 1 ≠ 0 := by
    intro heq
    have hh := mfderiv_comp_apply z hddReal
      ((hparamDiff z).mdifferentiableAt (by simp) |>.restrictScalars ℝ) (1 : ℂ)
    change (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (decode ∘ param) z (1 : ℂ)) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) decode (param z)) (deriv 1) at hh
    rw [hdecode, heq] at hh
    have hval : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (Subtype.val : crossingPuncturedDisk R → ℂ) z (1 : ℂ)) = 1 :=
      DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, ℂ)) z) (1 : ℂ)
    have hz' := map_zero (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) decode (param z))
    exact one_ne_zero (hval.symm.trans (hh.trans hz'))
  have hI : deriv Complex.I = Complex.I • deriv 1 := by
    have h : deriv (Complex.I • (1 : ℂ)) = Complex.I • deriv 1 :=
      smoothDensity_mfderiv_complex ((hparamDiff z).mdifferentiableAt (by simp)) (1 : ℂ)
    rwa [show Complex.I • (1 : ℂ) = Complex.I by simp [smul_eq_mul]] at h
  have hpos := (K.curvePair along).metric.pos (param z) (deriv 1) hnonzero
  rw [(K.curvePair along).metric_eq] at hpos
  have hformula : crossingComponentDensity K along param z.1 =
      ENNReal.ofReal (poincareTwoFormValue (K.curvePair along).form (param z)
        (deriv 1) (deriv Complex.I) * ‖z.1‖ ^ 2) := by
    unfold crossingComponentDensity
    rw [dif_pos z.2]
    rfl
  rw [hformula, hI, ENNReal.toReal_ofReal (mul_nonneg hpos.le (sq_nonneg _))]
  exact mul_pos hpos (sq_pos_of_pos z.2.1)

open Filter in
lemma shellCrossing_radius_logSq_limit (constant : ℝ) :
    Tendsto (fun radius : ℝ ↦ radius * (constant - 2 * Real.log radius) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hlog : Tendsto (fun radius : ℝ ↦ Real.log radius * Real.sqrt radius) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (1 / 2 : ℝ))
  have h := ((tendsto_const_nhds (x := constant)).mul hsqrt).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hlog)
  have hpow := h.pow 2
  simp only [mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hpow
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with radius hr
  rw [← mul_assoc, ← sub_mul, mul_pow, Real.sq_sqrt hr.le, mul_comm]

lemma shellCrossing_axis_density_finite (K : C.PoincareKahler P) (along : Fin B.numComponents) {R : ℝ}
    (param : crossingPuncturedDisk R → B.smoothComponent along) (z : ℂ) :
    crossingComponentDensity K along param z ≠ ⊤ := by
  unfold crossingComponentDensity
  split <;> simp

open scoped ContDiff in
open Filter in
set_option maxHeartbeats 1700000 in
lemma shellCrossing_axis_lower (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (first : Bool) (along across : {idx : Fin B.numComponents // b.1 ∈ B.component idx})
    (halong : letI := N.ambientCharts; (N.crossingChart b).axis along = first)
    (hacross : letI := N.ambientCharts; (N.crossingChart b).axis across = !first)
    (hR : 0 < R) (hstrict : letI := N.ambientCharts;
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius)
    (param : crossingPuncturedDisk R → B.smoothComponent along.1)
    (hparam : letI := N.ambientCharts; ∀ z, B.smoothComponentInclusion along.1 (param z) =
      (N.crossingChart b).chart.symm (protoOnAxis first z.1)) (large : ℝ) (hlarge : 0 < large) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      (∀ z ∈ (crossingPuncturedDisk R : Set ℂ),
        c * ‖z‖ ≤ (crossingComponentDensity K along.1 param z).toReal) ∧
      (∀ z ∈ (crossingPuncturedDisk R : Set ℂ), ‖z‖ < δ →
        large * ‖z‖ ≤ (crossingComponentDensity K along.1 param z).toReal) := by
  letI := N.ambientCharts
  let chart := N.crossingChart b
  let d := crossingComponentDensity K along.1 param
  let indices := (Finset.univ.erase along.1).erase across.1
  have habsent : ∀ idx ∈ indices, b.1 ∉ B.component idx := by
    intro idx hi hinc
    let inc : {idx : Fin B.numComponents // b.1 ∈ B.component idx} := ⟨idx, hinc⟩
    have heq : chart.axis inc = first ∨ chart.axis inc = !first := by
      cases first <;> cases chart.axis inc <;> simp
    rcases heq with heq | heq
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        (congrArg Subtype.val (chart.axis.injective (heq.trans halong.symm)))
    · exact (Finset.mem_erase.mp hi).1
        (congrArg Subtype.val (chart.axis.injective (heq.trans hacross.symm)))
  obtain ⟨bound, hbound, hsize, _⟩ := shellCrossing_regularForm_bounds K b indices habsent hstrict
  let outer := (R + min chart.firstRadius chart.secondRadius) / 2
  have hmin : R < min chart.firstRadius chart.secondRadius := lt_min hstrict.1 hstrict.2
  have houter : R < outer := by dsimp [outer]; linarith
  have houter' : outer < min chart.firstRadius chart.secondRadius := by dsimp [outer]; linarith
  have houterstrict : outer < chart.firstRadius ∧ outer < chart.secondRadius :=
    ⟨houter'.trans_le (min_le_left _ _), houter'.trans_le (min_le_right _ _)⟩
  obtain ⟨extended, hextended⟩ := shellCrossing_axis_extension first along halong
    ⟨houterstrict.1.le, houterstrict.2.le⟩
  let dext := crossingComponentDensity K along.1 extended
  obtain ⟨_, hcont, _⟩ := shellCrossing_axisMajorant_cont K first along across halong hacross
    (hR.trans houter) houterstrict extended hextended
  have hcontt : ContinuousOn (fun z ↦ (dext z).toReal) (crossingPuncturedDisk outer) :=
    ENNReal.continuousOn_toReal.comp hcont (fun z _ ↦ shellCrossing_axis_density_finite K along.1 extended z)
  have hdEq {z : ℂ} (hz : z ∈ (crossingPuncturedDisk R : Set ℂ)) :
      (d z).toReal = (dext z).toReal := by
    have h1 := shellCrossing_axis_diagonal K first along across halong hacross hstrict param hparam ⟨z, hz⟩
    have h2 := shellCrossing_axis_diagonal K first along across halong hacross houterstrict extended hextended
      ⟨z, ⟨hz.1, hz.2.trans houter⟩⟩
    exact h1.trans h2.symm
  let factor := large + bound * R
  have hfactor : 0 < factor := by dsimp [factor]; positivity
  have hnear : ∀ᶠ radius : ℝ in 𝓝[>] 0,
      radius * (P.c₀ - 2 * Real.log radius) ^ 2 < factor⁻¹ :=
    (shellCrossing_radius_logSq_limit P.c₀).eventually (gt_mem_nhds (inv_pos.mpr hfactor))
  obtain ⟨threshold, hthreshold, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let δ := min threshold (min R (Real.exp ((P.c₀ - 1) / 2)))
  have hδ : 0 < δ := lt_min hthreshold (lt_min hR (Real.exp_pos _))
  have hδR : δ ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hnearLower {z : ℂ} (hz : z ∈ (crossingPuncturedDisk R : Set ℂ)) (hzδ : ‖z‖ < δ) :
      large * ‖z‖ ≤ (d z).toReal := by
    let point := protoOnAxis first z
    let height := P.c₀ - 2 * Real.log ‖z‖
    have hnorm : ‖point‖ = ‖z‖ := shellCrossing_axis_norm first z
    have hmem : point ∈ Metric.closedBall (0 : ℂ × ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
      exact hz.2.le
    have hlow := (abs_le.mp (hsize point hmem point point)).1
    rw [hnorm, mul_assoc, ← pow_two] at hlow
    have hheight : 0 < height := by
      have hh := Real.log_lt_log hz.1 (hzδ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [Real.log_exp] at hh
      dsimp [height]
      linarith
    have hsmall' := hsmall (show ‖z‖ ∈ Set.Ioo 0 threshold from
      ⟨hz.1, hzδ.trans_le (min_le_left _ _)⟩)
    have hsing : factor * ‖z‖ ≤ (height ^ 2)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (sq_pos_of_pos hheight)).mpr
      have hh := (lt_div_iff₀ hfactor).mp (show ‖z‖ * height ^ 2 < 1 / factor from by
        rw [one_div]; exact hsmall')
      nlinarith only [hh]
    have heq := shellCrossing_axis_diagonal K first along across halong hacross hstrict param hparam ⟨z, hz⟩
    change (d z).toReal = shellCrossing_regularForm K b indices point point point +
      shellCrossing_singularWeight P.c₀ z * ‖z‖ ^ 2 at heq
    have hweight : shellCrossing_singularWeight P.c₀ z * ‖z‖ ^ 2 = (height ^ 2)⁻¹ := by
      rw [shellCrossing_singularWeight, Complex.normSq_eq_norm_sq, Real.log_pow]
      change (‖z‖ ^ 2)⁻¹ / height ^ 2 * ‖z‖ ^ 2 = _
      rw [div_eq_mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hz.1.ne'), one_mul]
    rw [heq, hweight]
    have hm := mul_nonneg (mul_nonneg hbound hz.1.le) (sub_nonneg.mpr hz.2.le)
    dsimp [factor] at hsing
    nlinarith only [hsing, hlow, hm]
  let compact := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | δ ≤ ‖z‖}
  have hc : IsCompact compact := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hsub : compact ⊆ (crossingPuncturedDisk outer : Set ℂ) := by
    intro z hz
    exact ⟨hδ.trans_le hz.2, (show ‖z‖ ≤ R by simpa [Metric.mem_closedBall] using hz.1).trans_lt houter⟩
  have hnonempty : compact.Nonempty := ⟨(R : ℂ), by
    simp [compact, Metric.mem_closedBall, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, hδR]⟩
  obtain ⟨point, hpoint, hmin⟩ := hc.exists_isMinOn hnonempty (hcontt.mono hsub)
  let least := (dext point).toReal
  have hleast : 0 < least := shellCrossing_axis_density_pos K first along.1
    ⟨houterstrict.1.le, houterstrict.2.le⟩ extended hextended ⟨point, hsub hpoint⟩
  let slope := min large (least / R)
  refine ⟨slope, δ, lt_min hlarge (div_pos hleast hR), hδ, fun z hz ↦ ?_,
    fun _ hz hzδ ↦ hnearLower hz hzδ⟩
  by_cases hnear : ‖z‖ < δ
  · exact (mul_le_mul_of_nonneg_right (min_le_left large (least / R)) hz.1.le).trans
      (hnearLower hz hnear)
  · have hzc : z ∈ compact := ⟨by simpa [Metric.mem_closedBall] using hz.2.le, le_of_not_gt hnear⟩
    rw [hdEq hz]
    calc
      slope * ‖z‖ ≤ least / R * R := mul_le_mul (min_le_right _ _) hz.2.le hz.1.le (by positivity)
      _ = least := div_mul_cancel₀ _ hR.ne'
      _ ≤ _ := hmin hzc

open Filter Set in
lemma shellCrossing_angular_weighted_compare {D F₀ : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasureSpace D] [BorelSpace D]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [MeasureSpace F₀] [BorelSpace F₀] [(volume : Measure F₀).IsAddHaarMeasure]
    (coordinates : (F₀ × ℝ) ≃L[ℝ] D) (hvol : MeasurePreserving coordinates)
    {region : Set D} (hregion : MeasurableSet region) (base : Set F₀)
    (hpre : coordinates ⁻¹' region = base ×ˢ Ioc (-Real.pi) Real.pi)
    (weight energy : D → ℝ≥0∞) (hweight : Measurable weight)
    (henergy : AEMeasurable energy (volume.restrict region))
    (weightBase : F₀ → ℝ≥0∞) (hwbase : ∀ point angle, weight (coordinates (point, angle)) = weightBase point)
    (hfinite : ∀ point, weightBase point ≠ ⊤)
    (mass : ℝ≥0∞) (hmass : ∀ᵐ point ∂(volume : Measure F₀).restrict base,
      mass ≤ ∫⁻ angle in Ioc (-Real.pi) Real.pi, energy (coordinates (point, angle))) :
    (∫⁻ point in region, weight point * (mass / ENNReal.ofReal (2 * Real.pi))) ≤
      ∫⁻ point in region, weight point * energy point := by
  let angularMeasure := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
  have hlen : angularMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    congr 1
    ring
  have hnonzero : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by positivity
  have hpres := hvol.restrict_preimage hregion
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hpres
  have hEmb : MeasurableEmbedding coordinates := coordinates.toHomeomorph.measurableEmbedding
  let left := fun point ↦ weight point * (mass / ENNReal.ofReal (2 * Real.pi))
  let right := fun point ↦ weight point * energy point
  have hleft : Measurable left := hweight.mul measurable_const
  have hright : AEMeasurable right (volume.restrict region) := hweight.aemeasurable.mul henergy
  change (∫⁻ point in region, left point) ≤ ∫⁻ point in region, right point
  rw [← hpres.lintegral_comp_emb hEmb left, ← hpres.lintegral_comp_emb hEmb right]
  change (∫⁻ a, (left ∘ coordinates) a ∂((volume : Measure F₀).restrict base).prod angularMeasure) ≤
    ∫⁻ a, (right ∘ coordinates) a ∂((volume : Measure F₀).restrict base).prod angularMeasure
  rw [
    lintegral_prod _ (hleft.comp hpres.measurable).aemeasurable,
    lintegral_prod _ (hright.comp_quasiMeasurePreserving hpres.quasiMeasurePreserving)]
  apply lintegral_mono_ae
  filter_upwards [hmass] with point hp
  simp only [Function.comp_apply, left, right, hwbase]
  change (∫⁻ _ : ℝ, weightBase point * (mass / ENNReal.ofReal (2 * Real.pi)) ∂angularMeasure) ≤
    ∫⁻ angle : ℝ, weightBase point * energy (coordinates (point, angle)) ∂angularMeasure
  rw [lintegral_const, hlen, div_eq_mul_inv, mul_assoc, mul_assoc,
    ENNReal.inv_mul_cancel hnonzero ENNReal.ofReal_lt_top.ne, mul_one,
    lintegral_const_mul' _ _ (hfinite point)]
  gcongr

def shellCrossing_radiusProduct (point : ℂ × ℂ) : ℝ := ‖point.1‖ * ‖point.2‖

def shellCrossing_smallRadius (δ : ℝ) (point : ℂ × ℂ) : Prop :=
  ‖point.1‖ < δ ∨ ‖point.2‖ < δ

noncomputable def shellCrossing_lowerWeight (δ L : ℝ) (density : ℂ → ℝ) (first : Bool)
    (point : ℂ × ℂ) : ℝ := by
  classical
  exact if shellCrossing_smallRadius δ point then
    density (if first then point.1 else point.2) - L * shellCrossing_radiusProduct point
    else 0

lemma shellCrossing_lowerWeight_measurable (δ L : ℝ) {density : ℂ → ℝ} (h : Measurable density)
    (first : Bool) : Measurable (shellCrossing_lowerWeight δ L density first) := by
  classical
  have hset : MeasurableSet {point : ℂ × ℂ | shellCrossing_smallRadius δ point} :=
    (isOpen_lt continuous_fst.norm continuous_const).measurableSet.union
      (isOpen_lt continuous_snd.norm continuous_const).measurableSet
  have hprod : Measurable shellCrossing_radiusProduct := by unfold shellCrossing_radiusProduct; fun_prop
  unfold shellCrossing_lowerWeight
  cases first
  · exact ((h.comp measurable_snd).sub (measurable_const.mul hprod)).piecewise hset measurable_const
  · exact ((h.comp measurable_fst).sub (measurable_const.mul hprod)).piecewise hset measurable_const

lemma shellCrossing_shellRadius_bounds {R inner outer : ℝ} (h : 0 ≤ inner) :
    MeasurableSet (crossingShell R inner outer) ∧ crossingShell R inner outer ⊆ crossingTruncatedBidisk R 0 := by
  have hmem (s : ℝ) : MeasurableSet (crossingTruncatedBidisk R s) :=
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))).measurableSet
  refine ⟨(hmem inner).diff (hmem outer), ?_⟩
  intro point hpoint
  exact ⟨⟨h.trans_lt hpoint.1.1.1, hpoint.1.1.2⟩, ⟨h.trans_lt hpoint.1.2.1, hpoint.1.2.2⟩⟩

lemma shellCrossing_logIntegral {R : ℝ} (hR : 0 < R) {D : Set (ℂ × ℂ)}
    (hD : MeasurableSet D) (hDU : D ⊆ crossingTruncatedBidisk R 0)
    {weight : (ℂ × ℂ) → ℝ≥0∞} (hweight : Measurable weight) :
    (∫⁻ point in (shellCrossing_logCut R ×ˢ shellCrossing_logCut R) ∩ shellCrossing_logPolar ⁻¹' D,
      weight (shellCrossing_logPolar point)) = ∫⁻ point in D, weight point ∂crossingReferenceMeasure := by
  have h := (shellCrossing_logPolar_measurePreserving hR).restrict_preimage hD
  rw [Measure.restrict_restrict (hD.preimage h.measurable), Measure.restrict_restrict_of_subset hDU,
    Set.inter_comm] at h
  exact h.lintegral_comp hweight

lemma shellCrossing_logRadiusCost {R : ℝ} (hR : 0 < R) {D : Set (ℂ × ℂ)}
    (hD : MeasurableSet D) (hDU : D ⊆ crossingTruncatedBidisk R 0)
    {bound : ℝ} (hbound : 0 ≤ bound) :
    (∫⁻ point in (shellCrossing_logCut R ×ˢ shellCrossing_logCut R) ∩ shellCrossing_logPolar ⁻¹' D,
      ENNReal.ofReal (bound * shellCrossing_radiusProduct (shellCrossing_logPolar point))) ≤
        ENNReal.ofReal (bound * (R * (2 * Real.pi)) ^ 2) := by
  let integrand (point : ℂ × ℂ) := ENNReal.ofReal (bound * shellCrossing_radiusProduct point)
  have hm : Measurable integrand := by dsimp [integrand, shellCrossing_radiusProduct]; fun_prop
  rw [shellCrossing_logIntegral hR hD hDU hm]
  refine (lintegral_mono_set hDU).trans_eq ?_
  change (∫⁻ point in crossingTruncatedBidisk R 0, integrand point ∂crossingReferenceMeasure) = _
  simp only [integrand, ENNReal.ofReal_mul hbound, shellCrossing_radiusProduct]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, shellCrossing_radiusProductIntegral]
  rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hbound]

open Filter in
lemma shellCrossing_integral_real_add_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (left right error : Y → ℝ) (herror : Measurable error) (hs : ∀ᵐ x ∂μ, 0 ≤ right x ∧ 0 ≤ error x)
    (hl : ∀ᵐ x ∂μ, left x ≤ right x + error x) :
    (∫⁻ x, ENNReal.ofReal (left x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (right x) ∂μ) + ∫⁻ x, ENNReal.ofReal (error x) ∂μ := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (error x)) := ENNReal.measurable_ofReal.comp herror
  rw [← lintegral_add_right (fun x ↦ ENNReal.ofReal (right x)) hm]
  apply lintegral_mono_ae
  filter_upwards [hl, hs] with point hp hs
  exact (ENNReal.ofReal_le_ofReal hp).trans_eq (ENNReal.ofReal_add hs.1 hs.2)

lemma shellCrossing_circleRate_eq {Q : Type*} [MetricSpace Q] (isometry : Q ≃ᵢ Q) :
    (Metric.translationLength isometry / (2 * Real.pi)) ^ 2 = circleEnergy isometry / (2 * Real.pi) := by
  rw [(circleEnergy_formula isometry 1).1]
  ring

lemma shellCrossing_logModelMass (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) {Q : Type*} [MetricSpace Q] (gi gj : Q ≃ᵢ Q)
    (ha : Measurable (A.density₁ K)) (hb : Measurable (A.density₂ K))
    {D : Set (ℂ × ℂ)} (hD : MeasurableSet D) (hDU : D ⊆ crossingTruncatedBidisk R 0) :
    let q₁ := circleEnergy gi / (2 * Real.pi)
    let q₂ := circleEnergy gj / (2 * Real.pi)
    A.modelMeasure K gi gj D =
      ∫⁻ point in (shellCrossing_logCut R ×ˢ shellCrossing_logCut R) ∩ shellCrossing_logPolar ⁻¹' D,
        let z := shellCrossing_logPolar point
        ENNReal.ofReal ((A.density₁ K z.1).toReal * q₂ + (A.density₂ K z.2).toReal * q₁) := by
  let q₁ := circleEnergy gi / (2 * Real.pi)
  let q₂ := circleEnergy gj / (2 * Real.pi)
  have hq₁ : 0 ≤ q₁ := div_nonneg (pbn_circleEnergy_nonneg gi) (by positivity)
  have hq₂ : 0 ≤ q₂ := div_nonneg (pbn_circleEnergy_nonneg gj) (by positivity)
  let weight (z : ℂ × ℂ) := ENNReal.ofReal ((A.density₁ K z.1).toReal * q₂ + (A.density₂ K z.2).toReal * q₁)
  have hw : Measurable weight := by
    exact ENNReal.measurable_ofReal.comp (((ha.comp measurable_fst).ennreal_toReal.mul measurable_const).add
      ((hb.comp measurable_snd).ennreal_toReal.mul measurable_const))
  change _ = ∫⁻ point in _, weight (shellCrossing_logPolar point)
  rw [shellCrossing_logIntegral A.radius_pos hD hDU hw,
    CrossingAxisParametrizations.modelMeasure, crossingModelMeasure_eq _ _ _ _ _ hD]
  apply lintegral_congr
  intro point
  have hfirst : A.density₁ K point.1 ≠ ⊤ := shellCrossing_axis_density_finite K A.j.1 A.first point.1
  have hsecond : A.density₂ K point.2 ≠ ⊤ := shellCrossing_axis_density_finite K A.i.1 A.second point.2
  change _ = weight point
  rw [show weight point = _ from ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hq₂)
    (mul_nonneg ENNReal.toReal_nonneg hq₁), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfirst, ENNReal.ofReal_toReal hsecond]
  rw [show ENNReal.ofReal q₁ = _ from ENNReal.ofReal_div_of_pos (by positivity),
    show ENNReal.ofReal q₂ = _ from ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [div_eq_mul_inv, add_mul, mul_left_comm, mul_assoc]

def shellCrossing_angleBase (R : ℝ) : Set (ℂ × ℝ) :=
  {point | Real.exp (-point.1.re) < R ∧ Real.exp (-point.2) < R}

lemma shellCrossing_angleBase_isOpen (R : ℝ) : IsOpen (shellCrossing_angleBase R) :=
  (isOpen_lt (by fun_prop : Continuous (fun p : ℂ × ℝ ↦ Real.exp (-p.1.re))) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous (fun p : ℂ × ℝ ↦ Real.exp (-p.2))) continuous_const)

lemma shellCrossing_angleBase_preimage (R : ℝ) (first : Bool) :
    shellCrossing_angleCoordinates first ⁻¹' (shellCrossing_logDomain R : Set (ℂ × ℂ)) =
      shellCrossing_angleBase R ×ˢ Set.univ := by
  ext point
  rcases point with ⟨point, angle⟩
  change (Real.exp (-(shellCrossing_angleCoordinates first (point, angle)).1.re) < R ∧
    Real.exp (-(shellCrossing_angleCoordinates first (point, angle)).2.re) < R) ↔
    (Real.exp (-point.1.re) < R ∧ Real.exp (-point.2) < R) ∧ True
  cases first <;> simp [shellCrossing_angleCoordinates_apply, and_comm]

lemma shellCrossing_angleBasis (first : Bool) :
    shellCrossing_angleCoordinates first (0, 1) = shellCrossing_signedBasis (if first then 1 else 3) := by
  cases first <;> simp [shellCrossing_angleCoordinates_apply, shellCrossing_signedBasis_apply] <;> rfl

def shellCrossing_angleShellBase (first : Bool) (R inner outer : ℝ) : Set (ℂ × ℝ) :=
  {point ∈ shellCrossing_angleBase R | point.1.im ∈ Set.Ioc (-Real.pi) Real.pi ∧
    shellCrossing_logPolar (shellCrossing_angleCoordinates first (point, 0)) ∈ crossingShell R inner outer}

lemma shellCrossing_angleShell_preimage (first : Bool) (R inner outer : ℝ) :
    shellCrossing_angleCoordinates first ⁻¹'
      ((shellCrossing_logCut R ×ˢ shellCrossing_logCut R) ∩
        shellCrossing_logPolar ⁻¹' crossingShell R inner outer) =
      shellCrossing_angleShellBase first R inner outer ×ˢ Set.Ioc (-Real.pi) Real.pi := by
  ext point
  rcases point with ⟨point, angle⟩
  cases first <;> simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
    shellCrossing_angleCoordinates_apply, Bool.false_eq_true, ↓reduceIte,
    shellCrossing_logCut, shellCrossing_angleShellBase, shellCrossing_angleBase, Set.mem_setOf_eq,
    crossingShell, crossingTruncatedBidisk, complexAnnulus, Set.mem_diff, shellCrossing_logPolar,
    protoAux_logPolar_norm] <;> tauto

lemma shellCrossing_lowerWeight_slicing (δ L : ℝ) (density : ℂ → ℝ) (first : Bool)
    (point : ℂ × ℝ) (angle : ℝ) :
    shellCrossing_lowerWeight δ L density (!first)
      (shellCrossing_logPolar (shellCrossing_angleCoordinates first (point, angle))) =
    shellCrossing_lowerWeight δ L density (!first)
      (shellCrossing_logPolar (shellCrossing_angleCoordinates first (point, 0))) := by
  classical
  cases first <;> simp [shellCrossing_lowerWeight, shellCrossing_smallRadius, shellCrossing_radiusProduct,
    shellCrossing_logPolar, shellCrossing_angleCoordinates_apply, protoAux_logPolar_norm]

lemma shellCrossing_error_le_axis {R L δ slope firstRadius secondRadius density : ℝ}
    (hL : 0 ≤ L) (hfirst : 0 ≤ firstRadius) (hsecond : 0 ≤ secondRadius)
    (hsecondR : secondRadius ≤ R) (hs : slope * firstRadius ≤ density)
    (hought : firstRadius < δ → (L * R + 1) * firstRadius ≤ density)
    (hδ : δ ≤ slope / (L + 1)) (hsmall : firstRadius < δ ∨ secondRadius < δ) :
    L * (firstRadius * secondRadius) ≤ density := by
  rcases hsmall with hsmall | hsmall
  · have hh := mul_le_mul_of_nonneg_left hsecondR hL
    have hh' := mul_le_mul_of_nonneg_right (show L * secondRadius ≤ L * R + 1 by linarith) hfirst
    have hc := hought hsmall
    nlinarith only [hh', hc]
  · have ht := (le_div_iff₀ (by positivity : 0 < L + 1)).mp ((hsmall.le).trans hδ)
    have hn := mul_le_mul_of_nonneg_right (show L * secondRadius ≤ slope by linarith) hfirst
    nlinarith only [hn, hs]

lemma shellCrossing_minorant_loss {L bound δ firstRadius secondRadius density : ℝ}
    (hL : 0 ≤ L) (hb : 0 ≤ bound) (hδ : 0 < δ) (hfirst : δ ≤ firstRadius) (hsecond : δ ≤ secondRadius)
    (hd : density ≤ bound) : density ≤ (L + bound / δ ^ 2) * (firstRadius * secondRadius) := by
  have hprod : δ ^ 2 ≤ firstRadius * secondRadius := by
    rw [pow_two]
    exact mul_le_mul hfirst hsecond hδ.le (hδ.le.trans hfirst)
  have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ L + bound / δ ^ 2 by positivity)
  calc
    density ≤ bound := hd
    _ ≤ (L + bound / δ ^ 2) * δ ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
      exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := h

open Filter in
set_option maxHeartbeats 5000000 in
/-- Upper and lower shell energy estimates in the inner crossing bidisk.
The inequalities use extended nonnegative energies. -/
theorem crossingShell_estimates (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (_hR : R ≤ V.innerRadius)
    (_hproj : IsQuotientCoveringMap proj G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (_hmetric : ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ u v = K.openData.pair.metric.inner (proj x) (d u) (d v))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X)) :
    let I := 𝓘(ℝ, E)
    let U := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
    let hU := crossingBidisk_isOpen (N := N) b R
    let gi := ρ (V.crossing b).meridian₁
    let gj := ρ (V.crossing b).meridian₂
    let v := prototypeSection N k V
    ∃ L : ℝ, 0 ≤ L ∧
      ∃ hv : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (v : X → Z),
        ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
          let D := crossingShell R r₁ r₂
          let W := crossingBaseRegion N b D
          let m := A.modelMeasure K gi gj D
          sectionEnergyOpen I proj hU (ρ := ρ) (fun g x _ => prototypeSection_equivariant V g x) hv hF W ≤
            m + ENNReal.ofReal L ∧
          ∀ (f : FlatBundleSection ρ X) (hf : HasLocallyFiniteKSEnergy I (proj ⁻¹' U) (f : X → Z)),
            m ≤ sectionEnergyOpen I proj hU (ρ := ρ) (fun g x _ => f.map_smul' g x) hf hF W + ENNReal.ofReal L := by
  classical
  letI := N.ambientCharts
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, ℂ × ℂ)
  let Y := shellCrossing_logDomain R
  letI : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [← shellCrossing_signedBasis_volume]
    infer_instance
  letI : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  letI : ChartedSpace (ℂ × ℂ) Y := Y.instChartedSpace
  let g := shellCrossing_logMetric A k V _hR _hsmooth
  letI : RiemannianBundle (fun point : Y ↦ TangentSpace J point) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (ℂ × ℂ) (fun point : Y ↦ TangentSpace J point) :=
    shellCrossing_metric_continuous g
  letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric J Y
  letI : PseudoEMetricSpace Y := PseudoEMetricSpace.ofRiemannianMetric J Y
  letI : IsRiemannianManifold J Y := shellCrossing_metric_riemannian g
  let region := crossingBaseRegion N b (crossingTruncatedBidisk R 0)
  let model := V.crossing b
  let lift : Y → X := fun point ↦ model.liftPoint point.1
  let gi := ρ model.meridian₁
  let gj := ρ model.meridian₂
  let q₁ := circleEnergy gi / (2 * Real.pi)
  let q₂ := circleEnergy gj / (2 * Real.pi)
  have hq₁ : 0 ≤ q₁ := div_nonneg (pbn_circleEnergy_nonneg _) (by positivity)
  have hq₂ : 0 ≤ q₂ := div_nonneg (pbn_circleEnergy_nonneg _) (by positivity)
  have radiusPos : 0 < R := A.radius_pos
  let v := prototypeSection N k V
  have hv := shellCrossing_prototype_energy K A k V _hR _hproj _hsmooth _hmetric
  obtain ⟨hvlog, hvlogeq⟩ := shellCrossing_sectionEnergy_log K A k V _hR _hproj _hsmooth _hmetric v hF hv
  let center : Y := ⟨(⟨diskLogRadius R + 1, 0⟩, ⟨diskLogRadius R + 1, 0⟩),
    ⟨(protoAux_logRadius_lt A.radius_pos).mp (lt_add_of_pos_right _ zero_lt_one),
     (protoAux_logRadius_lt A.radius_pos).mp (lt_add_of_pos_right _ zero_lt_one)⟩⟩
  let e := extChartAt J center
  have hstrict : R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius := by
    have h₁ := _hR.trans_lt (V.inner_small.trans (V.model_small_crossing b).1)
    have h₂ := _hR.trans_lt (V.inner_small.trans (V.model_small_crossing b).2)
    exact ⟨by linarith [(N.crossingChart b).firstRadius_pos], by linarith [(N.crossingChart b).secondRadius_pos]⟩
  obtain ⟨L, hL, hcomp⟩ := shellCrossing_logDensity K A k V _hR _hsmooth _hmetric
  let d₁ : ℂ → ℝ := fun z ↦ (A.density₁ K z).toReal
  let d₂ : ℂ → ℝ := fun z ↦ (A.density₂ K z).toReal
  have ha₁ := shellCrossing_axisMajorant_cont K true A.j A.i A.axis_j A.axis_i A.radius_pos hstrict A.first
    (by simpa [protoOnAxis] using A.first_eq)
  have ha₂ := shellCrossing_axisMajorant_cont K false A.i A.j A.axis_i A.axis_j A.radius_pos hstrict A.second
    (by simpa [protoOnAxis] using A.second_eq)
  obtain ⟨hm₁, _, B₁, hB₁, hB₁'⟩ := ha₁
  obtain ⟨hm₂, _, B₂, hB₂, hB₂'⟩ := ha₂
  have hbnd (density : ℂ → ℝ≥0∞) (bound : ℝ) (hb : 0 ≤ bound)
      (h : ∀ z ∈ complexAnnulus 0 R, density z ≤ ENNReal.ofReal
        (bound * ((1 + (Real.log R - Real.log ‖z‖)) ^ 2)⁻¹)) :
      ∀ z ∈ complexAnnulus 0 R, (density z).toReal ≤ bound := by
    intro z hz
    have hlog := Real.log_le_log hz.1 hz.2.le
    have hinv : ((1 + (Real.log R - Real.log ‖z‖)) ^ 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      linarith [sq_nonneg (Real.log R - Real.log ‖z‖)]
    have hh : density z ≤ ENNReal.ofReal bound := (h z hz).trans (ENNReal.ofReal_le_ofReal (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv hb))
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hh).trans_eq (ENNReal.toReal_ofReal hb)
  have hlarge : 0 < L * R + 1 := by positivity
  obtain ⟨s₁, δ₁, hs₁, hδ₁, hglob₁, hnear₁⟩ := shellCrossing_axis_lower K true A.j A.i
    A.axis_j A.axis_i A.radius_pos hstrict A.first (by simpa [protoOnAxis] using A.first_eq) _ hlarge
  obtain ⟨s₂, δ₂, hs₂, hδ₂, hglob₂, hnear₂⟩ := shellCrossing_axis_lower K false A.i A.j
    A.axis_i A.axis_j A.radius_pos hstrict A.second (by simpa [protoOnAxis] using A.second_eq) _ hlarge
  let δ := min (min δ₁ δ₂) (min (s₁ / (L + 1)) (s₂ / (L + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (by positivity) (by positivity))
  let critical := L + (B₁ + B₂) / δ ^ 2
  have hcritical : 0 ≤ critical := by dsimp [critical]; positivity
  have hLcrit : L ≤ critical := le_add_of_nonneg_right (by positivity)
  let w₁ := shellCrossing_lowerWeight δ L d₁ true
  let w₂ := shellCrossing_lowerWeight δ L d₂ false
  have hweight (z : ℂ × ℂ) (hz : z ∈ crossingTruncatedBidisk R 0) :
      0 ≤ w₁ z ∧ 0 ≤ w₂ z ∧
      d₁ z.1 ≤ w₁ z + critical * shellCrossing_radiusProduct z ∧
      d₂ z.2 ≤ w₂ z + critical * shellCrossing_radiusProduct z := by
    by_cases hsmall : shellCrossing_smallRadius δ z
    · have he₁ := shellCrossing_error_le_axis hL hz.1.1.le hz.2.1.le hz.2.2.le (hglob₁ _ hz.1)
        (fun ht ↦ hnear₁ _ hz.1 (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
        ((min_le_right _ _).trans (min_le_left _ _)) hsmall
      have he₂ := shellCrossing_error_le_axis hL hz.2.1.le hz.1.1.le hz.1.2.le (hglob₂ _ hz.2)
        (fun ht ↦ hnear₂ _ hz.2 (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
        ((min_le_right _ _).trans (min_le_right _ _)) hsmall.symm
      have hdiff := mul_le_mul_of_nonneg_right hLcrit (show 0 ≤ shellCrossing_radiusProduct z by
        unfold shellCrossing_radiusProduct; positivity)
      simp only [w₁, w₂, shellCrossing_lowerWeight, if_pos hsmall, Bool.false_eq_true, ↓reduceIte]
      rw [mul_comm ‖z.2‖ ‖z.1‖] at he₂
      exact ⟨sub_nonneg.mpr he₁, sub_nonneg.mpr he₂, by linarith, by linarith⟩
    · have hh := not_or.mp hsmall
      have hb1 : d₁ z.1 ≤ B₁ + B₂ := (hbnd _ _ hB₁ hB₁' _ hz.1).trans (by linarith)
      have hb2 : d₂ z.2 ≤ B₁ + B₂ := (hbnd _ _ hB₂ hB₂' _ hz.2).trans (by linarith)
      simp only [w₁, w₂, shellCrossing_lowerWeight, if_neg hsmall, zero_add]
      exact ⟨le_rfl, le_rfl,
        shellCrossing_minorant_loss hL (add_nonneg hB₁ hB₂) hδ (le_of_not_gt hh.1) (le_of_not_gt hh.2) hb1,
        shellCrossing_minorant_loss hL (add_nonneg hB₁ hB₂) hδ (le_of_not_gt hh.1) (le_of_not_gt hh.2) hb2⟩
  let rate : Fin 4 → ℝ := ![0, q₁, 0, q₂]
  let fv : Y → Z := (v : X → Z) ∘ lift
  have hvform (x : Y) : fv x = model.value x.1 :=
    (shellCrossing_prototype_logModel A k V _hR x.2.1 x.2.2).2.2
  have hquot (index : Fin 4) (x y : Y) (time : ℝ) (ht : 0 < time)
      (hxy : y.1 = x.1 + time • shellCrossing_signedBasis index) :
      dist (fv y) (fv x) ^ 2 / time ^ 2 = rate index := by
    rw [hvform y, hvform x]
    have h₁ := congrArg (fun point : ℂ × ℂ ↦ point.1.im) hxy
    have h₂ := congrArg (fun point : ℂ × ℂ ↦ point.2.im) hxy
    change dist (model.angular (y.1.1.im, y.1.2.im)) (model.angular (x.1.1.im, x.1.2.im)) ^ 2 / time ^ 2 = _
    fin_cases index
    · simp [shellCrossing_signedBasis_apply] at h₁ h₂
      simp [h₁, h₂, rate]
    · simp [shellCrossing_signedBasis_apply] at h₁ h₂
      rw [h₁, h₂, model.speed₁, add_sub_cancel_left, abs_of_pos ht]
      change (Metric.translationLength gi * time / (2 * Real.pi)) ^ 2 / time ^ 2 = q₁
      calc
        _ = (Metric.translationLength gi / (2 * Real.pi)) ^ 2 := by
          field_simp [ht.ne', Real.pi_ne_zero]
        _ = _ := shellCrossing_circleRate_eq gi
    · simp [shellCrossing_signedBasis_apply] at h₁ h₂
      simp [h₁, h₂, rate]
    · simp [shellCrossing_signedBasis_apply] at h₁ h₂
      rw [h₁, h₂, model.speed₂, add_sub_cancel_left, abs_of_pos ht]
      change (Metric.translationLength gj * time / (2 * Real.pi)) ^ 2 / time ^ 2 = q₂
      calc
        _ = (Metric.translationLength gj / (2 * Real.pi)) ^ 2 := by
          field_simp [ht.ne', Real.pi_ne_zero]
        _ = _ := shellCrossing_circleRate_eq gj
  let loss := critical * (q₁ + q₂)
  have hloss : 0 ≤ loss := mul_nonneg hcritical (add_nonneg hq₁ hq₂)
  let constant := loss * (R * (2 * Real.pi)) ^ 2
  try dsimp only
  refine ⟨constant, mul_nonneg hloss (sq_nonneg _), hv, ?_⟩
  intro r₁ r₂ hr₁ _ _
  try dsimp only
  let D := crossingShell R r₁ r₂
  obtain ⟨hD, hDU⟩ := shellCrossing_shellRadius_bounds (R := R) (outer := r₂) hr₁.le
  let T := (shellCrossing_logCut R ×ˢ shellCrossing_logCut R) ∩ shellCrossing_logPolar ⁻¹' D
  let ν := (volume : Measure (ℂ × ℂ)).restrict T
  have hpolar : Measurable shellCrossing_logPolar := (shellCrossing_logPolar_measurePreserving A.radius_pos).measurable
  have hCut : MeasurableSet (shellCrossing_logCut R) :=
    (isOpen_lt (by fun_prop : Continuous (fun w : ℂ ↦ Real.exp (-w.re))) continuous_const).measurableSet.inter
      (measurableSet_Ioc.preimage Complex.continuous_im.measurable)
  have hT : MeasurableSet T := (hCut.prod hCut).inter (hD.preimage hpolar)
  have hTY : T ⊆ (Y : Set (ℂ × ℂ)) := fun _ hp ↦ ⟨hp.1.1.1, hp.1.2.1⟩
  let weight₁ : ℂ × ℂ → ℝ := fun p ↦ w₁ (shellCrossing_logPolar p)
  let weight₂ : ℂ × ℂ → ℝ := fun p ↦ w₂ (shellCrossing_logPolar p)
  let modelReal : ℂ × ℂ → ℝ := fun p ↦
    d₁ (shellCrossing_logPolar p).1 * q₂ + d₂ (shellCrossing_logPolar p).2 * q₁
  let corrected : ℂ × ℂ → ℝ := fun p ↦ weight₁ p * q₂ + weight₂ p * q₁
  let error : ℂ × ℂ → ℝ := fun p ↦ loss * shellCrossing_radiusProduct (shellCrossing_logPolar p)
  have herror : Measurable error := (show Measurable (fun z : ℂ × ℂ ↦ loss * shellCrossing_radiusProduct z) by
    unfold shellCrossing_radiusProduct; fun_prop).comp hpolar
  have herrNonneg (p : ℂ × ℂ) : 0 ≤ error p := by
    dsimp [error, shellCrossing_radiusProduct]; positivity
  have herrBound : (∫⁻ p, ENNReal.ofReal (error p) ∂ν) ≤ ENNReal.ofReal constant :=
    shellCrossing_logRadiusCost A.radius_pos hD hDU hloss
  have hmass := shellCrossing_logModelMass K A gi gj hm₁ hm₂ hD hDU
  let weighted (f : Y → Z) (hf : HasLocallyFiniteKSEnergy J Set.univ f) (p : ℂ × ℂ) : ℝ :=
    let gram := Matrix.gram ℝ (fun i ↦ (show TangentSpace J (e.symm p) from shellCrossing_signedBasis i))
    ksEnergyDensity J hf (e.symm p) * Real.sqrt gram.det
  let diagonal (f : Y → Z) (hf : HasLocallyFiniteKSEnergy J Set.univ f) (p : ℂ × ℂ) (i : Fin 4) :=
    ksDirectionalEnergy ((ksPullbackTensor J hf).form (e.symm p)) (shellCrossing_signedBasis i)
  have henergyEq (f : Y → Z) (hf : HasLocallyFiniteKSEnergy J Set.univ f) :
      ksEnergy J hf (shellCrossing_logShellSet R D) = ∫⁻ p, ENNReal.ofReal (weighted f hf p) ∂ν := by
    unfold ksEnergy shellCrossing_logShellSet
    rw [shellCrossing_subtype_lintegral_gram shellCrossing_signedBasis (by
      rw [Module.finrank_prod, Complex.finrank_real_complex]) center hT hTY,
      shellCrossing_signedBasis_volume]
    apply lintegral_congr
    intro p
    let root := Real.sqrt (Matrix.gram ℝ (fun index ↦
      (show TangentSpace J (e.symm p) from shellCrossing_signedBasis index))).det
    change ENNReal.ofReal root * ENNReal.ofReal (ksEnergyDensity J hf (e.symm p)) =
      ENNReal.ofReal (ksEnergyDensity J hf (e.symm p) * root)
    rw [mul_comm (ksEnergyDensity J hf _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hpointwise (f : Y → Z) (hf : HasLocallyFiniteKSEnergy J Set.univ f) :
      ∀ᵐ p ∂ν, let z := shellCrossing_logPolar p
        let first := diagonal f hf p 0 + diagonal f hf p 1
        let second := diagonal f hf p 2 + diagonal f hf p 3
        |weighted f hf p - (d₁ z.1 * second + d₂ z.2 * first)| ≤
          L * shellCrossing_radiusProduct z * (first + second) := by
    have ht := ae_mono (Measure.restrict_mono hTY le_rfl)
      (shellCrossing_subtype_ae_chart (μ := volume) center (hcomp f hf))
    filter_upwards [ht, ae_restrict_mem hT] with p hp hmem
    dsimp only at hp ⊢
    rw [shellCrossing_subtype_chart_val center (hTY hmem)] at hp
    simpa only [weighted, diagonal, d₁, d₂, shellCrossing_radiusProduct, mul_assoc] using hp
  have hdiagV : ∀ᵐ p ∂ν, ∀ index, diagonal fv hvlog p index = rate index := by
    rw [Filter.eventually_all]
    intro index
    exact ae_mono (Measure.restrict_mono hTY le_rfl) (shellCrossing_subtype_ae_chart (μ := volume) center
      (shellCrossing_subtype_directional_const g center _ _ (hquot index) hvlog))
  constructor
  · rw [hvlogeq D hD hDU, henergyEq fv hvlog, hmass]
    refine (shellCrossing_integral_real_add_le ν (weighted fv hvlog) modelReal error herror
      (Filter.Eventually.of_forall fun p ↦ ⟨add_nonneg (mul_nonneg ENNReal.toReal_nonneg hq₂)
        (mul_nonneg ENNReal.toReal_nonneg hq₁), herrNonneg p⟩) ?_).trans (add_le_add le_rfl herrBound)
    filter_upwards [hpointwise fv hvlog, hdiagV] with p hp hvp
    dsimp only at hp
    have hrate₀ : rate 0 = 0 := rfl
    have hrate₁ : rate 1 = q₁ := rfl
    have hrate₂ : rate 2 = 0 := rfl
    have hrate₃ : rate 3 = q₂ := rfl
    simp only [hvp, hrate₀, hrate₁, hrate₂, hrate₃, zero_add] at hp
    have hh := (abs_le.mp hp).2
    have hprod : 0 ≤ shellCrossing_radiusProduct (shellCrossing_logPolar p) := by
      unfold shellCrossing_radiusProduct; positivity
    have hle := mul_le_mul_of_nonneg_right hLcrit (mul_nonneg hprod (add_nonneg hq₁ hq₂))
    dsimp [modelReal, error, loss]
    nlinarith only [hh, hle]
  · intro f hf
    obtain ⟨hfLog, hfEq⟩ := shellCrossing_sectionEnergy_log K A k V _hR _hproj _hsmooth _hmetric f hF hf
    let ff : Y → Z := (f : X → Z) ∘ lift
    rw [hfEq D hD hDU, henergyEq ff hfLog, hmass]
    have hmodelLoss : (∫⁻ p, ENNReal.ofReal (modelReal p) ∂ν) ≤
        (∫⁻ p, ENNReal.ofReal (corrected p) ∂ν) + ENNReal.ofReal constant := by
      refine (shellCrossing_integral_real_add_le ν modelReal corrected error herror ?_ ?_).trans
        (add_le_add le_rfl herrBound)
      · filter_upwards [ae_restrict_mem hT] with p hp
        have hh := hweight _ (hDU hp.2)
        exact ⟨add_nonneg (mul_nonneg hh.1 hq₂) (mul_nonneg hh.2.1 hq₁), herrNonneg p⟩
      · filter_upwards [ae_restrict_mem hT] with p hp
        have hh := hweight _ (hDU hp.2)
        have h₁ := mul_le_mul_of_nonneg_right hh.2.2.1 hq₂
        have h₂ := mul_le_mul_of_nonneg_right hh.2.2.2 hq₁
        dsimp [modelReal, corrected, weight₁, weight₂, error, loss]
        nlinarith only [h₁, h₂]
    refine hmodelLoss.trans (add_le_add ?_ le_rfl)
    let hi₁ : ℂ × ℂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (weight₁ p)
    let hi₂ : ℂ × ℂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (weight₂ p)
    let ea₁ : ℂ × ℂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (diagonal ff hfLog p 1)
    let ea₂ : ℂ × ℂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (diagonal ff hfLog p 3)
    have hi₁m : Measurable hi₁ := ENNReal.measurable_ofReal.comp
      ((shellCrossing_lowerWeight_measurable δ L hm₁.ennreal_toReal true).comp hpolar)
    have hi₂m : Measurable hi₂ := ENNReal.measurable_ofReal.comp
      ((shellCrossing_lowerWeight_measurable δ L hm₂.ennreal_toReal false).comp hpolar)
    have hea (index : Fin 4) : AEMeasurable (fun p ↦ ENNReal.ofReal (diagonal ff hfLog p index)) ν := by
      have hmeas := shellCrossing_subtype_directional_measurable g (shellCrossing_signedBasis index) hfLog
      have hchart : AEMeasurable (e.symm : (ℂ × ℂ) → Y) (volume.restrict (Y : Set (ℂ × ℂ))) := by
        apply ContinuousOn.aemeasurable _ Y.isOpen.measurableSet
        rw [← shellCrossing_subtype_chart_target center]
        exact (contMDiffOn_extChartAt_symm (n := 1) center).continuousOn
      refine ((hmeas.measurable_mk.comp_aemeasurable hchart).ennreal_ofReal.congr ?_).mono_measure
        (Measure.restrict_mono hTY le_rfl)
      filter_upwards [shellCrossing_subtype_ae_chart (μ := volume) center hmeas.ae_eq_mk] with p hp
      exact congrArg ENNReal.ofReal hp.symm
    have hlowerSlice (first : Bool) :
        let wn := if first then hi₂ else hi₁
        let en := if first then ea₁ else ea₂
        let qq := if first then q₁ else q₂
        (∫⁻ p, wn p * ENNReal.ofReal qq ∂ν) ≤ ∫⁻ p, wn p * en p ∂ν := by
      let coords := shellCrossing_angleCoordinates first
      let base := shellCrossing_angleBase R
      let iso := if first then gi else gj
      have htwist (p : ℂ × ℝ) (hp : p ∈ base) (angle : ℝ) :
          ff (e.symm (coords (p, angle + 2 * Real.pi))) = iso (ff (e.symm (coords (p, angle)))) := by
        have hmem (t : ℝ) : coords (p, t) ∈ (Y : Set (ℂ × ℂ)) := by
          change (p, t) ∈ coords ⁻¹' (Y : Set (ℂ × ℂ))
          rw [shellCrossing_angleBase_preimage R first]
          exact ⟨hp, trivial⟩
        let point := coords (p, angle)
        have hp₁ : diskLogRadius (N.crossingChart b).firstRadius < point.1.re :=
          (protoAux_logRadius_lt (N.crossingChart b).firstRadius_pos).mpr ((hmem angle).1.trans hstrict.1)
        have hp₂ : diskLogRadius (N.crossingChart b).secondRadius < point.2.re :=
          (protoAux_logRadius_lt (N.crossingChart b).secondRadius_pos).mpr ((hmem angle).2.trans hstrict.2)
        have h := model.shifts point hp₁ hp₂
        change f (model.liftPoint (e.symm (coords (p, angle + 2 * Real.pi))).1) =
          iso (f (model.liftPoint (e.symm (coords (p, angle))).1))
        rw [shellCrossing_subtype_chart_val center (hmem (angle + 2 * Real.pi)),
          shellCrossing_subtype_chart_val center (hmem angle)]
        cases first
        · have heq : coords (p, angle + 2 * Real.pi) = (point.1, point.2 + ⟨0, 2 * Real.pi⟩) := by
            simp [coords, point, shellCrossing_angleCoordinates_apply, Complex.add_re, Complex.add_im]
            apply Complex.ext <;> simp
          rw [heq, h.2]
          exact f.map_smul' _ _
        · have heq : coords (p, angle + 2 * Real.pi) = (point.1 + ⟨0, 2 * Real.pi⟩, point.2) := by
            simp [coords, point, shellCrossing_angleCoordinates_apply, Complex.add_re, Complex.add_im]
            apply Complex.ext <;> simp
          rw [heq, h.1]
          exact f.map_smul' _ _
      let slice := shellCrossing_angleShellBase first R r₁ r₂
      have hline := shellCrossing_subtype_circle_integral g center coords
        (shellCrossing_angleCoordinates_preserving first) base (shellCrossing_angleBase_isOpen R)
        (shellCrossing_angleBase_preimage R first) iso ff htwist hfLog
      have hline' := ae_mono (Measure.restrict_mono (show slice ⊆ base from fun _ hp ↦ hp.1) le_rfl) hline
      let wn := if first then hi₂ else hi₁
      let en := if first then ea₁ else ea₂
      let qq := if first then q₁ else q₂
      change (∫⁻ p, wn p * ENNReal.ofReal qq ∂ν) ≤ ∫⁻ p, wn p * en p ∂ν
      have hqeq : ENNReal.ofReal qq = ENNReal.ofReal (circleEnergy iso) / ENNReal.ofReal (2 * Real.pi) := by
        cases first <;> exact ENNReal.ofReal_div_of_pos (by positivity)
      rw [hqeq]
      refine shellCrossing_angular_weighted_compare coords (shellCrossing_angleCoordinates_preserving first)
        hT slice (shellCrossing_angleShell_preimage first R r₁ r₂) wn en
        (by cases first; exact hi₁m; exact hi₂m) (by cases first; exact hea 3; exact hea 1)
        (fun p ↦ wn (coords (p, 0))) (fun p angle ↦ ?_) (fun p ↦ ?_) _ ?_
      · cases first
        · exact congrArg ENNReal.ofReal (shellCrossing_lowerWeight_slicing δ L d₁ false p angle)
        · exact congrArg ENNReal.ofReal (shellCrossing_lowerWeight_slicing δ L d₂ true p angle)
      · cases first <;> exact ENNReal.ofReal_lt_top.ne
      · rw [shellCrossing_angleBasis first] at hline'
        cases first <;> exact hline'
    have hnn : ∀ᵐ p ∂ν, ∀ index, 0 ≤ diagonal ff hfLog p index := by
      have ha := (ksPullbackTensor_ae_symmetric_nonnegative J hfLog)
      rw [Measure.restrict_univ] at ha
      exact ae_mono (Measure.restrict_mono hTY le_rfl)
        (shellCrossing_subtype_ae_chart (μ := volume) center (ha.mono fun x hx i ↦ hx.2 (shellCrossing_signedBasis i)))
    have hsplit : (∫⁻ p, ENNReal.ofReal (corrected p) ∂ν) =
        (∫⁻ p, hi₁ p * ENNReal.ofReal q₂ ∂ν) + (∫⁻ p, hi₂ p * ENNReal.ofReal q₁ ∂ν) := by
      rw [← lintegral_add_left (μ := ν) (f := fun p ↦ hi₁ p * ENNReal.ofReal q₂)
        (hi₁m.mul measurable_const) (fun p ↦ hi₂ p * ENNReal.ofReal q₁)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hT] with p hp
      have hh := hweight _ (hDU hp.2)
      let z := shellCrossing_logPolar p
      change ENNReal.ofReal (w₁ z * q₂ + w₂ z * q₁) =
        ENNReal.ofReal (w₁ z) * ENNReal.ofReal q₂ + ENNReal.ofReal (w₂ z) * ENNReal.ofReal q₁
      rw [ENNReal.ofReal_add (mul_nonneg hh.1 hq₂) (mul_nonneg hh.2.1 hq₁),
        ENNReal.ofReal_mul hh.1, ENNReal.ofReal_mul hh.2.1]
    calc
      (∫⁻ p, ENNReal.ofReal (corrected p) ∂ν) = _ := hsplit
      _ ≤ (∫⁻ p, hi₁ p * ea₂ p ∂ν) + (∫⁻ p, hi₂ p * ea₁ p ∂ν) :=
        add_le_add (hlowerSlice false) (hlowerSlice true)
      _ ≤ _ := by
        rw [← lintegral_add_left' (f := fun p ↦ hi₁ p * ea₂ p)
          (hi₁m.aemeasurable.mul (hea 3)) (fun p ↦ hi₂ p * ea₁ p)]
        apply lintegral_mono_ae
        filter_upwards [hpointwise ff hfLog, hnn, ae_restrict_mem hT] with p hpoint hnonneg hp
        let z := shellCrossing_logPolar p
        have hw := hweight z (hDU hp.2)
        by_cases hsmall : shellCrossing_smallRadius δ z
        · let u₁ := diagonal ff hfLog p 0
          let u₂ := diagonal ff hfLog p 1
          let u₃ := diagonal ff hfLog p 2
          let u₄ := diagonal ff hfLog p 3
          have h₁ : w₁ z = d₁ z.1 - L * shellCrossing_radiusProduct z := by
            simp [w₁, shellCrossing_lowerWeight, hsmall]
          have h₂ : w₂ z = d₂ z.2 - L * shellCrossing_radiusProduct z := by
            simp [w₂, shellCrossing_lowerWeight, hsmall]
          have hlow := (abs_le.mp hpoint).1
          have hplus₁ := mul_nonneg hw.1 (hnonneg 2)
          have hplus₂ := mul_nonneg hw.2.1 (hnonneg 0)
          have hreal : w₁ z * u₄ + w₂ z * u₂ ≤ weighted ff hfLog p := by
            change -(L * shellCrossing_radiusProduct z * ((u₁ + u₂) + (u₃ + u₄))) ≤
              weighted ff hfLog p - (d₁ z.1 * (u₃ + u₄) + d₂ z.2 * (u₁ + u₂)) at hlow
            change 0 ≤ w₁ z * u₃ at hplus₁
            change 0 ≤ w₂ z * u₁ at hplus₂
            rw [h₁] at hplus₁ ⊢
            rw [h₂] at hplus₂ ⊢
            nlinarith only [hlow, hplus₁, hplus₂]
          have hfinal := ENNReal.ofReal_le_ofReal hreal
          have hnon₂ : 0 ≤ u₂ := hnonneg 1
          have hnon₄ : 0 ≤ u₄ := hnonneg 3
          rw [ENNReal.ofReal_add (mul_nonneg hw.1 hnon₄) (mul_nonneg hw.2.1 hnon₂),
            ENNReal.ofReal_mul hw.1, ENNReal.ofReal_mul hw.2.1] at hfinal
          exact hfinal
        · simp [hi₁, hi₂, weight₁, weight₂, w₁, w₂, shellCrossing_lowerWeight, show
            ¬ shellCrossing_smallRadius δ (shellCrossing_logPolar p) from hsmall]

/-- Uniform bounded remainder in the logarithmic asymptotic of the crossing
model mass, where `-Real.log r` is the height of radius `r`. -/
theorem crossingShellModelAsymptotic (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) {Y : Type*} [MetricSpace Y]
    (gi gj : Y ≃ᵢ Y)
    (_hR : letI := N.ambientCharts
      R < (N.crossingChart b).firstRadius ∧ R < (N.crossingChart b).secondRadius) :
    ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      |(A.modelMeasure K gi gj (crossingShell R r₁ r₂)).toReal -
        (circleEnergy gj * (A.area₁ K).toReal + circleEnergy gi * (A.area₂ K).toReal) *
          (Real.log r₂ - Real.log r₁)| ≤ L := by
  obtain ⟨hfirst, _, boundFirst, hboundFirst, hdomFirst⟩ :=
    shellCrossing_axisMajorant_cont K true A.j A.i A.axis_j A.axis_i A.radius_pos _hR A.first
      (by simpa [protoOnAxis] using A.first_eq)
  obtain ⟨hsecond, _, boundSecond, hboundSecond, hdomSecond⟩ :=
    shellCrossing_axisMajorant_cont K false A.i A.j A.axis_i A.axis_j A.radius_pos _hR A.second
      (by simpa [protoOnAxis] using A.second_eq)
  obtain ⟨hfinFirst, htailFirst⟩ :=
    shellCrossing_tails_of_majorant A.radius_pos hboundFirst (A.density₁ K) hdomFirst
  obtain ⟨hfinSecond, htailSecond⟩ :=
    shellCrossing_tails_of_majorant A.radius_pos hboundSecond (A.density₂ K) hdomSecond
  exact shellCrossing_shellMass_of_tails gi gj (A.density₁ K) (A.density₂ K) hfirst hsecond R
    (boundFirst * (2 * Real.pi)) (boundSecond * (2 * Real.pi)) hfinFirst hfinSecond htailFirst htailSecond
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_crossing_2ee1ebef"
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
