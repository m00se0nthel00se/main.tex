import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeMetric
import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
import PaperLib.Geometry.Complex.HolomorphicChernForm
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Complex.LeviForm
import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.MetricSpace.CATZero
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_pullback_d283db9d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_pullback_props_67714040
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_postcomposition_c2ba9cc2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_sobolev_local_6c08f16d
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
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_section_energy_open_1dadeeed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_divisor_line_bundle_00477cd7
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_0c7308b8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_normal_tube_charts_cf04afe6
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_proper_npc_939156fa
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_poincare_kahler_b93ef452
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_965a96a31d_5c97dd12
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_72f392f8cd_9e21b279
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_96d5db74ae_d78fae4e
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_09129439dc_4874bd20
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_smooth_density_22bacfa8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_d66fe329bb_15dc22d3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_e8722169ae_4c1a0ebd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_chern_weil_normal_degree_33c92e1b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_crossing_2ee1ebef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_annulus_85516126
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_shell_cee2f5a1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_surface_existence_d5a242c7
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_uv_shell_79f08c42
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_442f69e0ad_c08cf641 : String := "56c5f5fd3079476899acc13bb5d06ef9"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Bundle Manifold MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

attribute [local instance] IsometryEquiv.instMulAction

section LsuDefs
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- The part of the punctured tube annulus of the component `j` lying over `s`. -/
def lsuTube (N : C.NormalTubes B) (j : Fin B.numComponents) (s : Set (B.component j))
    (r₁ r₂ : ℝ) : Set M :=
  letI := N.ambientCharts
  letI := N.componentCharts j
  {x | ∃ b ∈ s, ∃ z : ℂ, r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧
    C.inclusion x = (N.tube j).productChart b (b, z)}

/-- The area measure of the smooth part of a component, pushed to the component. -/
def lsuAreaMeasure (K : C.PoincareKahler P) (j : Fin B.numComponents) :
    @Measure (B.component j) (borel _) :=
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI : MeasurableSpace (B.component j) := borel _
  letI : MeasurableSpace (B.smoothComponent j) := borel _
  letI : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
  let g := (K.curvePair j).metric.toContinuousRiemannianMetric
  letI : RiemannianBundle (fun x : B.smoothComponent j => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toRiemannianMetric⟩
  letI := Bundle.instIsContinuousRiemannianBundle g
  Measure.map (Subtype.val : B.smoothComponent j → B.component j)
    (riemannianVolume 𝓘(ℝ, ℂ) (B.smoothComponent j))

/-- Coordinate density of the component area in the chart `c`. -/
def lsuBaseArea (K : C.PoincareKahler P) (j : Fin B.numComponents)
    (c : OpenPartialHomeomorph (B.component j) ℂ) (z : ℂ) : ℝ := by
  classical
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI := N.componentReal j
  exact if h : c.symm z ∈ B.smoothComponent j then
      let v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z (1 : ℂ)
      (K.curvePair j).metric.inner ⟨c.symm z, h⟩ v v
    else 0

/-- Coefficient of the restricted curvature in the chart `c` and the frame `i`. -/
def lsuBaseKappa (P : C.PoincareKahlerInput N) (j : Fin B.numComponents)
    (i : letI := N.ambientCharts; (P.sectionNorm j).line.Index)
    (c : OpenPartialHomeomorph (B.component j) ℂ) (z : ℂ) : ℝ :=
  letI := N.ambientCharts
  (leviForm (fun w : ℂ => Real.log (((P.sectionNorm j).weight i (c.symm w).1)⁻¹)) z 1 1).re

/-- `g` is the holonomy of a lifted positive normal circle at a smooth point of the component `j`. -/
def LsuCircle {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    (N : C.NormalTubes B) (proj : X → M) (j : Fin B.numComponents) (g : G) : Prop :=
  letI := N.ambientCharts
  letI := N.componentCharts j
  ∃ (p : B.smoothComponent j) (r : ℝ) (l : ℝ → X),
    0 < r ∧ r < 1 ∧ ContinuousOn l (Set.Icc 0 1) ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r →
      (N.tube j).extendedChart p.1 (p.1, z) ∈ Set.range C.inclusion) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, C.inclusion (proj (l s)) =
      (N.tube j).extendedChart p.1
        (p.1, ksLogPolarPoint (diskLogRadius r) (2 * Real.pi * s))) ∧
    l 1 = g • l 0

/-- The part of the first axis (`z₂ = 0`) of a crossing chart with coordinate in `V`. -/
def lsuAxis₁ (N : C.NormalTubes B) (b : B.crossings) (j : Fin B.numComponents) (V : Set ℂ) :
    Set (B.component j) :=
  letI := N.ambientCharts
  {x | ∃ z ∈ V, x.1 = (N.crossingChart b).chart.symm (z, 0)}

/-- The part of the second axis (`z₁ = 0`) of a crossing chart with coordinate in `V`. -/
def lsuAxis₂ (N : C.NormalTubes B) (b : B.crossings) (j : Fin B.numComponents) (V : Set ℂ) :
    Set (B.component j) :=
  letI := N.ambientCharts
  {x | ∃ z ∈ V, x.1 = (N.crossingChart b).chart.symm (0, z)}

/-- Restriction of the axis parametrizations of a crossing chart to a smaller radius. -/
def lsuRestrictAxis {b : B.crossings} {R R' : ℝ} (A : CrossingAxisParametrizations N b R)
    (h₀ : 0 < R') (h : R' ≤ R) : CrossingAxisParametrizations N b R' where
  i := A.i
  j := A.j
  axis_i := A.axis_i
  axis_j := A.axis_j
  radius_pos := h₀
  radius_first := h.trans A.radius_first
  radius_second := h.trans A.radius_second
  first z := A.first ⟨z.1, z.2.1, z.2.2.trans_le h⟩
  second z := A.second ⟨z.1, z.2.1, z.2.2.trans_le h⟩
  first_eq z := A.first_eq ⟨z.1, z.2.1, z.2.2.trans_le h⟩
  second_eq z := A.second_eq ⟨z.1, z.2.1, z.2.2.trans_le h⟩

end LsuDefs

section PartA
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- Rescaling of the disk coordinate of a product chart. -/
def lsuA_scaleChart {A D : Type*} [TopologicalSpace A] [TopologicalSpace D]
    (e : OpenPartialHomeomorph (D × ℂ) A) (V : Set D) (R ε : ℝ)
    (hs : e.source = V ×ˢ Metric.ball (0 : ℂ) R) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    OpenPartialHomeomorph (D × ℂ) A where
  toFun q := e (q.1, (ε : ℂ) * q.2)
  invFun y := ((e.symm y).1, (ε : ℂ)⁻¹ * (e.symm y).2)
  source := V ×ˢ Metric.ball (0 : ℂ) R
  target := {y | y ∈ e.target ∧ ‖(e.symm y).2‖ < ε * R}
  map_source' := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hz' : ‖z‖ < R := by simpa using hz
    have hn : ‖(ε : ℂ) * z‖ = ε * ‖z‖ := by simp [abs_of_pos h0]
    have hz2 : ε * ‖z‖ < ε * R := by gcongr
    have hz3 : ε * ‖z‖ < R := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hz'
    have hm : (b, (ε : ℂ) * z) ∈ e.source := by
      rw [hs]; exact ⟨hb, by rwa [mem_ball_zero_iff, hn]⟩
    refine ⟨e.map_source hm, ?_⟩
    rw [e.left_inv hm]
    rwa [hn]
  map_target' := by
    rintro y ⟨hy, hn⟩
    have hm := e.map_target hy
    rw [hs] at hm
    refine ⟨hm.1, ?_⟩
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h0]
    rwa [inv_mul_lt_iff₀ h0]
  left_inv' := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hz' : ‖z‖ < R := by simpa using hz
    have hn : ‖(ε : ℂ) * z‖ = ε * ‖z‖ := by simp [abs_of_pos h0]
    have hz3 : ε * ‖z‖ < R := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hz'
    have hm : (b, (ε : ℂ) * z) ∈ e.source := by
      rw [hs]; exact ⟨hb, by rwa [mem_ball_zero_iff, hn]⟩
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [e.left_inv hm, inv_mul_cancel_left₀ hne]
  right_inv' := by
    rintro y ⟨hy, hn⟩
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [mul_inv_cancel_left₀ hne]
    exact e.right_inv hy
  continuousOn_toFun := by
    refine e.continuousOn.comp (by fun_prop) ?_
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hz' : ‖z‖ < R := by simpa using hz
    have hn : ‖(ε : ℂ) * z‖ = ε * ‖z‖ := by simp [abs_of_pos h0]
    have hz3 : ε * ‖z‖ < R := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hz'
    rw [hs]; exact ⟨hb, by rwa [mem_ball_zero_iff, hn]⟩
  continuousOn_invFun := by
    have h : ContinuousOn e.symm {y | y ∈ e.target ∧ ‖(e.symm y).2‖ < ε * R} :=
      e.symm.continuousOn.mono (fun y hy => And.left hy)
    exact (continuous_fst.comp_continuousOn h).prodMk
      (continuousOn_const.mul (continuous_snd.comp_continuousOn h))
  open_source := hs ▸ (by
    have := e.open_source
    exact this)
  open_target := by
    have h := e.symm.isOpen_inter_preimage (s := {q : D × ℂ | ‖q.2‖ < ε * R})
      (isOpen_lt (by fun_prop) continuous_const)
    exact h

/-- The target of a rescaled chart in terms of the region and the projection. -/
theorem lsuA_target_iff {A : Type} [TopologicalSpace A] {D : Set A}
    (e : D → OpenPartialHomeomorph (D × ℂ) A) (base : D → TopologicalSpace.Opens D)
    (R r : ℝ) (hs : ∀ x, (e x).source = (base x : Set D) ×ˢ Metric.ball (0 : ℂ) R)
    (region : TopologicalSpace.Opens A) (proj : region → D)
    (ht : ∀ x, (e x).target = {y | ∃ t : region, (t : A) = y ∧ proj t ∈ base x})
    (hp : ∀ x (t : region), (t : A) ∈ (e x).target → ((e x).symm (t : A)).1 = proj t)
    (htr : ∀ x x' b, b ∈ base x → b ∈ base x' → ∀ z : ℂ, ‖z‖ < R →
      ∃ w : ℂ, ‖w‖ = ‖z‖ ∧ e x (b, z) = e x' (b, w)) (x : D) (y : A) :
    (y ∈ (e x).target ∧ ‖((e x).symm y).2‖ < r) ↔
      ∃ hy : y ∈ region, (∃ x', y ∈ (e x').target ∧ ‖((e x').symm y).2‖ < r) ∧
        proj ⟨y, hy⟩ ∈ base x := by
  constructor
  · rintro ⟨hy, hn⟩
    have hy' := hy
    rw [ht] at hy'
    obtain ⟨t, rfl, hb⟩ := hy'
    exact ⟨t.2, ⟨x, hy, hn⟩, hb⟩
  · rintro ⟨hy, ⟨x', hx', hn⟩, hb⟩
    have hyx : y ∈ (e x).target := by rw [ht]; exact ⟨⟨y, hy⟩, rfl, hb⟩
    refine ⟨hyx, ?_⟩
    have hm := (e x').map_target hx'
    have h1 := hp x' ⟨y, hy⟩ hx'
    rw [hs] at hm
    have hz : ‖((e x').symm y).2‖ < R := by simpa using hm.2
    obtain ⟨w, hw, he⟩ := htr x' x ((e x').symm y).1 hm.1 (by rw [h1]; exact hb) _ hz
    rw [Prod.mk.eta, (e x').right_inv hx'] at he
    have hsrc : (((e x').symm y).1, w) ∈ (e x).source := by
      rw [hs]; exact ⟨by rw [h1]; exact hb, by simpa [hw] using hz⟩
    have : (e x).symm y = (((e x').symm y).1, w) := by
      conv_lhs => rw [he]
      exact (e x).left_inv hsrc
    rw [this]
    simpa [hw] using hn

theorem lsuA_eventually_box {X : Type*} [TopologicalSpace X] (f : ℂ × ℂ → X) (a : ℂ) {U : Set X}
    (hf : ContinuousAt f (a, 0)) (hU : U ∈ nhds (f (a, 0))) :
    ∃ r > 0, ∀ u ∈ Metric.closedBall a r, ∀ z : ℂ, ‖z‖ ≤ r → f (u, z) ∈ U := by
  obtain ⟨r, hr, h⟩ := (Metric.nhds_basis_closedBall.mem_iff).1 (hf hU)
  refine ⟨r, hr, fun u hu z hz => h ?_⟩
  rw [← closedBall_prod_same]
  exact ⟨hu, by simpa using hz⟩

theorem lsuA_norm_inv_mul {ε r : ℝ} (h0 : 0 < ε) (z : ℂ) :
    ‖(ε : ℂ)⁻¹ * z‖ < r ↔ ‖z‖ < ε * r := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
    inv_mul_lt_iff₀ h0]

theorem lsuA_norm_mul {ε : ℝ} (h0 : 0 < ε) (z : ℂ) : ‖(ε : ℂ) * z‖ = ε * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]

section LsuATube
variable {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]

theorem lsuA_norm_frame (T : UnitaryNormalTube D) (x x' b : D) (hb : b ∈ T.base x)
    (hb' : b ∈ T.base x') (z : ℂ) :
    ‖(T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ z)‖ = ‖z‖ := by
  have h1 := T.normSq_frame x ⟨b, hb⟩ z
  have h2 := T.normSq_frame x' ⟨b, hb'⟩ ((T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ z))
  rw [LinearEquiv.apply_symm_apply] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2.symm.trans h1)

theorem lsuA_product_transition (T : UnitaryNormalTube D) (x x' b : D) (hb : b ∈ T.base x)
    (hb' : b ∈ T.base x') (z : ℂ) (hz : ‖z‖ < 1) :
    T.productChart x (b, z) =
      T.productChart x' (b, (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ z)) := by
  have h1 : (b, z) ∈ (T.productChart x).source := by
    rw [T.source_eq]; exact ⟨hb, by simpa using hz⟩
  have h2 : (b, (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ z)) ∈
      (T.productChart x').source := by
    rw [T.source_eq]; exact ⟨hb', by rwa [mem_ball_zero_iff, lsuA_norm_frame]⟩
  rw [← T.extended_agrees x h1, ← T.extended_agrees x' h2]
  exact T.extended_transition x x' b hb hb' z (hz.trans T.one_lt_extensionRadius)

theorem lsuA_scale_mem {D : Type*} {V : Set D} {R ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {q : D × ℂ}
    (hq : q ∈ V ×ˢ Metric.ball (0 : ℂ) R) :
    (q.1, (ε : ℂ) * q.2) ∈ V ×ˢ Metric.ball (0 : ℂ) R := by
  obtain ⟨hb, hz⟩ := hq
  have hz' : ‖q.2‖ < R := by simpa using hz
  have hn : ‖(ε : ℂ) * q.2‖ = ε * ‖q.2‖ := by simp [abs_of_pos h0]
  refine ⟨hb, ?_⟩
  rw [mem_ball_zero_iff, hn]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hz'

theorem lsuA_scale_smooth {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (c : ℂ) :
    ContMDiff ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
      ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ)) ∞
      (fun q : D × ℂ => (q.1, c * q.2)) := by
  refine contMDiff_fst.prodMk ?_
  have h : ContDiff ℝ ∞ (fun z : ℂ => c * z) := by fun_prop
  exact h.contMDiff.comp contMDiff_snd

theorem lsuA_mfderiv_scale (e : D × ℂ → A) (b : D) (c : ℂ)
    (he : MDifferentiableAt ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
      (modelWithCornersSelf ℝ (ℂ × ℂ)) e (b, 0)) (z : ℂ) :
    (mfderiv ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
      (modelWithCornersSelf ℝ (ℂ × ℂ)) (fun q : D × ℂ => e (q.1, c * q.2)) (b, (0 : ℂ))
        ((0 : ℂ), z) : ℂ × ℂ) =
      mfderiv ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
        (modelWithCornersSelf ℝ (ℂ × ℂ)) e (b, (0 : ℂ)) ((0 : ℂ), c * z) := by
  let I := modelWithCornersSelf ℝ ℂ
  let g : D × ℂ → D × ℂ := Prod.map id (fun z : ℂ => c * z)
  have hg0 : g (b, 0) = (b, 0) := by simp [g]
  have key : ∀ q : D × ℂ, q = (b, 0) → ∀ v : ℂ × ℂ,
      (mfderiv (I.prod I) (modelWithCornersSelf ℝ (ℂ × ℂ)) e q v : ℂ × ℂ) =
      mfderiv (I.prod I) (modelWithCornersSelf ℝ (ℂ × ℂ)) e (b, (0 : ℂ)) v := by
    rintro _ rfl v; rfl
  have hmul : HasMFDerivAt I I (fun z : ℂ => c * z) (0 : ℂ)
      ((ContinuousLinearMap.mul ℝ ℂ c : ℂ →L[ℝ] ℂ)) :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.mul ℝ ℂ c)).hasMFDerivAt
  have hg : MDifferentiableAt (I.prod I) (I.prod I) g (b, (0 : ℂ)) :=
    (lsuA_scale_smooth (D := D) c).mdifferentiableAt (by simp)
  have he' : MDifferentiableAt (I.prod I) (modelWithCornersSelf ℝ (ℂ × ℂ)) e (g (b, 0)) := by
    rw [hg0]; exact he
  have hc := mfderiv_comp (b, (0 : ℂ)) he' hg
  have hgd : (mfderiv (I.prod I) (I.prod I) g (b, (0 : ℂ)) ((0 : ℂ), z) : ℂ × ℂ) =
      ((0 : ℂ), c * z) := by
    have h := mfderiv_prodMap (I := I) (I' := I) (J := I) (J' := I) (f := (id : D → D))
      (g := fun z : ℂ => c * z) (p := (b, (0 : ℂ))) mdifferentiableAt_id hmul.mdifferentiableAt
    rw [h]
    have h2 := hmul.mfderiv
    simp only [mfderiv_id]
    rw [h2]
    rfl
  have h1 : (mfderiv (I.prod I) (modelWithCornersSelf ℝ (ℂ × ℂ)) (e ∘ g) (b, (0 : ℂ))
        ((0 : ℂ), z) : ℂ × ℂ) =
      (mfderiv (I.prod I) (modelWithCornersSelf ℝ (ℂ × ℂ)) e (g (b, 0))
        (mfderiv (I.prod I) (I.prod I) g (b, (0 : ℂ)) ((0 : ℂ), z)) : ℂ × ℂ) := by
    rw [hc]; rfl
  exact h1.trans ((key _ hg0 _).trans (congrArg (fun v : ℂ × ℂ =>
    (mfderiv (I.prod I) (modelWithCornersSelf ℝ (ℂ × ℂ)) e (b, (0 : ℂ)) v : ℂ × ℂ)) hgd))

/-- Scaling of the fibre as a complex linear equivalence. -/
def lsuA_scaleEquiv (ε : ℝ) (h0 : 0 < ε) : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (ε : ℂ) (by exact_mod_cast h0.ne')

theorem lsuA_scaleEquiv_symm (ε : ℝ) (h0 : 0 < ε) (z : ℂ) :
    (lsuA_scaleEquiv ε h0).symm z = (ε : ℂ)⁻¹ * z := rfl

theorem lsuA_scaleEquiv_apply (ε : ℝ) (h0 : 0 < ε) (z : ℂ) :
    lsuA_scaleEquiv ε h0 z = (ε : ℂ) * z := rfl

theorem lsuA_scale_frame {F : Type*} [AddCommGroup F] [Module ℂ F] (f f' : ℂ ≃ₗ[ℂ] F)
    (ε : ℝ) (h0 : 0 < ε) (z : ℂ) :
    ((lsuA_scaleEquiv ε h0).trans f').symm (((lsuA_scaleEquiv ε h0).trans f) z) =
      f'.symm (f z) := by
  have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    lsuA_scaleEquiv_symm, lsuA_scaleEquiv_apply, ← smul_eq_mul (ε : ℂ) z, map_smul, map_smul,
    smul_eq_mul, inv_mul_cancel_left₀ hne]

/-- The product charts of the rescaled tube. -/
abbrev lsuA_prod (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (x : D) :
    OpenPartialHomeomorph (D × ℂ) A :=
  lsuA_scaleChart (T.productChart x) (T.base x) 1 ε (T.source_eq x) h0 h1

/-- The extended charts of the rescaled tube. -/
abbrev lsuA_ext (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (x : D) :
    OpenPartialHomeomorph (D × ℂ) A :=
  lsuA_scaleChart (T.extendedChart x) (T.base x) T.extensionRadius ε (T.extended_source_eq x) h0 h1

/-- The union of the targets of a family of charts. -/
def lsuA_region (e : D → OpenPartialHomeomorph (D × ℂ) A) : TopologicalSpace.Opens A :=
  ⟨⋃ x, (e x).target, isOpen_iUnion fun x => (e x).open_target⟩

theorem lsuA_region_le (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    lsuA_region (lsuA_prod T ε h0 h1) ≤ T.region := by
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
  have h := hx.1
  rw [T.target_eq] at h
  obtain ⟨t, rfl, -⟩ := h
  exact t.2

theorem lsuA_extRegion_le (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    lsuA_region (lsuA_ext T ε h0 h1) ≤ T.extendedRegion := by
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
  have h := hx.1
  rw [T.extended_target_eq] at h
  obtain ⟨t, rfl, -⟩ := h
  exact t.2

/-- The tube whose disk coordinate is divided by `ε`. -/
def lsuA_scaledTube (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    UnitaryNormalTube D where
  region := lsuA_region (lsuA_prod T ε h0 h1)
  projection := T.projection.comp
    ⟨Set.inclusion (lsuA_region_le T ε h0 h1), continuous_inclusion (lsuA_region_le T ε h0 h1)⟩
  base := T.base
  base_mem := T.base_mem
  productChart := lsuA_prod T ε h0 h1
  source_eq x := rfl
  target_eq x := by
    ext y
    have h := lsuA_target_iff T.productChart T.base 1 (ε * 1) T.source_eq T.region T.projection
      T.target_eq T.projection_eq (fun x x' b hb hb' z hz =>
        ⟨_, lsuA_norm_frame T x x' b hb hb' z, lsuA_product_transition T x x' b hb hb' z hz⟩) x y
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨hy, ⟨x', hx'⟩, hb⟩
      exact ⟨⟨y, Set.mem_iUnion.2 ⟨x', hx'⟩⟩, rfl, hb⟩
    · rintro ⟨t, rfl, hb⟩
      exact ⟨lsuA_region_le T ε h0 h1 t.2, Set.mem_iUnion.1 t.2, hb⟩
  smooth_product x := (T.smooth_product x).comp (lsuA_scale_smooth (ε : ℂ)).contMDiffOn
    (fun q hq => by rw [T.source_eq]; exact lsuA_scale_mem h0 h1 hq)
  smooth_product_inv x := (lsuA_scale_smooth (ε : ℂ)⁻¹).comp_contMDiffOn
    ((T.smooth_product_inv x).mono (fun y hy => And.left hy))
  projection_eq x t ht := T.projection_eq x ⟨t.1, lsuA_region_le T ε h0 h1 t.2⟩ ht.1
  zero_section x b hb := by
    refine Eq.trans ?_ (T.zero_section x b hb)
    change T.productChart x (b, (ε : ℂ) * 0) = _
    rw [mul_zero]
  normSq b v := T.normSq b v / ε ^ 2
  frame x b := (lsuA_scaleEquiv ε h0).trans (T.frame x b)
  normSq_frame x b z := by
    rw [LinearEquiv.trans_apply, T.normSq_frame, lsuA_scaleEquiv_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, mul_pow]
    field_simp
  frame_eq_derivative x b z := by
    rw [LinearEquiv.trans_apply, T.frame_eq_derivative, lsuA_scaleEquiv_apply]
    have hd : MDifferentiableAt ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
        (modelWithCornersSelf ℝ (ℂ × ℂ)) (T.productChart x) (b.1, 0) := by
      have hm : (b.1, (0 : ℂ)) ∈ (T.productChart x).source := by
        rw [T.source_eq]; exact ⟨b.2, by simp⟩
      exact ((T.smooth_product x).contMDiffAt
        ((T.productChart x).open_source.mem_nhds hm)).mdifferentiableAt (by simp)
    exact congrArg _ (lsuA_mfderiv_scale (T.productChart x) b.1 (ε : ℂ) hd z).symm
  transition x x' b hb hb' z hz := by
    have hz' : (b, (ε : ℂ) * z) ∈ (T.base x : Set D) ×ˢ Metric.ball (0 : ℂ) 1 :=
      lsuA_scale_mem (q := (b, z)) h0 h1 ⟨hb, by simpa using hz⟩
    have h := T.transition x x' b hb hb' ((ε : ℂ) * z) (by simpa using hz'.2)
    exact congrArg (fun w => (ε : ℂ)⁻¹ * w) h
  smooth_transition x x' := by
    obtain ⟨g, hg, h⟩ := T.smooth_transition x x'
    refine ⟨g, hg, fun b hb hb' => ⟨(h b hb hb').1, (h b hb hb').2.trans ?_⟩⟩
    exact (lsuA_scale_frame (T.frame x ⟨b, hb⟩) (T.frame x' ⟨b, hb'⟩) ε h0 1).symm
  local_phase x x' b hb hb' := by
    obtain ⟨U, θ, hU, hs, hθ, h⟩ := T.local_phase x x' b hb hb'
    refine ⟨U, θ, hU, hs, hθ, fun c hc hcx hcx' => Eq.trans ?_ (h c hc hcx hcx')⟩
    exact lsuA_scale_frame (T.frame x ⟨c, hcx⟩) (T.frame x' ⟨c, hcx'⟩) ε h0 1
  extensionRadius := T.extensionRadius
  one_lt_extensionRadius := T.one_lt_extensionRadius
  extendedRegion := lsuA_region (lsuA_ext T ε h0 h1)
  extendedProjection := T.extendedProjection.comp
    ⟨Set.inclusion (lsuA_extRegion_le T ε h0 h1),
      continuous_inclusion (lsuA_extRegion_le T ε h0 h1)⟩
  extendedChart := lsuA_ext T ε h0 h1
  extended_source_eq x := rfl
  extended_target_eq x := by
    ext y
    have h := lsuA_target_iff T.extendedChart T.base T.extensionRadius (ε * T.extensionRadius)
      T.extended_source_eq T.extendedRegion T.extendedProjection
      T.extended_target_eq T.extended_projection_eq (fun x x' b hb hb' z hz =>
        ⟨_, lsuA_norm_frame T x x' b hb hb' z, T.extended_transition x x' b hb hb' z hz⟩) x y
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨hy, ⟨x', hx'⟩, hb⟩
      exact ⟨⟨y, Set.mem_iUnion.2 ⟨x', hx'⟩⟩, rfl, hb⟩
    · rintro ⟨t, rfl, hb⟩
      exact ⟨lsuA_extRegion_le T ε h0 h1 t.2, Set.mem_iUnion.1 t.2, hb⟩
  extended_projection_eq x t ht :=
    T.extended_projection_eq x ⟨t.1, lsuA_extRegion_le T ε h0 h1 t.2⟩ ht.1
  extended_agrees x := by
    intro q hq
    have hm : (q.1, (ε : ℂ) * q.2) ∈ (T.productChart x).source := by
      rw [T.source_eq]; exact lsuA_scale_mem h0 h1 hq
    exact T.extended_agrees x hm
  extended_smooth x := (T.extended_smooth x).comp (lsuA_scale_smooth (ε : ℂ)).contMDiffOn
    (fun q hq => by rw [T.extended_source_eq]; exact lsuA_scale_mem h0 h1 hq)
  extended_smooth_inv x := (lsuA_scale_smooth (ε : ℂ)⁻¹).comp_contMDiffOn
    ((T.extended_smooth_inv x).mono (fun y hy => And.left hy))
  extended_transition x x' b hb hb' z hz := by
    have hz' : (b, (ε : ℂ) * z) ∈ (T.base x : Set D) ×ˢ Metric.ball (0 : ℂ) T.extensionRadius :=
      lsuA_scale_mem (q := (b, z)) h0 h1 ⟨hb, by simpa using hz⟩
    have h := T.extended_transition x x' b hb hb' ((ε : ℂ) * z) (by simpa using hz'.2)
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    refine h.trans (congrArg (fun w => T.extendedChart x' (b, w)) ?_)
    exact (mul_inv_cancel_left₀ hne _).symm

theorem lsuA_radiusRegion (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    {s : ℝ} (hs1 : s ≤ 1) :
    (lsuA_scaledTube T ε h0 h1).radiusRegion s = T.radiusRegion (ε * s) := by
  refine Set.iUnion_congr fun x => ?_
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨b, z⟩, ⟨hb, hz1, hz⟩, rfl⟩
    rw [mem_ball_zero_iff] at hz1 hz
    refine ⟨(b, (ε : ℂ) * z), ⟨hb, ?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, lsuA_norm_mul h0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hz1
    · rw [mem_ball_zero_iff, lsuA_norm_mul h0]; gcongr
  · rintro _ ⟨⟨b, z⟩, ⟨hb, hz1, hz⟩, rfl⟩
    rw [mem_ball_zero_iff] at hz1 hz
    have hz' := (lsuA_norm_inv_mul h0 z).2 hz
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    refine ⟨(b, (ε : ℂ)⁻¹ * z), ⟨hb, ?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff]; exact hz'.trans_le hs1
    · rw [mem_ball_zero_iff]; exact hz'
    · change T.productChart x (b, (ε : ℂ) * ((ε : ℂ)⁻¹ * z)) = _
      rw [mul_inv_cancel_left₀ hne]

theorem lsuA_region_radius (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ((lsuA_scaledTube T ε h0 h1).region : Set A) ⊆ T.radiusRegion ε := by
  intro y hy
  obtain ⟨x, hx, hn⟩ := Set.mem_iUnion.1 hy
  have hm := (T.productChart x).map_target hx
  rw [T.source_eq] at hm
  refine Set.mem_iUnion.2 ⟨x, ⟨(T.productChart x).symm y, ⟨hm.1, hm.2, ?_⟩,
    (T.productChart x).right_inv hx⟩⟩
  rw [mem_ball_zero_iff]
  simpa using hn

theorem lsuA_closedRegion_subset (T : UnitaryNormalTube D) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (lsuA_scaledTube T ε h0 h1).closedRegion ⊆ T.closedRegion := by
  refine Set.iUnion_mono fun x => ?_
  rintro _ ⟨⟨b, z⟩, ⟨hb, hz⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hz
  refine ⟨(b, (ε : ℂ) * z), ⟨hb, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff, lsuA_norm_mul h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz

/-- Off the zero section a tube point does not lie on the component. -/
theorem lsuA_product_notMem (T : UnitaryNormalTube D) (x b : D) (hb : b ∈ T.base x) (z : ℂ)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) : T.productChart x (b, z) ∉ D := by
  intro hD
  obtain ⟨d, hd⟩ : ∃ d : D, (d : A) = T.productChart x (b, z) := ⟨⟨_, hD⟩, rfl⟩
  have hsrc : (b, z) ∈ (T.productChart x).source := by
    rw [T.source_eq]; exact ⟨hb, by simpa using hz⟩
  have hsrc0 : (b, (0 : ℂ)) ∈ (T.productChart x).source := by
    rw [T.source_eq]; exact ⟨hb, by simp⟩
  have hsd : (d, (0 : ℂ)) ∈ (T.productChart d).source := by
    rw [T.source_eq]; exact ⟨T.base_mem d, by simp⟩
  have hzs : T.productChart d (d, 0) = (d : A) := T.zero_section d d (T.base_mem d)
  have hy : (d : A) ∈ (T.productChart x).target := by
    rw [hd]; exact (T.productChart x).map_source hsrc
  have hyd : (d : A) ∈ (T.productChart d).target := by
    have h := (T.productChart d).map_source hsd
    rwa [hzs] at h
  have hsymm : (T.productChart d).symm (d : A) = (d, 0) := by
    have h := (T.productChart d).left_inv hsd
    rwa [hzs] at h
  have hsx : (T.productChart x).symm (d : A) = (b, z) := by
    rw [hd]; exact (T.productChart x).left_inv hsrc
  have ht := hyd
  rw [T.target_eq] at ht
  obtain ⟨t, ht1, -⟩ := ht
  have e1 := T.projection_eq d t (by rw [ht1]; exact hyd)
  have e2 := T.projection_eq x t (by rw [ht1]; exact hy)
  rw [ht1, hsymm] at e1
  rw [ht1, hsx] at e2
  have hbd : b = d := e2.trans e1.symm
  have h3 : T.productChart x (b, 0) = T.productChart x (b, z) := by
    rw [T.zero_section x b hb, hbd, hd, hbd]
  exact hz0 (congrArg Prod.snd ((T.productChart x).injOn hsrc0 hsrc h3)).symm

end LsuATube

/-- A bidisk chart restricted to a smaller bidisk, with rescaled coordinates. -/
def lsuA_scaleBidisk {A : Type*} [TopologicalSpace A] (e : OpenPartialHomeomorph A (ℂ × ℂ))
    (R₁ R₂ ε : ℝ) (ht : e.target = Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂)
    (h0 : 0 < ε) (h1 : ε ≤ R₁) (h2 : ε ≤ R₂) : OpenPartialHomeomorph A (ℂ × ℂ) where
  toFun y := ((ε : ℂ)⁻¹ * (e y).1, (ε : ℂ)⁻¹ * (e y).2)
  invFun w := e.symm ((ε : ℂ) * w.1, (ε : ℂ) * w.2)
  source := {y | y ∈ e.source ∧ ‖(e y).1‖ < ε ∧ ‖(e y).2‖ < ε}
  target := Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1
  map_source' := by
    rintro y ⟨hy, hy1, hy2⟩
    constructor
    · rw [mem_ball_zero_iff, lsuA_norm_inv_mul h0, mul_one]; exact hy1
    · rw [mem_ball_zero_iff, lsuA_norm_inv_mul h0, mul_one]; exact hy2
  map_target' := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_ball_zero_iff] at hz hw
    have hz' : ‖(ε : ℂ) * z‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hz
    have hw' : ‖(ε : ℂ) * w‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hw
    have hm : ((ε : ℂ) * z, (ε : ℂ) * w) ∈ e.target := by
      rw [ht]; exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
    refine ⟨e.map_target hm, ?_⟩
    rw [e.right_inv hm]
    exact ⟨hz', hw'⟩
  left_inv' := by
    rintro y ⟨hy, -, -⟩
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [mul_inv_cancel_left₀ hne]
    exact e.left_inv hy
  right_inv' := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_ball_zero_iff] at hz hw
    have hz' : ‖(ε : ℂ) * z‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hz
    have hw' : ‖(ε : ℂ) * w‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hw
    have hm : ((ε : ℂ) * z, (ε : ℂ) * w) ∈ e.target := by
      rw [ht]; exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [e.right_inv hm, inv_mul_cancel_left₀ hne]
  continuousOn_toFun := by
    have h : ContinuousOn e {y | y ∈ e.source ∧ ‖(e y).1‖ < ε ∧ ‖(e y).2‖ < ε} :=
      e.continuousOn.mono (fun y hy => And.left hy)
    have hc : Continuous (fun q : ℂ × ℂ => ((ε : ℂ)⁻¹ * q.1, (ε : ℂ)⁻¹ * q.2)) := by fun_prop
    exact hc.comp_continuousOn h
  continuousOn_invFun := by
    refine e.symm.continuousOn.comp (by fun_prop) ?_
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_ball_zero_iff] at hz hw
    have hz' : ‖(ε : ℂ) * z‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hz
    have hw' : ‖(ε : ℂ) * w‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hw
    change ((ε : ℂ) * z, (ε : ℂ) * w) ∈ e.target
    rw [ht]; exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
  open_source := by
    have h := e.isOpen_inter_preimage (s := {q : ℂ × ℂ | ‖q.1‖ < ε ∧ ‖q.2‖ < ε})
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
    exact h
  open_target := Metric.isOpen_ball.prod Metric.isOpen_ball

/-- The crossing chart with both coordinates divided by `ε`. -/
def lsuA_scaledCrossing [ChartedSpace (ℂ × ℂ) C.analyticSpace] {p : B.crossings}
    (Q : QPCompactification.CrossingBidisk B p) (ε : ℝ) (h0 : 0 < ε)
    (h1 : ε ≤ Q.firstRadius) (h2 : ε ≤ Q.secondRadius) :
    QPCompactification.CrossingBidisk B p where
  chart := lsuA_scaleBidisk Q.chart Q.firstRadius Q.secondRadius ε Q.target_eq h0 h1 h2
  firstRadius := 1
  secondRadius := 1
  firstRadius_pos := one_pos
  secondRadius_pos := one_pos
  target_eq := rfl
  holo := by
    have h : Differentiable ℂ (fun q : ℂ × ℂ => ((ε : ℂ)⁻¹ * q.1, (ε : ℂ)⁻¹ * q.2)) := by fun_prop
    exact h.mdifferentiable.comp_mdifferentiableOn (Q.holo.mono (fun y hy => And.left hy))
  holo_inv := by
    have h : Differentiable ℂ (fun q : ℂ × ℂ => ((ε : ℂ) * q.1, (ε : ℂ) * q.2)) := by fun_prop
    refine Q.holo_inv.comp h.mdifferentiable.mdifferentiableOn ?_
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_ball_zero_iff] at hz hw
    have hz' : ‖(ε : ℂ) * z‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hz
    have hw' : ‖(ε : ℂ) * w‖ < ε := by rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hw
    change ((ε : ℂ) * z, (ε : ℂ) * w) ∈ Q.chart.target
    rw [Q.target_eq]
    exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
  center_mem := ⟨Q.center_mem, by rw [Q.center_eq]; simpa using h0, by rw [Q.center_eq]; simpa using h0⟩
  center_eq := by
    change ((ε : ℂ)⁻¹ * (Q.chart p.1).1, (ε : ℂ)⁻¹ * (Q.chart p.1).2) = 0
    rw [Q.center_eq]; simp
  axis := Q.axis
  component_eq j y := by
    have hne : (ε : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h0.ne')
    refine (Q.component_eq j ⟨y.1, y.2.1⟩).trans ?_
    change _ ↔ (if Q.axis j then (ε : ℂ)⁻¹ * (Q.chart y.1).2 else (ε : ℂ)⁻¹ * (Q.chart y.1).1) = 0
    split_ifs <;> simp [hne]
  absent j hj := (Q.absent j hj).mono_right (fun y hy => And.left hy)

theorem lsuA_axis_point {α : Type*} (f : ℂ × ℂ → α) (a : Prop) [Decidable a] {ε : ℂ}
    (hne : ε ≠ 0) (z : ℂ × ℂ) :
    f (if a then (z.1, 0) else (0, z.2)) =
      (fun w : ℂ × ℂ => f (ε * w.1, ε * w.2))
        (if a then (ε⁻¹ * z.1, 0) else (0, ε⁻¹ * z.2)) := by
  split_ifs <;> simp [mul_inv_cancel_left₀ hne]

theorem lsuA_ite_mul (a : Prop) [Decidable a] (c z w : ℂ) :
    c * (if a then z else w) = if a then c * z else c * w := by
  split_ifs <;> rfl

/-- The normal tubes with all disk coordinates divided by `ε`. -/
def lsuA_scaledTubes (N : C.NormalTubes B) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : letI := N.ambientCharts
      ∀ b : B.crossings, ε ≤ (N.crossingChart b).firstRadius ∧
        ε ≤ (N.crossingChart b).secondRadius) : C.NormalTubes B :=
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  letI := N.componentCharts
  letI := N.componentComplex
  letI := N.componentReal
  { ambientCharts := N.ambientCharts
    ambientComplex := N.ambientComplex
    ambientReal := N.ambientReal
    analytic_compatibility := N.analytic_compatibility
    componentCharts := N.componentCharts
    componentComplex := N.componentComplex
    componentReal := N.componentReal
    component_holo := N.component_holo
    tube := fun j => lsuA_scaledTube (N.tube j) ε h0 h1
    crossingChart := fun b => lsuA_scaledCrossing (N.crossingChart b) ε h0 (hr b).1 (hr b).2
    crossing_disjoint := fun p q hpq =>
      (N.crossing_disjoint p q hpq).mono (fun y hy => And.left hy) (fun y hy => And.left hy)
    crossing_tube_disjoint := fun p j hp => (N.crossing_tube_disjoint p j hp).mono
      (lsuA_closedRegion_subset (N.tube j) ε h0 h1) (fun y hy => And.left hy)
    disjoint_components_tubes := fun i j hij => (N.disjoint_components_tubes i j hij).mono
      (lsuA_region_le (N.tube i) ε h0 h1) (lsuA_region_le (N.tube j) ε h0 h1)
    tube_overlap := by
      rintro i j hij y ⟨hi, hj⟩
      obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (N.tube_overlap i j hij
        ⟨lsuA_region_le (N.tube i) ε h0 h1 hi, lsuA_region_le (N.tube j) ε h0 h1 hj⟩)
      refine Set.mem_iUnion.2 ⟨p, hp, ?_⟩
      have h3 := (N.crossing_radius p.1 ⟨i, p.2.1⟩ ε h0 h1 y hp).1
        (lsuA_region_radius (N.tube i) ε h0 h1 hi)
      have h4 := (N.crossing_radius p.1 ⟨j, p.2.2⟩ ε h0 h1 y hp).1
        (lsuA_region_radius (N.tube j) ε h0 h1 hj)
      have hne : (N.crossingChart p.1).axis ⟨i, p.2.1⟩ ≠ (N.crossingChart p.1).axis ⟨j, p.2.2⟩ :=
        fun h => hij (congrArg Subtype.val ((N.crossingChart p.1).axis.injective h))
      cases h5 : (N.crossingChart p.1).axis ⟨i, p.2.1⟩ <;>
        cases h6 : (N.crossingChart p.1).axis ⟨j, p.2.2⟩
      · exact absurd (h5.trans h6.symm) hne
      · simp only [h5, h6, Bool.false_eq_true, ite_true, ite_false] at h3 h4
        exact ⟨h3, h4⟩
      · simp only [h5, h6, Bool.false_eq_true, ite_true, ite_false] at h3 h4
        exact ⟨h4, h3⟩
      · exact absurd (h5.trans h6.symm) hne
    crossingProductBase := N.crossingProductBase
    crossing_product_mem := by
      intro p j y hy
      have hy1 := lsuA_region_le (N.tube j.1) ε h0 h1 hy
      have hm := N.crossing_product_mem p j ⟨y.1, y.2.1⟩ hy1
      refine ⟨hm, ?_⟩
      have h := (N.crossing_product p j ⟨y.1, y.2.1⟩ hy1).1
      change (((N.tube j.1).productChart (N.crossingProductBase p j)).symm y.1).2 = _ at h
      rw [h, mul_one]
      split_ifs
      · exact y.2.2.2
      · exact y.2.2.1
    crossing_product := by
      intro p j y hy
      have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have hy1 := lsuA_region_le (N.tube j.1) ε h0 h1 hy
      have h := N.crossing_product p j ⟨y.1, y.2.1⟩ hy1
      refine ⟨?_, ?_⟩
      · have h2 : (((N.tube j.1).productChart (N.crossingProductBase p j)).symm y.1).2 = _ := h.1
        change (ε : ℂ)⁻¹ * (((N.tube j.1).productChart (N.crossingProductBase p j)).symm y.1).2 =
          if (N.crossingChart p).axis j then (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y.1).2
            else (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y.1).1
        rw [h2]
        split_ifs <;> rfl
      · exact h.2.trans (lsuA_axis_point (N.crossingChart p).chart.symm _ hne _)
    crossing_radius := by
      intro p j s hs hs1 y hy
      have hsr := lsuA_radiusRegion (N.tube j.1) ε h0 h1 hs1
      have h := N.crossing_radius p j (ε * s) (mul_pos h0 hs)
        ((mul_le_of_le_one_right h0.le hs1).trans h1) y hy.1
      refine (Iff.of_eq (congrArg (fun U => y ∈ U) hsr)).trans (h.trans ?_)
      change _ ↔ ‖if (N.crossingChart p).axis j then (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y).2
            else (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y).1‖ < s
      split_ifs
      · exact (lsuA_norm_inv_mul h0 _).symm
      · exact (lsuA_norm_inv_mul h0 _).symm
    crossing_overlap := by
      intro p j x
      obtain ⟨g, hg, hg1, hg2⟩ := N.crossing_overlap p j x
      refine ⟨g, hg, fun b hd hx => ⟨(hg1 b hd hx).1, (hg1 b hd hx).2.trans ?_⟩, fun y hy => ?_⟩
      · exact (lsuA_scale_frame ((N.tube j.1).frame (N.crossingProductBase p j) ⟨b, hd⟩)
          ((N.tube j.1).frame x ⟨b, hx⟩) ε h0 1).symm
      · have h := hg2 ⟨y.1, y.2.1⟩ hy.1
        have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
        refine ⟨?_, ?_, h.2.2.trans (lsuA_axis_point (N.crossingChart p).chart.symm _ hne _)⟩
        · have h2 : (((N.tube j.1).productChart x).symm y.1).2 = _ := h.1
          change (ε : ℂ)⁻¹ * (((N.tube j.1).productChart x).symm y.1).2 = _ *
            if (N.crossingChart p).axis j then (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y.1).2
              else (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y.1).1
          rw [h2, ← lsuA_ite_mul, mul_left_comm]
          rfl
        · have h2 : ‖(((N.tube j.1).productChart x).symm y.1).2‖ = _ := h.2.1
          change ‖(ε : ℂ)⁻¹ * (((N.tube j.1).productChart x).symm y.1).2‖ =
            ‖if (N.crossingChart p).axis j then (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y.1).2
              else (ε : ℂ)⁻¹ * ((N.crossingChart p).chart y.1).1‖
          rw [← lsuA_ite_mul, norm_mul, norm_mul, h2] }

theorem lsuA_levi_congr {F X : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] {f g : X → ℝ} {x : X} (h : f =ᶠ[nhds x] g) (v w : F) :
    poincareLeviTwoFormValue f x v w = poincareLeviTwoFormValue g x v w := by
  unfold poincareLeviTwoFormValue
  rw [manifoldLeviForm_congr_of_eventuallyEq h]

theorem lsuA_normSq_pos {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace A] [ChartedSpace F A] {D : Set A} (H : PoincareSectionNorm (F := F) D)
    {x : A} (hx : x ∉ D) : 0 < H.normSq x := by
  obtain ⟨i, hi⟩ := H.line.covers x
  rw [H.normSq_eq i x hi]
  refine mul_pos (Complex.normSq_pos.2 fun h => hx ?_) (H.weight_pos i x hi)
  exact ((H.reduced i).2.2.1 x hi).1 h

/-- The section norm of the defining section divided by `ε`, on a refined family of frames. -/
def lsuA_scaledNorm {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace A] [ChartedSpace F A] {D : Set A} (H : PoincareSectionNorm (F := F) D)
    {J : Type} (φ : J → H.line.Index) (dom : J → Set A) (hopen : ∀ k, IsOpen (dom k))
    (hsub : ∀ k, dom k ⊆ H.line.domain (φ k)) (hcov : ∀ x, ∃ k, x ∈ dom k) (ε : ℝ)
    (h0 : 0 < ε) : PoincareSectionNorm (F := F) D where
  line :=
    { Fiber := H.line.Fiber
      frameLinear := H.line.frameLinear
      frameModule := H.line.frameModule
      Index := J
      domain := dom
      isOpen_domain := hopen
      covers := hcov
      frame := fun k x hx => H.line.frame (φ k) x (hsub k hx)
      transition := fun k l => H.line.transition (φ k) (φ l)
      holomorphic_transition := fun k l => (H.line.holomorphic_transition (φ k) (φ l)).mono
        (Set.inter_subset_inter (hsub k) (hsub l))
      transition_ne_zero := fun k l x hx =>
        H.line.transition_ne_zero _ _ x ⟨hsub k hx.1, hsub l hx.2⟩
      transition_frame := fun k l x hk hl z =>
        H.line.transition_frame (φ k) (φ l) x (hsub k hk) (hsub l hl) z }
  definingSection x := letI := H.line.frameLinear x; letI := H.line.frameModule x
    (ε : ℂ)⁻¹ • H.definingSection x
  equation k := (ε : ℂ)⁻¹ • H.equation (φ k)
  reduced k := by
    have hne : (ε : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h0.ne')
    obtain ⟨ho, hd, hz, hn⟩ := H.reduced (φ k)
    refine ⟨hopen k, (hd.mono (hsub k)).const_smul _, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hz x (hsub k hx), Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hne]
    · have hdx := (hd x (hsub k hx.1)).mdifferentiableAt (ho.mem_nhds (hsub k hx.1))
      rw [const_smul_mfderiv hdx]
      exact smul_ne_zero hne (hn x ⟨hsub k hx.1, hx.2⟩)
  section_eq k x hx := by
    let := H.line.frameLinear x
    let := H.line.frameModule x
    change (ε : ℂ)⁻¹ • H.definingSection x = H.line.frame (φ k) x (hsub k hx)
      ((ε : ℂ)⁻¹ • H.equation (φ k) x)
    rw [map_smul, H.section_eq (φ k) x (hsub k hx)]
  weight k := H.weight (φ k)
  weight_smooth k := (H.weight_smooth (φ k)).mono (hsub k)
  weight_pos k x hx := H.weight_pos (φ k) x (hsub k hx)
  weight_transition k l x hx := H.weight_transition (φ k) (φ l) x ⟨hsub k hx.1, hsub l hx.2⟩
  normSq x := H.normSq x / ε ^ 2
  normSq_eq k x hx := by
    rw [H.normSq_eq (φ k) x (hsub k hx), Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_inv, Complex.normSq_ofReal]
    field_simp

theorem lsuA_height {A F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace A] [ChartedSpace F A] {D : Set A} (H : PoincareSectionNorm (F := F) D)
    (c₀ ε : ℝ) (h0 : 0 < ε) {x : A} (hx : x ∉ D) :
    poincareLogHeight (c₀ - Real.log (ε ^ 2)) (fun x => H.normSq x / ε ^ 2) x =
      poincareLogHeight c₀ H.normSq x := by
  unfold poincareLogHeight
  rw [Real.log_div (lsuA_normSq_pos H hx).ne' (by positivity)]
  ring

/-- The input for the rescaled tubes, with the same height functions. -/
def lsuA_scaledInput (P : C.PoincareKahlerInput N) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : letI := N.ambientCharts
      ∀ b : B.crossings, ε ≤ (N.crossingChart b).firstRadius ∧
        ε ≤ (N.crossingChart b).secondRadius) :
    C.PoincareKahlerInput (lsuA_scaledTubes N ε h0 h1 hr) :=
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  { background := P.background
    background_kahler := P.background_kahler
    sectionNorm := fun j => lsuA_scaledNorm (P.sectionNorm j)
      (J := (P.sectionNorm j).line.Index ⊕ {b : B.crossings // b.1 ∈ B.component j})
      (Sum.elim id (fun b => (P.crossing_unit b.1 ⟨j, b.2⟩).choose))
      (Sum.elim (P.sectionNorm j).line.domain
        (fun b => ((lsuA_scaledTubes N ε h0 h1 hr).crossingChart b.1).chart.source))
      (by
        rintro (i | b)
        · exact (P.sectionNorm j).line.isOpen_domain i
        · exact ((lsuA_scaledTubes N ε h0 h1 hr).crossingChart b.1).chart.open_source)
      (by
        rintro (i | b)
        · exact subset_rfl
        · intro y hy
          have h := (P.crossing_unit b.1 ⟨j, b.2⟩).choose_spec.1
          change y ∈ (P.sectionNorm j).line.domain (P.crossing_unit b.1 ⟨j, b.2⟩).choose
          rw [h]
          exact hy.1)
      (fun x => by
        obtain ⟨i, hi⟩ := (P.sectionNorm j).line.covers x
        exact ⟨Sum.inl i, hi⟩) ε h0
    crossing_unit := by
      intro p j
      refine ⟨Sum.inr ⟨p, j.2⟩, rfl, fun y hy => ?_⟩
      have h := (P.crossing_unit p j).choose_spec.2 y hy.1
      refine ⟨h.1, ?_⟩
      have h2 := congrArg (fun z => (ε : ℂ)⁻¹ * z) h.2
      refine Eq.trans h2 ?_
      exact lsuA_ite_mul _ _ _ _
    c₀ := P.c₀ - Real.log (ε ^ 2)
    height_ge_one := by
      intro j x hx
      exact (P.height_ge_one j x hx).trans_eq (lsuA_height (P.sectionNorm j) P.c₀ ε h0 hx).symm }

theorem lsuA_inclusion_notMem (x : M) (j : Fin B.numComponents) :
    C.inclusion x ∉ B.component j := by
  intro h
  have h2 : C.inclusion x ∈ C.boundary := by rw [B.boundary_eq]; exact Set.mem_iUnion.2 ⟨j, h⟩
  exact h2 ⟨x, rfl⟩

theorem lsuA_smooth_notMem {j l : Fin B.numComponents} (hl : l ≠ j) {x : B.component j}
    (hx : x ∈ B.smoothComponent j) : x.1 ∉ B.component l :=
  fun h => hx (Set.mem_iUnion.2 ⟨⟨l, hl⟩, h⟩)

theorem lsuA_T (P : C.PoincareKahlerInput N) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : letI := N.ambientCharts
      ∀ b : B.crossings, ε ≤ (N.crossingChart b).firstRadius ∧
        ε ≤ (N.crossingChart b).secondRadius) (j : Fin B.numComponents) :
    (lsuA_scaledInput P ε h0 h1 hr).T j = P.T j := by
  let := N.ambientCharts
  funext x
  exact lsuA_height (P.sectionNorm j) P.c₀ ε h0 (lsuA_inclusion_notMem x j)

theorem lsuA_openFormValue (P : C.PoincareKahlerInput N) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : letI := N.ambientCharts
      ∀ b : B.crossings, ε ≤ (N.crossingChart b).firstRadius ∧
        ε ≤ (N.crossingChart b).secondRadius) (m : ℝ) (x : M) (v w : E) :
    (lsuA_scaledInput P ε h0 h1 hr).openFormValue m x v w = P.openFormValue m x v w := by
  unfold QPCompactification.PoincareKahlerInput.openFormValue
  simp only [lsuA_T]
  rfl

/-- The Poincaré data for the rescaled tubes, with the same forms and metrics. -/
def lsuA_scaledKahler (K : C.PoincareKahler P) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : letI := N.ambientCharts
      ∀ b : B.crossings, ε ≤ (N.crossingChart b).firstRadius ∧
        ε ≤ (N.crossingChart b).secondRadius) :
    C.PoincareKahler (lsuA_scaledInput P ε h0 h1 hr) :=
  letI := N.ambientCharts
  letI := N.ambientComplex
  letI := N.ambientReal
  { openData :=
      { multiple := K.openData.multiple
        multiple_pos := K.openData.multiple_pos
        pair := K.openData.pair
        height_ge_one := fun j x => by rw [lsuA_T]; exact K.openData.height_ge_one j x
        formula := fun x v w => (K.openData.formula x v w).trans
          (lsuA_openFormValue P ε h0 h1 hr K.openData.multiple x v w).symm }
    curvature := K.curvature
    curvature_eq := fun j x hx v w => (K.curvature_eq j x hx v w).trans (lsuA_levi_congr (by
      filter_upwards [(B.component_closed j).isOpen_compl.mem_nhds hx] with y hy
      exact (lsuA_height (P.sectionNorm j) P.c₀ ε h0 hy).symm) v w)
    curvature_local_frame := by
      rintro j (i | b) x hx v w
      · exact K.curvature_local_frame j i x hx v w
      · refine K.curvature_local_frame j (P.crossing_unit b.1 ⟨j, b.2⟩).choose x ?_ v w
        have h := (P.crossing_unit b.1 ⟨j, b.2⟩).choose_spec.1
        rw [h]
        exact hx.1
    correction_split := fun j x v w => by
      have h := K.correction_split j x v w
      rw [lsuA_T]
      exact h
    curvePair := K.curvePair
    curve_formula := fun j x v w => (K.curve_formula j x v w).trans (by
      let := N.componentCharts j
      refine congrArg (fun a => _ - a) (Finset.sum_congr rfl fun l hl => ?_)
      refine congrArg (fun f => poincareLeviTwoFormValue f x v w) (funext fun y => ?_)
      exact congrArg Real.log (lsuA_height (P.sectionNorm l) P.c₀ ε h0
        (lsuA_smooth_notMem (Finset.ne_of_mem_erase hl) y.2)).symm) }

/-- A point different from the crossing is away from small bidisks at the crossing. -/
theorem lsuA_away_crossing [ChartedSpace (ℂ × ℂ) C.analyticSpace] {b : B.crossings}
    (Q : QPCompactification.CrossingBidisk B b) (y₀ : C.analyticSpace) (hy : y₀ ≠ b.1) :
    ∃ δ > 0, δ ≤ Q.firstRadius ∧ δ ≤ Q.secondRadius ∧ ∀ᶠ y in nhds y₀,
      ¬ (y ∈ Q.chart.source ∧ ‖(Q.chart y).1‖ < δ ∧ ‖(Q.chart y).2‖ < δ) := by
  classical
  let r : ℝ := if y₀ ∈ Q.chart.source then ‖Q.chart y₀‖ else 1
  have hr : 0 < r := by
    by_cases h : y₀ ∈ Q.chart.source
    · simp only [r, ite_eq_left h]
      rw [norm_pos_iff]
      intro h0
      exact hy (Q.chart.injOn h Q.center_mem (h0.trans Q.center_eq.symm))
    · simp only [r, ite_eq_right h]; exact one_pos
  let δ : ℝ := min (min (Q.firstRadius / 2) (Q.secondRadius / 2)) (r / 2)
  have hR1 := Q.firstRadius_pos
  have hR2 := Q.secondRadius_pos
  have hδ : 0 < δ := lt_min (lt_min (half_pos hR1) (half_pos hR2)) (half_pos hr)
  have hδ1 : δ ≤ Q.firstRadius / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ Q.secondRadius / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ r / 2 := min_le_right _ _
  let W : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : ℂ) δ
  have hW : W ⊆ Q.chart.target := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_closedBall_zero_iff] at hz hw
    rw [Q.target_eq]
    exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
  have hK : IsCompact (Q.chart.symm '' W) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (Q.chart.symm.continuousOn.mono hW)
  have hn : y₀ ∉ Q.chart.symm '' W := by
    rintro ⟨w, hw, rfl⟩
    have hs := Q.chart.map_target (hW hw)
    have hrw : r = ‖w‖ := by
      simp only [r, ite_eq_left hs]
      rw [Q.chart.right_inv (hW hw)]
    have h1 : ‖w‖ ≤ δ := by
      rw [Prod.norm_def]
      exact max_le (mem_closedBall_zero_iff.1 hw.1) (mem_closedBall_zero_iff.1 hw.2)
    linarith
  refine ⟨δ, hδ, by linarith, by linarith, ?_⟩
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy1 hy2
  exact hy1 ⟨Q.chart y, ⟨mem_closedBall_zero_iff.2 hy2.2.1.le, mem_closedBall_zero_iff.2 hy2.2.2.le⟩,
    Q.chart.left_inv hy2.1⟩

theorem lsuA_smooth_ne_crossing {j : Fin B.numComponents} {p : B.component j}
    (hp : p ∈ B.smoothComponent j) (b : B.crossings) : p.1 ≠ b.1 := by
  intro h
  obtain ⟨i, k, hik, hi, hk⟩ := b.2
  rw [← h] at hi hk
  by_cases hij : i = j
  · exact lsuA_smooth_notMem (fun hkj => hik (hij.trans hkj.symm)) hp hk
  · exact lsuA_smooth_notMem hij hp hi

/-- In complex dimension one the metric of a Kähler pair is Hermitian. -/
theorem lsuA_pair_hermitian {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ∞ X] (Q : PoincareKahlerPair ℂ X) (x : X) (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hg : ∀ v w : ℂ, g v w = Q.metric.inner x v w) (e v w : ℂ) :
    g (v * e) (w * e) = g e e * (star v * w).re := by
  have h0 : ∀ v : ℂ, g v (Complex.I * v) = 0 := by
    intro v
    have h1 := (hg v (-(Complex.I * v))).trans (Q.metric_eq x v (-(Complex.I * v)))
    have h2 : Complex.I • (-(Complex.I * v)) = v := by
      rw [smul_eq_mul, mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
    rw [h2] at h1
    have h3 : poincareTwoFormValue Q.form x v v = 0 :=
      (Q.form.val x).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
    rw [h3, map_neg] at h1
    linarith
  have h1 := h0 e
  have h2 : g (Complex.I * e) e = 0 := by
    have h := h0 (Complex.I * e)
    have hI : Complex.I * (Complex.I * e) = -e := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [hI, map_neg] at h
    linarith
  have h3 : g (Complex.I * e) (Complex.I * e) = g e e := by
    have h := h0 (e + Complex.I * e)
    have hI : Complex.I * (e + Complex.I * e) = Complex.I * e + -e := by
      rw [mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]; ring
    rw [hI, map_add, map_add, map_neg, add_apply,
      add_apply, h1, h2] at h
    linarith
  have hd : ∀ a : ℂ, a * e = a.re • e + a.im • (Complex.I * e) := by
    intro a
    conv_lhs => rw [← Complex.re_add_im a]
    simp only [Complex.real_smul]
    ring
  rw [hd v, hd w]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, h1, h2, h3]
  have hs : (star v * w).re = v.re * w.re + v.im * w.im := by
    simp [Complex.mul_re]
  rw [hs]
  ring

theorem lsuA_metric_eq (K : C.PoincareKahler P) (j : Fin B.numComponents) (p : B.component j) :
    letI := N.componentCharts j
    letI := N.componentComplex j
    let c := chartAt ℂ p
    ∀ u ∈ c.target, ∀ x : B.smoothComponent j, x.1 = c.symm u →
      0 < lsuBaseArea K j c u ∧ ∀ v w : ℂ,
        let d (v : ℂ) : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => c.symm z) u v
        (K.curvePair j).metric.inner x (d v) (d w) = lsuBaseArea K j c u * (star v * w).re := by
  let := N.componentCharts j
  let := N.componentComplex j
  let := N.componentReal j
  intro c u hu x hx
  obtain ⟨x, hxs⟩ := x
  change x = c.symm u at hx
  subst hx
  let g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (K.curvePair j).metric.inner ⟨c.symm u, hxs⟩
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm u
  have harea : lsuBaseArea K j c u = g (L 1) (L 1) := by
    unfold lsuBaseArea
    exact dite_eq_left hxs
  have hholo : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm u :=
    (mdifferentiableOn_atlas_symm (I := 𝓘(ℂ, ℂ)) (chart_mem_atlas ℂ p)).mdifferentiableAt
      (c.open_target.mem_nhds hu)
  have hLI : ∀ v : ℂ, L (Complex.I * v) = Complex.I * L v := fun v =>
    smoothDensity_mfderiv_complex hholo v
  have hL : ∀ v : ℂ, L v = v * L 1 := by
    intro v
    have h1 : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by
      simp only [Complex.real_smul, mul_one]
      exact (Complex.re_add_im v).symm
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, hLI]
    conv_rhs => rw [← Complex.re_add_im v]
    simp only [Complex.real_smul]
    ring
  have hne : L 1 ≠ 0 := by
    intro h
    have hmd := mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p)
    let Lc : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm u)
    have h3 : Lc (L 1) = 1 :=
      congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) (hmd.comp_symm_deriv hu)
    rw [h, map_zero] at h3
    exact zero_ne_one h3
  refine ⟨?_, fun v w => ?_⟩
  · rw [harea]
    exact (K.curvePair j).metric.pos ⟨c.symm u, hxs⟩ (L 1) hne
  · rw [harea]
    change g (L v) (L w) = _
    rw [hL v, hL w]
    exact lsuA_pair_hermitian (K.curvePair j) ⟨c.symm u, hxs⟩ g (fun _ _ => rfl) (L 1) v w

/-- A: around a smooth point, shrunken tubes and a full smooth-point patch for them. -/
theorem lsu_shrunk_patch (hfin : B.crossings.Finite) (K : C.PoincareKahler P) (j : Fin B.numComponents)
    (p : B.component j) (hp : p ∈ B.smoothComponent j) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    let c := chartAt ℂ p
    ∃ (N' : C.NormalTubes B) (P' : C.PoincareKahlerInput N') (K' : C.PoincareKahler P')
      (s ε : ℝ) (i : (P.sectionNorm j).line.Index)
      (D : PoincareTubeCoordinates K' j (Metric.ball (c p) s)),
      0 < s ∧ 0 < ε ∧ ε ≤ 1 ∧ Metric.closedBall (c p) s ⊆ c.target ∧
      (∀ z ∈ Metric.closedBall (c p) s, c.symm z ∈ B.smoothComponent j ∧
        c.symm z ∈ (N.tube j).base p ∧
        ((c.symm z).1 : C.analyticSpace) ∈ (P.sectionNorm j).line.domain i) ∧
      K'.openData.pair = K.openData.pair ∧
      (∀ u ∈ Metric.closedBall (c p) s, ∀ z : ℂ, ‖z‖ < 1 →
        D.point (u, z) = (N.tube j).productChart p (c.symm u, (ε : ℂ) * z)) ∧
      (∀ u ∈ Metric.closedBall (c p) s, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
        D.point (u, z) ∈ Set.range C.inclusion) ∧
      (∀ u ∈ Metric.ball (c p) s, D.lambda u = lsuBaseArea K j c u) ∧
      (∀ u ∈ Metric.ball (c p) s, D.kappa u = lsuBaseKappa P j i c u) := by
  classical
  let := N.ambientCharts
  let := N.ambientComplex
  let := N.ambientReal
  let := N.componentCharts j
  let := N.componentComplex j
  let := N.componentReal j
  intro c
  have := hfin.to_subtype
  obtain ⟨i, hi⟩ := (P.sectionNorm j).line.covers p.1
  choose δ hδ hδ1 hδ2 hδ3 using fun b : B.crossings =>
    lsuA_away_crossing (N.crossingChart b) p.1 (lsuA_smooth_ne_crossing hp b)
  have hpt : p ∈ c.source := mem_chart_source ℂ p
  have hct : c p ∈ c.target := mem_chart_target ℂ p
  have hcp : c.symm (c p) = p := c.left_inv hpt
  let f : ℂ × ℂ → C.analyticSpace := fun q => (N.tube j).productChart p (c.symm q.1, q.2)
  have hf0 : f (c p, 0) = p.1 := by
    change (N.tube j).productChart p (c.symm (c p), 0) = p.1
    rw [hcp]
    exact (N.tube j).zero_section p p ((N.tube j).base_mem p)
  have hsymm : ContinuousAt c.symm (c p) := c.continuousAt_symm hct
  have hf : ContinuousAt f (c p, 0) := by
    have h1 : ContinuousAt (fun q : ℂ × ℂ => (c.symm q.1, q.2)) (c p, 0) :=
      (ContinuousAt.comp (x := ((c p, 0) : ℂ × ℂ)) (g := c.symm) (f := Prod.fst) hsymm
        continuousAt_fst).prodMk continuousAt_snd
    have h2 : ContinuousAt ((N.tube j).productChart p) (c.symm (c p), (0 : ℂ)) := by
      refine ((N.tube j).productChart p).continuousAt ?_
      rw [(N.tube j).source_eq, hcp]
      exact ⟨(N.tube j).base_mem p, by simp⟩
    exact ContinuousAt.comp (f := fun q : ℂ × ℂ => (c.symm q.1, q.2)) h2 h1
  let V : Set C.analyticSpace := (P.sectionNorm j).line.domain i ∩
    (⋃ l : {l : Fin B.numComponents // l ≠ j}, B.component l.1)ᶜ
  have hVo : IsOpen V := ((P.sectionNorm j).line.isOpen_domain i).inter
    (isClosed_iUnion_of_finite fun (l : {l : Fin B.numComponents // l ≠ j}) =>
      B.component_closed l.1).isOpen_compl
  have hpV : p.1 ∈ V := ⟨hi, fun h => by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 h
    exact lsuA_smooth_notMem l.2 hp hl⟩
  obtain ⟨r, hr, hrV⟩ := lsuA_eventually_box f (c p) hf
    (hVo.mem_nhds (by rw [hf0]; exact hpV))
  obtain ⟨ε, h0, h1, hεr, hεδ⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ r ∧ ∀ b, ε ≤ δ b := by
    obtain ⟨e, he, heb⟩ : ∃ e > 0, ∀ b, e ≤ δ b := by
      rcases isEmpty_or_nonempty B.crossings with h | h
      · exact ⟨1, one_pos, fun b => (h.false b).elim⟩
      · obtain ⟨b₀, hb₀⟩ := Finite.exists_min δ
        exact ⟨δ b₀, hδ b₀, hb₀⟩
    exact ⟨min e (min 1 r), lt_min he (lt_min one_pos hr),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun b => (min_le_left _ _).trans (heb b)⟩
  have hrad : ∀ b : B.crossings, ε ≤ (N.crossingChart b).firstRadius ∧
      ε ≤ (N.crossingChart b).secondRadius :=
    fun b => ⟨(hεδ b).trans (hδ1 b), (hεδ b).trans (hδ2 b)⟩
  have hev : ∀ᶠ u in nhds (c p), u ∈ c.target ∧ c.symm u ∈ B.smoothComponent j ∧
      c.symm u ∈ (N.tube j).base p ∧
      ((c.symm u).1 : C.analyticSpace) ∈ (P.sectionNorm j).line.domain i ∧
      ∀ b : B.crossings, ¬ ((c.symm u).1 ∈ (N.crossingChart b).chart.source ∧
        ‖((N.crossingChart b).chart (c.symm u).1).1‖ < δ b ∧
        ‖((N.crossingChart b).chart (c.symm u).1).2‖ < δ b) := by
    have hs : Filter.Tendsto c.symm (nhds (c p)) (nhds p) := by
      have h := hsymm.tendsto
      rwa [hcp] at h
    have hs' : Filter.Tendsto (fun u => ((c.symm u).1 : C.analyticSpace)) (nhds (c p))
        (nhds p.1) := (continuous_subtype_val.tendsto p).comp hs
    filter_upwards [c.open_target.mem_nhds hct,
      hs.eventually ((B.smoothComponent j).isOpen.mem_nhds hp),
      hs.eventually (((N.tube j).base p).isOpen.mem_nhds ((N.tube j).base_mem p)),
      hs'.eventually (((P.sectionNorm j).line.isOpen_domain i).mem_nhds hi),
      hs'.eventually (Filter.eventually_all.2 hδ3)] with u a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨s₀, hs₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  obtain ⟨s, hs, hsr0, hss0⟩ : ∃ s > 0, s ≤ r ∧ s ≤ s₀ :=
    ⟨min r s₀, lt_min hr hs₀, min_le_left _ _, min_le_right _ _⟩
  have hsr : Metric.closedBall (c p) s ⊆ Metric.closedBall (c p) r :=
    Metric.closedBall_subset_closedBall hsr0
  have hball' := fun u (hu : u ∈ Metric.closedBall (c p) s) =>
    hball (Metric.closedBall_subset_closedBall hss0 hu)
  have hcl : closure (Metric.ball (c p) s) ⊆ Metric.closedBall (c p) s :=
    Metric.closure_ball_subset_closedBall
  have hc1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source :=
    mdifferentiableOn_atlas (I := 𝓘(ℂ, ℂ)) (chart_mem_atlas ℂ p)
  have hc2 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target :=
    mdifferentiableOn_atlas_symm (I := 𝓘(ℂ, ℂ)) (chart_mem_atlas ℂ p)
  let D : PoincareTubeCoordinates (lsuA_scaledKahler K ε h0 h1 hrad) j (Metric.ball (c p) s) :=
    { isOpen_base := Metric.isOpen_ball
      compact_base := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl
      center := p
      chart := c
      holo := hc1
      holo_inv := hc2
      base_target := fun u hu => (hball' u (hcl hu)).1
      base_tube := by
        rintro _ ⟨u, hu, rfl⟩
        exact (hball' u (hcl hu)).2.2.1
      base_smooth := fun u hu => (hball' u (Metric.ball_subset_closedBall hu)).2.1
      closure_base_smooth := by
        rintro _ ⟨u, hu, rfl⟩
        exact (hball' u (hcl hu)).2.1
      frameIndex := Sum.inl i
      patchRadius := 1 / 2
      patchRadius_pos := by norm_num
      patchRadius_lt_one := by norm_num
      frame_covers := by
        rintro _ ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
        rw [mem_closedBall_zero_iff] at hz
        exact (hrV u (hsr (hcl hu)) ((ε : ℂ) * z)
          (by rw [lsuA_norm_mul h0]; nlinarith [norm_nonneg z])).1
      lambda := lsuBaseArea K j c
      metric_eq := fun u hu x hx =>
        lsuA_metric_eq K j p u (hball' u (Metric.ball_subset_closedBall hu)).1 x hx }
  refine ⟨_, _, lsuA_scaledKahler K ε h0 h1 hrad, s, ε, i, D, hs, h0, h1,
    fun u hu => (hball' u hu).1,
    fun u hu => ⟨(hball' u hu).2.1, (hball' u hu).2.2.1, (hball' u hu).2.2.2.1⟩, rfl,
    fun u hu z hz => rfl, fun u hu z hz0 hz => ?_, fun u hu => rfl, fun u hu => ?_⟩
  · have hz' : ‖(ε : ℂ) * z‖ < ε := by
      rw [lsuA_norm_mul h0]; exact mul_lt_of_lt_one_right h0 hz
    have hj := lsuA_product_notMem (N.tube j) p (c.symm u) (hball' u hu).2.2.1 ((ε : ℂ) * z)
      (hz'.trans_le h1) (mul_ne_zero (by exact_mod_cast h0.ne') hz0)
    have hV := (hrV u (hsr hu) ((ε : ℂ) * z) (hz'.le.trans hεr)).2
    by_contra hcon
    have hbd : D.point (u, z) ∈ C.boundary := hcon
    rw [B.boundary_eq] at hbd
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hbd
    by_cases hlj : l = j
    · rw [hlj] at hl
      exact hj hl
    · exact hV (Set.mem_iUnion.2 ⟨⟨l, hlj⟩, hl⟩)
  · have hcongr : D.logBaseB =ᶠ[nhds u]
        fun w : ℂ => Real.log (((P.sectionNorm j).weight i (c.symm w).1)⁻¹) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
      have h : D.point (w, 0) = (c.symm w).1 :=
        (lsuA_scaledTube (N.tube j) ε h0 h1).zero_section p (c.symm w)
          (hball' w (Metric.ball_subset_closedBall hw)).2.2.1
      change Real.log (((P.sectionNorm j).weight i (D.point (w, 0)))⁻¹) = _
      rw [h]
    change (leviForm D.logBaseB u 1 1).re = _
    rw [leviForm_congr_of_eventuallyEq hcongr]
    rfl

end PartA

section PartB1
open scoped InnerProductSpace in
/-- Rank-one change of the metric: the trace of a bilinear form. -/
theorem lsuB1_trace {T₁ T₂ : Type*} [NormedAddCommGroup T₁] [InnerProductSpace ℝ T₁]
    [FiniteDimensional ℝ T₁] [NormedAddCommGroup T₂] [InnerProductSpace ℝ T₂]
    [FiniteDimensional ℝ T₂] (φ : T₁ ≃ₗ[ℝ] T₂) (V : T₁)
    (hφ : ∀ u w, ⟪φ u, φ w⟫_ℝ = ⟪u, w⟫_ℝ + ⟪V, u⟫_ℝ * ⟪V, w⟫_ℝ)
    (B : LinearMap.BilinForm ℝ T₁) (B' : LinearMap.BilinForm ℝ T₂)
    (hB : ∀ u w, B' (φ u) (φ w) = B u w) :
    B V V = (1 + ⟪V, V⟫_ℝ) * (bilinFormTrace B - bilinFormTrace B') := by
  classical
  let b := stdOrthonormalBasis ℝ T₁
  let β : Fin (Module.finrank ℝ T₁) → ℝ := fun i => ⟪V, b i⟫_ℝ
  have hV : V = ∑ i, β i • b i := by
    conv_lhs => rw [← b.sum_repr V]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply, real_inner_comm]
  have hVV : ⟪V, V⟫_ℝ = ∑ i, β i * β i := by
    conv_lhs => rw [hV]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← hV]
  have hpos : (0 : ℝ) < 1 + ⟪V, V⟫_ℝ := by
    have := real_inner_self_nonneg (x := V); linarith
  set c : ℝ := 1 + ⟪V, V⟫_ℝ with hc
  have hg : Matrix.gram ℝ (b.toBasis.map φ) =
      (1 : Matrix _ _ ℝ) + Matrix.vecMulVec β β := by
    ext i j
    rw [Matrix.gram_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
    simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, hφ]
    rw [b.inner_eq_ite, Matrix.one_apply]
  have hinv : (Matrix.gram ℝ (b.toBasis.map φ))⁻¹ =
      (1 : Matrix _ _ ℝ) - c⁻¹ • Matrix.vecMulVec β β := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hg]
    have h2 : Matrix.vecMulVec β β * Matrix.vecMulVec β β =
        (c - 1) • Matrix.vecMulVec β β := by
      ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply]
      simp only [Matrix.vecMulVec_apply, smul_eq_mul]
      rw [hc, add_sub_cancel_left, hVV, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [mul_sub, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.mul_smul, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hB' : bilinFormTrace B' = bilinFormTrace B - c⁻¹ * B V V := by
    rw [bilinFormTrace_eq_sum_inv_gram B' (b.toBasis.map φ), hinv, bilinFormTrace_eq_sum B b]
    have h3 : B V V = ∑ i, ∑ j, β i * β j * B (b i) (b j) := by
      conv_lhs => rw [hV]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, hB, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hB']
  field_simp
  ring

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The metric `g + V♭ ⊗ V♭` for a continuous vector field `V`. -/
theorem lsuB1_exists_metric (V : (x : X) → TangentSpace 𝓘(ℝ, E) x)
    (hV : Continuous (fun x : X =>
      (⟨x, V x⟩ : TotalSpace E (fun x : X => TangentSpace 𝓘(ℝ, E) x)))) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) 0 E (fun x : X => TangentSpace 𝓘(ℝ, E) x),
      ∀ x (u w : TangentSpace 𝓘(ℝ, E) x),
        g.inner x u w = inner ℝ u w + inner ℝ (V x) u * inner ℝ (V x) w := by
  obtain ⟨G, hGc, hG⟩ := IsContinuousRiemannianBundle.exists_continuous (F := E)
    (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)
  let h : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
    fun x => G x + (G x (V x)).smulRight (G x (V x))
  have key : ∀ x (u w : TangentSpace 𝓘(ℝ, E) x),
      h x u w = inner ℝ u w + inner ℝ (V x) u * inner ℝ (V x) w := by
    intro x u w
    rw [hG, hG, hG]
    rfl
  refine ⟨⟨h, ?_, ?_, ?_, ?_⟩, key⟩
  · intro x v w
    rw [key, key, real_inner_comm, mul_comm]
  · intro x v hv
    rw [key]
    have h1 : 0 < inner ℝ v v := real_inner_self_pos.2 hv
    have h2 : 0 ≤ inner ℝ (V x) v * inner ℝ (V x) v := mul_self_nonneg _
    linarith
  · intro x
    refine ((RiemannianBundle.g (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)).isVonNBounded x).subset
      fun v hv => ?_
    have h1 : h x v v < 1 := hv
    rw [key] at h1
    have h2 : 0 ≤ inner ℝ (V x) v * inner ℝ (V x) v := mul_self_nonneg _
    have h3 : inner ℝ v v < 1 := by linarith
    exact h3
  · rw [contMDiff_zero_iff, continuous_iff_continuousAt]
    intro x₀
    rw [continuousAt_hom_bundle]
    refine ⟨continuousAt_id, ?_⟩
    let e := trivializationAt E (fun x : X => TangentSpace 𝓘(ℝ, E) x) x₀
    have hs : e.baseSet ∈ nhds x₀ := e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
    refine ContinuousOn.continuousAt ?_ hs
    rw [continuousOn_clm_apply]
    intro v
    rw [continuousOn_clm_apply]
    intro w
    have hsec : ∀ v : E, ContinuousOn (fun x : X =>
        (⟨x, e.symm x v⟩ : TotalSpace E (fun x : X => TangentSpace 𝓘(ℝ, E) x))) e.baseSet := by
      intro v
      exact e.continuousOn_symm.comp (f := fun x : X => (x, v)) (by fun_prop)
        fun x hx => ⟨hx, trivial⟩
    have h1 : ContinuousOn (fun x : X => inner ℝ (e.symm x v) (e.symm x w) +
        inner ℝ (V x) (e.symm x v) * inner ℝ (V x) (e.symm x w)) e.baseSet :=
      ((hsec v).inner_bundle (hsec w)).add
        ((hV.continuousOn.inner_bundle (hsec v)).mul (hV.continuousOn.inner_bundle (hsec w)))
    refine h1.congr fun x hx => ?_
    refine Eq.trans ?_ (key x (e.symm x v) (e.symm x w))
    have h2 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun x : X => TangentSpace 𝓘(ℝ, E) x) (E₂ := fun x : X => TangentSpace 𝓘(ℝ, E) x)
      (E₃ := Trivial X ℝ) (x₀ := x₀) (x := x) (ϕ := h x) (v := v) (w := w) hx hx
      (Set.mem_univ _)
    refine h2.trans ?_
    simp [e]

/-- Passing to another continuous metric preserves null sets. -/
theorem lsuB1_qmp [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) 0 E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x)) :
    QuasiMeasurePreserving (WithMetric.toWithMetric g) (riemannianVolume 𝓘(ℝ, E) X)
      (riemannianVolume 𝓘(ℝ, E) (WithMetric g)) := by
  refine ⟨WithMetric.continuous_toWithMetric.measurable.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  rw [Measure.map_apply WithMetric.continuous_toWithMetric.measurable hA]
  borelize E
  rw [← isNullSet_iff_riemannianVolume_eq_zero, isNullSet_iff] at hA0 ⊢
  intro α μ hμ
  refine measure_mono_null ?_ (hA0 (WithMetric.toWithMetric g α) μ)
  rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
  exact ⟨WithMetric.toWithMetric g x, ⟨hx, hxs⟩, rfl⟩
end Metric

section Meas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {U : Set X}
    {f : X → Z}

/-- The energy density is almost everywhere measurable. -/
theorem lsuB1_trace_aemeasurable (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) U f) :
    AEMeasurable (ksEnergyDensity 𝓘(ℝ, E) hf) ((riemannianVolume 𝓘(ℝ, E) X).restrict U) := by
  have h := (ksSphereApproxEnergy_weakLimit 𝓘(ℝ, E) hf).1
  have hc0 := (uvShell_ballVolume_pos (Module.finrank ℝ E)).ne'
  have hct := uvShell_ballVolume_ne_top (Module.finrank ℝ E)
  have h1 : AEMeasurable (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf x))
      ((riemannianVolume 𝓘(ℝ, E) X).restrict U) := by
    refine (h.const_mul (ksEuclideanUnitBallVolume (Module.finrank ℝ E))⁻¹).congr
      (ae_of_all _ fun x => ?_)
    show _ * (_ * _) = _
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  refine h1.ennreal_toReal.congr ?_
  filter_upwards [ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, E) hf] with x hx
  refine ENNReal.toReal_ofReal ?_
  rw [ksEnergyDensity, bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x))]
  exact Finset.sum_nonneg fun i _ => hx.2 _

/-- The diagonal of the tensor along a continuous vector field is measurable. -/
theorem lsuB1_form_field_aemeasurable (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) U f)
    (V : (x : X) → TangentSpace 𝓘(ℝ, E) x)
    (hV : Continuous (fun x : X =>
      (⟨x, V x⟩ : TotalSpace E (fun x : X => TangentSpace 𝓘(ℝ, E) x)))) :
    AEMeasurable (fun x => (ksPullbackTensor 𝓘(ℝ, E) hf).form x (V x) (V x))
      ((riemannianVolume 𝓘(ℝ, E) X).restrict U) := by
  obtain ⟨g, hg⟩ := lsuB1_exists_metric V hV
  let _ : EMetricSpace (WithMetric g) := .ofRiemannianMetric 𝓘(ℝ, E) (WithMetric g)
  obtain ⟨hcomp, hae⟩ := ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) hf
    (WithMetric.diffeomorph g ⊤)
  have htr := lsuB1_trace_aemeasurable hcomp
  have hq := (lsuB1_qmp g).restrict (s := U)
    (t := (WithMetric.diffeomorph (I := 𝓘(ℝ, E)) g ⊤) ⁻¹' U) (fun x hx => by simpa using hx)
  have hk := htr.comp_quasiMeasurePreserving hq
  have hae' := hq.ae hae
  have hVm : Measurable (fun x => inner ℝ (V x) (V x)) := (hV.inner_bundle hV).measurable
  have hD := (hVm.const_add 1).aemeasurable (μ := (riemannianVolume 𝓘(ℝ, E) X).restrict U)
    |>.mul ((lsuB1_trace_aemeasurable hf).sub hk)
  refine hD.congr ?_
  filter_upwards [hae'] with x hx
  refine (lsuB1_trace (T₁ := TangentSpace 𝓘(ℝ, E) x)
    (T₂ := TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric g x)) (LinearEquiv.refl ℝ E) (V x)
    ?_ _ _ ?_).symm
  · intro u w
    refine (WithMetric.inner_def (g := g) (WithMetric.toWithMetric g x) u w).trans ?_
    exact (congrArg₂ (fun a b : TangentSpace 𝓘(ℝ, E) x => g.inner x a b)
      (WithMetric.mfderiv_ofWithMetric_apply (g := g) (WithMetric.toWithMetric g x) u)
      (WithMetric.mfderiv_ofWithMetric_apply (g := g) (WithMetric.toWithMetric g x) w)).trans
      (hg x u w)
  · intro u w
    refine (hx u w).trans ?_
    rw [WithMetric.coe_diffeomorph]
    exact congrArg₂ (fun a b : TangentSpace 𝓘(ℝ, E) x =>
        (ksPullbackTensor 𝓘(ℝ, E) hf).form x a b)
      (WithMetric.mfderiv_ofWithMetric_apply (g := g) (WithMetric.toWithMetric g x) u)
      (WithMetric.mfderiv_ofWithMetric_apply (g := g) (WithMetric.toWithMetric g x) w)

/-- The diagonal of the tensor along constant chart directions is measurable near a point. -/
theorem lsuB1_form_chart_aemeasurable (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) U f) (a : X) :
    ∃ O : Set X, IsOpen O ∧ a ∈ O ∧ ∀ v : E,
      AEMeasurable (fun x => (ksPullbackTensor 𝓘(ℝ, E) hf).form x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a x) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a x) v))
      ((riemannianVolume 𝓘(ℝ, E) X).restrict (U ∩ O)) := by
  let e := trivializationAt E (fun x : X => TangentSpace 𝓘(ℝ, E) x) a
  have hs : e.baseSet ∈ nhds a :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' a)
  obtain ⟨t₁, ht₁, ht₁c, ht₁s⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨t₂, ht₂, ht₂c, ht₂s⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 ht₁)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl ht₂c
    (Set.disjoint_left.2 fun x hx hx' => hx (ht₂s hx') : Disjoint (interior t₁)ᶜ t₂)
  have hsupp : tsupport χ ⊆ e.baseSet := by
    refine (closure_minimal ?_ ht₁c).trans ht₁s
    intro x hx
    by_contra hxt
    exact hx (hχ0 fun h => hxt (interior_subset h))
  refine ⟨interior t₂, isOpen_interior, mem_interior_iff_mem_nhds.2 ht₂, fun v => ?_⟩
  let V : (x : X) → TangentSpace 𝓘(ℝ, E) x := fun x => e.symmL ℝ x (χ x • v)
  have hV : Continuous (fun x : X =>
      (⟨x, V x⟩ : TotalSpace E (fun x : X => TangentSpace 𝓘(ℝ, E) x))) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ e.baseSet
    · refine ContinuousOn.continuousAt ?_ (e.open_baseSet.mem_nhds hx)
      refine (e.continuousOn_symm.comp (f := fun x : X => (x, χ x • v)) (by fun_prop)
        fun x hx => ⟨hx, trivial⟩).congr fun x hx => ?_
      exact congrArg (TotalSpace.mk' E x) (Trivialization.symmL_apply e hx (χ x • v))
    · have hx' : (tsupport χ)ᶜ ∈ nhds x :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hsupp h)
      refine ((Bundle.Trivialization.continuous_zeroSection ℝ (F := E)
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)).continuousAt (x := x)).congr ?_
      filter_upwards [hx'] with y hy
      have : V y = 0 := by
        show e.symmL ℝ y (χ y • v) = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, map_zero]
      rw [this]
      rfl
  have h := lsuB1_form_field_aemeasurable hf V hV
  refine (h.mono_set (Set.inter_subset_left (t := interior t₂))).congr ?_
  refine ae_restrict_of_forall_mem (hf.1.inter isOpen_interior).measurableSet fun x hx => ?_
  have hxb : x ∈ e.baseSet := ht₁s (interior_subset (ht₂s (interior_subset hx.2)))
  have hxs : x ∈ (chartAt E a).source := by simpa [e] using hxb
  have hVx : V x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a).symm
      (extChartAt 𝓘(ℝ, E) a x) v := by
    have h1 := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := 𝓘(ℝ, E)) hxs
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
    have h4 : V x = e.symmL ℝ x v := by
      show e.symmL ℝ x (χ x • v) = e.symmL ℝ x v
      have : χ x = 1 := hχ1 (interior_subset hx.2)
      rw [this, one_smul]
    exact h4.trans (DFunLike.congr_fun h1 v)
  exact congrArg (fun u => (ksPullbackTensor 𝓘(ℝ, E) hf).form x u u) hVx

/-- The diagonal of the tensor in a constant chart direction. -/
def lsuB1_diag (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) U f) (a : X) (v : E) (x : X) : ℝ :=
  (ksPullbackTensor 𝓘(ℝ, E) hf).form x
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a x) v)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a x) v)

/-- The squared difference quotient in a constant chart direction. -/
def lsuB1_quot (f : X → Z) (a : X) (v : E) (t : ℝ) (x : X) : ℝ :=
  dist (f ((extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a x + t • v))) (f x) ^ 2 / t ^ 2

theorem lsuB1_dir_eventually (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) U f) (hfc : ContinuousOn f U)
    (a : X) (v : E) {K : Set X} (hK : IsCompact K)
    (hKU : K ⊆ U ∩ (extChartAt 𝓘(ℝ, E) a).source)
    (hm : AEMeasurable (lsuB1_diag hf a v) ((riemannianVolume 𝓘(ℝ, E) X).restrict K))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEMeasurable (fun x => ENNReal.ofReal |lsuB1_quot f a v t x - lsuB1_diag hf a v x|)
        ((riemannianVolume 𝓘(ℝ, E) X).restrict K) ∧
      ∫⁻ x in K, ENNReal.ofReal |lsuB1_quot f a v t x - lsuB1_diag hf a v x|
        ∂(riemannianVolume 𝓘(ℝ, E) X) ≤ ε := by
  have h1 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      ∫⁻ x in K, ENNReal.ofReal |lsuB1_quot f a v t x - lsuB1_diag hf a v x|
        ∂(riemannianVolume 𝓘(ℝ, E) X) ≤ ε := by
    have h := (ksPullbackTensor 𝓘(ℝ, E) hf).directional_limit a v K hK
      (fun x hx => ⟨(hKU hx).1, (hKU hx).2, by
        rw [(isOpen_extChartAt_target a).interior_eq]
        exact (extChartAt 𝓘(ℝ, E) a).map_source (hKU hx).2⟩)
    exact Filter.Tendsto.eventually_le_const hε h
  let T : Set E := (extChartAt 𝓘(ℝ, E) a).target ∩ (extChartAt 𝓘(ℝ, E) a).symm ⁻¹' U
  have hT : IsOpen T :=
    (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) hf.1
  have h2 : ∀ᶠ t in nhds (0:ℝ), ∀ x ∈ K, extChartAt 𝓘(ℝ, E) a x + t • v ∈ T := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx' := hKU hx
    have hc : ContinuousAt (fun z : ℝ × X => extChartAt 𝓘(ℝ, E) a z.2 + z.1 • v) (0, x) := by
      refine ContinuousAt.add ?_ (by fun_prop)
      exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) a) (f := fun z : ℝ × X => z.2)
        (continuousAt_extChartAt' hx'.2) continuousAt_snd
    refine hc.eventually_mem (hT.mem_nhds ?_)
    refine ⟨?_, ?_⟩
    · simpa using (extChartAt 𝓘(ℝ, E) a).map_source hx'.2
    · show (extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a x + (0:ℝ) • v) ∈ U
      rw [zero_smul, add_zero, (extChartAt 𝓘(ℝ, E) a).left_inv hx'.2]
      exact hx'.1
  filter_upwards [h1, nhdsWithin_le_nhds h2] with t ht1 ht2
  refine ⟨?_, ht1⟩
  have hc : ContinuousOn (lsuB1_quot f a v t) K := by
    have he : ContinuousOn (extChartAt 𝓘(ℝ, E) a) K :=
      (continuousOn_extChartAt a).mono fun x hx => (hKU hx).2
    have h3 : ContinuousOn (fun x => f ((extChartAt 𝓘(ℝ, E) a).symm
        (extChartAt 𝓘(ℝ, E) a x + t • v))) K :=
      hfc.comp ((continuousOn_extChartAt_symm a).comp (he.add continuousOn_const)
        fun x hx => (ht2 x hx).1) fun x hx => (ht2 x hx).2
    exact ((continuous_dist.comp_continuousOn
      (h3.prodMk (hfc.mono fun x hx => (hKU hx).1))).pow 2).div_const _
  exact (continuous_abs.measurable.comp_aemeasurable
    ((hc.aemeasurable hK.measurableSet).sub hm)).ennreal_ofReal
end Meas

section Abstract
open Filter Topology

theorem lsuB1_seq (Q : ℕ → ℕ → ℝ → Prop) (hQ : ∀ k n, ∀ᶠ t in 𝓝[>] (0:ℝ), Q k n t) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧ ∀ k n, k ≤ n → Q k n (t n) := by
  have h : ∀ n : ℕ, ∃ t : ℝ, (0 < t ∧ t < 1 / ((n : ℝ) + 1)) ∧
      ∀ k ∈ Finset.range (n + 1), Q k n t := by
    intro n
    have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) (1 / ((n : ℝ) + 1)) :=
      Ioo_mem_nhdsGT (by positivity)
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range (n + 1), Q k n t :=
      (Filter.eventually_all_finset _).2 fun k _ => hQ k n
    exact (h1.and h2).exists
  choose t ht using h
  refine ⟨t, fun n => (ht n).1.1, ?_,
    fun k n hkn => (ht n).2 k (Finset.mem_range.2 (by omega))⟩
  exact squeeze_zero (fun n => (ht n).1.1.le) (fun n => (ht n).1.2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem lsuB1_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℕ → α → ℝ}
    {p : α → ℝ} (k : ℕ)
    (h : ∀ n, k ≤ n → AEMeasurable (fun x => ENNReal.ofReal |q n x - p x|) μ ∧
      ∫⁻ x, ENNReal.ofReal |q n x - p x| ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => q n x) atTop (𝓝 (p x)) := by
  have h1 : ∫⁻ x, ∑' n, ENNReal.ofReal |q (n + k) x - p x| ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (h (n + k) (by omega)).1]
    refine ne_top_of_le_ne_top (b := 2) (by simp) ?_
    calc ∑' n, ∫⁻ x, ENNReal.ofReal |q (n + k) x - p x| ∂μ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
          refine tsum_le_tsum fun n => (h (n + k) (by omega)).2.trans ?_
          exact pow_le_pow_of_le_one bot_le (ENNReal.inv_le_one.2 one_le_two) (by omega)
      _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have h2 := ae_lt_top' (AEMeasurable.tsum fun n => (h (n + k) (by omega)).1) h1
  filter_upwards [h2] with x hx
  have h3 : Tendsto (fun n => ENNReal.ofReal |q n x - p x|) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat k).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  rw [tendsto_iff_dist_tendsto_zero]
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  simpa [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq] using h4

theorem lsuB1_form_continuous {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] (A : LinearMap.BilinForm ℝ C) : Continuous fun v => A v v := by
  let A' : C →ₗ[ℝ] C →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap.toLinearMap).comp A
  have h : Continuous A' := A'.continuous_of_finiteDimensional
  exact h.clm_apply continuous_id

theorem lsuB1_polar {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] (A B : LinearMap.BilinForm ℝ C) (hA : ∀ v w, A v w = A w v)
    (hB : ∀ v w, B v w = B w v) {w : ℕ → C} (hw : DenseRange w)
    (h : ∀ l, A (w l) (w l) = B (w l) (w l)) (v w : C) : A v w = B v w := by
  have h1 : (fun v => A v v) = fun v => B v v :=
    hw.equalizer (lsuB1_form_continuous A) (lsuB1_form_continuous B) (funext h)
  have h2 := congrFun h1 (v + w)
  have h3 := congrFun h1 v
  have h4 := congrFun h1 w
  simp only [map_add, LinearMap.add_apply] at h2 h3 h4
  have h5 := hA v w
  have h6 := hB v w
  linarith

theorem lsuB1_pointwise {E C Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [MetricSpace Z]
    {F : E → Z} {g : C → Z} {φ : C → E} {q : C} {φ' : C →L[ℝ] E} (hφ : HasFDerivAt φ φ' q)
    {L : NNReal} {U : Set E} (hU : U ∈ 𝓝 (φ q)) (hF : LipschitzOnWith L F U)
    (hg : ∀ᶠ q' in 𝓝 q, g q' = F (φ q'))
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    {P : E → ℝ} (hPc : Continuous P) (hP0 : ∀ v, 0 ≤ P v) {v : ℕ → E} (hv : DenseRange v)
    (hlim : ∀ k, Tendsto (fun n => dist (F (φ q + t n • v k)) (F (φ q)) ^ 2 / t n ^ 2) atTop
      (𝓝 (P (v k)))) (w : C) :
    Tendsto (fun n => dist (g (q + t n • w)) (g q) ^ 2 / t n ^ 2) atTop (𝓝 (P (φ' w))) := by
  have hD : ∀ k, Tendsto (fun n => dist (F (φ q + t n • v k)) (F (φ q)) / t n) atTop
      (𝓝 (Real.sqrt (P (v k)))) := by
    intro k
    refine ((Real.continuous_sqrt.tendsto _).comp (hlim k)).congr fun n => ?_
    show Real.sqrt (dist (F (φ q + t n • v k)) (F (φ q)) ^ 2 / t n ^ 2) = _
    rw [← div_pow, Real.sqrt_sq (div_nonneg dist_nonneg (ht0 n).le)]
  have hr : Tendsto (fun n => (t n)⁻¹ • (φ (q + t n • w) - φ q)) atTop (𝓝 (φ' w)) :=
    (hφ.hasLineDerivAt w).tendsto_slope_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => (ht0 n).ne'⟩)
  have hq : Tendsto (fun n => q + t n • w) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add (ht.smul_const w)
  have hm1 : ∀ᶠ n in atTop, φ (q + t n • w) ∈ U :=
    (hφ.continuousAt.tendsto.comp hq).eventually_mem hU
  have hm2 : ∀ k, ∀ᶠ n in atTop, φ q + t n • v k ∈ U := by
    intro k
    have : Tendsto (fun n => φ q + t n • v k) atTop (𝓝 (φ q)) := by
      simpa using (tendsto_const_nhds (x := φ q)).add (ht.smul_const (v k))
    exact this.eventually_mem hU
  have hgq : g q = F (φ q) := hg.self_of_nhds
  have hA : Tendsto (fun n => dist (g (q + t n • w)) (g q) / t n) atTop
      (𝓝 (Real.sqrt (P (φ' w)))) := by
    rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop']
    intro ε hε
    have ho : IsOpen {u : E | (L : ℝ) * ‖φ' w - u‖ +
        |Real.sqrt (P u) - Real.sqrt (P (φ' w))| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨k, hk⟩ := hv.exists_mem_open ho ⟨φ' w, by simpa using hε⟩
    have hlim2 : Tendsto (fun n => (L : ℝ) * ‖(t n)⁻¹ • (φ (q + t n • w) - φ q) - v k‖ +
        |dist (F (φ q + t n • v k)) (F (φ q)) / t n - Real.sqrt (P (φ' w))|) atTop
        (𝓝 ((L : ℝ) * ‖φ' w - v k‖ + |Real.sqrt (P (v k)) - Real.sqrt (P (φ' w))|)) :=
      ((hr.sub_const _).norm.const_mul _).add ((hD k).sub_const _).abs
    have hev := (hlim2.eventually_lt_const hk).and (hm1.and ((hm2 k).and (hq.eventually hg)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hN n hn.le
    have htn := ht0 n
    have h5 : |dist (g (q + t n • w)) (g q) / t n -
        dist (F (φ q + t n • v k)) (F (φ q)) / t n| ≤
        (L : ℝ) * ‖(t n)⁻¹ • (φ (q + t n • w) - φ q) - v k‖ := by
      rw [h4, hgq, ← sub_div, abs_div, abs_of_pos htn, div_le_iff₀ htn]
      have h6 := abs_dist_sub_le (F (φ (q + t n • w))) (F (φ q + t n • v k)) (F (φ q))
      refine h6.trans ((hF.dist_le_mul _ h2 _ h3).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) L.coe_nonneg
      rw [dist_eq_norm, ← abs_of_pos htn, ← Real.norm_eq_abs, mul_comm, ← norm_smul,
        Real.norm_eq_abs, abs_of_pos htn, smul_sub, smul_inv_smul₀ htn.ne']
      congr 1
      abel
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
    calc _ ≤ |dist (g (q + t n • w)) (g q) / t n -
          dist (F (φ q + t n • v k)) (F (φ q)) / t n| +
          |dist (F (φ q + t n • v k)) (F (φ q)) / t n - Real.sqrt (P (φ' w))| :=
          abs_sub_le _ _ _
      _ ≤ _ := add_le_add_left h5 _
      _ < ε := h1
  have h := hA.pow 2
  rw [Real.sq_sqrt (hP0 _)] at h
  exact h.congr fun n => div_pow _ _ _

theorem lsuB1_null_preimage {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [FiniteDimensional ℝ C] [MeasurableSpace C] [BorelSpace C]
    (ν : Measure C) [ν.IsAddHaarMeasure] (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : C → E} {q : C} (hφ : ContDiffAt ℝ 1 φ q)
    (hbij : Function.Bijective (fderiv ℝ φ q)) :
    ∃ O ∈ 𝓝 q, ∀ N : Set E, μ N = 0 → ν (O ∩ φ ⁻¹' N) = 0 := by
  let L : C ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ φ q).toLinearMap hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt φ (L : C →L[ℝ] E) q := by
    have : (L : C →L[ℝ] E) = fderiv ℝ φ q := by ext u; rfl
    rw [this]
    exact (hφ.differentiableAt one_ne_zero).hasFDerivAt
  let H := hφ.toOpenPartialHomeomorph φ hL one_ne_zero
  have hH : ∀ x, H x = φ x := fun x => rfl
  have hψ : ContDiffAt ℝ 1 H.symm (φ q) := hφ.to_localInverse hL one_ne_zero
  have hD : {y | ContDiffAt ℝ 1 H.symm y} ∈ 𝓝 (φ q) := hψ.eventually (by simp)
  refine ⟨H.source ∩ φ ⁻¹' {y | ContDiffAt ℝ 1 H.symm y}, Filter.inter_mem
    (H.open_source.mem_nhds (hφ.mem_toOpenPartialHomeomorph_source hL one_ne_zero))
    (hφ.continuousAt.preimage_mem_nhds hD), fun N hN => ?_⟩
  have h1 : μ ((fun y => L (H.symm y)) '' (N ∩ {y | ContDiffAt ℝ 1 H.symm y})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (fun y hy => ?_)
      (measure_mono_null Set.inter_subset_left hN)
    exact (L.differentiableAt.comp y
      (hy.2.differentiableAt one_ne_zero)).differentiableWithinAt
  have h2 : (ν.map L) ((fun y => L (H.symm y)) '' (N ∩ {y | ContDiffAt ℝ 1 H.symm y})) = 0 := by
    have : (ν.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map ν
    exact Measure.absolutelyContinuous_isAddHaarMeasure (ν.map L) μ h1
  refine measure_mono_null ?_
    (Measure.preimage_null_of_map_null L.continuous.measurable.aemeasurable h2)
  rintro x ⟨⟨hx1, hx2⟩, hx3⟩
  refine ⟨φ x, ⟨hx3, hx2⟩, ?_⟩
  show L (H.symm (φ x)) = L x
  rw [← hH x, H.left_inv hx1]
end Abstract

section Main
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : X → Z}

theorem lsuB1_point (hlip : LocallyLipschitzOn Set.univ f)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f)
    {W₀ : Set NormalTubeCylinder} (hW₀ : IsOpen W₀) {Ψ : NormalTubeCylinder → X}
    (hΨ : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ W₀)
    {g : NormalTubeCylinder → Z}
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) W₀ g)
    (hgf : ∀ q ∈ W₀, g q = f (Ψ q)) (a : X) {q : NormalTubeCylinder} (hq : q ∈ W₀)
    (hqa : Ψ q ∈ (extChartAt 𝓘(ℝ, E) a).source)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    {v : ℕ → E} (hv : DenseRange v) {w : ℕ → NormalTubeCylinder} (hw : DenseRange w)
    (h1 : ∀ k, Tendsto (fun n => lsuB1_quot f a (v k) (t n) (Ψ q)) atTop
      (𝓝 (lsuB1_diag hf a (v k) (Ψ q))))
    (h2 : ∀ k, Tendsto (fun n => dist (g (q + t n • w k)) (g q) ^ 2 / t n ^ 2) atTop
      (𝓝 ((ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q (w k) (w k))))
    (hs1 : ∀ v w, (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q) v w =
      (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q) w v)
    (hs2 : ∀ v, 0 ≤ (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q) v v)
    (hs3 : ∀ v w, (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q v w =
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q w v) (v' w' : NormalTubeCylinder) :
    (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q v' w' =
      (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q)
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v')
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w') := by
  let e := extChartAt 𝓘(ℝ, E) a
  have hqa' : Ψ q ∈ (chartAt E a).source := by simpa using hqa
  let d : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ q) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a).symm (extChartAt 𝓘(ℝ, E) a (Ψ q))
  let dΨ : NormalTubeCylinder →L[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ q) :=
    mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q
  let de : TangentSpace 𝓘(ℝ, E) (Ψ q) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a) (Ψ q)
  have hΨq : MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q :=
    ((hΨ q hq).contMDiffAt (hW₀.mem_nhds hq)).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a) (Ψ q) :=
    mdifferentiableAt_extChartAt hqa'
  have hφ : HasFDerivAt (extChartAt 𝓘(ℝ, E) a ∘ Ψ) (de.comp dΨ) q :=
    (he.hasMFDerivAt.comp q hΨq.hasMFDerivAt).hasFDerivAt
  have hd : ∀ u : TangentSpace 𝓘(ℝ, E) (Ψ q), d (de u) = u := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hqa
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact fun u => DFunLike.congr_fun h u
  let P : LinearMap.BilinForm ℝ E :=
    ((ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q)).compl₁₂ d.toLinearMap d.toLinearMap
  let B : LinearMap.BilinForm ℝ NormalTubeCylinder :=
    ((ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q)).compl₁₂ dΨ.toLinearMap dΨ.toLinearMap
  have hmem : extChartAt 𝓘(ℝ, E) a (Ψ q) ∈ (extChartAt 𝓘(ℝ, E) a).target :=
    (extChartAt 𝓘(ℝ, E) a).map_source hqa
  obtain ⟨L, U, hU, hL⟩ : ∃ L : NNReal, ∃ U ∈ 𝓝 (extChartAt 𝓘(ℝ, E) a (Ψ q)),
      LipschitzOnWith L (f ∘ (extChartAt 𝓘(ℝ, E) a).symm) U := by
    have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) a).symm
        (extChartAt 𝓘(ℝ, E) a (Ψ q)) :=
      (contMDiffOn_extChartAt_symm a _ hmem).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a).mem_nhds hmem)
    obtain ⟨r, hr, C, hC⟩ := IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
      (I := 𝓘(ℝ, E)) hsm
    obtain ⟨K, T, hT, hK⟩ := hlip (Set.mem_univ (Ψ q))
    rw [nhdsWithin_univ] at hT
    refine ⟨K * C, Metric.ball (extChartAt 𝓘(ℝ, E) a (Ψ q)) r ∩
      (extChartAt 𝓘(ℝ, E) a).symm ⁻¹' T, Filter.inter_mem (Metric.ball_mem_nhds _ hr)
      (hsm.continuousAt.preimage_mem_nhds ?_), hK.comp (hC.mono Set.inter_subset_left)
      fun y hy => hy.2⟩
    rwa [(extChartAt 𝓘(ℝ, E) a).left_inv hqa]
  have hF0 : (f ∘ (extChartAt 𝓘(ℝ, E) a).symm) ((extChartAt 𝓘(ℝ, E) a ∘ Ψ) q) = f (Ψ q) :=
    congrArg f ((extChartAt 𝓘(ℝ, E) a).left_inv hqa)
  have hev : ∀ᶠ q' in 𝓝 q, g q' =
      (f ∘ (extChartAt 𝓘(ℝ, E) a).symm) ((extChartAt 𝓘(ℝ, E) a ∘ Ψ) q') := by
    have ho := hΨ.continuousOn.isOpen_inter_preimage hW₀ 
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a)
    filter_upwards [ho.mem_nhds ⟨hq, hqa⟩] with q' hq'
    rw [hgf q' hq'.1]
    exact (congrArg f ((extChartAt 𝓘(ℝ, E) a).left_inv hq'.2)).symm
  have key := lsuB1_pointwise hφ hU hL hev ht0 ht (lsuB1_form_continuous P)
    (fun v => hs2 _) hv (fun k => (h1 k).congr fun n => by rw [hF0]; rfl)
  refine lsuB1_polar ((ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q) B hs3
    (fun v w => hs1 _ _) hw (fun l => ?_) v' w'
  refine (tendsto_nhds_unique (h2 l) (key (w l))).trans ?_
  exact congrArg (fun u => (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q) u u) (hd (dΨ (w l)))
end Main

/-- B1: transfer of the KS tensor of a locally Lipschitz map along a `C¹` local diffeomorphism from the cylinder. -/
theorem lsu_tensor_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : X → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f)
    (hlip : ∀ x : X, ∃ (W : Set X) (L : NNReal), IsOpen W ∧ x ∈ W ∧ LipschitzOnWith L f W)
    {W₀ : Set NormalTubeCylinder} (hW₀ : IsOpen W₀) {Ψ : NormalTubeCylinder → X}
    (hΨ : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ W₀)
    (hinv : ∀ q ∈ W₀, Function.Bijective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q))
    {g : NormalTubeCylinder → Z}
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) W₀ g)
    (hgf : ∀ q ∈ W₀, g q = f (Ψ q)) :
    ∀ᵐ q ∂(volume.restrict W₀ : Measure NormalTubeCylinder), ∀ v w : NormalTubeCylinder,
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q v w =
        (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w) := by
  classical
  have hlip' : LocallyLipschitzOn Set.univ f := by
    intro x _
    obtain ⟨W, L, hW, hxW, hL⟩ := hlip x
    exact ⟨L, W, by rw [nhdsWithin_univ]; exact hW.mem_nhds hxW, hL⟩
  have hfc : ContinuousOn f Set.univ := hlip'.continuousOn
  have hgc : ContinuousOn g W₀ :=
    (hfc.comp hΨ.continuousOn (fun _ _ => trivial)).congr hgf
  let S : NormalTubeCylinder → Prop := fun q => ∀ v w : NormalTubeCylinder,
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q v w =
        (ksPullbackTensor 𝓘(ℝ, E) hf).form (Ψ q)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w)
  rw [ae_restrict_iff' hW₀.measurableSet]
  show volume {q | ¬ (q ∈ W₀ → S q)} = 0
  refine measure_null_of_locally_null _ fun q₀ hq₀ => ?_
  have hq₀W : q₀ ∈ W₀ := by
    by_contra h
    exact hq₀ fun h' => absurd h' h
  suffices h : ∃ O ∈ nhds q₀, ∀ᵐ q ∂(volume : Measure NormalTubeCylinder), q ∈ O → S q by
    obtain ⟨O, hO, h⟩ := h
    refine ⟨{q | ¬ (q ∈ O → S q)}, ?_, h⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqO
    exact fun h' => hq fun _ => h' hqO
  have _ := ChartedSpace.locallyCompactSpace E X
  have _ := FiniteDimensional.proper_real E
  borelize E
  obtain ⟨O₁, hO₁, haO₁, hm₁⟩ := lsuB1_form_chart_aemeasurable hf (Ψ q₀)
  obtain ⟨O₂, hO₂, haO₂, hm₂⟩ := lsuB1_form_chart_aemeasurable hg q₀
  have hΨ₀ := (hΨ q₀ hq₀W).contMDiffAt (hW₀.mem_nhds hq₀W)
  have hφ : ContDiffAt ℝ 1 (extChartAt 𝓘(ℝ, E) (Ψ q₀) ∘ Ψ) q₀ :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := 1) (x := Ψ q₀)).comp q₀ hΨ₀).contDiffAt
  have hbij : Function.Bijective (fderiv ℝ (extChartAt 𝓘(ℝ, E) (Ψ q₀) ∘ Ψ) q₀) := by
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (Ψ q₀)) (Ψ q₀) :=
      mdifferentiableAt_extChartAt (mem_chart_source E (Ψ q₀))
    let dΨ : NormalTubeCylinder →L[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ q₀) :=
      mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q₀
    let de : TangentSpace 𝓘(ℝ, E) (Ψ q₀) →L[ℝ] E :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (Ψ q₀)) (Ψ q₀)
    have h3 : HasFDerivAt (extChartAt 𝓘(ℝ, E) (Ψ q₀) ∘ Ψ) (de.comp dΨ) q₀ :=
      (h2.hasMFDerivAt.comp q₀ (hΨ₀.mdifferentiableAt one_ne_zero).hasMFDerivAt).hasFDerivAt
    rw [h3.fderiv]
    exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E))
      (mem_extChartAt_source (Ψ q₀))).bijective.comp (hinv q₀ hq₀W)
  obtain ⟨O₃, hO₃, hnull⟩ := lsuB1_null_preimage (volume : Measure NormalTubeCylinder)
    (Module.finBasis ℝ E).addHaar hφ hbij
  obtain ⟨K₁, hK₁, haK₁, hK₁s⟩ := exists_compact_subset
    (hO₁.inter (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (Ψ q₀)))
    ⟨haO₁, mem_extChartAt_source (Ψ q₀)⟩
  obtain ⟨K₂, hK₂, haK₂, hK₂s⟩ := exists_compact_subset
    ((hΨ.continuousOn.isOpen_inter_preimage hW₀ (isOpen_interior (s := K₁))).inter
      (hO₂.inter (isOpen_interior (s := O₃))))
    ⟨⟨hq₀W, haK₁⟩, haO₂, mem_interior_iff_mem_nhds.2 hO₃⟩
  have hv := TopologicalSpace.denseRange_denseSeq E
  have hw := TopologicalSpace.denseRange_denseSeq NormalTubeCylinder
  generalize TopologicalSpace.denseSeq E = v at hv
  generalize TopologicalSpace.denseSeq NormalTubeCylinder = w at hw
  have hε : ∀ n : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ n := fun n => ENNReal.pow_pos (by simp) n
  have hs₁ : K₁ ⊆ Set.univ ∩ O₁ := fun x hx => ⟨trivial, (hK₁s hx).1⟩
  have hs₂ : K₂ ⊆ W₀ ∩ O₂ := fun x hx => ⟨(hK₂s hx).1.1, (hK₂s hx).2.1⟩
  have hs₃ : ∀ T : Set X, K₁ ∩ T ⊆ (extChartAt 𝓘(ℝ, E) (Ψ q₀)).source :=
    fun T x hx => (hK₁s hx.1).2
  have hX := fun k n => lsuB1_dir_eventually hf hfc (Ψ q₀) (v k) hK₁
    (fun x hx => ⟨trivial, (hK₁s hx).2⟩)
    ((hm₁ (v k)).mono_set hs₁) (hε n)
  have hC := fun k n => lsuB1_dir_eventually hg hgc q₀ (w k) hK₂
    (fun x hx => ⟨(hK₂s hx).1.1, by simp⟩)
    ((hm₂ (w k)).mono_set hs₂) (hε n)
  obtain ⟨t, ht0, ht, hQ⟩ := lsuB1_seq _ (fun k n => (hX k n).and (hC k n))
  have hXae := (ae_restrict_iff' hK₁.measurableSet).1
    (ae_all_iff.2 fun k => lsuB1_ae_tendsto k fun n hn => (hQ k n hn).1)
  have hCae := (ae_restrict_iff' hK₂.measurableSet).1
    (ae_all_iff.2 fun k => lsuB1_ae_tendsto k fun n hn => (hQ k n hn).2)
  have hXs := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, E) hf
  rw [Measure.restrict_univ] at hXs
  have hCs := (ae_restrict_iff' hW₀.measurableSet).1
    (ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, NormalTubeCylinder) hg)
  have hXg := hXae.and hXs
  rw [ae_iff] at hXg
  have hN := (riemannianVolume_eq_zero_iff_image_of_subset (I := 𝓘(ℝ, E)) (α := Ψ q₀)
    (hs₃ _) (Module.finBasis ℝ E).addHaar).1
    (measure_mono_null (Set.inter_subset_right (s := K₁)) hXg)
  have hN3 := measure_eq_zero_iff_ae_notMem.1 (hnull _ hN)
  refine ⟨K₂, mem_interior_iff_mem_nhds.1 haK₂, ?_⟩
  filter_upwards [hN3, smoothDensity_cylinder_volume_ac.ae_le hCae,
    smoothDensity_cylinder_volume_ac.ae_le hCs] with q h1 h2 h3 hqK
  have hqs := hK₂s hqK
  have hΨK : Ψ q ∈ K₁ := interior_subset hqs.1.2
  have hgood := not_not.1 fun hcon =>
    h1 ⟨interior_subset hqs.2.2, ⟨Ψ q, ⟨hΨK, hcon⟩, rfl⟩⟩
  refine lsuB1_point hlip' hf hW₀ hΨ hg hgf (Ψ q₀) hqs.1.1 (hK₁s hΨK).2 ht0 ht hv hw
    (hgood.1 hΨK) (fun k => ?_) hgood.2.1 hgood.2.2 (h3 hqs.1.1).1
  have h4 := h2 hqK k
  have hd : mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, NormalTubeCylinder)
      (extChartAt 𝓘(ℝ, NormalTubeCylinder) q₀).symm
      (extChartAt 𝓘(ℝ, NormalTubeCylinder) q₀ q) (w k) = w k := by
    rw [extChartAt_model_space_eq_id]
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, NormalTubeCylinder))) (w k)
  have h5 : lsuB1_diag hg q₀ (w k) q =
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q (w k) (w k) :=
    congrArg (fun u => (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hg).form q u u) hd
  rw [h5] at h4
  refine h4.congr fun n => ?_
  rw [lsuB1_quot, extChartAt_model_space_eq_id]
  rfl

end PartB1

section PartB2

/-- Continuous lift through a covering of a map on a convex open set. -/
theorem lsuB2_exists_lift {A X M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace X] [TopologicalSpace M] {p : X → M} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) {W : Set A} (hW : IsOpen W) (hc : Convex ℝ W) (hne : W.Nonempty)
    {φ : A → M} (hφ : ContinuousOn φ W) :
    ∃ Ψ : A → X, ContinuousOn Ψ W ∧ ∀ q ∈ W, p (Ψ q) = φ q := by
  classical
  have : ContractibleSpace W := hc.contractibleSpace hne
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨x₀, hx₀⟩ := hs (φ q₀)
  let f : C(W, M) := ⟨W.domRestrict φ, hφ.domRestrict⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts f ⟨q₀, hq₀⟩ x₀ hx₀
  refine ⟨fun q => if h : q ∈ W then L ⟨q, h⟩ else x₀, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert L.continuous using 1
    ext q; simp
  · intro q hq
    simpa [hq, f] using congrFun hL ⟨q, hq⟩

theorem lsuB2_domain_open {Ω : Set ℂ} (hΩ : IsOpen Ω) : IsOpen (normalTubeCylinderDomain Ω) := by
  have h1 : Continuous fun q : NormalTubeCylinder => (normalTubeCylinderProjection q).1 :=
    continuous_fst.comp smoothDensity_projection_smooth.continuous
  have h2 : Continuous fun q : NormalTubeCylinder => q 2 := by fun_prop
  exact (hΩ.preimage h1).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) h2)

theorem lsuB2_domain_convex {Ω : Set ℂ} (hΩ : Convex ℝ Ω) :
    Convex ℝ (normalTubeCylinderDomain Ω) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have h := hΩ hx.1 hy.1 ha hb hab
    convert h using 1
    apply Complex.ext <;> simp
  · have h1 : 0 < x 2 := hx.2
    have h2 : 0 < y 2 := hy.2
    show 0 < (a • x + b • y) 2
    have h3 : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
    rw [h3]
    rcases eq_or_lt_of_le ha with h | h
    · subst h
      have : b = 1 := by linarith
      subst this; linarith
    · have := mul_pos h h1
      have := mul_nonneg hb h2.le
      linarith

theorem lsuB2_point_mem {Ω : Set ℂ} {p : ℂ} (hp : p ∈ Ω) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    normalTubeCylinderPoint p t θ ∈ normalTubeCylinderDomain Ω := by
  refine ⟨?_, ?_⟩
  · simpa [normalTubeCylinderPoint] using hp
  · simpa [normalTubeCylinderPoint] using ht

theorem lsuB2_projection_mem {Ω : Set ℂ} {q : NormalTubeCylinder}
    (hq : q ∈ normalTubeCylinderDomain Ω) :
    (normalTubeCylinderProjection q).1 ∈ Ω ∧ (normalTubeCylinderProjection q).2 ≠ 0 ∧
      ‖(normalTubeCylinderProjection q).2‖ < 1 := by
  refine ⟨hq.1, Complex.exp_ne_zero _, ?_⟩
  rw [smoothDensity_projection_norm, Real.exp_lt_one_iff]
  have : 0 < q 2 := hq.2
  linarith

theorem lsuB2_shellChart_subset {Ω : Set ℂ} {r a : ℝ} :
    poincareTubeShellChart Ω r a ⊆ normalTubeCylinderDomain Ω := fun _ hq => hq.1.1

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

section openPointFacts
variable {K : C.PoincareKahler P} {j : Fin B.numComponents} {Ω : Set ℂ}

theorem lsuB2_inclusion_openPoint (D : PoincareTubeCoordinates K j Ω)
    (hinside : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (v, z) ∈ Set.range C.inclusion)
    {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω) :
    C.inclusion (D.openPoint q) = D.point (normalTubeCylinderProjection q) := by
  obtain ⟨h1, h2, h3⟩ := lsuB2_projection_mem hq
  exact Function.invFun_eq (hinside _ (subset_closure h1) _ h2 h3)

theorem lsuB2_projection_source (D : PoincareTubeCoordinates K j Ω)
    {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω) :
    normalTubeCylinderProjection q ∈ (smoothDensity_productChart D).source := by
  obtain ⟨h1, h2, h3⟩ := lsuB2_projection_mem hq
  exact smoothDensity_product_source D ⟨subset_closure h1, by simpa using h3⟩

theorem lsuB2_openPoint_smooth (D : PoincareTubeCoordinates K j Ω)
    (hinside : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (v, z) ∈ Set.range C.inclusion) :
    ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) ∞ D.openPoint (normalTubeCylinderDomain Ω) := by
  let _ := N.ambientCharts
  have h1 : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q => D.point (normalTubeCylinderProjection q)) (normalTubeCylinderDomain Ω) :=
    (smoothDensity_point_smooth D).comp smoothDensity_projection_smooth.contMDiff.contMDiffOn
      (fun q hq => lsuB2_projection_source D hq)
  exact (smoothDensity_inverseInterior_smooth (N := N)).comp h1 (fun q hq => by
    obtain ⟨h1, h2, h3⟩ := lsuB2_projection_mem hq
    exact hinside _ (subset_closure h1) _ h2 h3)

theorem lsuB2_point_inj (D : PoincareTubeCoordinates K j Ω) {p : ℂ × ℂ}
    (hp : p ∈ (smoothDensity_productChart D).source) :
    letI := N.ambientCharts
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p) := by
  let _ := N.ambientCharts
  let _ := N.componentCharts j
  set a := (N.tube j).productChart D.center with ha
  have hΦ : ∀ x, smoothDensity_productChart D x = D.point x := fun _ => rfl
  have hp1 : p.1 ∈ D.chart.target := by
    have h := hp
    simp only [smoothDensity_productChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source, Set.mem_inter_iff, Set.mem_prod] at h
    exact h.1.1
  have hp2 : (D.chart.symm p.1, p.2) ∈ a.source := by
    have h := hp
    simp only [smoothDensity_productChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source, Set.mem_inter_iff, Set.mem_prod] at h
    exact h.2
  have hpt : D.point p = a (D.chart.symm p.1, p.2) := rfl
  have hat : D.point p ∈ a.target := by rw [hpt]; exact a.map_source hp2
  have hai : a.symm (D.point p) = (D.chart.symm p.1, p.2) := by rw [hpt]; exact a.left_inv hp2
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) a.symm (D.point p) :=
    (((N.tube j).smooth_product_inv D.center).contMDiffAt
      (a.open_target.mem_nhds hat)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.chart (a.symm (D.point p)).1 := by
    rw [hai]
    exact ((D.holo _ (D.chart.map_target hp1)).mdifferentiableAt
      (D.chart.open_source.mem_nhds (D.chart.map_target hp1))).restrictScalars ℝ
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => D.chart (a.symm y).1) (D.point p) :=
    MDifferentiableAt.comp (D.point p) hc
      (mdifferentiableAt_fst.comp (D.point p) h1)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => (a.symm y).2) (D.point p) :=
    mdifferentiableAt_snd.comp (D.point p) h1
  have h4 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
      (fun y => (D.chart (a.symm y).1, (a.symm y).2)) (D.point p) := h2.prodMk_space h3
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point p :=
    ((smoothDensity_point_smooth D).contMDiffAt
      ((smoothDensity_productChart D).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have heq : ((fun y => (D.chart (a.symm y).1, (a.symm y).2)) ∘ D.point) =ᶠ[nhds p] id := by
    filter_upwards [(smoothDensity_productChart D).open_source.mem_nhds hp] with x hx
    exact (smoothDensity_productChart D).left_inv hx
  have h6 := mfderiv_comp p h4 h5
  rw [heq.mfderiv_eq, mfderiv_id] at h6
  intro v w hvw
  have h7 := congrArg (fun L => L v) h6
  have h8 := congrArg (fun L => L w) h6
  simp only [ContinuousLinearMap.comp_apply] at h7 h8
  rw [hvw] at h7
  exact h7.trans h8.symm

theorem lsuB2_projection_deriv_inj (q : NormalTubeCylinder) :
    Function.Injective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ)
      normalTubeCylinderProjection q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := (smoothDensity_projection_deriv q v).symm.trans hv
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h3 : (normalTubeCylinderProjection q).2 ≠ 0 := Complex.exp_ne_zero _
  simp only at h1 h2
  have h4 := (mul_eq_zero.1 h2).resolve_left h3
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.im h1
  have r3 := congrArg Complex.re h4
  have r4 := congrArg Complex.im h4
  simp at r1 r2 r3 r4
  apply PiLp.ext
  intro i
  fin_cases i
  · exact r1
  · exact r2
  · exact r3
  · exact r4

theorem lsuB2_openPoint_deriv_inj (D : PoincareTubeCoordinates K j Ω)
    (hinside : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (v, z) ∈ Set.range C.inclusion)
    (hΩ : IsOpen Ω) {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω) :
    Function.Injective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q) := by
  let _ := N.ambientCharts
  have hop := lsuB2_domain_open hΩ
  have hnhds : normalTubeCylinderDomain Ω ∈ nhds q := hop.mem_nhds hq
  have hOd : MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q :=
    ((lsuB2_openPoint_smooth D hinside).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hId : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion (D.openPoint q) :=
    ((smoothDensity_inclusion_holo (N := N)) _).restrictScalars ℝ
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point (normalTubeCylinderProjection q) :=
    ((smoothDensity_point_smooth D).contMDiffAt ((smoothDensity_productChart D).open_source.mem_nhds
      (lsuB2_projection_source D hq))).mdifferentiableAt (by simp)
  have hπd : MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ)
      normalTubeCylinderProjection q :=
    smoothDensity_projection_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have heq : (C.inclusion ∘ D.openPoint) =ᶠ[nhds q] (D.point ∘ normalTubeCylinderProjection) :=
    Filter.eventually_of_mem hnhds fun x hx => lsuB2_inclusion_openPoint D hinside hx
  have h1 := mfderiv_comp q hId hOd
  have h2 := mfderiv_comp q hPd hπd
  have h3 := heq.mfderiv_eq (I := 𝓘(ℝ, NormalTubeCylinder)) (I' := 𝓘(ℝ, ℂ × ℂ))
  have h4 : Function.Injective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ)
      (C.inclusion ∘ D.openPoint) q) := by
    rw [h3, h2]
    exact (lsuB2_point_inj D (lsuB2_projection_source D hq)).comp (lsuB2_projection_deriv_inj q)
  rw [h1] at h4
  exact Function.Injective.of_comp h4
end openPointFacts

variable {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

section coveringFacts

/-- Change of variables along an injective differentiable map from the cylinder. -/
theorem lsuB2_lintegral_image {V : Set NormalTubeCylinder} (hV : MeasurableSet V)
    {Ψ : NormalTubeCylinder → X} (hinj : Set.InjOn Ψ V)
    (hd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q)
    (hfin : Module.finrank ℝ E = 4) {J : NormalTubeCylinder → ℝ}
    (hJ : AEMeasurable J (volume.restrict V))
    (hJe : ∀ q ∈ V, smoothDensity_jacobian E (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis Ψ q = J q)
    (h : X → ℝ≥0∞) :
    MeasurableSet (Ψ '' V) ∧ ∫⁻ q in V, ENNReal.ofReal (J q) * h (Ψ q) =
      ∫⁻ x in Ψ '' V, h x ∂(riemannianVolume 𝓘(ℝ, E) X) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hc : ContinuousOn Ψ V := fun q hq => (hd q hq).continuousAt.continuousWithinAt
  have hb : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.addHaar =
      (volume : Measure NormalTubeCylinder) := (EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume
  have hvol : ∀ A ⊆ V, MeasurableSet A → riemannianVolume 𝓘(ℝ, E) X (Ψ '' A) =
      ∫⁻ q in A, ENNReal.ofReal (J q) := by
    intro A hAV hA
    rw [smoothDensity_volume_image_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (finCongr hfin) hA (hinj.mono hAV) (fun q hq => hd q (hAV hq)), hb]
    exact setLIntegral_congr_fun hA (fun q hq => by rw [hJe q (hAV hq)])
  set μ := (volume.restrict V).withDensity (fun q => ENNReal.ofReal (J q)) with hμ
  have hme : MeasurableEmbedding (V.domRestrict Ψ) := hc.measurableEmbedding hV hinj
  have hrange : Set.range (V.domRestrict Ψ) = Ψ '' V := by
    ext x; simp
  have himg : MeasurableSet (Ψ '' V) := hrange ▸ hme.measurableSet_range
  have hmap : (Measure.comap (Subtype.val : V → NormalTubeCylinder) μ).map (V.domRestrict Ψ) =
      (riemannianVolume 𝓘(ℝ, E) X).restrict (Ψ '' V) := by
    ext A hA
    rw [Measure.map_apply hme.measurable hA, Measure.restrict_apply hA,
      comap_subtype_coe_apply hV]
    set S : Set NormalTubeCylinder := Subtype.val '' (V.domRestrict Ψ ⁻¹' A) with hS
    have hSm : MeasurableSet S := hV.subtype_image (hme.measurable hA)
    have hSV : S ⊆ V := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hSi : Ψ '' S = A ∩ Ψ '' V := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨hx, x.1, x.2, rfl⟩
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨⟨x, hx⟩, hy, rfl⟩, rfl⟩
    rw [hμ, withDensity_apply _ hSm, Measure.restrict_restrict hSm, Set.inter_eq_left.2 hSV,
      ← hvol S hSV hSm, hSi]
  refine ⟨himg, ?_⟩
  have hμV : μ.restrict V = μ := by
    rw [hμ, restrict_withDensity hV, Measure.restrict_restrict hV, Set.inter_self]
  calc ∫⁻ q in V, ENNReal.ofReal (J q) * h (Ψ q) = ∫⁻ q, h (Ψ q) ∂μ :=
        (lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hJ.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).symm
    _ = ∫⁻ q : V, h (Ψ q) ∂(Measure.comap (Subtype.val : V → NormalTubeCylinder) μ) := by
        rw [← (MeasurableEmbedding.subtype_coe hV).lintegral_map (fun q => h (Ψ q)),
          map_comap_subtype_coe hV, hμV]
    _ = ∫⁻ x, h x ∂((Measure.comap (Subtype.val : V → NormalTubeCylinder) μ).map
          (V.domRestrict Ψ)) := (hme.lintegral_map _).symm
    _ = _ := by rw [hmap]

open scoped Pointwise in
/-- A set on which the covering is injective has at most the energy of its image. -/
theorem lsuB2_measure_le_energyMeasure [MeasurableSpace M] [BorelSpace M] (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {f : X → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ f)
    (heq : ∀ (g : G) (x : X), f (g • x) = ρ g (f x))
    {A : Set X} (hA : MeasurableSet A) (hinj : Set.InjOn proj A) {T : Set M}
    (hT : ∀ x ∈ A, proj x ∈ T) :
    uvShell_liftMeasure (E := E) hf A ≤ uvShell_energyMeasure (E := E) proj F hf T := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have hcount : Countable G := ksDescent_countableGroup hproj a₀
  set ν := uvShell_liftMeasure (E := E) hf with hν
  have hiso := uvShell_deckIsometry (hproj := hproj) (hsmooth := hsmooth) (hmetric := hmetric)
  have hdiff := uvShell_deckDifferential (hproj := hproj) (hsmooth := hsmooth) (hmetric := hmetric)
  have hpres : ∀ g : G, MeasurePreserving (fun x : X => g • x) ν ν := by
    intro g
    let φ : X ≃ᵢ X := IsometryEquiv.mk' (fun x => g • x) (fun x => g⁻¹ • x)
      (fun x => smul_inv_smul g x) (hiso g)
    have hv : MeasurePreserving φ (riemannianVolume 𝓘(ℝ, E) X) (riemannianVolume 𝓘(ℝ, E) X) :=
      φ.toHomeomorph.measurePreserving_riemannianVolume (fun x v w => (hdiff g).2 x v w)
    exact uvShell_liftMeasure_preserving hf φ (ρ g) hv (heq g)
  have : MeasurableConstSMul G X := ⟨fun g => (hpres g).measurable⟩
  have : SMulInvariantMeasure G X ν :=
    ⟨fun g s hs => (hpres g).measure_preimage hs.nullMeasurableSet⟩
  have hFν : IsFundamentalDomain G F ν := hF.mono (withDensity_absolutelyContinuous _ _)
  have := hproj.isCancelSMul
  have hmeas : ∀ g : G, MeasurableSet (g • A) := fun g => hA.const_smul g
  have hdisj : Pairwise (Function.onFun Disjoint fun g : G => g • A) := by
    intro g g' hgg
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : g' • b = g • a := hab
    have h1 : proj b = proj a := by
      rw [← hproj.map_smul g' (e := b), hab', hproj.map_smul g (e := a)]
    have h2 := hinj hb ha h1
    subst h2
    exact hgg (IsCancelSMul.right_cancel _ _ b hab').symm
  rw [hFν.measure_eq_tsum A]
  have h1 : ∀ g : G, ν (g • A ∩ F) = ν.restrict F (g • A) :=
    fun g => (Measure.restrict_apply (hmeas g)).symm
  simp_rw [h1]
  rw [← measure_iUnion hdisj hmeas]
  have h2 : (⋃ g : G, g • A) ⊆ proj ⁻¹' T := by
    intro x hx
    obtain ⟨g, a, ha, rfl⟩ := Set.mem_iUnion.1 hx
    show proj (g • a) ∈ T
    rw [hproj.map_smul]
    exact hT a ha
  refine (measure_mono h2).trans ?_
  have h3 : ν.restrict F = ((riemannianVolume 𝓘(ℝ, E) X).restrict F).withDensity
      (fun point => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hf point)) :=
    restrict_withDensity' F _
  rw [h3]
  exact Measure.le_map_apply hproj.continuous.aemeasurable T

end coveringFacts

section liftFacts

theorem lsuB2_metric_congr (K : C.PoincareKahler P) {m m' : M} (h : m = m') {a b a' b' : E}
    (ha : a = a') (hb : b = b') :
    (K.openData.pair.metric.inner m : E →L[ℝ] E →L[ℝ] ℝ) a b =
      (K.openData.pair.metric.inner m' : E →L[ℝ] E →L[ℝ] ℝ) a' b' := by
  subst h ha hb; rfl

theorem lsuB2_lift_deriv (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    {W : Set NormalTubeCylinder} (hW : IsOpen W) {φ : NormalTubeCylinder → M}
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ W)
    (hΨ : ∀ q ∈ W, proj (Ψ q) = φ q) {q : NormalTubeCylinder} (hq : q ∈ W)
    (v : NormalTubeCylinder) :
    (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj (Ψ q)
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)) =
      (show E from mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) φ q v) := by
  have hnhds := hW.mem_nhds hq
  have hd : MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q :=
    (hΨs.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  have hp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) proj (Ψ q) :=
    (hsmooth (Ψ q)).mdifferentiableAt one_ne_zero
  have heq : (proj ∘ Ψ) =ᶠ[nhds q] φ := Filter.eventually_of_mem hnhds hΨ
  have h1 := mfderiv_comp q hp hd
  have h2 := heq.mfderiv_eq (I := 𝓘(ℝ, NormalTubeCylinder)) (I' := 𝓘(ℝ, E))
  exact congrArg (fun L => L v) (h1.symm.trans h2)

theorem lsuB2_lift_bijective (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hfin : Module.finrank ℝ E = 4)
    {W : Set NormalTubeCylinder} (hW : IsOpen W) {φ : NormalTubeCylinder → M}
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ W)
    (hΨ : ∀ q ∈ W, proj (Ψ q) = φ q) {q : NormalTubeCylinder} (hq : q ∈ W)
    (hφ : Function.Injective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) φ q)) :
    Function.Bijective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q) := by
  let L : NormalTubeCylinder →ₗ[ℝ] E :=
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q : NormalTubeCylinder →L[ℝ] E).toLinearMap
  have hinj : Function.Injective L := by
    intro v w hvw
    apply hφ
    have h1 := lsuB2_lift_deriv hsmooth hW hΨs hΨ hq v
    have h2 := lsuB2_lift_deriv hsmooth hW hΨs hΨ hq w
    have h3 : (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v) =
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w) := hvw
    rw [h3] at h1
    exact h1.symm.trans h2
  have hrank : Module.finrank ℝ NormalTubeCylinder = Module.finrank ℝ E := by
    rw [hfin]; simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

theorem lsuB2_metric_lift {K : C.PoincareKahler P}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (normalTubeCylinderDomain Ω))
    (hΨ : ∀ q ∈ normalTubeCylinderDomain Ω, proj (Ψ q) = D.openPoint q)
    {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω) (v w : NormalTubeCylinder) :
    inner ℝ (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v)
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w) =
      K.openData.pair.metric.inner (D.openPoint q)
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q v)
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q w) := by
  have hop := lsuB2_domain_open D.isOpen_base
  exact (hmetric (Ψ q) _ _).trans (lsuB2_metric_congr K (hΨ q hq)
    (lsuB2_lift_deriv hsmooth hop hΨs hΨ hq v) (lsuB2_lift_deriv hsmooth hop hΨs hΨ hq w))

/-- The frame of the logarithmic cylinder as a basis. -/
def lsuB2_frameBasis : Module.Basis (Fin 4) ℝ NormalTubeCylinder :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul (fun i => if i = 2 then -1 else 1)

theorem lsuB2_frameBasis_apply (i : Fin 4) : lsuB2_frameBasis i = poincareTubeFrame i := by
  unfold lsuB2_frameBasis poincareTubeFrame
  rw [Module.Basis.unitsSMul_apply]
  ext k
  by_cases h : i = 2 <;> by_cases h' : k = i <;> simp [h, h', Units.smul_def]
  subst h; simp [h']

theorem lsuB2_trace_eq {K : C.PoincareKahler P}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (normalTubeCylinderDomain Ω))
    (hΨ : ∀ q ∈ normalTubeCylinderDomain Ω, proj (Ψ q) = D.openPoint q)
    {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q))
    (b : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) (Ψ q))) :
    ∑ i : Fin 4, ∑ k : Fin 4, (D.shellMetric q)⁻¹ i k *
      b (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q (poincareTubeFrame i))
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q (poincareTubeFrame k)) =
      TauCeti.bilinFormTrace b := by
  let L : NormalTubeCylinder →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ q) :=
    (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q).toLinearMap
  let e : NormalTubeCylinder ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ q) := LinearEquiv.ofBijective L hbij
  let β : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) (Ψ q)) := lsuB2_frameBasis.map e
  have hβ : ∀ i, β i = mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q (poincareTubeFrame i) := by
    intro i
    rw [← lsuB2_frameBasis_apply]
    rfl
  have hgram : D.shellMetric q = Matrix.gram ℝ β := by
    ext i k
    rw [Matrix.gram_apply, hβ, hβ]
    exact (lsuB2_metric_lift hsmooth hmetric D hΨs hΨ hq _ _).symm
  rw [TauCeti.bilinFormTrace_eq_sum_inv_gram b β, hgram]
  simp_rw [hβ]

theorem lsuB2_jacobian_eq {K : C.PoincareKahler P}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (normalTubeCylinderDomain Ω))
    (hΨ : ∀ q ∈ normalTubeCylinderDomain Ω, proj (Ψ q) = D.openPoint q)
    {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω) :
    smoothDensity_jacobian E (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis Ψ q =
      Real.sqrt (D.shellMetric q).det := by
  rw [← smoothDensity_shell_jacobian D q]
  unfold smoothDensity_jacobian
  congr 2
  ext i k
  exact lsuB2_metric_lift hsmooth hmetric D hΨs hΨ hq _ _

theorem lsuB2_shell_det_continuousOn {K : C.PoincareKahler P} {j : Fin B.numComponents}
    {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    (hinside : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (v, z) ∈ Set.range C.inclusion) :
    ContinuousOn (fun q => Real.sqrt (D.shellMetric q).det) (normalTubeCylinderDomain Ω) := by
  refine Real.continuous_sqrt.comp_continuousOn ?_
  refine (continuous_id.matrix_det).comp_continuousOn (continuousOn_pi.2 fun i =>
    continuousOn_pi.2 fun k => ?_)
  exact (smoothDensity_pullbackMetric_smooth K.openData.pair.metric
    (lsuB2_domain_open D.isOpen_base) (lsuB2_openPoint_smooth D hinside)
    (poincareTubeFrame i) (poincareTubeFrame k)).continuousOn

end liftFacts

section shiftFacts

/-- One turn of the logarithmic angle. -/
def lsuB2_shift : NormalTubeCylinder := EuclideanSpace.single 3 (2 * Real.pi)

theorem lsuB2_point_shift (p : ℂ) (t θ : ℝ) :
    normalTubeCylinderPoint p t (θ + 2 * Real.pi) =
      normalTubeCylinderPoint p t θ + lsuB2_shift := by
  ext i
  fin_cases i <;> simp [normalTubeCylinderPoint, lsuB2_shift]

theorem lsuB2_projection_shift (q : NormalTubeCylinder) :
    normalTubeCylinderProjection (q + lsuB2_shift) = normalTubeCylinderProjection q := by
  have h0 : (q + lsuB2_shift) 0 = q 0 := by simp [lsuB2_shift]
  have h1 : (q + lsuB2_shift) 1 = q 1 := by simp [lsuB2_shift]
  have h2 : (q + lsuB2_shift) 2 = q 2 := by simp [lsuB2_shift]
  have h3 : (q + lsuB2_shift) 3 = q 3 + 2 * Real.pi := by simp [lsuB2_shift]
  unfold normalTubeCylinderProjection
  rw [h0, h1, h2, h3]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

theorem lsuB2_domain_shift {Ω : Set ℂ} {q : NormalTubeCylinder}
    (hq : q ∈ normalTubeCylinderDomain Ω) : q + lsuB2_shift ∈ normalTubeCylinderDomain Ω := by
  refine ⟨?_, ?_⟩
  · show (normalTubeCylinderProjection (q + lsuB2_shift)).1 ∈ Ω
    rw [lsuB2_projection_shift]
    exact hq.1
  · have h2 : (q + lsuB2_shift) 2 = q 2 := by simp [lsuB2_shift]
    show 0 < (q + lsuB2_shift) 2
    rw [h2]; exact hq.2

/-- The lift changes by a deck transformation after one turn. -/
theorem lsuB2_deck (hproj : IsQuotientCoveringMap proj G) {Ω : Set ℂ} (hconv : Convex ℝ Ω)
    (hne : (normalTubeCylinderDomain Ω).Nonempty) {φ : NormalTubeCylinder → M}
    (hφ : ∀ q, φ (q + lsuB2_shift) = φ q) {Ψ : NormalTubeCylinder → X}
    (hΨc : ContinuousOn Ψ (normalTubeCylinderDomain Ω))
    (hΨ : ∀ q ∈ normalTubeCylinderDomain Ω, proj (Ψ q) = φ q) :
    ∃ g : G, ∀ q ∈ normalTubeCylinderDomain Ω, Ψ (q + lsuB2_shift) = g • Ψ q := by
  obtain ⟨q₀, hq₀⟩ := hne
  have h1 : proj (Ψ (q₀ + lsuB2_shift)) = proj (Ψ q₀) := by
    rw [hΨ _ (lsuB2_domain_shift hq₀), hΨ _ hq₀, hφ]
  obtain ⟨g, hg⟩ := hproj.apply_eq_iff_mem_orbit.1 h1
  have := hproj.toContinuousConstSMul
  refine ⟨g, fun q hq => ?_⟩
  have h2 : ContinuousOn (fun q => Ψ (q + lsuB2_shift)) (normalTubeCylinderDomain Ω) :=
    hΨc.comp (continuous_id.add continuous_const).continuousOn
      (fun q hq => lsuB2_domain_shift hq)
  exact hproj.isCoveringMap.eqOn_of_comp_eqOn (lsuB2_domain_convex hconv).isPreconnected h2
    (hΨc.const_smul g) (fun x hx => by
      show proj (Ψ (x + lsuB2_shift)) = proj (g • Ψ x)
      rw [hproj.map_smul, hΨ _ (lsuB2_domain_shift hx), hΨ _ hx, hφ]) hq₀ hg.symm hq

theorem lsuB2_comp_locallyLipschitz {W : Set NormalTubeCylinder} (hW : IsOpen W)
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ W) {f : X → Z}
    (hlip : ∀ x : X, ∃ (W : Set X) (L : NNReal), IsOpen W ∧ x ∈ W ∧ LipschitzOnWith L f W) :
    ∀ q ∈ W, ∃ (V : Set NormalTubeCylinder) (L : NNReal), IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧
      LipschitzOnWith L (fun q => f (Ψ q)) V := by
  intro q hq
  obtain ⟨W', L, hW'o, hqW', hL⟩ := hlip (Ψ q)
  obtain ⟨r, hr, C', hC⟩ := TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
    (hΨs.contMDiffAt (hW.mem_nhds hq))
  refine ⟨(W ∩ Ψ ⁻¹' W') ∩ Metric.ball q r, L * C',
    (hΨs.continuousOn.isOpen_inter_preimage hW hW'o).inter Metric.isOpen_ball,
    ⟨⟨hq, hqW'⟩, Metric.mem_ball_self hr⟩, fun x hx => hx.1.1, ?_⟩
  exact hL.comp (hC.mono Set.inter_subset_right) (fun x hx => hx.1.2)

end shiftFacts

section energyFacts

theorem lsuB2_density_eq [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {K : C.PoincareKahler P}
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (normalTubeCylinderDomain Ω))
    (hΨ : ∀ q ∈ normalTubeCylinderDomain Ω, proj (Ψ q) = D.openPoint q)
    {v : X → Z} (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ v)
    {f : NormalTubeCylinderSection Ω Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    {r : ℝ} {q : NormalTubeCylinder} (hq : q ∈ normalTubeCylinderDomain Ω)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q))
    (hq1 : ∀ v' w' : NormalTubeCylinder,
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form q v' w' =
        (ksPullbackTensor 𝓘(ℝ, E) hv).form (Ψ q)
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q v')
          (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q w'))
    (hq2 : ((D.shellVolume r 0).rnDeriv (poincareTubeReferenceMeasure Ω) q).toReal =
      Real.sqrt (D.shellMetric q).det) :
    D.shellEnergyDensity r 0 hf q =
      Real.sqrt (D.shellMetric q).det * ksEnergyDensity 𝓘(ℝ, E) hv (Ψ q) := by
  have h := lsuB2_trace_eq hsmooth hmetric D hΨs hΨ hq hbij
    ((ksPullbackTensor 𝓘(ℝ, E) hv).form (Ψ q))
  have h' : ∑ i : Fin 4, ∑ k : Fin 4, (D.shellMetric q)⁻¹ i k *
      (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form q (poincareTubeFrame i)
        (poincareTubeFrame k) = ksEnergyDensity 𝓘(ℝ, E) hv (Ψ q) := by
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      congrArg (fun z => (D.shellMetric q)⁻¹ i k * z) (hq1 _ _)
  rw [← h', ← hq2]
  unfold PoincareTubeCoordinates.shellEnergyDensity
  rfl

theorem lsuB2_energy_le [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    {v : X → Z} (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ v)
    (hlip : ∀ x : X, ∃ (W : Set X) (L : NNReal), IsOpen W ∧ x ∈ W ∧ LipschitzOnWith L v W)
    (hequiv : ∀ (g : G) (x : X), v (g • x) = ρ g (v x))
    {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    (hinside : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (v, z) ∈ Set.range C.inclusion)
    {Ψ : NormalTubeCylinder → X}
    (hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (normalTubeCylinderDomain Ω))
    (hΨ : ∀ q ∈ normalTubeCylinderDomain Ω, proj (Ψ q) = D.openPoint q)
    (hfin : Module.finrank ℝ E = 4)
    {f : NormalTubeCylinderSection Ω Z} (hfv : ∀ q, f.lift q = v (Ψ q))
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    {r : ℝ} (hrp : r ≤ D.patchRadius) {V : Set NormalTubeCylinder}
    (hV : V ⊆ poincareTubeShellChart Ω r 0) (hVm : MeasurableSet V) :
    ∫⁻ q in V, ENNReal.ofReal (D.shellEnergyDensity r 0 hf q)
        ∂(poincareTubeReferenceMeasure Ω) ≤
      uvShell_energyMeasure (E := E) proj F hv
        (C.inclusion ⁻¹' (D.point '' (normalTubeCylinderProjection '' V))) := by
  have hΩ := D.isOpen_base
  have hop := lsuB2_domain_open hΩ
  have hφs := lsuB2_openPoint_smooth D hinside
  have hbij : ∀ q ∈ normalTubeCylinderDomain Ω,
      Function.Bijective (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) Ψ q) := fun q hq =>
    lsuB2_lift_bijective hsmooth hfin hop hΨs hΨ hq (lsuB2_openPoint_deriv_inj D hinside hΩ hq)
  have hVW : V ⊆ normalTubeCylinderDomain Ω := hV.trans lsuB2_shellChart_subset
  have htens := lsu_tensor_transfer hv hlip hop hΨs hbij hf (fun q _ => hfv q)
  have hri : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      D.point (v, z) ∈ Set.range C.inclusion := fun v hv z hz hzr =>
    hinside v hv z hz (hzr.trans_le (hrp.trans D.patchRadius_lt_one.le))
  have hinj := (smoothDensity_openPoint_smooth_injOn D hrp hri 0).2
  have hvd := smoothDensity_shell_volume_density D (hφs.mono lsuB2_shellChart_subset) hinj
  have hΨinj : Set.InjOn Ψ V := fun a ha b hb hab => hinj (hV ha) (hV hb) (by
    rw [← hΨ a (hVW ha), ← hΨ b (hVW hb), hab])
  have hprojinj : Set.InjOn proj (Ψ '' V) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hΨ a (hVW ha), hΨ b (hVW hb)] at hab
    rw [hinj (hV ha) (hV hb) hab]
  have hJm : AEMeasurable (fun q => Real.sqrt (D.shellMetric q).det)
      ((volume : Measure NormalTubeCylinder).restrict V) :=
    ((lsuB2_shell_det_continuousOn D hinside).mono hVW).aemeasurable hVm
  obtain ⟨himg, hint⟩ := lsuB2_lintegral_image hVm hΨinj
    (fun q hq => (hΨs.contMDiffAt (hop.mem_nhds (hVW hq))).mdifferentiableAt one_ne_zero)
    hfin hJm (fun q hq => lsuB2_jacobian_eq hsmooth hmetric D hΨs hΨ (hVW hq))
    (fun x => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hv x))
  have hrestr : (poincareTubeReferenceMeasure Ω).restrict V = volume.restrict V := by
    unfold poincareTubeReferenceMeasure
    rw [Measure.restrict_restrict hVm, Set.inter_eq_left.2 hVW]
  have hae : ∀ᵐ q ∂((volume : Measure NormalTubeCylinder).restrict V),
      ENNReal.ofReal (D.shellEnergyDensity r 0 hf q) =
        ENNReal.ofReal (Real.sqrt (D.shellMetric q).det) *
          ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hv (Ψ q)) := by
    have h1 := ae_mono (Measure.restrict_mono hVW le_rfl) htens
    have h2 : ∀ᵐ q ∂((volume : Measure NormalTubeCylinder).restrict V),
        ((D.shellVolume r 0).rnDeriv (poincareTubeReferenceMeasure Ω) q).toReal =
          Real.sqrt (D.shellMetric q).det := by
      rw [← hrestr]; exact ae_mono (Measure.restrict_mono hV le_rfl) hvd
    filter_upwards [h1, h2, ae_restrict_mem hVm] with q hq1 hq2 hq3
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      lsuB2_density_eq hsmooth hmetric D hΨs hΨ hv hf (hVW hq3) (hbij q (hVW hq3)) hq1 hq2]
  have hlm : ∫⁻ x in Ψ '' V, ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, E) hv x)
      ∂(riemannianVolume 𝓘(ℝ, E) X) = uvShell_liftMeasure (E := E) hv (Ψ '' V) :=
    (withDensity_apply _ himg).symm
  rw [hrestr, lintegral_congr_ae hae, hint, hlm]
  refine lsuB2_measure_le_energyMeasure K hproj hsmooth hmetric hF hv hequiv himg hprojinj ?_
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
  rw [hΨ q (hVW hq)]
  exact (lsuB2_inclusion_openPoint D hinside (hVW hq)).symm

end energyFacts

/-- B2: lift of a smooth-point patch to the covering, the section on the logarithmic cylinder,
and comparison of its energy with the energy measure of the section. -/
theorem lsu_lift_energy [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (hinside : ∀ v ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (v, z) ∈ Set.range C.inclusion) :
    ∃ (f : NormalTubeCylinderSection Ω Z) (g : G) (Ψ : NormalTubeCylinder → X)
      (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift),
      f.monodromy = ρ g ∧ ContinuousOn f.lift (normalTubeCylinderDomain Ω) ∧
      ContinuousOn Ψ (normalTubeCylinderDomain Ω) ∧
      (∀ q ∈ normalTubeCylinderDomain Ω,
        C.inclusion (proj (Ψ q)) = D.point (normalTubeCylinderProjection q)) ∧
      (∀ p ∈ Ω, ∀ t > 0, ∀ θ : ℝ, Ψ (normalTubeCylinderPoint p t (θ + 2 * Real.pi)) =
        g • Ψ (normalTubeCylinderPoint p t θ)) ∧
      ∀ r : ℝ, 0 < r → r ≤ D.patchRadius →
        ∀ V ⊆ poincareTubeShellChart Ω r 0, MeasurableSet V →
          ∫⁻ q in V, ENNReal.ofReal (D.shellEnergyDensity r 0 hf q)
              ∂(poincareTubeReferenceMeasure Ω) ≤
            uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy
              (C.inclusion ⁻¹' (D.point '' (normalTubeCylinderProjection '' V))) := by
  classical
  have hΩ := D.isOpen_base
  have hop := lsuB2_domain_open hΩ
  obtain ⟨p₀, hp₀⟩ := hne
  have hnee : (normalTubeCylinderDomain Ω).Nonempty := ⟨_, lsuB2_point_mem hp₀ one_pos 0⟩
  have hφs := lsuB2_openPoint_smooth D hinside
  obtain ⟨Ψ, hΨc, hΨ⟩ := lsuB2_exists_lift hproj.isCoveringMap hproj.surjective hop
    (lsuB2_domain_convex hconv) hnee hφs.continuousOn
  have hφ1 : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 D.openPoint
      (normalTubeCylinderDomain Ω) := hφs.of_le (by norm_num)
  have hΨs : ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 Ψ (normalTubeCylinderDomain Ω) :=
    ContMDiffOn.of_comp_isLocalDiffeomorph hsmooth hΨc (hφ1.congr hΨ)
  have hfin : Module.finrank ℝ E = 4 := smoothDensity_model_finrank N (D.openPoint 0)
  have hshift : ∀ q, D.openPoint (q + lsuB2_shift) = D.openPoint q := fun q => by
    unfold PoincareTubeCoordinates.openPoint; rw [lsuB2_projection_shift]
  obtain ⟨g, hg⟩ := lsuB2_deck hproj hconv hnee hshift hΨc hΨ
  have huK : IsKSHarmonicOn 𝓘(ℝ, E) Set.univ (u.lift : X → Z) := hu
  have hlip : ∀ x : X, ∃ (W : Set X) (L : NNReal), IsOpen W ∧ x ∈ W ∧
      LipschitzOnWith L (u.lift : X → Z) W := fun x => by
    obtain ⟨W, L, h1, h2, -, h3⟩ :=
      IsKSHarmonicOn.locallyLipschitzOn 𝓘(ℝ, E) huK x (Set.mem_univ x)
    exact ⟨W, L, h1, h2, h3⟩
  have hequiv : ∀ (g : G) (x : X), (u.lift : X → Z) (g • x) = ρ g ((u.lift : X → Z) x) :=
    fun g x => u.map_smul' g x
  have htw : ∀ p ∈ Ω, ∀ t > 0, ∀ θ : ℝ,
      Ψ (normalTubeCylinderPoint p t (θ + 2 * Real.pi)) =
        g • Ψ (normalTubeCylinderPoint p t θ) := fun p hp t ht θ => by
    rw [lsuB2_point_shift]; exact hg _ (lsuB2_point_mem hp ht θ)
  let f : NormalTubeCylinderSection Ω Z :=
    ⟨fun q => (u.lift : X → Z) (Ψ q), ρ g, fun p hp t ht θ => by
      show (u.lift : X → Z) (Ψ _) = _
      rw [htw p hp t ht θ]; exact hequiv g _⟩
  have hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω)
      f.lift := hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, NormalTubeCylinder) hop
        (lsuB2_comp_locallyLipschitz hop hΨs hlip)
  have huc : Continuous (u.lift : X → Z) := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨W, L, h1, h2, h3⟩ := hlip x
    exact h3.continuousOn.continuousAt (h1.mem_nhds h2)
  refine ⟨f, g, Ψ, hf, rfl, huc.comp_continuousOn hΨc, hΨc, fun q hq => by
    rw [hΨ q hq]; exact lsuB2_inclusion_openPoint D hinside hq, htw, ?_⟩
  intro r hr hrp V hV hVm
  exact lsuB2_energy_le K hproj hsmooth hmetric hF huK.hasLocallyFiniteKSEnergy hlip hequiv D
    hinside hΨs hΨ hfin (fun _ => rfl) hf hrp hV hVm

end PartB2

section PartB3
/-- The linear coordinates `((p,t),θ)` on the cylinder. -/
def lsuB3_coordLin : ((ℂ × ℝ) × ℝ) ≃ₗ[ℝ] NormalTubeCylinder where
  toFun x := normalTubeCylinderPoint x.1.1 x.1.2 x.2
  map_add' x y := by
    ext i; fin_cases i <;> simp [normalTubeCylinderPoint]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [normalTubeCylinderPoint]
  invFun q := ((⟨q 0, q 1⟩, q 2), q 3)
  left_inv x := by
    simp [normalTubeCylinderPoint]
  right_inv q := by
    ext i; fin_cases i <;> simp [normalTubeCylinderPoint]

def lsuB3_coord : ((ℂ × ℝ) × ℝ) ≃L[ℝ] NormalTubeCylinder :=
  lsuB3_coordLin.toContinuousLinearEquiv

theorem lsuB3_coord_apply (p : ℂ) (t θ : ℝ) :
    lsuB3_coord ((p, t), θ) = normalTubeCylinderPoint p t θ := rfl

theorem lsuB3_coord_mp : MeasurePreserving (lsuB3_coord : ((ℂ × ℝ) × ℝ) → NormalTubeCylinder)
    volume volume := by
  have h1 : MeasurePreserving (fun x : (ℂ × ℝ) × ℝ => (![x.1.1.re, x.1.1.im, x.1.2, x.2] : Fin 4 → ℝ))
      volume volume := by
    refine ⟨?_, ?_⟩
    · refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact Complex.measurable_re.comp (measurable_fst.comp measurable_fst)
      · exact Complex.measurable_im.comp (measurable_fst.comp measurable_fst)
      · exact measurable_snd.comp measurable_fst
      · exact measurable_snd
    · symm
      refine Measure.pi_eq fun s hs => ?_
      have hm : Measurable (fun x : (ℂ × ℝ) × ℝ =>
          (![x.1.1.re, x.1.1.im, x.1.2, x.2] : Fin 4 → ℝ)) := by
        refine measurable_pi_iff.2 fun i => ?_
        fin_cases i
        · exact Complex.measurable_re.comp (measurable_fst.comp measurable_fst)
        · exact Complex.measurable_im.comp (measurable_fst.comp measurable_fst)
        · exact measurable_snd.comp measurable_fst
        · exact measurable_snd
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
      have hpre : (fun x : (ℂ × ℝ) × ℝ => (![x.1.1.re, x.1.1.im, x.1.2, x.2] : Fin 4 → ℝ)) ⁻¹'
          Set.univ.pi s = ((Complex.measurableEquivRealProd ⁻¹' (s 0 ×ˢ s 1)) ×ˢ s 2) ×ˢ s 3 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_succ, Set.mem_prod]
        simp
        tauto
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          ((hs 0).prod (hs 1)).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
      simp [Fin.prod_univ_succ, mul_assoc]
  exact (PiLp.volume_preserving_toLp (Fin 4)).comp h1

section Cylinder
variable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {f : NormalTubeCylinderSection Ω Z}

theorem lsuB3_coord_single : lsuB3_coord ((0, 0), 1) = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  rw [lsuB3_coord_apply]
  ext i; fin_cases i <;> simp [normalTubeCylinderPoint]

theorem lsuB3_constField (U : Set NormalTubeCylinder) (v : NormalTubeCylinder) :
    IsLocallyLipschitzKSVectorField 𝓘(ℝ, NormalTubeCylinder) U (fun _ => v) := by
  intro a s y hy
  refine ⟨s, self_mem_nhdsWithin, 0, ?_⟩
  have : ksVectorFieldInChart 𝓘(ℝ, NormalTubeCylinder) a (fun _ => v) = fun _ => v := by
    funext y
    simp only [ksVectorFieldInChart]
    exact congrArg (fun L : NormalTubeCylinder →L[ℝ] NormalTubeCylinder => L v) mfderiv_id
  rw [this]
  exact (LipschitzWith.const v).lipschitzOnWith

theorem lsuB3_energy_nonneg
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    ∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω),
      ∀ i, 0 ≤ normalTubeDirectionalEnergy hf i q := by
  have h := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, NormalTubeCylinder) hf
  have h' := (smoothDensity_cylinder_volume_ac.restrict (normalTubeCylinderDomain Ω)).ae_le h
  filter_upwards [h'] with q hq i
  exact hq.2 _

theorem lsuB3_energy_aemeasurable
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (i : Fin 4) :
    AEMeasurable (normalTubeDirectionalEnergy hf i)
      ((volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)) := by
  have hop : IsOpen (normalTubeCylinderDomain Ω) := hf.1
  have hsc : IsSigmaCompact (normalTubeCylinderDomain Ω) := by
    have := hop.locallyCompactSpace
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    infer_instance
  obtain ⟨K, hK, hKU⟩ := hsc
  rw [← hKU, aemeasurable_iUnion_iff]
  intro n
  have hKn : K n ⊆ normalTubeCylinderDomain Ω := hKU ▸ Set.subset_iUnion K n
  have h := ksPullbackTensor_integrableOn_compact 𝓘(ℝ, NormalTubeCylinder) hf
    (fun _ => (EuclideanSpace.single i 1 : NormalTubeCylinder))
    (fun _ => (EuclideanSpace.single i 1 : NormalTubeCylinder))
    (lsuB3_constField _ _) (lsuB3_constField _ _) (hK n) hKn
  exact h.aemeasurable.mono_ac (smoothDensity_cylinder_volume_ac.restrict (K n))

theorem lsuB3_sqrt_sq (x : ℝ) : (ENNReal.ofReal (Real.sqrt x)) ^ 2 = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  rcases le_total 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, ENNReal.ofReal_of_nonpos h]; simp

theorem lsuB3_limsup {X : Type*} [MetricSpace X] (c : ℝ → X) {a b t L : ℝ} (hab : a < b)
    (ht : t ∈ Set.Icc a b)
    (h : Filter.Tendsto (fun h : ℝ => dist (c (t + h)) (c t) / |h|) (nhdsWithin 0 {0}ᶜ) (nhds L)) :
    Filter.limsup (fun s => edist (c s) (c t) / edist s t) (nhdsWithin t (Set.Icc a b \ {t})) =
      ENNReal.ofReal L := by
  have := tcmAux_nhdsWithin_Icc_diff_neBot hab ht
  apply Filter.Tendsto.limsup_eq
  have h1 : Filter.Tendsto (fun s : ℝ => s - t) (nhdsWithin t (Set.Icc a b \ {t}))
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun s : ℝ => s - t) (nhds t) (nhds (t - t)) :=
        (continuous_id.sub continuous_const).tendsto t
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_ne_zero.2 hs.2
  have h2 := (ENNReal.continuous_ofReal.tendsto L).comp (h.comp h1)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : s - t ≠ 0 := sub_ne_zero.2 hs.2
  simp only [Function.comp, add_sub_cancel]
  rw [ENNReal.ofReal_div_of_pos (abs_pos.2 hst), ← edist_dist, edist_dist s t, Real.dist_eq]

theorem lsuB3_circle_ae (hΩ : IsOpen Ω)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (hcont : ContinuousOn f.lift (normalTubeCylinderDomain Ω)) :
    ∀ᵐ y ∂(volume : Measure (ℂ × ℝ)).restrict (Ω ×ˢ Set.Ioi 0),
      ENNReal.ofReal (circleEnergy f.monodromy) ≤
        ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (normalTubeDirectionalEnergy hf 3
            (normalTubeCylinderPoint y.1 y.2 θ)) := by
  have hhaar : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.IsAddHaarMeasure
      ((volume : Measure ℂ).prod (volume : Measure ℝ)))
  obtain ⟨f', -, hf', h⟩ := ks_absolutelyContinuous_coordinateLines 𝓘(ℝ, NormalTubeCylinder) hf
    (F := ℂ × ℝ) 0 lsuB3_coord (Ω ×ˢ Set.Ioi 0) Set.univ (hΩ.prod isOpen_Ioi) isOpen_univ
    Set.ordConnected_univ (by
      rintro _ ⟨⟨⟨p, t⟩, θ⟩, ⟨⟨hp, ht⟩, -⟩, rfl⟩
      simp only [extChartAt_model_space_eq_id]
      refine ⟨by simp, ?_⟩
      change (_ : ℂ) ∈ Ω ∧ _
      rw [lsuB3_coord_apply]
      simpa [normalTubeCylinderPoint] using And.intro hp ht)
  have hfe := hf' hcont
  subst hfe
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  filter_upwards [h, ae_restrict_mem (hΩ.prod isOpen_Ioi).measurableSet] with y hy hyB
  obtain ⟨hac, hsp⟩ := hy
  have hp : y.1 ∈ Ω := hyB.1
  have ht : 0 < y.2 := hyB.2
  let c : ℝ → Z := fun θ => f.lift (normalTubeCylinderPoint y.1 y.2 θ)
  have hAC : IsACTwistedCircleMap f.monodromy c := by
    refine ⟨?_, ?_⟩
    · have := f.twist y.1 hp y.2 ht 0
      rw [zero_add] at this
      exact this
    · exact hac 0 (2 * Real.pi) hpi.le (Set.subset_univ _)
  refine (circleEnergy_le_twistedCircleMapEnergy f.monodromy hAC).trans (le_of_eq ?_)
  unfold twistedCircleMapEnergy
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine lintegral_congr_ae ?_
  have hsp' := ae_mono (Measure.restrict_mono
    (Set.subset_univ (Set.Icc 0 (2 * Real.pi))) (le_refl (volume : Measure ℝ))) hsp
  filter_upwards [hsp', ae_restrict_mem measurableSet_Icc] with θ hθ hmem
  have key : ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form
      ((extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).symm (lsuB3_coord (y, θ))))
      (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, NormalTubeCylinder)
        (extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).symm (lsuB3_coord (y, θ))
        (lsuB3_coord (0, 1))) =
      normalTubeDirectionalEnergy hf 3 (normalTubeCylinderPoint y.1 y.2 θ) := by
    have hd : (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, NormalTubeCylinder)
        (extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).symm (lsuB3_coord (y, θ))
        (lsuB3_coord (0, 1)) : NormalTubeCylinder) = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
      rw [← lsuB3_coord_single]
      exact congrArg (fun L : NormalTubeCylinder →L[ℝ] NormalTubeCylinder =>
        L (lsuB3_coord ((0, 0), 1))) mfderiv_id
    exact congrArg (fun v : NormalTubeCylinder =>
      ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form
        (lsuB3_coord (y, θ))) v) hd
  have h1 := lsuB3_limsup c hpi hmem hθ
  rw [h1, lsuB3_sqrt_sq]
  exact congrArg ENNReal.ofReal key

theorem lsuB3_coord_mem_domain {x : (ℂ × ℝ) × ℝ} :
    lsuB3_coord x ∈ normalTubeCylinderDomain Ω ↔ x.1.1 ∈ Ω ∧ 0 < x.1.2 := by
  obtain ⟨⟨p, t⟩, θ⟩ := x
  rw [lsuB3_coord_apply]
  simp [normalTubeCylinderDomain, normalTubeCylinderPoint]

theorem lsuB3_tonelli (hΩ : IsOpen Ω)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (hcont : ContinuousOn f.lift (normalTubeCylinderDomain Ω)) {U : Set ℂ} (hU : U ⊆ Ω)
    {a b : ℝ} (ha : 0 ≤ a) {g : ℂ × ℝ → ℝ≥0∞}
    (hg : AEMeasurable g ((volume : Measure (ℂ × ℝ)).restrict (U ×ˢ Set.Ioo a b))) :
    (∫⁻ y in U ×ˢ Set.Ioo a b, g y) * ENNReal.ofReal (circleEnergy f.monodromy) ≤
      ∫⁻ q in lsuB3_coord '' ((U ×ˢ Set.Ioo a b) ×ˢ Set.Ioo 0 (2 * Real.pi)),
        g (⟨q 0, q 1⟩, q 2) * ENNReal.ofReal (normalTubeDirectionalEnergy hf 3 q) := by
  have hemb : MeasurableEmbedding (lsuB3_coord : ((ℂ × ℝ) × ℝ) → NormalTubeCylinder) :=
    lsuB3_coord.toHomeomorph.measurableEmbedding
  rw [← lsuB3_coord_mp.setLIntegral_comp_emb hemb]
  have hsub : (U ×ˢ Set.Ioo a b) ×ˢ Set.Ioo 0 (2 * Real.pi) ⊆
      (lsuB3_coord : ((ℂ × ℝ) × ℝ) → NormalTubeCylinder) ⁻¹' normalTubeCylinderDomain Ω := by
    rintro x ⟨⟨hx1, hx2⟩, -⟩
    exact lsuB3_coord_mem_domain.2 ⟨hU hx1, lt_of_le_of_lt ha hx2.1⟩
  have hE : AEMeasurable (fun x : (ℂ × ℝ) × ℝ =>
      ENNReal.ofReal (normalTubeDirectionalEnergy hf 3 (lsuB3_coord x)))
      (((volume : Measure (ℂ × ℝ)).restrict (U ×ˢ Set.Ioo a b)).prod
        ((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 := (lsuB3_energy_aemeasurable hf 3).ennreal_ofReal
    have h2 : MeasurePreserving (lsuB3_coord : ((ℂ × ℝ) × ℝ) → NormalTubeCylinder)
        ((volume : Measure ((ℂ × ℝ) × ℝ)).restrict
          ((lsuB3_coord : ((ℂ × ℝ) × ℝ) → NormalTubeCylinder) ⁻¹' normalTubeCylinderDomain Ω))
        ((volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)) :=
      lsuB3_coord_mp.restrict_preimage hf.1.measurableSet
    exact (h1.comp_quasiMeasurePreserving h2.quasiMeasurePreserving).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hG : AEMeasurable (fun x : (ℂ × ℝ) × ℝ => g x.1)
      (((volume : Measure (ℂ × ℝ)).restrict (U ×ˢ Set.Ioo a b)).prod
        ((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi)))) :=
    hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hrw : (∫⁻ x in (U ×ˢ Set.Ioo a b) ×ˢ Set.Ioo 0 (2 * Real.pi),
      g (⟨(lsuB3_coord x) 0, (lsuB3_coord x) 1⟩, (lsuB3_coord x) 2) *
        ENNReal.ofReal (normalTubeDirectionalEnergy hf 3 (lsuB3_coord x))) =
      ∫⁻ y in U ×ˢ Set.Ioo a b, ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
        g y * ENNReal.ofReal (normalTubeDirectionalEnergy hf 3 (lsuB3_coord (y, θ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod _ (hG.mul hE)
  rw [hrw, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hsub2 : U ×ˢ Set.Ioo a b ⊆ Ω ×ˢ Set.Ioi 0 := Set.prod_mono hU
    (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha))
  have hc := ae_mono (Measure.restrict_mono hsub2 (le_refl (volume : Measure (ℂ × ℝ))))
    (lsuB3_circle_ae hΩ hf hcont)
  filter_upwards [hc] with y hy
  refine le_trans ?_ (lintegral_const_mul_le _ _)
  exact mul_le_mul_right hy _

theorem lsuB3_set_eq {U : Set ℂ} {r₀ r₁ r₂ : ℝ} (hr₀ : r₀ ≤ 1 / 4) (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (h2 : r₂ ≤ r₀) :
    poincareTubeShellChart U r₀ 0 ∩
        normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus r₁ r₂) =
      lsuB3_coord '' ((U ×ˢ Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁)) ×ˢ
        Set.Ioo 0 (2 * Real.pi)) := by
  have h20 : 0 < r₂ := h1.trans h12
  have hlog : ∀ r : ℝ, diskLogRadius r = -Real.log r := fun r => by
    rw [diskLogRadius, one_div, Real.log_inv]
  ext q
  obtain ⟨⟨⟨p, t⟩, θ⟩, rfl⟩ := lsuB3_coord.surjective q
  rw [lsuB3_coord.injective.mem_set_image, hlog, hlog]
  have hn := smoothDensity_projection_norm (lsuB3_coord ((p, t), θ))
  have ht : (lsuB3_coord ((p, t), θ)) 2 = t := rfl
  have hθ : (lsuB3_coord ((p, t), θ)) 3 = θ := rfl
  have hp : (normalTubeCylinderProjection (lsuB3_coord ((p, t), θ))).1 = p := rfl
  rw [ht] at hn
  have e1 : r₁ < Real.exp (-t) ↔ t < -Real.log r₁ := by
    rw [← Real.log_lt_iff_lt_exp h1]; constructor <;> intro h <;> linarith
  have e2 : Real.exp (-t) < r₂ ↔ -Real.log r₂ < t := by
    rw [← Real.lt_log_iff_exp_lt h20]; constructor <;> intro h <;> linarith
  simp only [poincareTubeShellChart, poincareTubeShell, Set.mem_inter_iff, Set.mem_ofPred_eq,
    lsuB3_coord_mem_domain, Set.mem_preimage, Set.mem_prod, complexAnnulus, hn, hθ, hp, e1, e2,
    Set.mem_Ioo, zero_add]
  constructor
  · rintro ⟨⟨⟨⟨hpU, ht0⟩, -, -⟩, hθ'⟩, -, h3, h4⟩
    exact ⟨⟨hpU, h4, h3⟩, hθ'⟩
  · rintro ⟨⟨hpU, h4, h3⟩, hθ'⟩
    have hr2 : r₂ < 1 := by linarith
    have ht0 : 0 < t := lt_trans (by linarith [Real.log_neg h20 hr2]) h4
    exact ⟨⟨⟨⟨hpU, ht0⟩, Real.exp_pos _, (e2.2 h4).trans_le h2⟩, hθ'⟩, hpU, h3, h4⟩

end Cylinder

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

theorem lsuB3_lambda {K : C.PoincareKahler P} {j : Fin B.numComponents} {Ω : Set ℂ}
    (D : PoincareTubeCoordinates K j Ω) :
    ContinuousOn D.lambda Ω ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Ω, D.lambda u ≤ L := by
  obtain ⟨radius, hr, -, -, W, hW, hsub, hsource, -, havoid⟩ :=
    smoothDensity_goodProduct D (bound := 1) one_pos
  have h := (smoothDensity_regular_contDiff D hW hsource havoid (1, 0) (1, 0)).continuousOn
  have hF := h.comp (f := fun u : ℂ => (u, (0 : ℂ))) (s := closure Ω) (by fun_prop)
    (fun u hu => hsub ⟨hu, by simp [hr.le]⟩)
  have heq : Set.EqOn D.lambda (fun u => smoothDensity_ambientRegular K j (D.point (u, 0))
      (letI := N.ambientCharts; mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point (u, 0) (1, 0))
      (letI := N.ambientCharts; mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) D.point (u, 0) (1, 0))) Ω := by
    intro u hu
    have := (smoothDensity_zeroBlocks D hu 1 1).1
    simp only [star_one, mul_one, Complex.one_re] at this
    exact this.symm
  refine ⟨ContinuousOn.congr (hF.mono subset_closure) heq, ?_⟩
  obtain ⟨L, hL, hb⟩ := tubeCompactBound_09129439dc D.compact_base hF
  exact ⟨L, hL, fun u hu => (heq hu).le.trans (hb u (subset_closure hu))⟩

theorem lsuB3_kappa {K : C.PoincareKahler P} {j : Fin B.numComponents} {Ω : Set ℂ}
    (D : PoincareTubeCoordinates K j Ω) : ContinuousOn D.kappa Ω := by
  let _ := N.ambientCharts
  let _ := N.ambientComplex
  let _ := N.ambientReal
  obtain ⟨radius, hr, -, -, W, hW, hsub, hsource, -, havoid⟩ :=
    smoothDensity_goodProduct D (bound := 1) one_pos
  have h := (smoothDensity_smoothTwoForm_pullback hW ((smoothDensity_point_smooth D).mono hsource)
    (K.curvature j) (1, 0) (1, 0)).continuousOn
  have hF := h.comp (f := fun u : ℂ => (u, (0 : ℂ))) (s := closure Ω) (by fun_prop)
    (fun u hu => hsub ⟨hu, by simp [hr.le]⟩)
  refine ContinuousOn.congr (hF.mono subset_closure) ?_
  intro u hu
  have := (smoothDensity_zeroBlocks D hu 1 1).2
  simp only [star_one, mul_one, Complex.one_re] at this
  exact this.symm

theorem lsuB3_integral {U : Set ℂ} (hU : volume U ≠ ⊤) {lam kap : ℂ → ℝ}
    (hl : IntegrableOn lam U) (hk : IntegrableOn kap U) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (C : ℝ) :
    IntegrableOn (fun y : ℂ × ℝ => lam y.1 - kap y.1 / (2 * y.2) - C / y.2 ^ 2)
      (U ×ˢ Set.Ioo a b) ∧
    ∫ y in U ×ˢ Set.Ioo a b, (lam y.1 - kap y.1 / (2 * y.2) - C / y.2 ^ 2) =
      (∫ z in U, lam z) * (b - a) - 1 / 2 * (∫ z in U, kap z) * Real.log (b / a)
        - C * (volume U).toReal * (1 / a - 1 / b) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]; exact fun h => absurd h.1 (not_le.2 ha)
  have hc1 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioo a b) := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Set.Ioo_subset_Icc_self
    exact continuousOn_id.inv₀ fun t ht => (ha.trans_le ht.1).ne'
  have hc2 : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioo a b) := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Set.Ioo_subset_Icc_self
    exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ha.trans_le ht.1).ne'
  have hc0 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo a b) :=
    integrableOn_const (by simp)
  have hu0 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) U := integrableOn_const hU
  have e0 : ∫ t in Set.Ioo a b, (1 : ℝ) = b - a := by
    simp [hab.le]
  have e1 : ∫ t in Set.Ioo a b, t⁻¹ = Real.log (b / a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, integral_inv h0]
  have e2 : ∫ t in Set.Ioo a b, (t ^ 2)⁻¹ = 1 / a - 1 / b := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    have := integral_zpow (a := a) (b := b) (n := -2) (Or.inr ⟨by norm_num, h0⟩)
    have h2 : (fun t : ℝ => (t ^ 2)⁻¹) = fun t : ℝ => t ^ (-2 : ℤ) := by
      funext t; rw [zpow_neg]; rfl
    rw [h2, this]
    norm_num
    ring
  have i0 := (hl.integrable.mul_prod hc0.integrable)
  have i1 := (hk.integrable.mul_prod hc1.integrable)
  have i2 := (hu0.integrable.mul_prod hc2.integrable)
  have hfun : (fun y : ℂ × ℝ => lam y.1 - kap y.1 / (2 * y.2) - C / y.2 ^ 2) =
      fun y : ℂ × ℝ => lam y.1 * 1 - 1 / 2 * (kap y.1 * y.2⁻¹) - C * (1 * (y.2 ^ 2)⁻¹) := by
    funext y
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have i01 : Integrable (fun y : ℂ × ℝ => lam y.1 * 1 - 1 / 2 * (kap y.1 * y.2⁻¹))
      ((volume.restrict U).prod (volume.restrict (Set.Ioo a b))) := i0.sub (i1.const_mul _)
  have p0 := integral_prod_mul (μ := volume.restrict U) (ν := volume.restrict (Set.Ioo a b))
    lam (fun _ : ℝ => (1 : ℝ))
  have p1 := integral_prod_mul (μ := volume.restrict U) (ν := volume.restrict (Set.Ioo a b))
    kap (fun t : ℝ => t⁻¹)
  have p2 := integral_prod_mul (μ := volume.restrict U) (ν := volume.restrict (Set.Ioo a b))
    (fun _ : ℂ => (1 : ℝ)) (fun t : ℝ => (t ^ 2)⁻¹)
  rw [hfun]
  constructor
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact i01.sub (i2.const_mul _)
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_sub i01
      (i2.const_mul _), integral_sub i0 (i1.const_mul _), integral_const_mul, integral_const_mul,
      p0, p1, p2, e0, e1, e2]
    simp [Measure.real]
    ring

theorem lsuB3_ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

theorem lsuB3_one_lt_depth {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1 / 4) : 1 < diskLogRadius r := by
  rw [diskLogRadius, Real.lt_log_iff_exp_lt (by positivity)]
  have : (4 : ℝ) ≤ 1 / r := by
    rw [le_div_iff₀ h0]; linarith
  linarith [Real.exp_one_lt_d9]

theorem lsuB3_pointwise {K : C.PoincareKahler P} {j : Fin B.numComponents} {Ω : Set ℂ}
    (D : PoincareTubeCoordinates K j Ω) {C₁ r₀ : ℝ} (hC₁ : 0 < C₁) (h0 : 0 < r₀) (hr₀ : r₀ ≤ 1 / 4)
    (h : ∀ u ∈ Ω, ∀ t > diskLogRadius r₀,
        0 ≤ D.lambda u - D.kappa u / D.ell u t - C₁ / (D.ell u t) ^ 2) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ u ∈ Ω, ∀ t > diskLogRadius r₀,
      D.lambda u - D.kappa u / (2 * t) - C₃ / t ^ 2 ≤
        D.lambda u - D.kappa u / D.ell u t - C₁ / (D.ell u t) ^ 2 := by
  obtain ⟨-, L, hL0, hL⟩ := lsuB3_lambda D
  obtain ⟨k, hk0, hk⟩ := smoothDensity_kappa_bounded D
  obtain ⟨⟨W, -, hW, -, hA⟩, -⟩ := D.taylor_control_09129439dc
  obtain ⟨α, hα0, hα⟩ := tubeCompactBound_09129439dc D.compact_base (hA.mono hW).abs
  obtain ⟨t₀, ht₀⟩ := D.ell_bounds
  have hT : 0 < max t₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨k * α / 2 + C₁ + (L + k / 2) * (max t₀ 1) ^ 2, by positivity, fun u hu t ht => ?_⟩
  have ht1 : 1 < t := (lsuB3_one_lt_depth h0 hr₀).trans ht
  have htpos : 0 < t := one_pos.trans ht1
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  rcases le_or_gt t₀ t with hge | hlt
  · obtain ⟨hl1, -⟩ := ht₀ u hu t hge
    have hlpos : 0 < D.ell u t := htpos.trans_le hl1
    have hell : D.ell u t = 2 * t + D.A u := rfl
    have hsq : C₁ / (D.ell u t) ^ 2 ≤ C₁ / t ^ 2 := by gcongr
    have hdiff : D.kappa u / D.ell u t - D.kappa u / (2 * t) ≤ (k * α / 2) / t ^ 2 := by
      have e : D.kappa u / D.ell u t - D.kappa u / (2 * t) =
          -(D.kappa u * D.A u) / (2 * t * D.ell u t) := by
        rw [div_sub_div _ _ hlpos.ne' (by positivity), hell]
        congr 1 <;> ring
      rw [e]
      have h1 : -(D.kappa u * D.A u) ≤ k * α := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hk u hu) (hα u (subset_closure hu)) (abs_nonneg _) hk0
      calc -(D.kappa u * D.A u) / (2 * t * D.ell u t) ≤ (k * α) / (2 * t * D.ell u t) := by
            gcongr
        _ ≤ (k * α) / (2 * t * t) := by gcongr
        _ = (k * α / 2) / t ^ 2 := by field_simp
    have hrest : 0 ≤ ((L + k / 2) * (max t₀ 1) ^ 2) / t ^ 2 := by positivity
    rw [add_div, add_div]
    linarith
  · refine le_trans ?_ (h u hu t ht)
    have hkt : -(D.kappa u / (2 * t)) ≤ k / 2 := by
      rw [← neg_div]
      calc -D.kappa u / (2 * t) ≤ k / (2 * t) := by
            have := (neg_le_abs _).trans (hk u hu)
            gcongr
        _ ≤ k / 2 := by
            apply div_le_div_of_nonneg_left hk0 (by norm_num); linarith
    have hmax : t ^ 2 ≤ (max t₀ 1) ^ 2 := by
      have : t ≤ max t₀ 1 := hlt.le.trans (le_max_left _ _)
      gcongr
    have hbig : L + k / 2 ≤ (k * α / 2 + C₁ + (L + k / 2) * (max t₀ 1) ^ 2) / t ^ 2 := by
      rw [le_div_iff₀ ht2]
      have : (L + k / 2) * t ^ 2 ≤ (L + k / 2) * (max t₀ 1) ^ 2 := by gcongr
      have : 0 ≤ k * α / 2 := by positivity
      linarith
    linarith [hL u hu]

/-- B3: circle lower bound for the energy of any continuous section on a smooth-point patch. -/
theorem lsu_section_lower [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {K : C.PoincareKahler P} {j : Fin B.numComponents} {Ω : Set ℂ} (D : PoincareTubeCoordinates K j Ω)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    (f : NormalTubeCylinderSection Ω Z)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (hcont : ContinuousOn f.lift (normalTubeCylinderDomain Ω)) :
    ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ r₀ ≤ D.patchRadius ∧ 0 ≤ C₀ ∧
      ∀ c : ℝ, 0 ≤ c → c ≤ circleEnergy f.monodromy →
      ∀ U ⊆ Ω, MeasurableSet U → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ r₀ →
        ENNReal.ofReal (c * (∫ z in U, D.lambda z) * (diskLogRadius r₁ - diskLogRadius r₂)
          - c / 2 * (∫ z in U, D.kappa z) *
            Real.log (diskLogRadius r₁ / diskLogRadius r₂) - C₀) ≤
        ∫⁻ q in poincareTubeShellChart U r₀ 0 ∩
            normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus r₁ r₂),
          ENNReal.ofReal (D.shellEnergyDensity r₀ 0 hf q) ∂(poincareTubeReferenceMeasure Ω) := by
  have hR : 0 < min D.patchRadius (1 / 4) := lt_min D.patchRadius_pos (by norm_num)
  obtain ⟨r₀, c₁, C₁, h0, hr0, hc₁, hC₁, hpos, hdens⟩ :=
    D.smooth_density hR ((min_le_right _ _).trans (by norm_num))
  have hr4 : r₀ ≤ 1 / 4 := hr0.trans (min_le_right _ _)
  obtain ⟨low, hlow0, hlow⟩ := smoothDensity_lambda_lower D
  have hb : ∀ u ∈ Ω, ∀ t > diskLogRadius r₀,
      0 ≤ D.lambda u - D.kappa u / D.ell u t - C₁ / (D.ell u t) ^ 2 := by
    intro u hu t ht
    have ht0 : 0 < t := (one_pos.trans (lsuB3_one_lt_depth h0 hr4)).trans ht
    have hn : ‖(normalTubeCylinderProjection (lsuB3_coord ((u, t), 0))).2‖ = Real.exp (-t) :=
      smoothDensity_projection_norm (lsuB3_coord ((u, t), 0))
    have hq : lsuB3_coord ((u, t), 0) ∈ poincareTubeShell Ω r₀ := by
      refine ⟨lsuB3_coord_mem_domain.2 ⟨hu, ht0⟩, ?_, ?_⟩
      · rw [hn]; exact Real.exp_pos _
      · rw [hn, ← Real.lt_log_iff_exp_lt h0]
        rw [diskLogRadius, one_div, Real.log_inv] at ht
        linarith
    have h := hpos _ hq
    have e1 : (normalTubeCylinderProjection (lsuB3_coord ((u, t), 0))).1 = u := rfl
    have e2 : (lsuB3_coord ((u, t), 0)) 2 = t := rfl
    simp only [e1, e2] at h
    linarith [hlow u hu]
  obtain ⟨C₃, hC₃, hpt⟩ := lsuB3_pointwise D hC₁ h0 hr4 hb
  have hce : 0 ≤ circleEnergy f.monodromy := by
    unfold circleEnergy; positivity
  have hvol : volume Ω ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt D.compact_base.measure_lt_top).ne
  refine ⟨r₀, circleEnergy f.monodromy * (C₃ * (volume Ω).toReal), h0, hr4,
    hr0.trans (min_le_left _ _), by positivity, ?_⟩
  intro c hc0 hc U hU hUm r₁ r₂ h1 h12 h2
  have h20 : 0 < r₂ := h1.trans h12
  have hT2 : 1 < diskLogRadius r₂ := lsuB3_one_lt_depth h20 (h2.trans hr4)
  have hT12 : diskLogRadius r₂ < diskLogRadius r₁ :=
    Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt h1 h12)
  have hT20 : diskLogRadius r₀ ≤ diskLogRadius r₂ :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le h20 h2)
  have hvolU : volume U ≠ ⊤ := ((measure_mono hU).trans_lt hvol.lt_top).ne
  obtain ⟨hlc, L, hL0, hL⟩ := lsuB3_lambda D
  obtain ⟨k, hk0, hk⟩ := smoothDensity_kappa_bounded D
  have hlI : IntegrableOn D.lambda U := by
    refine IntegrableOn.of_bound hvolU.lt_top ((hlc.mono hU).aestronglyMeasurable hUm) L ?_
    filter_upwards [ae_restrict_mem hUm] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hlow0.le.trans (hlow u (hU hu)))]
    exact hL u (hU hu)
  have hkI : IntegrableOn D.kappa U := by
    refine IntegrableOn.of_bound hvolU.lt_top
      (((lsuB3_kappa D).mono hU).aestronglyMeasurable hUm) k ?_
    filter_upwards [ae_restrict_mem hUm] with u hu
    exact hk u (hU hu)
  obtain ⟨hgi, hge⟩ := lsuB3_integral hvolU hlI hkI (one_pos.trans hT2) hT12 C₃
  have hton := lsuB3_tonelli D.isOpen_base hf hcont hU (one_pos.trans hT2).le
    hgi.aemeasurable.ennreal_ofReal
  have hemb : MeasurableEmbedding (lsuB3_coord : ((ℂ × ℝ) × ℝ) → NormalTubeCylinder) :=
    lsuB3_coord.toHomeomorph.measurableEmbedding
  rw [lsuB3_set_eq hr4 h1 h12 h2]
  have hTchart : lsuB3_coord '' ((U ×ˢ Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁)) ×ˢ
      Set.Ioo 0 (2 * Real.pi)) ⊆ poincareTubeShellChart Ω r₀ 0 := by
    rw [← lsuB3_set_eq hr4 h1 h12 h2]
    rintro q ⟨⟨⟨hq1, hq2⟩, hq3⟩, -⟩
    exact ⟨⟨⟨hU hq1.1, hq1.2⟩, hq2⟩, hq3⟩
  have hTdepth : ∀ q ∈ lsuB3_coord '' ((U ×ˢ Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁)) ×ˢ
      Set.Ioo 0 (2 * Real.pi)), diskLogRadius r₀ < q 2 := by
    rintro _ ⟨x, ⟨⟨-, hx2⟩, -⟩, rfl⟩
    exact hT20.trans_lt hx2.1
  have hTm : MeasurableSet (lsuB3_coord '' ((U ×ˢ
      Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁)) ×ˢ Set.Ioo 0 (2 * Real.pi))) :=
    hemb.measurableSet_image.2 ((hUm.prod measurableSet_Ioo).prod measurableSet_Ioo)
  generalize lsuB3_coord '' ((U ×ˢ Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁)) ×ˢ
      Set.Ioo 0 (2 * Real.pi)) = T at hton hTchart hTdepth hTm ⊢
  have hTdom : T ⊆ normalTubeCylinderDomain Ω := fun q hq => (hTchart hq).1.1
  have hmono : (∫⁻ q in T, ENNReal.ofReal (D.lambda (⟨q 0, q 1⟩ : ℂ) -
        D.kappa (⟨q 0, q 1⟩ : ℂ) / (2 * q 2) - C₃ / (q 2) ^ 2) *
      ENNReal.ofReal (normalTubeDirectionalEnergy hf 3 q)) ≤
      ∫⁻ q in T, ENNReal.ofReal (D.shellEnergyDensity r₀ 0 hf q)
        ∂(poincareTubeReferenceMeasure Ω) := by
    have hd := hdens hf 0
    have hcd : poincareTubeShellChart Ω r₀ 0 ⊆ normalTubeCylinderDomain Ω :=
      fun q hq => hq.1.1
    rw [poincareTubeReferenceMeasure, Measure.restrict_restrict_of_subset hcd] at hd
    rw [poincareTubeReferenceMeasure, Measure.restrict_restrict_of_subset hTdom]
    have hd' := ae_mono (Measure.restrict_mono hTchart
      (le_refl (volume : Measure NormalTubeCylinder))) hd
    have hn := ae_mono (Measure.restrict_mono hTdom
      (le_refl (volume : Measure NormalTubeCylinder))) (lsuB3_energy_nonneg hf)
    refine lintegral_mono_ae ?_
    filter_upwards [hd', hn, ae_restrict_mem hTm] with q hq hnq hqT
    rw [← ENNReal.ofReal_mul' (hnq 3)]
    apply ENNReal.ofReal_le_ofReal
    have hqc : (⟨q 0, q 1⟩ : ℂ) ∈ Ω := (hTdom hqT).1
    have hb1 := hb _ hqc _ (hTdepth q hqT)
    have hg1 := hpt _ hqc _ (hTdepth q hqT)
    have hq1 := hq.1
    have ep : (normalTubeCylinderProjection q).1 = ⟨q 0, q 1⟩ := rfl
    rw [ep] at hq1
    have hpar : 0 ≤ c₁ / (D.ell (⟨q 0, q 1⟩ : ℂ) (q 2)) ^ 2 * normalTubeParallelEnergy hf q :=
      mul_nonneg (by positivity) (add_nonneg (hnq 0) (hnq 1))
    have hperp : normalTubeDirectionalEnergy hf 3 q ≤ normalTubePerpEnergy hf q :=
      le_add_of_nonneg_left (hnq 2)
    refine (mul_le_mul_of_nonneg_right hg1 (hnq 3)).trans ?_
    refine (mul_le_mul_of_nonneg_left hperp hb1).trans ?_
    linarith
  refine le_trans ?_ (hton.trans hmono)
  have hstep : ENNReal.ofReal (c * ∫ y in U ×ˢ Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁),
      (D.lambda y.1 - D.kappa y.1 / (2 * y.2) - C₃ / y.2 ^ 2)) ≤
      (∫⁻ y in U ×ˢ Set.Ioo (diskLogRadius r₂) (diskLogRadius r₁),
        ENNReal.ofReal (D.lambda y.1 - D.kappa y.1 / (2 * y.2) - C₃ / y.2 ^ 2)) *
        ENNReal.ofReal (circleEnergy f.monodromy) := by
    rw [mul_comm c, ENNReal.ofReal_mul' hc0]
    exact mul_le_mul' (lsuB3_ofReal_integral_le hgi) (ENNReal.ofReal_le_ofReal hc)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hstep
  rw [hge]
  have hinv0 : 0 ≤ 1 / diskLogRadius r₂ - 1 / diskLogRadius r₁ :=
    sub_nonneg.2 (one_div_le_one_div_of_le (one_pos.trans hT2) hT12.le)
  have hinv1 : 1 / diskLogRadius r₂ - 1 / diskLogRadius r₁ ≤ 1 := by
    have h3 : 1 / diskLogRadius r₂ ≤ 1 := by
      rw [div_le_one (one_pos.trans hT2)]; exact hT2.le
    have h4 : 0 ≤ 1 / diskLogRadius r₁ := by
      have := (one_pos.trans hT2).trans hT12
      positivity
    linarith
  have hvle : (volume U).toReal ≤ (volume Ω).toReal := ENNReal.toReal_mono hvol (measure_mono hU)
  have hA : C₃ * (volume U).toReal * (1 / diskLogRadius r₂ - 1 / diskLogRadius r₁) ≤
      C₃ * (volume Ω).toReal := by
    calc C₃ * (volume U).toReal * (1 / diskLogRadius r₂ - 1 / diskLogRadius r₁)
        ≤ C₃ * (volume U).toReal * 1 := by gcongr
      _ ≤ C₃ * (volume Ω).toReal := by rw [mul_one]; gcongr
  have hA0 : 0 ≤ C₃ * (volume Ω).toReal := by positivity
  have hB : c * (C₃ * (volume U).toReal * (1 / diskLogRadius r₂ - 1 / diskLogRadius r₁)) ≤
      circleEnergy f.monodromy * (C₃ * (volume Ω).toReal) :=
    (mul_le_mul_of_nonneg_left hA hc0).trans (mul_le_mul_of_nonneg_right hc hA0)
  linarith

end PartB3

section PartC

theorem lsuC_metric {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℝ, ℂ) ∞ D] [T2Space D] [CompactSpace D] :
    Nonempty (ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x)) :=
  nonempty_contMDiffRiemannianMetric

/-- The Wirtinger Laplacian of a real function, up to real parts. -/
theorem lsuC_wirtinger {F : ℂ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    (Complex.planarWirtingerDerivBar
      (fun s => Complex.planarWirtingerDeriv (fun t => (F t : ℂ)) s) z).re =
      (leviForm F z 1 1).re := by
  have hd : ∀ᶠ s in nhds z, DifferentiableAt ℝ F s :=
    hF.eventually_differentiableAt (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ F) z := h1.differentiableAt (by norm_num)
  have hv (v : ℂ) : HasFDerivAt (fun s => ((fderiv ℝ F s v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ F) z).flip v)) z := by
    have := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
    have h3 : HasFDerivAt (fun s => fderiv ℝ F s v) ((fderiv ℝ (fderiv ℝ F) z).flip v) z := by
      simpa using this
    exact Complex.ofRealCLM.hasFDerivAt.comp z h3
  have hev : (fun s => Complex.planarWirtingerDeriv (fun t => (F t : ℂ)) s) =ᶠ[nhds z]
      fun s => (2 : ℂ)⁻¹ * (((fderiv ℝ F s 1 : ℝ) : ℂ) - Complex.I * ((fderiv ℝ F s Complex.I : ℝ) : ℂ)) := by
    filter_upwards [hd] with s hs
    have h4 : HasFDerivAt (fun t => (F t : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ F s)) s :=
      Complex.ofRealCLM.hasFDerivAt.comp s hs.hasFDerivAt
    rw [Complex.planarWirtingerDeriv_eq_fderiv, h4.fderiv]
    rfl
  have hD : HasFDerivAt (fun s => (2 : ℂ)⁻¹ * (((fderiv ℝ F s 1 : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ F s Complex.I : ℝ) : ℂ))) _ z :=
    (((hv 1).sub ((hv Complex.I).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹)
  rw [Complex.planarWirtingerDerivBar_eq_fderiv, hev.fderiv_eq, hD.fderiv, re_leviForm_apply]
  simp
  ring

/-- The coordinate Chern form on `(1, I)` as a Levi form. -/
theorem lsuC_coord (H : ℂ → ℝ) (z : ℂ) (hC : ContDiffAt ℝ 2 (fun s => Real.log (H s)) z) :
    (Complex.coordFirstChernForm (fun w : Fin 1 → ℂ => H (w 0)) (fun _ => z) 0 0 *
      (1 * star Complex.I - Complex.I * star 1)).re =
      -(1 / Real.pi) * (leviForm (fun s => Real.log (H s)) z 1 1).re := by
  have hw := lsuC_wirtinger hC
  have hform : Complex.coordFirstChernForm (fun w : Fin 1 → ℂ => H (w 0))
      (fun _ => z) 0 0 = (Complex.I / (2 * (Real.pi : ℂ))) *
        -(Complex.planarWirtingerDerivBar (fun s => Complex.planarWirtingerDeriv
          (fun t => ((Real.log (H t) : ℝ) : ℂ)) s) z) := by
    rw [Complex.coordFirstChernForm_apply, Complex.delBarDel_def]
    simp only [Complex.sliceWirtingerDerivBar_apply, Complex.sliceWirtingerDeriv_apply,
      Complex.coordSlice_apply_self]
  rw [← hw, hform]
  generalize Complex.planarWirtingerDerivBar _ _ = lam
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : Complex.I / (2 * (Real.pi : ℂ)) * -lam * (1 * star Complex.I - Complex.I * star 1) =
      ((-(1 / Real.pi) : ℝ) : ℂ) * lam := by
    push_cast
    simp only [star_one, Complex.star_def, Complex.conj_I]
    field_simp
    linear_combination (2 * lam) * Complex.I_sq
  rw [this, Complex.re_ofReal_mul]

open AlgebraicGeometry.Kollar in
theorem lsuC_inFrame {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]
    {L : HolomorphicLineBundle ℂ D} (h : HermitianLineMetric L) (W : D → ℝ) (i : L.ι)
    (hW : ∀ (y : L.cover i), h.weight i y = W y.1) (x : D) (hi : x ∈ L.cover i)
    (hS : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ W) x) :
    (firstChernFormInFrame h i x (fun _ => chartAt ℂ x x) 0 0 *
      (1 * star Complex.I - Complex.I * star 1)).re =
      -(1 / Real.pi) * (manifoldLeviForm ℂ (Real.log ∘ W) x 1 1).re := by
  classical
  have hchart : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hmem : ∀ᶠ s in nhds (chartAt ℂ x x), (chartAt ℂ x).symm s ∈ L.cover i :=
    ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds
      (by rw [hchart]; exact (L.cover i).2.mem_nhds hi)
  let H : ℂ → ℝ := fun s => if hz : (chartAt ℂ x).symm s ∈ L.cover i then
      h.weight i ⟨(chartAt ℂ x).symm s, hz⟩ else 1
  have hev : (fun s => Real.log (H s)) =ᶠ[nhds (chartAt ℂ x x)]
      (Real.log ∘ W) ∘ (chartAt ℂ x).symm := by
    filter_upwards [hmem] with s hs
    simp only [H, Function.comp_apply, dite_eq_left hs, hW]
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hC := ((hS.of_le h2).contDiffAt_comp_chartAt_symm).congr_of_eventuallyEq hev
  rw [manifoldLeviForm_def, ← leviForm_congr_of_eventuallyEq hev]
  have hfin := lsuC_coord H (chartAt ℂ x x) hC
  have hdef : firstChernFormInFrame h i x =
    Complex.coordFirstChernForm (fun w : Fin 1 → ℂ => H (w 0)) := by
    unfold firstChernFormInFrame
    rfl
  rw [hdef]
  exact hfin

open AlgebraicGeometry.Kollar in
/-- The first Chern form evaluated on `(1, I)`, for the frame chosen in its definition. -/
theorem lsuC_chern_choice {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]
    {L : HolomorphicLineBundle ℂ D} (h : HermitianLineMetric L) (W : L.ι → D → ℝ)
    (hW : ∀ i (y : L.cover i), h.weight i y = W i y.1)
    (hS : ∀ i, ∀ x ∈ L.cover i, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ W i) x) (x : D) :
    ∃ i, x ∈ L.cover i ∧ firstChernFormValue h x 1 Complex.I =
      -(1 / Real.pi) * (manifoldLeviForm ℂ (Real.log ∘ W i) x 1 1).re :=
  ⟨(L.exists_mem_cover x).choose, (L.exists_mem_cover x).choose_spec,
    lsuC_inFrame h (W _) _ (hW _) x (L.exists_mem_cover x).choose_spec
      (hS _ x (L.exists_mem_cover x).choose_spec)⟩

open AlgebraicGeometry.Kollar in
theorem lsuC_logSmooth {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]
    {L : HolomorphicLineBundle ℂ D} (h : HermitianLineMetric L) (W : L.ι → D → ℝ)
    (hW : ∀ i (y : L.cover i), h.weight i y = W i y.1) (i : L.ι) (x : D) (hx : x ∈ L.cover i) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ W i) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (W i) x := by
    have h2 := h.smooth_weight i ⟨x, hx⟩
    have h3 : h.weight i = fun y : L.cover i => W i y.1 := funext (hW i)
    rw [h3] at h2
    exact contMDiffAt_subtype_iff.mp h2
  have hpos : 0 < W i x := by rw [← hW i ⟨x, hx⟩]; exact h.weight_pos i _
  exact (Real.contDiffAt_log.mpr hpos.ne').contMDiffAt.comp x h1

open AlgebraicGeometry.Kollar in
/-- Frame independence of the Levi form of the logarithmic weight. -/
theorem lsuC_frame {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ∞ D]
    {L : HolomorphicLineBundle ℂ D} (h : HermitianLineMetric L) (W : L.ι → D → ℝ)
    (hW : ∀ i (y : L.cover i), h.weight i y = W i y.1) (i j : L.ι) (x : D)
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    manifoldLeviForm ℂ (Real.log ∘ W i) x = manifoldLeviForm ℂ (Real.log ∘ W j) x := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (L.cocycle i j) x :=
    (contMDiffAt_subtype_iff (U := L.cover i ⊓ L.cover j) (x := ⟨x, hi, hj⟩)).mp
      (L.holomorphic_cocycle i j ⟨x, hi, hj⟩)
  have hne := L.cocycle_ne_zero i j x hi hj
  have hev : (Real.log ∘ W j) =ᶠ[nhds x]
      (fun y => Real.log (Complex.normSq (L.cocycle i j y))) + (Real.log ∘ W i) := by
    filter_upwards [(L.cover i).2.mem_nhds hi, (L.cover j).2.mem_nhds hj] with y hy hy'
    have h3 := h.compat i j y hy hy'
    rw [hW, hW] at h3
    have hpos : 0 < W i y := by rw [← hW i ⟨y, hy⟩]; exact h.weight_pos i _
    have hn : Complex.normSq (L.cocycle i j y) ≠ 0 :=
      (Complex.normSq_pos.mpr (L.cocycle_ne_zero i j y hy hy')).ne'
    change Real.log (W j y) = Real.log (Complex.normSq (L.cocycle i j y)) + Real.log (W i y)
    rw [← Real.log_mul hn hpos.ne', Complex.normSq_eq_norm_sq]
    exact congrArg Real.log h3
  rw [manifoldLeviForm_congr_of_eventuallyEq hev, manifoldLeviForm_add
    (poincareLogNormSmoothAt (hg.of_le h2) hne) ((lsuC_logSmooth h W hW i x hi).of_le h2),
    poincareLeviLogNorm (hg.of_le h2) hne, zero_add]

open AlgebraicGeometry.Kollar in
theorem lsuC_chern {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ∞ D]
    {L : HolomorphicLineBundle ℂ D} (h : HermitianLineMetric L) (W : L.ι → D → ℝ)
    (hW : ∀ i (y : L.cover i), h.weight i y = W i y.1) (i : L.ι) (x : D) (hi : x ∈ L.cover i) :
    firstChernFormValue h x 1 Complex.I =
      -(1 / Real.pi) * (manifoldLeviForm ℂ (Real.log ∘ W i) x 1 1).re := by
  obtain ⟨j, hj, he⟩ := lsuC_chern_choice h W hW (lsuC_logSmooth h W hW) x
  rw [he, lsuC_frame h W hW i j x hi hj]

/-- Transformation of the Levi coefficient under a holomorphic parametrization. -/
theorem lsuC_kappa_chart {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]
    {u : D → ℝ} {f : ℂ → D} {z : ℂ} (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 2 f z)
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u (f z)) :
    (leviForm (fun w => u (f w)) z 1 1).re =
      Complex.normSq (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z (1 : ℂ)) *
        (manifoldLeviForm ℂ u (f z) 1 1).re := by
  have h := manifoldLeviForm_comp_apply hu hf (1 : ℂ) (1 : ℂ)
  rw [manifoldLeviForm_eq_leviForm] at h
  change leviForm (fun w => u (f w)) z 1 1 = _ at h
  rw [h]
  set a : ℂ := (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z (1 : ℂ)) with ha
  change (manifoldLeviForm ℂ u (f z) a a).re = _
  have h1 : a = a • (1 : ℂ) := by simp
  have h2 : manifoldLeviForm ℂ u (f z) a a =
      (Complex.normSq a : ℂ) * manifoldLeviForm ℂ u (f z) 1 1 := by
    conv_lhs => rw [h1]
    rw [LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  rw [h2, Complex.re_ofReal_mul]

/-- Determinant of the Gram matrix of `(a, I a)` for a real bilinear form. -/
theorem lsuC_gram (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (a : ℂ) :
    B a a * B (Complex.I * a) (Complex.I * a) - B a (Complex.I * a) * B (Complex.I * a) a =
      Complex.normSq a ^ 2 * (B 1 1 * B Complex.I Complex.I - (B 1 Complex.I) ^ 2) := by
  have h1 : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : Complex.I * a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp
  rw [h2, Complex.normSq_apply]
  generalize a.re = p at *
  generalize a.im = q at *
  rw [h1]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hB Complex.I 1]
  ring

theorem lsuC_det_pos (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) : 0 < B 1 1 * B Complex.I Complex.I - (B 1 Complex.I) ^ 2 := by
  have h1 := hpos 1 one_ne_zero
  have h2 := hpos (B 1 1 • Complex.I - B 1 Complex.I • (1 : ℂ)) (by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact h1.ne' this)
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, hB Complex.I 1] at h2
  have h3 : 0 < B 1 1 * (B 1 1 * B Complex.I Complex.I - (B 1 Complex.I) ^ 2) := by
    nlinarith [h2]
  exact (mul_pos_iff_of_pos_left h1).mp h3

section
variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℝ, ℂ) ∞ D]

theorem lsuC_jacobian
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x))
    {f : ℂ → D} {z : ℂ} (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z) :
    letI : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    smoothDensity_jacobian ℂ Complex.basisOneI f z =
      Complex.normSq (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z (1 : ℂ)) *
        Real.sqrt (g.inner (f z) (1 : ℂ) (1 : ℂ) * g.inner (f z) Complex.I Complex.I -
          (g.inner (f z) (1 : ℂ) Complex.I)^2) := by
  let : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (f z)
  set a : ℂ := (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z (1 : ℂ)) with ha
  have h0 : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (Complex.basisOneI 0)) = a := by
    rw [show Complex.basisOneI 0 = 1 by simp]
    exact poincareRealDerivative hf (1 : ℂ)
  have h1 : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (Complex.basisOneI 1)) = Complex.I * a := by
    have h2 := smoothDensity_mfderiv_complex hf (1 : ℂ)
    have h3 := poincareRealDerivative hf (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at h2
    rw [show Complex.basisOneI 1 = Complex.I by simp]
    exact h2.trans (congrArg (fun t : ℂ => Complex.I * t) h3)
  have hdet : (Matrix.gram ℝ (fun index ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (Complex.basisOneI index))).det =
      B a a * B (Complex.I * a) (Complex.I * a) - B a (Complex.I * a) * B (Complex.I * a) a := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply]
    rw [← h1, ← h0]
    rfl
  unfold smoothDensity_jacobian
  rw [hdet, lsuC_gram B (fun v w => g.symm (f z) v w), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Complex.normSq_nonneg _)]
  rfl

theorem lsuC_jacobian_cont
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x))
    {f : ℂ → D} {z : ℂ} (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) :
    letI : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    ContinuousAt (smoothDensity_jacobian ℂ Complex.basisOneI f) z := by
  let : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hentry (v w : ℂ) : ContinuousAt (fun y => inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y w)) z :=
    ContinuousAt.inner_bundle (F := ℂ) (smoothDensity_tangentLift hf v).continuousAt
      (smoothDensity_tangentLift hf w).continuousAt
  have hfun : smoothDensity_jacobian ℂ Complex.basisOneI f = fun y => Real.sqrt
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 0)) *
       inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 1))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 1)) -
       inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 1)) *
       inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 1))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y (Complex.basisOneI 0))) := by
    funext y
    unfold smoothDensity_jacobian
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply]
  rw [hfun]
  exact Real.continuous_sqrt.continuousAt.comp
    (((hentry _ _).mul (hentry _ _)).sub ((hentry _ _).mul (hentry _ _)))

theorem lsuC_restrict [CompactSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x))
    {f : ℂ → D} {U : Set ℂ} (hU : MeasurableSet U) (hinj : Set.InjOn f U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) :
    letI : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    (riemannianVolume 𝓘(ℝ, ℂ) D).restrict (f '' U) =
      Measure.map (U.domRestrict f) (Measure.comap Subtype.val (volume.withDensity fun z =>
        ENNReal.ofReal (smoothDensity_jacobian ℂ Complex.basisOneI f z))) := by
  let : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hcont : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hme : MeasurableEmbedding (U.domRestrict f) := hcont.measurableEmbedding hU hinj
  have hvol : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  ext s hs
  have hpre : MeasurableSet ((U.domRestrict f) ⁻¹' s) := hme.measurable hs
  have himg : (Subtype.val : U → ℂ) '' ((U.domRestrict f) ⁻¹' s) = U ∩ f ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · exact fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩
  have hA : MeasurableSet (U ∩ f ⁻¹' s) := by
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr hpre
  have hset : s ∩ f '' U = f '' (U ∩ f ⁻¹' s) := by
    rw [Set.image_inter_preimage, Set.inter_comm]
  rw [Measure.restrict_apply hs, Measure.map_apply hme.measurable hs,
    (MeasurableEmbedding.subtype_coe hU).comap_apply, himg, withDensity_apply _ hA, hset,
    smoothDensity_volume_image_basis Complex.basisOneI (finCongr hdim) hA
      (hinj.mono Set.inter_subset_left)
      (fun z hz => (hf z hz.1).mdifferentiableAt (by simp)), hvol]

theorem lsuC_integral [CompactSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x))
    {f : ℂ → D} {U : Set ℂ} (hU : MeasurableSet U) (hinj : Set.InjOn f U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) (φ : D → ℝ) :
    letI : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    ∫ x in f '' U, φ x ∂(riemannianVolume 𝓘(ℝ, ℂ) D) =
      ∫ z in U, smoothDensity_jacobian ℂ Complex.basisOneI f z * φ (f z) := by
  let : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hcont : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hme : MeasurableEmbedding (U.domRestrict f) := hcont.measurableEmbedding hU hinj
  have hJ : AEMeasurable (fun z => (smoothDensity_jacobian ℂ Complex.basisOneI f z).toNNReal)
      (volume.restrict U) :=
    ((show ContinuousOn (smoothDensity_jacobian ℂ Complex.basisOneI f) U from fun z hz =>
      (lsuC_jacobian_cont g (hf z hz)).continuousWithinAt).aemeasurable hU).real_toNNReal
  rw [lsuC_restrict g hU hinj hf, hme.integral_map]
  simp only [Set.domRestrict_apply, ← Function.comp_apply (f := φ), ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe hU).integral_map, map_comap_subtype_coe hU,
    setIntegral_withDensity_eq_setIntegral_smul₀ hJ _ hU]
  congr with z
  have hnn : 0 ≤ smoothDensity_jacobian ℂ Complex.basisOneI f z := Real.sqrt_nonneg _
  rw [NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_eq_mul]

theorem lsuC_integrableOn [CompactSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x))
    {f : ℂ → D} {U : Set ℂ} (hU : MeasurableSet U) (hinj : Set.InjOn f U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) (φ : D → ℝ) :
    letI : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    IntegrableOn (fun z => smoothDensity_jacobian ℂ Complex.basisOneI f z * φ (f z)) U →
    IntegrableOn φ (f '' U) (riemannianVolume 𝓘(ℝ, ℂ) D) := by
  let : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  intro hφ
  have hcont : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hme : MeasurableEmbedding (U.domRestrict f) := hcont.measurableEmbedding hU hinj
  have hJ : AEMeasurable (fun z => (smoothDensity_jacobian ℂ Complex.basisOneI f z).toNNReal)
      (volume.restrict U) :=
    ((show ContinuousOn (smoothDensity_jacobian ℂ Complex.basisOneI f) U from fun z hz =>
      (lsuC_jacobian_cont g (hf z hz)).continuousWithinAt).aemeasurable hU).real_toNNReal
  have hnn (z : ℂ) : 0 ≤ smoothDensity_jacobian ℂ Complex.basisOneI f z := Real.sqrt_nonneg _
  rw [IntegrableOn, lsuC_restrict g hU hinj hf, hme.integrable_map_iff]
  simp only [Set.domRestrict_eq, ← Function.comp_assoc, ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe hU).integrable_map_iff, map_comap_subtype_coe hU,
    restrict_withDensity hU, integrable_withDensity_iff_integrable_coe_smul₀ hJ]
  simp_rw [Real.coe_toNNReal _ (hnn _), smul_eq_mul, Function.comp_apply]
  exact hφ

end

/-- Continuity of the Levi coefficient of a smooth function on the plane. -/
theorem lsuC_levi_cont {F : ℂ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ ∞ F z) :
    ContinuousAt (fun y => (leviForm F y 1 1).re) z := by
  have h1 : ContDiffAt ℝ 2 F z :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ F) z := h1.fderiv_right (by norm_num)
  have h3 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ F)) z := h2.fderiv_right (by norm_num)
  have h4 (v : ℂ) : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ F) y v v) z :=
    (h3.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  simp only [re_leviForm_apply]
  exact ((h4 _).add (h4 _)).div_const _

open AlgebraicGeometry.Kollar in
theorem lsuC_general {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ D] [IsManifold 𝓘(ℝ, ℂ) ∞ D] [T2Space D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] {L : HolomorphicLineBundle ℂ D}
    (h : HermitianLineMetric L) (W : L.ι → D → ℝ)
    (hW : ∀ i (y : L.cover i), h.weight i y = W i y.1) :
    ∃ (μ : Measure D) (φ : D → ℝ), Integrable φ μ ∧
      ∫ x, φ x ∂μ = Real.pi * (holomorphicLineBundleDegree L : ℝ) ∧
      (∀ c : OpenPartialHomeomorph D ℂ,
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target →
        ∀ (i : L.ι) (U : Set ℂ), MeasurableSet U → U ⊆ c.target →
          (∀ z ∈ U, c.symm z ∈ L.cover i) →
          ∫ x in c.symm '' U, φ x ∂μ =
            ∫ z in U, (leviForm (fun w : ℂ => Real.log ((W i (c.symm w))⁻¹)) z 1 1).re) ∧
      (∀ (x : D) (i : L.ι), x ∈ L.cover i → (∀ᶠ y in nhds x, W i y = 1) → φ x = 0) := by
  have : IsManifold 𝓘(ℂ, ℂ) ∞ D := .of_le (m := ∞) (n := ⊤) le_top
  have : IsManifold 𝓘(ℂ, ℂ) 1 D := .of_le (m := 1) (n := ⊤) le_top
  have two_le : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  obtain ⟨g⟩ := lsuC_metric (D := D)
  let : RiemannianBundle (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : D => TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let s : D → ℝ := fun x => Real.sqrt (g.inner x (1 : ℂ) (1 : ℂ) * g.inner x Complex.I Complex.I -
      (g.inner x (1 : ℂ) Complex.I)^2)
  have hs (x : D) : 0 < s x := Real.sqrt_pos.mpr
    (lsuC_det_pos (g.inner x) (fun v w => g.symm x v w) (fun v hv => g.pos x v hv))
  let φ : D → ℝ := fun x => Real.pi * (firstChernFormValue h x 1 Complex.I / s x)
  have hlogS := lsuC_logSmooth h W hW
  have hholo (c : OpenPartialHomeomorph D ℂ)
      (hc : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target) (z : ℂ) (hz : z ∈ c.target) :
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ c.symm z :=
    (hc.contMDiffOn c.open_target).contMDiffAt (c.open_target.mem_nhds hz)
  have hreal (c : OpenPartialHomeomorph D ℂ)
      (hc : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target) (z : ℂ) (hz : z ∈ c.target) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm z := (hholo c hc z hz).restrictScalars ℝ
  have hinvlog (i : L.ι) (c : OpenPartialHomeomorph D ℂ) :
      (fun w : ℂ => Real.log ((W i (c.symm w))⁻¹)) = -(fun w : ℂ => (Real.log ∘ W i) (c.symm w)) := by
    funext w
    exact Real.log_inv _
  have hkey (c : OpenPartialHomeomorph D ℂ)
      (hc : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target) (i : L.ι) (z : ℂ)
      (hz : z ∈ c.target) (hi : c.symm z ∈ L.cover i) :
      smoothDensity_jacobian ℂ Complex.basisOneI c.symm z * φ (c.symm z) =
        (leviForm (fun w : ℂ => Real.log ((W i (c.symm w))⁻¹)) z 1 1).re := by
    have hJ := lsuC_jacobian g ((hholo c hc z hz).mdifferentiableAt (by simp))
    have hκ := lsuC_kappa_chart ((hholo c hc z hz).of_le two_le) ((hlogS i _ hi).of_le two_le)
    rw [hinvlog, leviForm_neg]
    change _ = -(leviForm (fun w : ℂ => (Real.log ∘ W i) (c.symm w)) z 1 1).re
    rw [hκ]
    have hJ' : smoothDensity_jacobian ℂ Complex.basisOneI c.symm z = _ * s (c.symm z) := hJ
    rw [hJ']
    simp only [φ]
    rw [lsuC_chern h W hW i _ hi]
    have h1 := (hs (c.symm z)).ne'
    have h2 := Real.pi_ne_zero
    field_simp
  refine ⟨riemannianVolume 𝓘(ℝ, ℂ) D, φ, ?_, ?_, ?_, ?_⟩
  · -- integrability
    have hcov : ∀ x : D, ∃ (i : L.ι) (r : ℝ), 0 < r ∧
        Metric.closedBall (chartAt ℂ x x) r ⊆
          (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (L.cover i) := by
      intro x
      obtain ⟨i, hi⟩ := L.exists_mem_cover x
      have ho : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (L.cover i : Set D)) :=
        (chartAt ℂ x).isOpen_inter_preimage_symm (L.cover i).2
      have hx : chartAt ℂ x x ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (L.cover i : Set D) := by
        refine ⟨mem_chart_target ℂ x, ?_⟩
        change (chartAt ℂ x).symm (chartAt ℂ x x) ∈ L.cover i
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact hi
      obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
      exact ⟨i, r, hr, hsub⟩
    choose i r hr hsub using hcov
    have hchart (x : D) : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm (chartAt ℂ x).target :=
      mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ x)
    have hnb (x : D) : (chartAt ℂ x).symm '' Metric.closedBall (chartAt ℂ x x) (r x) ∈ nhds x := by
      have h1 := (chartAt ℂ x).symm.image_mem_nhds (x := chartAt ℂ x x) (mem_chart_target ℂ x)
        (Metric.closedBall_mem_nhds _ (hr x))
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h1
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hnb
    rw [← integrableOn_univ, ← Set.top_eq_univ, ← ht, integrableOn_finset_iUnion]
    intro x _
    refine lsuC_integrableOn g Metric.isClosed_closedBall.measurableSet
      ((chartAt ℂ x).symm.injOn.mono fun z hz => (hsub x hz).1)
      (fun z hz => hreal _ (hchart x) z (hsub x hz).1) φ ?_
    have hc : ContinuousOn (fun z => (leviForm (fun w : ℂ =>
        Real.log ((W (i x) ((chartAt ℂ x).symm w))⁻¹)) z 1 1).re)
        (Metric.closedBall (chartAt ℂ x x) (r x)) := by
      intro z hz
      refine (lsuC_levi_cont ?_).continuousWithinAt
      rw [hinvlog]
      exact (((hlogS (i x) _ (hsub x hz).2).comp z
        (hreal _ (hchart x) z (hsub x hz).1)).contDiffAt).neg
    refine (hc.integrableOn_compact (isCompact_closedBall _ _)).congr_fun (fun z hz => ?_)
      Metric.isClosed_closedBall.measurableSet
    exact (hkey _ (hchart x) (i x) z (hsub x hz).1 (hsub x hz).2).symm
  · have hdeg := integral_chernForm_eq_degree L h g
    unfold integralComplexCurveTwoForm at hdeg
    rw [← hdeg, ← integral_const_mul]
  · intro c hc i U hU hUc hUi
    rw [lsuC_integral g hU (c.symm.injOn.mono hUc) (fun z hz => hreal c hc z (hUc hz)) φ]
    exact setIntegral_congr_fun hU fun z hz => hkey c hc i z (hUc hz) (hUi z hz)
  · intro x i hi hev
    simp only [φ]
    rw [lsuC_chern h W hW i x hi]
    have h0 : (Real.log ∘ W i) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hev] with y hy
      simp [hy]
    have h1 : (manifoldLeviForm ℂ (fun _ : D => (0 : ℝ)) x 1 1).re = 0 := by
      have h2 := manifoldLeviForm_neg (E := ℂ) (fun _ : D => (0 : ℝ)) x
      have h3 : (-(fun _ : D => (0 : ℝ))) = fun _ : D => (0 : ℝ) := by funext y; simp
      rw [h3] at h2
      have h4 := congrArg (fun T => (T (1 : ℂ) (1 : ℂ)).re) h2
      simp only [LinearMap.neg_apply, Complex.neg_re] at h4
      linarith
    rw [manifoldLeviForm_congr_of_eventuallyEq h0, h1]
    simp

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- C: Chern--Weil for the normal bundle of a component, localized in charts. -/
theorem lsu_curvature_total (P : C.PoincareKahlerInput N) (j : Fin B.numComponents) :
    letI := N.ambientCharts
    letI := N.componentCharts j
    letI : MeasurableSpace (B.component j) := borel _
    ∃ (μ : Measure (B.component j)) (φ : B.component j → ℝ), Integrable φ μ ∧
      ∫ x, φ x ∂μ = Real.pi * ((uvShell_divisorRestriction N P j).selfIntersection : ℝ) ∧
      (∀ c : OpenPartialHomeomorph (B.component j) ℂ,
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source →
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target →
        ∀ (i : (P.sectionNorm j).line.Index) (U : Set ℂ), MeasurableSet U → U ⊆ c.target →
          (∀ z ∈ U, ((c.symm z).1 : C.analyticSpace) ∈ (P.sectionNorm j).line.domain i) →
          ∫ x in c.symm '' U, φ x ∂μ = ∫ z in U, lsuBaseKappa P j i c z) ∧
      (∀ (x : B.component j) (i : (P.sectionNorm j).line.Index),
        (x.1 : C.analyticSpace) ∈ (P.sectionNorm j).line.domain i →
        (∀ᶠ y in nhds (x.1 : C.analyticSpace), (P.sectionNorm j).weight i y = 1) → φ x = 0) := by
  let := N.ambientCharts
  let := N.ambientComplex
  let := N.ambientReal
  let := N.componentCharts j
  let := N.componentComplex j
  let := N.componentReal j
  let : MeasurableSpace (B.component j) := borel _
  have : BorelSpace (B.component j) := ⟨rfl⟩
  have : CompactSpace C.analyticSpace := C.compactSpace
  have : CompactSpace (B.component j) :=
    isCompact_iff_compactSpace.mp (B.component_closed j).isCompact
  let J := uvShell_divisorRestriction N P j
  let H := P.sectionNorm j
  have hval : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Subtype.val : B.component j → C.analyticSpace) :=
    (N.component_holo j).contMDiff.restrictScalars ℝ
  have hsm (i : J.line.ι) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun x : J.line.cover i => H.weight i x.1.1) := by
    intro x
    have hx : x.1.1 ∈ H.line.domain i := x.2
    exact ((H.weight_smooth i).contMDiffAt ((H.line.isOpen_domain i).mem_nhds hx)).comp x
      ((hval x.1).comp x (contMDiff_subtype_val x))
  let h : AlgebraicGeometry.Kollar.HermitianLineMetric J.line :=
    { weight := fun i x => H.weight i x.1.1
      smooth_weight := hsm
      weight_pos := fun i x => H.weight_pos i x.1.1 x.2
      compat := fun i k x hi hk => by
        have h1 := H.weight_transition i k x.1 ⟨hi, hk⟩
        rw [Complex.normSq_eq_norm_sq] at h1
        exact h1 }
  obtain ⟨μ, φ, h1, h2, h3, h4⟩ :=
    lsuC_general h (fun i x => H.weight i x.1) (fun _ _ => rfl)
  refine ⟨μ, φ, h1, ?_, ?_, ?_⟩
  · rw [h2, divisorRestriction_degree_eq_normal_degree J, normal_degree_eq_selfIntersection J]
  · intro c _ hc i U hU hUc hUi
    exact h3 c hc i U hU hUc hUi
  · intro x i hx hev
    exact h4 x i hx (continuous_subtype_val.continuousAt.eventually hev)

end PartC

section PartD

section LsuDAbstract

theorem lsuD_alt_swap (φ : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (v w : ℂ) : φ ![v, w] = - φ ![w, v] := by
  have h := φ.toAlternatingMap.map_swap ![w, v] (i := 0) (j := 1) (by decide)
  have h2 : (![w, v] : Fin 2 → ℂ) ∘ (Equiv.swap (0 : Fin 2) 1) = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  rw [h2] at h
  exact h

theorem lsuD_alt_neg (φ : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (v w : ℂ) : φ ![v, -w] = - φ ![v, w] := by
  have h := φ.toAlternatingMap.map_update_neg ![v, w] 1 w
  have h1 : Function.update ![v, w] 1 (-w) = ![v, -w] := by
    funext i
    fin_cases i <;> rfl
  have h2 : Function.update ![v, w] 1 w = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, h2] at h
  exact h

theorem lsuD_alt_self (φ : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (v : ℂ) : φ ![v, v] = 0 := by
  have := lsuD_alt_swap φ v v
  linarith

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ∞ X]

/-- The real differential of a curve in a Riemann surface, as a map of the model space. -/
def lsuD_d (f : ℂ → X) (z v : ℂ) : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v

/-- The squared length of the image of the first basis vector. -/
def lsuD_len (Q : PoincareKahlerPair ℂ X) (f : ℂ → X) (z : ℂ) : ℝ :=
  Q.metric.inner (f z) (lsuD_d f z 1) (lsuD_d f z 1)

theorem lsuD_form_self (Q : PoincareKahlerPair ℂ X) (x : X) (v : ℂ) :
    poincareTwoFormValue Q.form x v v = 0 :=
  lsuD_alt_self (Q.form.val x) v

theorem lsuD_form_swap (Q : PoincareKahlerPair ℂ X) (x : X) (v w : ℂ) :
    poincareTwoFormValue Q.form x v w = - poincareTwoFormValue Q.form x w v :=
  lsuD_alt_swap (Q.form.val x) v w

theorem lsuD_form_neg (Q : PoincareKahlerPair ℂ X) (x : X) (v w : ℂ) :
    poincareTwoFormValue Q.form x v (-w) = - poincareTwoFormValue Q.form x v w :=
  lsuD_alt_neg (Q.form.val x) v w

theorem lsuD_inner_I_right (Q : PoincareKahlerPair ℂ X) (x : X) (v : ℂ) :
    Q.metric.inner x v (Complex.I * v : ℂ) = 0 := by
  have h : (Complex.I • (Complex.I * v) : ℂ) = -v := by
    rw [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]; simp
  have h1 := Q.metric_eq x v (Complex.I * v)
  rw [h, lsuD_form_neg, lsuD_form_self, neg_zero] at h1
  exact h1

theorem lsuD_inner_I_left (Q : PoincareKahlerPair ℂ X) (x : X) (v : ℂ) :
    Q.metric.inner x (Complex.I * v : ℂ) v = 0 := by
  have h1 := Q.metric_eq x (Complex.I * v) v
  rw [smul_eq_mul, lsuD_form_self] at h1
  exact h1

theorem lsuD_inner_I_I (Q : PoincareKahlerPair ℂ X) (x : X) (v : ℂ) :
    Q.metric.inner x (Complex.I * v : ℂ) (Complex.I * v : ℂ) = Q.metric.inner x v v := by
  have h : (Complex.I • (Complex.I * v) : ℂ) = -v := by
    rw [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]; simp
  have h1 := Q.metric_eq x (Complex.I * v) (Complex.I * v)
  have h2 := Q.metric_eq x v v
  rw [h, lsuD_form_neg, lsuD_form_swap, neg_neg] at h1
  exact h1.trans h2.symm

theorem lsuD_len_nonneg (Q : PoincareKahlerPair ℂ X) (f : ℂ → X) (z : ℂ) : 0 ≤ lsuD_len Q f z := by
  unfold lsuD_len
  by_cases h : lsuD_d f z 1 = 0
  · rw [h]; exact (congrArg (fun T => T (0 : ℂ)) (map_zero (Q.metric.inner (f z)))).ge
  · exact (Q.metric.pos _ _ h).le

theorem lsuD_len_pos (Q : PoincareKahlerPair ℂ X) (f : ℂ → X) (z : ℂ)
    (h : lsuD_d f z 1 ≠ 0) : 0 < lsuD_len Q f z :=
  Q.metric.pos _ _ h

theorem lsuD_len_continuousOn (Q : PoincareKahlerPair ℂ X) {f : ℂ → X} {W : Set ℂ} (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f W) : ContinuousOn (lsuD_len Q f) W := by
  have h : ContDiffOn ℝ ∞ (lsuD_len Q f) W :=
    smoothDensity_pullbackMetric_smooth Q.metric hW hf (1 : ℂ) (1 : ℂ)
  exact h.continuousOn

theorem lsuD_basis_addHaar : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
  rw [← Complex.toBasis_orthonormalBasisOneI]
  exact Complex.orthonormalBasisOneI.addHaar_eq_volume

/-- Volume of the image of a conformal map. -/
theorem lsuD_volume_image [MeasurableSpace X] [BorelSpace X] [LindelofSpace X]
    (Q : PoincareKahlerPair ℂ X) {f : ℂ → X} {U : Set ℂ} (hU : MeasurableSet U)
    (hinj : Set.InjOn f U)
    (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hJ : ∀ z ∈ U, lsuD_d f z Complex.I = Complex.I * lsuD_d f z 1) :
    let g := Q.metric.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g.toRiemannianMetric⟩
    letI := Bundle.instIsContinuousRiemannianBundle g
    riemannianVolume 𝓘(ℝ, ℂ) X (f '' U) = ∫⁻ z in U, ENNReal.ofReal (lsuD_len Q f z) := by
  intro g
  let _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g.toRiemannianMetric⟩
  have _ := Bundle.instIsContinuousRiemannianBundle g
  have h := smoothDensity_volume_image_basis (V := ℂ) (X := X) Complex.basisOneI
    (Fintype.equivOfCardEq (by simp)) hU hinj hf
  refine h.trans ?_
  rw [lsuD_basis_addHaar]
  refine setLIntegral_congr_fun hU fun z hz => ?_
  congr 1
  unfold smoothDensity_jacobian
  have h01 : Q.metric.inner (f z) (lsuD_d f z 1) (lsuD_d f z Complex.I) = 0 := by
    rw [hJ z hz]
    exact lsuD_inner_I_right Q (f z) _
  have h10 : Q.metric.inner (f z) (lsuD_d f z Complex.I) (lsuD_d f z 1) = 0 := by
    rw [hJ z hz]
    exact lsuD_inner_I_left Q (f z) _
  have h11 : Q.metric.inner (f z) (lsuD_d f z Complex.I) (lsuD_d f z Complex.I) =
      lsuD_len Q f z := by
    rw [hJ z hz]
    exact lsuD_inner_I_I Q (f z) _
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one]
  change √(lsuD_len Q f z * Q.metric.inner (f z) (lsuD_d f z Complex.I) (lsuD_d f z Complex.I) -
    Q.metric.inner (f z) (lsuD_d f z 1) (lsuD_d f z Complex.I) *
      Q.metric.inner (f z) (lsuD_d f z Complex.I) (lsuD_d f z 1)) = _
  rw [h01, h10, h11, mul_zero, sub_zero]
  exact Real.sqrt_mul_self (lsuD_len_nonneg Q f z)

theorem lsuD_d_congr {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f g : ℂ → Y} {z : ℂ}
    (h : f =ᶠ[nhds z] g) (v : ℂ) : lsuD_d f z v = lsuD_d g z v := by
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
  unfold lsuD_d
  rw [h1]
  rfl

theorem lsuD_d_val {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {S : TopologicalSpace.Opens Y} (f : ℂ → S) (z v : ℂ) :
    lsuD_d (Subtype.val ∘ f) z v = lsuD_d f z v :=
  TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := S) (f := f) v

/-- The lift of a map to an open part. -/
theorem lsuD_exists_lift {D : Type} [TopologicalSpace D] {S : TopologicalSpace.Opens D}
    {g : ℂ → D} {W : Set ℂ} (hgS : ∀ z ∈ W, g z ∈ S) {z₀ : ℂ} (hz₀ : z₀ ∈ W) :
    ∃ f : ℂ → S, ∀ z ∈ W, (f z : D) = g z := by
  classical
  refine ⟨fun z => if h : g z ∈ S then ⟨g z, h⟩ else ⟨g z₀, hgS z₀ hz₀⟩, fun z hz => ?_⟩
  simp only [dite_eq_left (hgS z hz)]

variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ∞ D]
  {S : TopologicalSpace.Opens D}

/-- The area density of a map into the ambient curve, for a metric on an open part. -/
def lsuD_area (Q : PoincareKahlerPair ℂ S) (g : ℂ → D) (z : ℂ) : ℝ := by
  classical
  exact if h : g z ∈ S then Q.metric.inner ⟨g z, h⟩ (lsuD_d g z 1) (lsuD_d g z 1) else 0

theorem lsuD_area_eq_len (Q : PoincareKahlerPair ℂ S) {g : ℂ → D} {f : ℂ → S} {z : ℂ}
    (h : (Subtype.val ∘ f) =ᶠ[nhds z] g) : lsuD_area Q g z = lsuD_len Q f z := by
  have h0 : (f z : D) = g z := h.self_of_nhds
  have hz : g z ∈ S := h0 ▸ (f z).2
  have h1 : lsuD_d f z 1 = lsuD_d g z 1 := (lsuD_d_val f z 1).symm.trans (lsuD_d_congr h 1)
  have h2 : f z = ⟨g z, hz⟩ := Subtype.ext h0
  unfold lsuD_area lsuD_len
  rw [dite_eq_left hz, h1]
  exact congrArg (fun x : S => (Q.metric.inner x (lsuD_d g z 1) (lsuD_d g z 1) : ℝ)) h2.symm

theorem lsuD_open_chart (Q : PoincareKahlerPair ℂ S) {g : ℂ → D} {W : Set ℂ} (hW : IsOpen W)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g W) (hgS : ∀ z ∈ W, g z ∈ S) (hinj : Set.InjOn g W)
    (hJ : ∀ z ∈ W, lsuD_d g z Complex.I = Complex.I * lsuD_d g z 1)
    (hne : ∀ z ∈ W, lsuD_d g z 1 ≠ 0)
    [MeasurableSpace S] [BorelSpace S] [LindelofSpace S] [MeasurableSpace D] [BorelSpace D] :
    let m := Q.metric.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨m.toRiemannianMetric⟩
    letI := Bundle.instIsContinuousRiemannianBundle m
    ContinuousOn (lsuD_area Q g) W ∧ (∀ z ∈ W, 0 < lsuD_area Q g z) ∧
    ∀ U : Set ℂ, MeasurableSet U → U ⊆ W →
      Measure.map (Subtype.val : S → D) (riemannianVolume 𝓘(ℝ, ℂ) S) (g '' U) =
        ∫⁻ z in U, ENNReal.ofReal (lsuD_area Q g z) := by
  intro m
  let _ : RiemannianBundle (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨m.toRiemannianMetric⟩
  have _ := Bundle.instIsContinuousRiemannianBundle m
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z₀, hz₀⟩
  · refine ⟨continuousOn_empty _, fun z hz => hz.elim, fun U _ hUW => ?_⟩
    rw [Set.subset_empty_iff.mp hUW]
    simp
  obtain ⟨f, hf⟩ := lsuD_exists_lift hgS hz₀
  have hev : ∀ z ∈ W, (Subtype.val ∘ f) =ᶠ[nhds z] g := fun z hz =>
    Filter.eventually_of_mem (hW.mem_nhds hz) hf
  have hd : ∀ z ∈ W, ∀ v, lsuD_d f z v = lsuD_d g z v := fun z hz v =>
    (lsuD_d_val f z v).symm.trans (lsuD_d_congr (hev z hz) v)
  have harea : ∀ z ∈ W, lsuD_area Q g z = lsuD_len Q f z := fun z hz =>
    lsuD_area_eq_len Q (hev z hz)
  have hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f W :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff S f W).mp (hg.congr hf)
  refine ⟨(lsuD_len_continuousOn Q hW hfs).congr harea, fun z hz => ?_, fun U hU hUW => ?_⟩
  · rw [harea z hz]
    exact lsuD_len_pos Q f z (by rw [hd z hz]; exact hne z hz)
  · have hemb : MeasurableEmbedding (Subtype.val : S → D) :=
      S.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
    rw [hemb.map_apply]
    have himg : (Subtype.val : S → D) ⁻¹' (g '' U) = f '' U := by
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, hz, Subtype.ext ((hf z (hUW hz)).trans hzx)⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (hf z (hUW hz)).symm⟩
    rw [himg]
    refine (lsuD_volume_image Q hU ?_ ?_ ?_).trans ?_
    · intro z hz w hw hzw
      apply hinj (hUW hz) (hUW hw)
      rw [← hf z (hUW hz), ← hf w (hUW hw), hzw]
    · intro z hz
      exact (hfs.contMDiffAt (hW.mem_nhds (hUW hz))).mdifferentiableAt (by simp)
    · intro z hz
      rw [hd z (hUW hz), hd z (hUW hz)]
      exact hJ z (hUW hz)
    · refine setLIntegral_congr_fun hU fun z hz => ?_
      rw [harea z (hUW hz)]

end LsuDAbstract

theorem lsuD_complexAnnulus_measurable (r₁ r₂ : ℝ) : MeasurableSet (complexAnnulus r₁ r₂) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem lsuD_lintegral_inv {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h : r₁ < r₂) :
    ∫⁻ r in Set.Ioo r₁ r₂, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log r₂ - Real.log r₁) := by
  have h2 : 0 < r₂ := h₁.trans h
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioo r₁ r₂) := by
    have h3 : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc r₁ r₂) :=
      continuousOn_inv₀.mono fun x hx => (h₁.trans_le hx.1).ne'
    exact h3.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
      integral_inv_of_pos h₁ h2, Real.log_div h2.ne' h₁.ne']
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact inv_nonneg.mpr (h₁.trans hx.1).le

theorem lsuD_logPolar_annulus {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h : r₁ < r₂) :
    crossingLogPolarMeasure (complexAnnulus r₁ r₂) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.log r₂ - Real.log r₁) := by
  unfold crossingLogPolarMeasure
  rw [withDensity_apply _ (lsuD_complexAnnulus_measurable r₁ r₂),
    ← lintegral_indicator (lsuD_complexAnnulus_measurable r₁ r₂),
    ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      (complexAnnulus r₁ r₂).indicator (fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
        (Complex.polarCoord.symm p) =
      (Set.Ioo r₁ r₂ ×ˢ Set.univ).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1⁻¹) p := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
    by_cases hr : p.1 ∈ Set.Ioo r₁ r₂
    · rw [Set.indicator_of_mem (show p ∈ Set.Ioo r₁ r₂ ×ˢ Set.univ from ⟨hr, trivial⟩),
        Set.indicator_of_mem (show Complex.polarCoord.symm p ∈ complexAnnulus r₁ r₂ from by
          show r₁ < ‖_‖ ∧ ‖_‖ < r₂
          rw [hn]; exact hr), hn, smul_eq_mul, ← ENNReal.ofReal_mul hp0.le]
      congr 1
      field_simp
    · rw [Set.indicator_of_notMem (show p ∉ Set.Ioo r₁ r₂ ×ˢ Set.univ from fun h3 => hr h3.1),
        Set.indicator_of_notMem (show Complex.polarCoord.symm p ∉ complexAnnulus r₁ r₂ from by
          intro h3
          apply hr
          have h4 : r₁ < ‖_‖ ∧ ‖_‖ < r₂ := h3
          rw [hn] at h4
          exact h4), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
  have hset : (Set.Ioo r₁ r₂ ×ˢ Set.univ) ∩ polarCoord.target =
      Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext p
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨hp.1, hq.2⟩
    · rintro ⟨hp, hq⟩
      exact ⟨⟨hp, trivial⟩, ⟨h₁.trans hp.1, hq⟩⟩
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmul := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Set.Ioo r₁ r₂))
    (ν := (volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi))
    (f := fun r => ENNReal.ofReal r⁻¹) (g := fun _ => 1)
    (by fun_prop) (by fun_prop)
  simp only [mul_one] at hmul
  rw [hmul, lsuD_lintegral_inv h₁ h, setLIntegral_one, Real.volume_Ioo, mul_comm]
  congr 2
  ring

theorem lsuD_logPolar_sfinite : SigmaFinite crossingLogPolarMeasure := by
  unfold crossingLogPolarMeasure
  infer_instance

attribute [local instance] lsuD_logPolar_sfinite

theorem lsuD_model_rect {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y) {d₁ d₂ : ℂ → ℝ≥0∞}
    (hd₁ : Measurable d₁) (hd₂ : Measurable d₂) {S₁ S₂ : Set ℂ}
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) :
    crossingModelMeasure gi gj d₁ d₂ (S₁ ×ˢ S₂) =
      (ENNReal.ofReal (circleEnergy gj) *
          ((∫⁻ z in S₁, d₁ z ∂crossingLogPolarMeasure) * crossingLogPolarMeasure S₂) +
        ENNReal.ofReal (circleEnergy gi) *
          (crossingLogPolarMeasure S₁ * ∫⁻ z in S₂, d₂ z ∂crossingLogPolarMeasure)) /
        ENNReal.ofReal (2 * Real.pi) := by
  rw [crossingModelMeasure_eq gi gj d₁ d₂ _ (h₁.prod h₂)]
  unfold crossingReferenceMeasure
  rw [← Measure.prod_restrict]
  simp only [div_eq_mul_inv]
  have hm1 : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (circleEnergy gj) * d₁ z.1) := by fun_prop
  have hm2 : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (circleEnergy gi) * d₂ z.2) := by fun_prop
  have hm3 : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (circleEnergy gj) * d₁ z.1 +
      ENNReal.ofReal (circleEnergy gi) * d₂ z.2) := hm1.add hm2
  rw [lintegral_mul_const _ hm3, lintegral_add_left hm1,
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have hmul1 := lintegral_prod_mul (μ := crossingLogPolarMeasure.restrict S₁)
    (ν := crossingLogPolarMeasure.restrict S₂) (f := d₁) (g := fun _ => 1)
    hd₁.aemeasurable (by fun_prop)
  have hmul2 := lintegral_prod_mul (μ := crossingLogPolarMeasure.restrict S₁)
    (ν := crossingLogPolarMeasure.restrict S₂) (f := fun _ => 1) (g := d₂)
    (by fun_prop) hd₂.aemeasurable
  simp only [mul_one, one_mul, setLIntegral_one] at hmul1 hmul2
  rw [hmul1, hmul2]

section LsuDCharts
variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) ∞ Y]

theorem lsuD_symm_smooth (c : OpenPartialHomeomorph Y V)
    (hc' : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, V) c.symm c.target) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c.symm c.target := by
  have : IsManifold 𝓘(ℂ, V) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have h : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ c.symm c.target := hc'.contMDiffOn c.open_target
  exact h.restrictScalars ℝ

theorem lsuD_chart_smooth (c : OpenPartialHomeomorph Y V)
    (hc : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, V) c c.source) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c c.source := by
  have : IsManifold 𝓘(ℂ, V) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have h : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) ∞ c c.source := hc.contMDiffOn c.open_source
  exact h.restrictScalars ℝ

theorem lsuD_symm_injective (c : OpenPartialHomeomorph Y V)
    (hc : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, V) c c.source)
    (hc' : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, V) c.symm c.target) {z : V} (hz : z ∈ c.target) :
    Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm z) := by
  have h : c.MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) :=
    ⟨(lsuD_chart_smooth c hc).mdifferentiableOn (by simp),
      (lsuD_symm_smooth c hc').mdifferentiableOn (by simp)⟩
  exact h.symm.mfderiv_injective hz

end LsuDCharts

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- D1: the component area in a holomorphic chart. -/
theorem lsu_area_chart (K : C.PoincareKahler P) (j : Fin B.numComponents)
    (c : OpenPartialHomeomorph (B.component j) ℂ)
    (hc : letI := N.componentCharts j; MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source)
    (hc' : letI := N.componentCharts j; MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target) :
    ContinuousOn (lsuBaseArea K j c) (c.target ∩ c.symm ⁻¹' (B.smoothComponent j : Set (B.component j))) ∧
    (∀ z ∈ c.target ∩ c.symm ⁻¹' (B.smoothComponent j : Set (B.component j)), 0 < lsuBaseArea K j c z) ∧
    ∀ U : Set ℂ, MeasurableSet U →
      U ⊆ c.target ∩ c.symm ⁻¹' (B.smoothComponent j : Set (B.component j)) →
      lsuAreaMeasure K j (c.symm '' U) = ∫⁻ z in U, ENNReal.ofReal (lsuBaseArea K j c z) := by
  let := N.componentCharts j
  let := N.componentComplex j
  let := N.componentReal j
  let : MeasurableSpace (B.component j) := borel _
  have : BorelSpace (B.component j) := ⟨rfl⟩
  let : MeasurableSpace (B.smoothComponent j) := borel _
  have : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' (B.smoothComponent j : Set (B.component j))) :=
    c.isOpen_inter_preimage_symm (B.smoothComponent j).isOpen
  have hs := lsuD_symm_smooth c hc'
  refine lsuD_open_chart (K.curvePair j) hW (g := c.symm) (hs.mono Set.inter_subset_left)
    (fun z hz => hz.2) (c.symm.injOn.mono (by intro z hz; exact hz.1)) ?_ ?_
  · intro z hz
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm z :=
      hc'.mdifferentiableAt (c.open_target.mem_nhds hz.1)
    have h2 := smoothDensity_mfderiv_complex h1 (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h2
    exact h2
  · intro z hz h0
    have h1 := lsuD_symm_injective c hc hc' hz.1
    have h2 : (1 : ℂ) = 0 := h1 (h0.trans (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z)).symm)
    exact one_ne_zero h2

/-- D2 -/
theorem lsu_area_compact (K : C.PoincareKahler P) (j : Fin B.numComponents)
    {s : Set (B.component j)} (hs : IsCompact s) (hsm : s ⊆ (B.smoothComponent j : Set (B.component j))) :
    lsuAreaMeasure K j s < ⊤ := by
  let := N.componentCharts j
  let := N.componentComplex j
  let : MeasurableSpace (B.component j) := borel _
  have : BorelSpace (B.component j) := ⟨rfl⟩
  let : MeasurableSpace (B.smoothComponent j) := borel _
  have : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
  let g := (K.curvePair j).metric.toContinuousRiemannianMetric
  let : RiemannianBundle (fun x : B.smoothComponent j => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨g.toRiemannianMetric⟩
  have := Bundle.instIsContinuousRiemannianBundle g
  have hemb : MeasurableEmbedding (Subtype.val : B.smoothComponent j → B.component j) :=
    (B.smoothComponent j).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have h1 : lsuAreaMeasure K j s = riemannianVolume 𝓘(ℝ, ℂ) (B.smoothComponent j)
      ((Subtype.val : B.smoothComponent j → B.component j) ⁻¹' s) := hemb.map_apply _ _
  rw [h1]
  have h2 : IsCompact ((Subtype.val : B.smoothComponent j → B.component j) ⁻¹' s) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range,
      Set.inter_eq_left.mpr]
    · exact hs
    · intro x hx
      exact ⟨⟨x, hsm hx⟩, rfl⟩
  have h3 : IsLocallyFiniteMeasure (riemannianVolume 𝓘(ℝ, ℂ) (B.smoothComponent j)) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume
  have h4 : IsFiniteMeasureOnCompacts (riemannianVolume 𝓘(ℝ, ℂ) (B.smoothComponent j)) :=
    isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure
  exact h2.measure_lt_top

/-- A map into a component is smooth as soon as it is smooth in the compactification. -/
theorem lsuD_component_smooth (N : C.NormalTubes B) (j : Fin B.numComponents)
    {g : ℂ → B.component j} {W : Set ℂ} (hW : IsOpen W)
    (hg : letI := N.ambientCharts
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Subtype.val ∘ g : ℂ → C.analyticSpace) W) :
    letI := N.componentCharts j
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g W := by
  let := N.ambientCharts
  let := N.componentCharts j
  have hgc : ContinuousOn g W :=
    (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr hg.continuousOn
  intro z₀ hz₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  set T := N.tube j
  set φ := T.productChart (g z₀)
  have hbase : ∀ᶠ z in nhds z₀, g z ∈ T.base (g z₀) :=
    (hgc.continuousAt (hW.mem_nhds hz₀)).eventually
      ((T.base (g z₀)).isOpen.mem_nhds (T.base_mem (g z₀)))
  have hsrc : ∀ b ∈ T.base (g z₀), ((b, 0) : B.component j × ℂ) ∈ φ.source := by
    intro b hb
    rw [show φ.source = _ from T.source_eq (g z₀)]
    exact ⟨hb, by simp⟩
  have hinv : ∀ b ∈ T.base (g z₀), φ.symm (b : C.analyticSpace) = (b, 0) := by
    intro b hb
    rw [← T.zero_section (g z₀) b hb]
    exact φ.left_inv (hsrc b hb)
  have htar : ((g z₀ : B.component j) : C.analyticSpace) ∈ φ.target := by
    rw [← T.zero_section (g z₀) (g z₀) (T.base_mem _)]
    exact φ.map_source (hsrc _ (T.base_mem _))
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ φ.symm
      ((Subtype.val ∘ g : ℂ → C.analyticSpace) z₀) :=
    (T.smooth_product_inv (g z₀)).contMDiffAt (φ.open_target.mem_nhds htar)
  have h2 := (h1.comp z₀ (hg.contMDiffAt (hW.mem_nhds hz₀))).fst
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hbase] with z hz
  simp only [Function.comp_apply]
  rw [hinv _ hz]

/-- The complex linearity and injectivity of the differential of a map into a component. -/
theorem lsuD_component_deriv (N : C.NormalTubes B) (j : Fin B.numComponents)
    {g : ℂ → B.component j} {W : Set ℂ} (hW : IsOpen W)
    (hgS : ∀ z ∈ W, g z ∈ B.smoothComponent j)
    {F : ℂ → C.analyticSpace} (hF : ∀ z ∈ W, ((g z : B.component j) : C.analyticSpace) = F z)
    (hFh : letI := N.ambientCharts
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) F W)
    (hFi : letI := N.ambientCharts
      ∀ z ∈ W, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z)) :
    letI := N.componentCharts j
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g W ∧
    (∀ z ∈ W, lsuD_d g z Complex.I = Complex.I * lsuD_d g z 1) ∧
    (∀ z ∈ W, lsuD_d g z 1 ≠ 0) := by
  let := N.ambientCharts
  let := N.ambientComplex
  let := N.componentCharts j
  let := N.componentComplex j
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ F W := by
    have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ F W := by
      have : IsManifold 𝓘(ℂ, ℂ × ℂ) 1 C.analyticSpace := IsManifold.of_le (n := ⊤) (by simp)
      exact hFh.contMDiffOn hW
    exact h.restrictScalars ℝ
  have hgs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g W :=
    lsuD_component_smooth N j hW (hFs.congr hF)
  have hval := N.component_holo j
  have hvalR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Subtype.val : B.component j → C.analyticSpace) := by
    have h : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
        (Subtype.val : B.component j → C.analyticSpace) := by
      have : IsManifold 𝓘(ℂ, ℂ × ℂ) 1 C.analyticSpace := IsManifold.of_le (n := ⊤) (by simp)
      have : IsManifold 𝓘(ℂ, ℂ) 1 (B.component j) := IsManifold.of_le (n := ⊤) (by simp)
      exact hval.contMDiff
    exact h.restrictScalars ℝ
  have hchain : ∀ z ∈ W, ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : B.component j → C.analyticSpace) (g z)
        (lsuD_d g z v) : ℂ × ℂ) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z v := by
    intro z hz v
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Subtype.val : B.component j → C.analyticSpace) (g z) :=
      hvalR.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z :=
      (hgs.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp z h1 h2
    have h4 : ((Subtype.val : B.component j → C.analyticSpace) ∘ g) =ᶠ[nhds z] F :=
      Filter.eventually_of_mem (hW.mem_nhds hz) hF
    have h5 := h4.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
    rw [h3] at h5
    exact congrArg (fun T : ℂ →L[ℝ] (ℂ × ℂ) => T v) h5
  have hinj : ∀ z ∈ W, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : B.component j → C.analyticSpace) (g z)) := by
    intro z hz
    have h1 := poincareCurveDerivative N j ⟨g z, hgS z hz⟩
    intro v w hvw
    apply h1
    exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := B.smoothComponent j)
      (J := 𝓘(ℝ, ℂ)) (I := 𝓘(ℝ, ℂ × ℂ)) (f := (Subtype.val : B.component j → C.analyticSpace))
      (x := ⟨g z, hgS z hz⟩) v).trans (hvw.trans
      (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := B.smoothComponent j)
      (J := 𝓘(ℝ, ℂ)) (I := 𝓘(ℝ, ℂ × ℂ)) (f := (Subtype.val : B.component j → C.analyticSpace))
      (x := ⟨g z, hgS z hz⟩) w).symm)
  refine ⟨hgs, fun z hz => ?_, fun z hz h0 => ?_⟩
  · apply hinj z hz
    have h1 := smoothDensity_mfderiv_complex (hval (g z)) (lsuD_d g z 1)
    have h2 := smoothDensity_mfderiv_complex
      ((hFh.mdifferentiableAt (hW.mem_nhds hz) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) F z)) (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h2
    refine (hchain z hz Complex.I).trans (h2.trans ?_)
    refine Eq.trans ?_ h1.symm
    exact congrArg (fun T : ℂ × ℂ => Complex.I • T) (hchain z hz 1).symm
  · have h1 := hchain z hz 1
    rw [h0] at h1
    have h2 : (1 : ℂ) = 0 := hFi z hz (h1.symm.trans ((map_zero
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : B.component j → C.analyticSpace) (g z))).trans
      (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z)).symm))
    exact one_ne_zero h2

/-- The component density in terms of an extension of the parametrization to the plane. -/
theorem lsuD_density_form (K : C.PoincareKahler P) (j : Fin B.numComponents) {R : ℝ}
    (a : crossingPuncturedDisk R → B.smoothComponent j) (g : ℂ → B.component j)
    (hg : ∀ w : crossingPuncturedDisk R, g w.1 = (a w).1) (z : ℂ)
    (h : z ∈ crossingPuncturedDisk R) :
    letI := N.componentCharts j
    letI := N.componentReal j
    letI := N.componentComplex j
    crossingComponentDensity K j a z =
      ENNReal.ofReal (poincareTwoFormValue (K.curvePair j).form (a ⟨z, h⟩)
        (lsuD_d g z 1) (lsuD_d g z Complex.I) * ‖z‖ ^ 2) := by
  let := N.componentCharts j
  let := N.componentReal j
  let := N.componentComplex j
  have hd : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a ⟨z, h⟩ v : ℂ) = lsuD_d g z v := by
    intro v
    have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := B.smoothComponent j)
      (J := 𝓘(ℝ, ℂ)) (I := 𝓘(ℝ, ℂ)) (f := a) (x := ⟨z, h⟩) v
    have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := crossingPuncturedDisk R)
      (J := 𝓘(ℝ, ℂ)) (I := 𝓘(ℝ, ℂ)) (f := g) (x := ⟨z, h⟩) v
    have h3 : (Subtype.val : B.smoothComponent j → B.component j) ∘ a =
        g ∘ (Subtype.val : crossingPuncturedDisk R → ℂ) := funext fun w => (hg w).symm
    rw [h3] at h1
    exact h1.symm.trans h2
  unfold crossingComponentDensity
  rw [dite_eq_left h]
  exact congrArg₂ (fun v w : ℂ => ENNReal.ofReal
    (poincareTwoFormValue (K.curvePair j).form (a ⟨z, h⟩) v w * ‖z‖ ^ 2)) (hd 1) (hd Complex.I)

/-- The component density in terms of an extension of the parametrization to the plane. -/
theorem lsuD_density_restrict (K : C.PoincareKahler P) (j : Fin B.numComponents) {R R' : ℝ}
    (hR : R' ≤ R)
    (a : crossingPuncturedDisk R → B.smoothComponent j) (z : ℂ)
    (h : z ∈ crossingPuncturedDisk R') :
    crossingComponentDensity K j
      (fun w : crossingPuncturedDisk R' => a ⟨w.1, w.2.1, w.2.2.trans_le hR⟩) z =
      crossingComponentDensity K j a z := by
  classical
  have hz : z ∈ crossingPuncturedDisk R := ⟨h.1, h.2.trans_le hR⟩
  let g : ℂ → B.component j := fun w =>
    if h : w ∈ crossingPuncturedDisk R then (a ⟨w, h⟩).1 else (a ⟨z, hz⟩).1
  have hg : ∀ w : crossingPuncturedDisk R, g w.1 = (a w).1 := fun w => dite_eq_left w.2
  have hg' : ∀ w : crossingPuncturedDisk R', g w.1 =
      ((fun w : crossingPuncturedDisk R' => a ⟨w.1, w.2.1, w.2.2.trans_le hR⟩) w).1 := fun w =>
    hg ⟨w.1, w.2.1, w.2.2.trans_le hR⟩
  rw [lsuD_density_form K j _ g hg' z h, lsuD_density_form K j a g hg z hz]

theorem lsuD_axis_core (K : C.PoincareKahler P) (j : Fin B.numComponents) {R : ℝ}
    (a : crossingPuncturedDisk R → B.smoothComponent j) {F : ℂ → C.analyticSpace}
    (ha : ∀ z : crossingPuncturedDisk R, B.smoothComponentInclusion j (a z) = F z.1)
    (hFh : letI := N.ambientCharts
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) F (crossingPuncturedDisk R))
    (hFi : letI := N.ambientCharts
      ∀ z ∈ crossingPuncturedDisk R, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z))
    (hFinj : Set.InjOn F (crossingPuncturedDisk R)) :
    Measurable (crossingComponentDensity K j a) ∧
    ∀ V : Set ℂ, MeasurableSet V → V ⊆ (crossingPuncturedDisk R : Set ℂ) →
      ∫⁻ z in V, crossingComponentDensity K j a z ∂crossingLogPolarMeasure =
        lsuAreaMeasure K j {x | ∃ z ∈ V, x.1 = F z} := by
  classical
  let := N.ambientCharts
  let := N.ambientComplex
  let := N.componentCharts j
  let := N.componentReal j
  let := N.componentComplex j
  let : MeasurableSpace (B.component j) := borel _
  have : BorelSpace (B.component j) := ⟨rfl⟩
  let : MeasurableSpace (B.smoothComponent j) := borel _
  have : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
  obtain ⟨p, hp⟩ := (B.component_connected j).nonempty
  set W : Set ℂ := (crossingPuncturedDisk R : Set ℂ) with hWdef
  have hW : IsOpen W := (crossingPuncturedDisk R).isOpen
  let g : ℂ → B.component j := fun w =>
    if h : w ∈ crossingPuncturedDisk R then (a ⟨w, h⟩).1 else ⟨p, hp⟩
  have hg : ∀ w : crossingPuncturedDisk R, g w.1 = (a w).1 := fun w => dite_eq_left w.2
  have hgS : ∀ z ∈ W, g z ∈ B.smoothComponent j := fun z hz => by
    rw [hg ⟨z, hz⟩]
    exact (a ⟨z, hz⟩).2
  have hF : ∀ z ∈ W, ((g z : B.component j) : C.analyticSpace) = F z := fun z hz => by
    rw [hg ⟨z, hz⟩]
    exact ha ⟨z, hz⟩
  obtain ⟨hgs, hJ, hne⟩ := lsuD_component_deriv N j hW hgS hF hFh hFi
  have hinj : Set.InjOn g W := fun z hz w hw hzw => hFinj hz hw (by
    rw [← hF z hz, ← hF w hw, hzw])
  obtain ⟨hcont, hpos, harea⟩ := lsuD_open_chart (K.curvePair j) hW hgs hgS hinj hJ hne
  have hden : ∀ z ∈ W, crossingComponentDensity K j a z =
      ENNReal.ofReal (lsuD_area (K.curvePair j) g z * ‖z‖ ^ 2) := by
    intro z hz
    rw [lsuD_density_form K j a g hg z hz, hJ z hz]
    have h1 : lsuD_area (K.curvePair j) g z =
        (K.curvePair j).metric.inner (a ⟨z, hz⟩) (lsuD_d g z 1) (lsuD_d g z 1) := by
      unfold lsuD_area
      rw [dite_eq_left (hgS z hz)]
      exact congrArg (fun x : B.smoothComponent j =>
        ((K.curvePair j).metric.inner x (lsuD_d g z 1) (lsuD_d g z 1) : ℝ))
        (Subtype.ext (hg ⟨z, hz⟩))
    have h2 := (K.curvePair j).metric_eq (a ⟨z, hz⟩) (lsuD_d g z 1) (lsuD_d g z 1)
    rw [h1]
    exact congrArg (fun t : ℝ => ENNReal.ofReal (t * ‖z‖ ^ 2)) h2.symm
  have hzero : ∀ z ∉ W, crossingComponentDensity K j a z = 0 := fun z hz => dite_eq_right hz
  have hmeas : Measurable (crossingComponentDensity K j a) := by
    have h1 : crossingComponentDensity K j a = W.piecewise
        (fun z => ENNReal.ofReal (lsuD_area (K.curvePair j) g z * ‖z‖ ^ 2)) (fun _ => 0) := by
      funext z
      by_cases hz : z ∈ W
      · rw [Set.piecewise_eq_of_mem _ _ _ hz, hden z hz]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hz, hzero z hz]
    rw [h1]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hW.measurableSet
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (hcont.mul (continuous_norm.pow 2).continuousOn)
  refine ⟨hmeas, fun V hV hVW => ?_⟩
  have himg : {x : B.component j | ∃ z ∈ V, x.1 = F z} = g '' V := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, Subtype.ext ((hF z (hVW hz)).trans hx.symm)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, hF z (hVW hz)⟩
  rw [himg]
  refine Eq.trans ?_ (harea V hV hVW).symm
  unfold crossingLogPolarMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) hmeas hV]
  refine setLIntegral_congr_fun hV fun z hz => ?_
  have hz0 : (0 : ℝ) < ‖z‖ := (hVW hz).1
  simp only [Pi.mul_apply]
  rw [hden z (hVW hz), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem lsuD_axis_linear (K : C.PoincareKahler P) (j : Fin B.numComponents) (b : B.crossings) {R : ℝ}
    (a : crossingPuncturedDisk R → B.smoothComponent j) (L : ℂ →L[ℂ] ℂ × ℂ)
    (hL : Function.Injective L)
    (hLt : letI := N.ambientCharts
      ∀ z ∈ crossingPuncturedDisk R, L z ∈ (N.crossingChart b).chart.target)
    (ha : letI := N.ambientCharts
      ∀ z : crossingPuncturedDisk R,
        B.smoothComponentInclusion j (a z) = (N.crossingChart b).chart.symm (L z.1)) :
    letI := N.ambientCharts
    Measurable (crossingComponentDensity K j a) ∧
    ∀ V : Set ℂ, MeasurableSet V → V ⊆ (crossingPuncturedDisk R : Set ℂ) →
      ∫⁻ z in V, crossingComponentDensity K j a z ∂crossingLogPolarMeasure =
        lsuAreaMeasure K j {x | ∃ z ∈ V, x.1 = (N.crossingChart b).chart.symm (L z)} := by
  let := N.ambientCharts
  let := N.ambientComplex
  set c := (N.crossingChart b).chart with hcdef
  have hc := (N.crossingChart b).holo
  have hc' := (N.crossingChart b).holo_inv
  have hLh : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) L := L.mdifferentiable
  have hLR : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) L := (L.restrictScalars ℝ).mdifferentiable
  refine lsuD_axis_core K j a (F := fun z => c.symm (L z)) ha ?_ ?_ ?_
  · exact hc'.comp (hLh.mdifferentiableOn) hLt
  · intro z hz
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) c.symm (L z) :=
      ((lsuD_symm_smooth c hc').contMDiffAt (c.open_target.mem_nhds (hLt z hz))).mdifferentiableAt
        (by simp)
    have h2 := mfderiv_comp z h1 (hLR z)
    have h3 := lsuD_symm_injective c hc hc' (hLt z hz)
    have h4 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) L z) = L.restrictScalars ℝ := by
      rw [mfderiv_eq_fderiv]
      exact (L.restrictScalars ℝ).fderiv
    have h5 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun z => c.symm (L z)) z = _ := h2
    rw [h5]
    intro v w hvw
    have h6 := h3 hvw
    rw [h4] at h6
    exact hL h6
  · intro z hz w hw hzw
    exact hL (c.symm.injOn (hLt z hz) (hLt w hw) hzw)

/-- D3 -/
theorem lsu_axis_density (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) :
    Measurable (A.density₁ K) ∧ Measurable (A.density₂ K) ∧
    ∀ V : Set ℂ, MeasurableSet V → V ⊆ (crossingPuncturedDisk R : Set ℂ) →
      ∫⁻ z in V, A.density₁ K z ∂crossingLogPolarMeasure = lsuAreaMeasure K A.j.1 (lsuAxis₁ N b A.j.1 V) ∧
      ∫⁻ z in V, A.density₂ K z ∂crossingLogPolarMeasure = lsuAreaMeasure K A.i.1 (lsuAxis₂ N b A.i.1 V) := by
  let := N.ambientCharts
  have h1 := lsuD_axis_linear K A.j.1 b A.first (ContinuousLinearMap.inl ℂ ℂ ℂ)
    (fun v w h => congrArg Prod.fst h) (by
      intro z hz
      rw [(N.crossingChart b).target_eq]
      exact ⟨by simpa using hz.2.trans_le A.radius_first,
        by simpa using (N.crossingChart b).secondRadius_pos⟩) A.first_eq
  have h2 := lsuD_axis_linear K A.i.1 b A.second (ContinuousLinearMap.inr ℂ ℂ ℂ)
    (fun v w h => congrArg Prod.snd h) (by
      intro z hz
      rw [(N.crossingChart b).target_eq]
      exact ⟨by simpa using (N.crossingChart b).firstRadius_pos,
        by simpa using hz.2.trans_le A.radius_second⟩) A.second_eq
  exact ⟨h1.1, h2.1, fun V hV hVW => ⟨h1.2 V hV hVW, h2.2 V hV hVW⟩⟩

/-- The part of an axis away from the crossing has finite area. -/
theorem lsuD_axis_area_finite (K : C.PoincareKahler P) (j : Fin B.numComponents) (b : B.crossings)
    (L : ℂ → ℂ × ℂ) (hLn : ∀ z, ‖z‖ ≤ ‖L z‖) {r : ℝ} (hr : 0 < r) {V : Set ℂ}
    (hV : ∀ z ∈ V, r < ‖z‖)
    (hLt : letI := N.ambientCharts
      ∀ z ∈ V, L z ∈ (N.crossingChart b).chart.target) :
    letI := N.ambientCharts
    lsuAreaMeasure K j {x | ∃ z ∈ V, x.1 = (N.crossingChart b).chart.symm (L z)} < ⊤ := by
  let := N.ambientCharts
  set c := (N.crossingChart b).chart with hcdef
  set T : Set (B.component j) := {x | ∃ z ∈ V, x.1 = c.symm (L z)} with hT
  have hcomp : CompactSpace (B.component j) :=
    isCompact_iff_compactSpace.mp (B.component_closed j).isCompact
  have hcl : IsCompact (closure T) := isClosed_closure.isCompact
  refine lt_of_le_of_lt (measure_mono subset_closure) (lsu_area_compact K j hcl ?_)
  intro x hx
  by_contra hxs
  have hxs' : ∃ l : Fin B.numComponents, l ≠ j ∧ x.1 ∈ B.component l := by
    by_contra hno
    push Not at hno
    apply hxs
    intro hmem
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
    exact hno l.1 l.2 hl
  obtain ⟨l, hlj, hxl⟩ := hxs'
  let p : B.crossings := ⟨x.1, l, j, hlj, hxl, x.2⟩
  have hO : ∃ O : Set C.analyticSpace, IsOpen O ∧ x.1 ∈ O ∧ ∀ z ∈ V, c.symm (L z) ∉ O := by
    by_cases hpb : p = b
    · have hxb : x.1 = b.1 := congrArg Subtype.val hpb
      refine ⟨c.source ∩ c ⁻¹' Metric.ball 0 r, c.isOpen_inter_preimage Metric.isOpen_ball, ?_, ?_⟩
      · rw [hxb]
        refine ⟨(N.crossingChart b).center_mem, ?_⟩
        rw [Set.mem_preimage, show c b.1 = 0 from (N.crossingChart b).center_eq]
        exact Metric.mem_ball_self hr
      · intro z hz hzO
        have h1 : c (c.symm (L z)) ∈ Metric.ball (0 : ℂ × ℂ) r := hzO.2
        rw [c.right_inv (hLt z hz), mem_ball_zero_iff] at h1
        exact absurd h1 (not_lt.mpr ((hV z hz).le.trans (hLn z)))
    · refine ⟨(N.crossingChart p).chart.source, (N.crossingChart p).chart.open_source,
        (N.crossingChart p).center_mem, ?_⟩
      intro z hz hzO
      exact Set.disjoint_left.mp (N.crossing_disjoint p b hpb) hzO (c.map_target (hLt z hz))
  obtain ⟨O, hOo, hxO, hOV⟩ := hO
  obtain ⟨y, hyO, z, hz, hyz⟩ := mem_closure_iff.mp hx (Subtype.val ⁻¹' O)
    (hOo.preimage continuous_subtype_val) hxO
  exact hOV z hz (hyz ▸ hyO)

theorem lsuD_circleEnergy_nonneg {Y : Type*} [MetricSpace Y] (g : Y ≃ᵢ Y) : 0 ≤ circleEnergy g := by
  unfold circleEnergy
  positivity

/-- The lower bound for one wing. -/
theorem lsuD_wing {e l : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) {X Z m : ℝ≥0∞}
    (hm : (ENNReal.ofReal e * (X * (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal l)) + Z) /
      ENNReal.ofReal (2 * Real.pi) ≤ m) (hmt : m ≠ ⊤) :
    e * X.toReal * l ≤ m.toReal := by
  have hT0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h1 : ENNReal.ofReal e * X * ENNReal.ofReal l ≤ m := by
    refine le_trans ?_ hm
    rw [← ENNReal.mul_div_cancel_right (a := ENNReal.ofReal e * X * ENNReal.ofReal l) hT0
      ENNReal.ofReal_ne_top]
    refine ENNReal.div_le_div_right (le_trans (le_of_eq ?_) le_self_add) _
    ring
  have h2 := ENNReal.toReal_mono hmt h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal he,
    ENNReal.toReal_ofReal hl] at h2

theorem lsuD_axis₁_finite (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) {r : ℝ} (hr : 0 < r) {V : Set ℂ}
    (hV : ∀ z ∈ V, r < ‖z‖ ∧ ‖z‖ < R) :
    lsuAreaMeasure K A.j.1 (lsuAxis₁ N b A.j.1 V) < ⊤ := by
  let := N.ambientCharts
  refine lsuD_axis_area_finite K A.j.1 b (fun z => (z, 0)) (fun z => by simp) hr
    (fun z hz => (hV z hz).1) ?_
  intro z hz
  rw [(N.crossingChart b).target_eq]
  exact ⟨by simpa using (hV z hz).2.trans_le A.radius_first,
    by simpa using (N.crossingChart b).secondRadius_pos⟩

theorem lsuD_axis₂_finite (K : C.PoincareKahler P) {b : B.crossings} {R : ℝ}
    (A : CrossingAxisParametrizations N b R) {r : ℝ} (hr : 0 < r) {V : Set ℂ}
    (hV : ∀ z ∈ V, r < ‖z‖ ∧ ‖z‖ < R) :
    lsuAreaMeasure K A.i.1 (lsuAxis₂ N b A.i.1 V) < ⊤ := by
  let := N.ambientCharts
  refine lsuD_axis_area_finite K A.i.1 b (fun z => (0, z)) (fun z => by simp) hr
    (fun z hz => (hV z hz).1) ?_
  intro z hz
  rw [(N.crossingChart b).target_eq]
  exact ⟨by simpa using (N.crossingChart b).firstRadius_pos,
    by simpa using (hV z hz).2.trans_le A.radius_second⟩

theorem lsuD_shell_measurable (R r₁ r₂ : ℝ) : MeasurableSet (crossingShell R r₁ r₂) :=
  ((lsuD_complexAnnulus_measurable _ _).prod (lsuD_complexAnnulus_measurable _ _)).diff
    ((lsuD_complexAnnulus_measurable _ _).prod (lsuD_complexAnnulus_measurable _ _))

/-- The model measures for the two radii agree on the smaller bidisk. -/
theorem lsuD_model_restrict (K : C.PoincareKahler P) {b : B.crossings} {R R' : ℝ}
    (A : CrossingAxisParametrizations N b R) (h₀ : 0 < R') (hRR' : R' ≤ R)
    {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    A.modelMeasure K gi gj (crossingShell R' r₁ r₂) =
      (lsuRestrictAxis A h₀ hRR').modelMeasure K gi gj (crossingShell R' r₁ r₂) := by
  unfold CrossingAxisParametrizations.modelMeasure
  rw [crossingModelMeasure_eq _ _ _ _ _ (lsuD_shell_measurable R' r₁ r₂),
    crossingModelMeasure_eq _ _ _ _ _ (lsuD_shell_measurable R' r₁ r₂)]
  refine setLIntegral_congr_fun (lsuD_shell_measurable R' r₁ r₂) fun z hz => ?_
  have hz1 : z.1 ∈ crossingPuncturedDisk R' := ⟨hr₁.trans hz.1.1.1, hz.1.1.2⟩
  have hz2 : z.2 ∈ crossingPuncturedDisk R' := ⟨hr₁.trans hz.1.2.1, hz.1.2.2⟩
  have h1 : (lsuRestrictAxis A h₀ hRR').density₁ K z.1 = A.density₁ K z.1 :=
    lsuD_density_restrict K A.j.1 hRR' A.first z.1 hz1
  have h2 : (lsuRestrictAxis A h₀ hRR').density₂ K z.2 = A.density₂ K z.2 :=
    lsuD_density_restrict K A.i.1 hRR' A.second z.2 hz2
  simp only [h1, h2]

/-- D6: lower bound and finiteness of the crossing model measure of a shell, compared with a smaller radius `R'`. -/
theorem lsu_crossing_model_lower (K : C.PoincareKahler P) {b : B.crossings} {R R' : ℝ}
    (A : CrossingAxisParametrizations N b R) (h₀ : 0 < R') (hRR' : R' ≤ R)
    (hR' : letI := N.ambientCharts
      R' < (N.crossingChart b).firstRadius ∧ R' < (N.crossingChart b).secondRadius)
    {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R' →
      A.modelMeasure K gi gj (crossingShell R r₁ r₂) < ⊤ ∧
      (circleEnergy gj *
          ((lsuAreaMeasure K A.j.1 (lsuAxis₁ N b A.j.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < R})).toReal +
            (lsuAreaMeasure K A.j.1 (lsuAxis₁ N b A.j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal) +
        circleEnergy gi *
          ((lsuAreaMeasure K A.i.1 (lsuAxis₂ N b A.i.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < R})).toReal +
            (lsuAreaMeasure K A.i.1 (lsuAxis₂ N b A.i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal)) *
          (diskLogRadius r₁ - diskLogRadius r₂) - L ≤
        (A.modelMeasure K gi gj (crossingShell R r₁ r₂)).toReal := by
  obtain ⟨L, hL⟩ := crossingShellModelAsymptotic K (lsuRestrictAxis A h₀ hRR') gi gj hR'
  refine ⟨max L 0, le_max_right _ _, fun r₁ r₂ hr₁ hr₁₂ hr₂ => ?_⟩
  obtain ⟨hm₁, hm₂, hdens⟩ := lsu_axis_density K A
  obtain ⟨-, -, hdens'⟩ := lsu_axis_density K (lsuRestrictAxis A h₀ hRR')
  have hr₂0 : 0 < r₂ := hr₁.trans hr₁₂
  have hr₁R : r₁ < R := hr₁₂.trans_le (hr₂.trans hRR')
  set W : Set ℂ := {z | R' ≤ ‖z‖ ∧ ‖z‖ < R} with hW
  have hWm : MeasurableSet W :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hWsub : W ⊆ (crossingPuncturedDisk R : Set ℂ) := fun z hz => ⟨h₀.trans_le hz.1, hz.2⟩
  have hann := lsuD_complexAnnulus_measurable r₁ r₂
  have hannR := lsuD_complexAnnulus_measurable r₁ R
  have hannRsub : complexAnnulus r₁ R ⊆ (crossingPuncturedDisk R : Set ℂ) :=
    fun z hz => ⟨hr₁.trans hz.1, hz.2⟩
  -- finiteness
  have hfin : A.modelMeasure K gi gj (crossingShell R r₁ r₂) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono Set.sdiff_subset) ?_
    change crossingModelMeasure gi gj (A.density₁ K) (A.density₂ K)
      (complexAnnulus r₁ R ×ˢ complexAnnulus r₁ R) < ⊤
    rw [lsuD_model_rect gi gj hm₁ hm₂ hannR hannR, (hdens _ hannR hannRsub).1,
      (hdens _ hannR hannRsub).2, lsuD_logPolar_annulus hr₁ hr₁R]
    have h1 := (lsuD_axis₁_finite K A hr₁ (V := complexAnnulus r₁ R) (fun z hz => hz)).ne
    have h2 := (lsuD_axis₂_finite K A hr₁ (V := complexAnnulus r₁ R) (fun z hz => hz)).ne
    refine ENNReal.div_lt_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩) ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top h1
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h2)
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
  refine ⟨hfin, ?_⟩
  -- the disjoint pieces
  have hU₁m : MeasurableSet (W ×ˢ complexAnnulus r₁ r₂) := hWm.prod hann
  have hU₂m : MeasurableSet (complexAnnulus r₁ r₂ ×ˢ W) := hann.prod hWm
  have hd₁₂ : Disjoint (W ×ˢ complexAnnulus r₁ r₂) (complexAnnulus r₁ r₂ ×ˢ W) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : R' ≤ ‖z.1‖ := hz.1.1
    have h2 : ‖z.1‖ < r₂ := hz'.1.2
    linarith
  have hd : Disjoint (crossingShell R' r₁ r₂)
      ((W ×ˢ complexAnnulus r₁ r₂) ∪ (complexAnnulus r₁ r₂ ×ˢ W)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : ‖z.1‖ < R' := hz.1.1.2
    have h2 : ‖z.2‖ < R' := hz.1.2.2
    rcases hz' with hz' | hz'
    · have h3 : R' ≤ ‖z.1‖ := hz'.1.1
      linarith
    · have h3 : R' ≤ ‖z.2‖ := hz'.2.1
      linarith
  have hsub : crossingShell R' r₁ r₂ ∪
      ((W ×ˢ complexAnnulus r₁ r₂) ∪ (complexAnnulus r₁ r₂ ×ˢ W)) ⊆ crossingShell R r₁ r₂ := by
    rintro z (hz | hz | hz)
    · refine ⟨⟨⟨hz.1.1.1, hz.1.1.2.trans_le hRR'⟩, ⟨hz.1.2.1, hz.1.2.2.trans_le hRR'⟩⟩, ?_⟩
      intro h
      exact hz.2 ⟨⟨h.1.1, hz.1.1.2⟩, ⟨h.2.1, hz.1.2.2⟩⟩
    · have h1 : R' ≤ ‖z.1‖ := hz.1.1
      have h2 : ‖z.1‖ < R := hz.1.2
      have h3 : r₁ < ‖z.2‖ := hz.2.1
      have h4 : ‖z.2‖ < r₂ := hz.2.2
      refine ⟨⟨⟨by linarith, h2⟩, ⟨h3, by linarith⟩⟩, fun h => ?_⟩
      have h5 : r₂ < ‖z.2‖ := h.2.1
      linarith
    · have h1 : R' ≤ ‖z.2‖ := hz.2.1
      have h2 : ‖z.2‖ < R := hz.2.2
      have h3 : r₁ < ‖z.1‖ := hz.1.1
      have h4 : ‖z.1‖ < r₂ := hz.1.2
      refine ⟨⟨⟨h3, by linarith⟩, ⟨by linarith, h2⟩⟩, fun h => ?_⟩
      have h5 : r₂ < ‖z.1‖ := h.1.1
      linarith
  have hsum := measure_mono (μ := A.modelMeasure K gi gj) hsub
  rw [measure_union hd (hU₁m.union hU₂m), measure_union hd₁₂ hU₂m] at hsum
  have hf₀ : A.modelMeasure K gi gj (crossingShell R' r₁ r₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.ne (le_trans le_self_add hsum)
  have hf₁ : A.modelMeasure K gi gj (W ×ˢ complexAnnulus r₁ r₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.ne (le_trans (le_trans le_self_add le_add_self) hsum)
  have hf₂ : A.modelMeasure K gi gj (complexAnnulus r₁ r₂ ×ˢ W) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.ne (le_trans (le_trans le_add_self le_add_self) hsum)
  have hreal := ENNReal.toReal_mono hfin.ne hsum
  rw [ENNReal.toReal_add hf₀ (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩), ENNReal.toReal_add hf₁ hf₂] at hreal
  have hl : 0 ≤ Real.log r₂ - Real.log r₁ := sub_nonneg.mpr (Real.log_le_log hr₁ hr₁₂.le)
  -- the wings
  have hw₁ := lsuD_wing (lsuD_circleEnergy_nonneg gj) hl
    (X := lsuAreaMeasure K A.j.1 (lsuAxis₁ N b A.j.1 W))
    (Z := ENNReal.ofReal (circleEnergy gi) *
          (crossingLogPolarMeasure W * ∫⁻ z in complexAnnulus r₁ r₂, A.density₂ K z
            ∂crossingLogPolarMeasure))
    (m := A.modelMeasure K gi gj (W ×ˢ complexAnnulus r₁ r₂)) (by
      unfold CrossingAxisParametrizations.modelMeasure
      rw [lsuD_model_rect gi gj hm₁ hm₂ hWm hann, (hdens _ hWm hWsub).1,
        lsuD_logPolar_annulus hr₁ hr₁₂]) hf₁
  have hw₂ := lsuD_wing (lsuD_circleEnergy_nonneg gi) hl
    (X := lsuAreaMeasure K A.i.1 (lsuAxis₂ N b A.i.1 W))
    (Z := ENNReal.ofReal (circleEnergy gj) *
          ((∫⁻ z in complexAnnulus r₁ r₂, A.density₁ K z
            ∂crossingLogPolarMeasure) * crossingLogPolarMeasure W))
    (m := A.modelMeasure K gi gj (complexAnnulus r₁ r₂ ×ˢ W)) (by
      unfold CrossingAxisParametrizations.modelMeasure
      rw [lsuD_model_rect gi gj hm₁ hm₂ hann hWm, (hdens _ hWm hWsub).2,
        lsuD_logPolar_annulus hr₁ hr₁₂, add_comm (ENNReal.ofReal (circleEnergy gj) * _),
        mul_comm (ENNReal.ofReal (2 * Real.pi) * _)]) hf₂
  -- the inner shell
  have hin := (abs_le.mp (hL r₁ r₂ hr₁ hr₁₂ hr₂)).1
  rw [← lsuD_model_restrict K A h₀ hRR' gi gj hr₁] at hin
  have ha₁ : (lsuRestrictAxis A h₀ hRR').area₁ K =
      lsuAreaMeasure K A.j.1 (lsuAxis₁ N b A.j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'}) :=
    (hdens' _ (crossingPuncturedDisk R').isOpen.measurableSet subset_rfl).1
  have ha₂ : (lsuRestrictAxis A h₀ hRR').area₂ K =
      lsuAreaMeasure K A.i.1 (lsuAxis₂ N b A.i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'}) :=
    (hdens' _ (crossingPuncturedDisk R').isOpen.measurableSet subset_rfl).2
  rw [ha₁, ha₂] at hin
  have hlog : diskLogRadius r₁ - diskLogRadius r₂ = Real.log r₂ - Real.log r₁ := by
    unfold diskLogRadius
    rw [one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  rw [hlog]
  have hLmax := le_max_left L 0
  linarith

end PartD

section PartE
set_option linter.style.haveILetI false

section Tube
variable {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]

/-- `y` lies in the unit tube over `b` at radius `t`. -/
def lsuE_at (T : UnitaryNormalTube D) (y : A) (b : D) (t : ℝ) : Prop :=
  ∃ (a : D) (w : ℂ), b ∈ T.base a ∧ ‖w‖ < 1 ∧ ‖w‖ = t ∧ y = T.productChart a (b, w)

theorem lsuE_at_of_target (T : UnitaryNormalTube D) {y : A} {a : D} (hy : y ∈ (T.productChart a).target) :
    lsuE_at T y ((T.productChart a).symm y).1 ‖((T.productChart a).symm y).2‖ := by
  have h := (T.productChart a).map_target hy
  rw [T.source_eq] at h
  exact ⟨a, ((T.productChart a).symm y).2, h.1, by simpa using h.2, rfl,
    ((T.productChart a).right_inv hy).symm⟩

theorem lsuE_at_target (T : UnitaryNormalTube D) {y : A} {b : D} {t : ℝ} (h : lsuE_at T y b t) {a : D}
    (ha : b ∈ T.base a) : y ∈ (T.productChart a).target ∧ ((T.productChart a).symm y).1 = b ∧
      ‖((T.productChart a).symm y).2‖ = t := by
  obtain ⟨a', w, hb, hw, rfl, rfl⟩ := h
  have hs : (b, w) ∈ (T.productChart a').source := by
    rw [T.source_eq]; exact ⟨hb, by simpa using hw⟩
  have ht := (T.productChart a').map_source hs
  have ht' := ht
  rw [T.target_eq] at ht'
  obtain ⟨r, hr, hr'⟩ := ht'
  have hp := T.projection_eq a' r (hr ▸ ht)
  rw [hr, (T.productChart a').left_inv hs] at hp
  have hya : T.productChart a' (b, w) ∈ (T.productChart a).target := by
    rw [T.target_eq]; exact ⟨r, hr, by rw [← hp]; exact ha⟩
  have hq := T.projection_eq a r (hr ▸ hya)
  rw [hr, ← hp] at hq
  refine ⟨hya, hq, ?_⟩
  have htr := T.transition a' a b hb ha w hw
  rw [htr]
  have h1 := T.normSq_frame a ⟨b, ha⟩ ((T.frame a ⟨b, ha⟩).symm (T.frame a' ⟨b, hb⟩ w))
  rw [LinearEquiv.apply_symm_apply, T.normSq_frame a' ⟨b, hb⟩ w] at h1
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1).symm

theorem lsuE_at_unique (T : UnitaryNormalTube D) {y : A} {b b' : D} {t t' : ℝ} (h : lsuE_at T y b t)
    (h' : lsuE_at T y b' t') : b = b' ∧ t = t' := by
  obtain ⟨a', w, hb, hw, rfl, rfl⟩ := id h'
  have h1 := lsuE_at_target T h (T.base_mem b)
  have h2 := lsuE_at_target T h' (T.base_mem b')
  have ht' := h2.1
  rw [T.target_eq] at ht'
  obtain ⟨r, hr, -⟩ := ht'
  have p1 := T.projection_eq b r (hr ▸ h1.1)
  have p2 := T.projection_eq b' r (hr ▸ h2.1)
  rw [hr, h1.2.1] at p1
  rw [hr, h2.2.1] at p2
  have hbb : b = b' := p1.trans p2.symm
  subst hbb
  exact ⟨rfl, h1.2.2.symm.trans h2.2.2⟩

theorem lsuE_at_self (T : UnitaryNormalTube D) {y : A} {b : D} {t : ℝ} :
    lsuE_at T y b t ↔ ∃ w : ℂ, ‖w‖ < 1 ∧ ‖w‖ = t ∧ y = T.productChart b (b, w) := by
  constructor
  · intro h
    have h1 := lsuE_at_target T h (T.base_mem b)
    refine ⟨((T.productChart b).symm y).2, ?_, h1.2.2, ?_⟩
    · obtain ⟨a', w, hb, hw, hw', -⟩ := h
      rw [h1.2.2, ← hw']; exact hw
    · exact ((T.productChart b).right_inv h1.1).symm.trans
        (congrArg (T.productChart b) (Prod.ext h1.2.1 rfl))
  · rintro ⟨w, hw, hw', h⟩
    exact ⟨b, w, T.base_mem b, hw, hw', h⟩

theorem lsuE_at_region (T : UnitaryNormalTube D) {y : A} {b : D} {t : ℝ} (h : lsuE_at T y b t) :
    ∃ hy : y ∈ T.region, T.projection ⟨y, hy⟩ = b := by
  have h1 := lsuE_at_target T h (T.base_mem b)
  have ht' := h1.1
  rw [T.target_eq] at ht'
  obtain ⟨r, hr, -⟩ := ht'
  have p1 := T.projection_eq b r (hr ▸ h1.1)
  rw [hr, h1.2.1] at p1
  subst hr
  exact ⟨r.2, p1.symm⟩

theorem lsuE_at_closedRegion (T : UnitaryNormalTube D) {y : A} {b : D} {t : ℝ} (h : lsuE_at T y b t) :
    y ∈ T.closedRegion := by
  obtain ⟨a, w, hb, hw, -, rfl⟩ := h
  refine Set.mem_iUnion.mpr ⟨a, (b, w), ⟨hb, by simpa using hw.le⟩, ?_⟩
  exact T.extended_agrees a (by rw [T.source_eq]; exact ⟨hb, by simpa using hw⟩)

theorem lsuE_mem_openRegion (T : UnitaryNormalTube D) {y : A} {s : ℝ} :
    y ∈ T.openRegionAtRadius s ↔ ∃ b t, lsuE_at T y b t ∧ t < s := by
  constructor
  · intro h
    obtain ⟨a, hy, h⟩ := Set.mem_iUnion.mp h
    exact ⟨_, _, lsuE_at_of_target T hy, h⟩
  · rintro ⟨b, t, h, ht⟩
    have h1 := lsuE_at_target T h (T.base_mem b)
    exact Set.mem_iUnion.mpr ⟨b, h1.1, by
      change ‖((T.productChart b).symm y).2‖ < s
      rw [h1.2.2]; exact ht⟩

theorem lsuE_mem_radiusRegion (T : UnitaryNormalTube D) {y : A} {s : ℝ} (h : y ∈ T.radiusRegion s) :
    ∃ b t, lsuE_at T y b t ∧ t < s := by
  obtain ⟨a, ⟨b, w⟩, ⟨hb, hw⟩, rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨b, ‖w‖, ⟨a, w, hb, by simpa using hw.1, rfl, rfl⟩, by simpa using hw.2⟩

end Tube

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}

/-- The point `x` of the open manifold lies in the tube `j` over `b` at radius `t`. -/
def lsuE_over (N : C.NormalTubes B) (j : Fin B.numComponents) (x : M) (b : B.component j) (t : ℝ) : Prop :=
  letI := N.ambientCharts
  letI := N.componentCharts j
  lsuE_at (N.tube j) (C.inclusion x) b t

/-- Sum of the norms of the crossing coordinates of a point of the compactification. -/
def lsuE_size (N : C.NormalTubes B) (p : B.crossings) (y : C.analyticSpace) : ℝ :=
  letI := N.ambientCharts
  ‖((N.crossingChart p).chart y).1‖ + ‖((N.crossingChart p).chart y).2‖

def lsuE_source (N : C.NormalTubes B) (p : B.crossings) : Set C.analyticSpace :=
  letI := N.ambientCharts
  (N.crossingChart p).chart.source

/-- The part of a component outside the crossing disks of radius `R`. -/
def lsuCore (N : C.NormalTubes B) (j : Fin B.numComponents) (R : ℝ) : Set (B.component j) :=
  {x | ∀ p : B.crossings, x.1 ∈ lsuE_source N p → R ≤ lsuE_size N p x.1}

theorem lsuE_mem_tube {j : Fin B.numComponents} {s : Set (B.component j)} {r₁ r₂ : ℝ} (h₂ : r₂ ≤ 1)
    {x : M} : x ∈ lsuTube N j s r₁ r₂ ↔ ∃ b ∈ s, ∃ t, r₁ < t ∧ t < r₂ ∧ lsuE_over N j x b t := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  constructor
  · rintro ⟨b, hb, z, h1, h2, h⟩
    exact ⟨b, hb, ‖z‖, h1, h2, (lsuE_at_self (N.tube j)).mpr ⟨z, h2.trans_le h₂, rfl, h⟩⟩
  · rintro ⟨b, hb, t, h1, h2, h⟩
    obtain ⟨w, hw, rfl, h'⟩ := (lsuE_at_self (N.tube j)).mp h
    exact ⟨b, hb, w, h1, h2, h'⟩

theorem lsuE_mem_openTubeUnion {x : M} {s : ℝ} :
    x ∈ N.openTubeUnion s ↔ ∃ j b t, lsuE_over N j x b t ∧ t < s := by
  letI := N.ambientCharts
  letI := N.componentCharts
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact ⟨j, (lsuE_mem_openRegion (N.tube j)).mp hj⟩
  · rintro ⟨j, h⟩
    exact Set.mem_iUnion.mpr ⟨j, (lsuE_mem_openRegion (N.tube j)).mpr h⟩

/-- Coordinates of a tube point in a crossing chart. -/
theorem lsuE_crossing_amb {j : Fin B.numComponents} {y : C.analyticSpace} {b : B.component j} {t : ℝ}
    (h : letI := N.ambientCharts; letI := N.componentCharts j; lsuE_at (N.tube j) y b t) {p : B.crossings} (hp : y ∈ lsuE_source N p) :
    letI := N.ambientCharts
    ∃ hj : p.1 ∈ B.component j,
      let c := (N.crossingChart p).chart
      let a := (N.crossingChart p).axis ⟨j, hj⟩
      ‖if a then (c (y)).2 else (c (y)).1‖ = t ∧
      b.1 = c.symm (if a then ((c (y)).1, 0) else (0, (c (y)).2)) ∧
      b.1 ∈ lsuE_source N p ∧
      lsuE_size N p b.1 = ‖if a then (c (y)).1 else (c (y)).2‖ := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  have hj : p.1 ∈ B.component j := by
    by_contra hj
    exact Set.disjoint_left.mp (N.crossing_tube_disjoint p j hj) (lsuE_at_closedRegion (N.tube j) h) hp
  refine ⟨hj, ?_⟩
  obtain ⟨g, -, -, hg⟩ := N.crossing_overlap p ⟨j, hj⟩ b
  have h1 := lsuE_at_target (N.tube j) h ((N.tube j).base_mem b)
  have h2 := hg ⟨y, hp⟩ h1.1
  dsimp only at h2 ⊢
  have h2b := h2.2.2
  rw [h1.2.1] at h2b
  have h3 : ‖if (N.crossingChart p).axis ⟨j, hj⟩ then ((N.crossingChart p).chart (y)).2
      else ((N.crossingChart p).chart (y)).1‖ = t := h2.2.1.symm.trans h1.2.2
  refine ⟨h3, h2b, ?_⟩
  have hm := (N.crossingChart p).chart.map_source hp
  have hz : (if (N.crossingChart p).axis ⟨j, hj⟩ then
      (((N.crossingChart p).chart (y)).1, (0:ℂ))
      else (0, ((N.crossingChart p).chart (y)).2)) ∈ (N.crossingChart p).chart.target := by
    rw [(N.crossingChart p).target_eq] at hm ⊢
    split_ifs
    · exact ⟨hm.1, Metric.mem_ball_self (N.crossingChart p).secondRadius_pos⟩
    · exact ⟨Metric.mem_ball_self (N.crossingChart p).firstRadius_pos, hm.2⟩
  have hb : b.1 ∈ lsuE_source N p := by
    rw [h2b]; exact (N.crossingChart p).chart.map_target hz
  refine ⟨hb, ?_⟩
  unfold lsuE_size
  rw [h2b, (N.crossingChart p).chart.right_inv hz]
  split_ifs <;> simp

/-- Two tubes of different components overlap only near crossings. -/
theorem lsuE_overlap_amb {i j : Fin B.numComponents} (hij : i ≠ j) {y : C.analyticSpace} {b : B.component i}
    {b' : B.component j} {t t' : ℝ} (h : letI := N.ambientCharts; letI := N.componentCharts i; lsuE_at (N.tube i) y b t) (h' : letI := N.ambientCharts; letI := N.componentCharts j; lsuE_at (N.tube j) y b' t') :
    ∃ p : B.crossings, b.1 ∈ lsuE_source N p ∧ lsuE_size N p b.1 = t' := by
  letI := N.ambientCharts
  letI := N.componentCharts
  obtain ⟨hy, -⟩ := lsuE_at_region (N.tube i) h
  obtain ⟨hy', -⟩ := lsuE_at_region (N.tube j) h'
  obtain ⟨⟨p, hp⟩, hs⟩ := Set.mem_iUnion.mp (N.tube_overlap i j hij ⟨hy, hy'⟩)
  obtain ⟨hi, h1, h2, h3, h4⟩ := lsuE_crossing_amb h hs
  obtain ⟨hj, h1', h2', h3', h4'⟩ := lsuE_crossing_amb h' hs
  refine ⟨p, h3, h4.trans ?_⟩
  rw [← h1']
  have hne : (N.crossingChart p).axis ⟨i, hi⟩ ≠ (N.crossingChart p).axis ⟨j, hj⟩ := by
    intro h
    exact hij (congrArg (fun q => q.1) ((N.crossingChart p).axis.injective h))
  cases ha : (N.crossingChart p).axis ⟨i, hi⟩ <;> cases hb : (N.crossingChart p).axis ⟨j, hj⟩ <;>
    simp_all

/-- Coordinates of a tube point in a crossing chart. -/
theorem lsuE_crossing {j : Fin B.numComponents} {x : M} {b : B.component j} {t : ℝ}
    (h : lsuE_over N j x b t) {p : B.crossings} (hp : C.inclusion x ∈ lsuE_source N p) :
    letI := N.ambientCharts
    ∃ hj : p.1 ∈ B.component j,
      let c := (N.crossingChart p).chart
      let a := (N.crossingChart p).axis ⟨j, hj⟩
      ‖if a then (c (C.inclusion x)).2 else (c (C.inclusion x)).1‖ = t ∧
      b.1 = c.symm (if a then ((c (C.inclusion x)).1, 0) else (0, (c (C.inclusion x)).2)) ∧
      b.1 ∈ lsuE_source N p ∧
      lsuE_size N p b.1 = ‖if a then (c (C.inclusion x)).1 else (c (C.inclusion x)).2‖ :=
  lsuE_crossing_amb h hp

/-- Two tubes of different components overlap only near crossings. -/
theorem lsuE_overlap {i j : Fin B.numComponents} (hij : i ≠ j) {x : M} {b : B.component i}
    {b' : B.component j} {t t' : ℝ} (h : lsuE_over N i x b t) (h' : lsuE_over N j x b' t') :
    ∃ p : B.crossings, b.1 ∈ lsuE_source N p ∧ lsuE_size N p b.1 = t' :=
  lsuE_overlap_amb hij h h'

theorem lsuE_tube_disjoint_same {j : Fin B.numComponents} {s s' : Set (B.component j)} (hs : Disjoint s s')
    {r₁ r₂ : ℝ} (h₂ : r₂ ≤ 1) : Disjoint (lsuTube N j s r₁ r₂) (lsuTube N j s' r₁ r₂) := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨b, hb, t, -, -, h⟩ := (lsuE_mem_tube h₂).mp hx
  obtain ⟨b', hb', t', -, -, h'⟩ := (lsuE_mem_tube h₂).mp hx'
  have := (lsuE_at_unique (N.tube j) h h').1
  subst this
  exact Set.disjoint_left.mp hs hb hb'

theorem lsuE_tube_disjoint_ne {i j : Fin B.numComponents} (hij : i ≠ j) {s : Set (B.component i)}
    {s' : Set (B.component j)} {R r₁ r₂ : ℝ} (hs : s ⊆ lsuCore N i R) (hR : R ≤ 1) (h₂ : r₂ ≤ R) :
    Disjoint (lsuTube N i s r₁ r₂) (lsuTube N j s' r₁ r₂) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨b, hb, t, -, -, h⟩ := (lsuE_mem_tube (h₂.trans hR)).mp hx
  obtain ⟨b', hb', t', -, ht', h'⟩ := (lsuE_mem_tube (h₂.trans hR)).mp hx'
  obtain ⟨p, hp, hsz⟩ := lsuE_overlap hij h h'
  have := hs hb p hp
  linarith

/-- A tube piece over base points of size at least `R` in the crossing chart misses the bidisk of radius `R`. -/
theorem lsuE_tube_disjoint_bidisk {j : Fin B.numComponents} {s : Set (B.component j)} {p : B.crossings}
    {R r r₁ r₂ : ℝ} (hs : ∀ x ∈ s, x.1 ∈ lsuE_source N p → R ≤ lsuE_size N p x.1) (h₂ : r₂ ≤ 1) :
    Disjoint (lsuTube N j s r₁ r₂) (crossingBaseRegion N p (crossingTruncatedBidisk R r)) := by
  letI := N.ambientCharts
  rw [Set.disjoint_left]
  rintro x hx ⟨hx1, hx2⟩
  obtain ⟨b, hb, t, -, -, h⟩ := (lsuE_mem_tube h₂).mp hx
  obtain ⟨hj, -, -, h3, h4⟩ := lsuE_crossing h hx1
  have h5 := hs b hb h3
  rw [h4] at h5
  have h6 : (N.crossingChart p).chart (C.inclusion x) ∈ crossingTruncatedBidisk R r := hx2
  split_ifs at h5
  · exact absurd h6.1.2 (not_lt.mpr h5)
  · exact absurd h6.2.2 (not_lt.mpr h5)

theorem lsuE_crossing_disjoint {p q : B.crossings} (hpq : p ≠ q) (V W : Set (ℂ × ℂ)) :
    Disjoint (crossingBaseRegion N p V) (crossingBaseRegion N q W) := by
  letI := N.ambientCharts
  rw [Set.disjoint_left]
  rintro x ⟨hx, -⟩ ⟨hx', -⟩
  exact Set.disjoint_left.mp (N.crossing_disjoint p q hpq) hx hx'

theorem lsuE_tube_subset_annulus {j : Fin B.numComponents} {s : Set (B.component j)} {R r₁ r₂ : ℝ}
    (hs : s ⊆ lsuCore N j R) (hR : R ≤ 1) (h₂R : r₂ ≤ R) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂)
    (h₂ : r₂ ≤ normalTubeCutoffRadius) : lsuTube N j s r₁ r₂ ⊆ N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂ := by
  letI := N.ambientCharts
  letI := N.componentCharts
  intro x hx
  obtain ⟨b, hb, t, ht1, ht2, h⟩ := (lsuE_mem_tube (h₂R.trans hR)).mp hx
  refine ⟨lsuE_mem_openTubeUnion.mpr ⟨j, b, t, h, ht2⟩, fun hcl => ?_⟩
  obtain ⟨s₀, hs1, hs2⟩ := exists_between ht1
  have hmem := uvShell_closureTube N h₁ hs1 (by linarith : s₀ ≤ 1) hcl
  obtain ⟨j', b', t', h', ht'⟩ := lsuE_mem_openTubeUnion.mp hmem
  by_cases hj : j = j'
  · subst hj
    have := (lsuE_at_unique (N.tube j) h h').2
    linarith
  · obtain ⟨p, hp, hsz⟩ := lsuE_overlap hj h h'
    have := hs hb p hp
    linarith

theorem lsuE_inclusion_continuous (N : C.NormalTubes B) : Continuous C.inclusion := by
  letI := N.ambientCharts
  exact (poincareInclusionHolomorphic N).continuous

theorem lsuE_tube_isOpen {j : Fin B.numComponents} {s : Set (B.component j)} (hs : IsOpen s) {r₁ r₂ : ℝ}
    (h₂ : r₂ ≤ 1) : IsOpen (lsuTube N j s r₁ r₂) := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  have h : lsuTube N j s r₁ r₂ = C.inclusion ⁻¹' (⋃ a : B.component j, (N.tube j).productChart a ''
      ((s ∩ ((N.tube j).base a : Set (B.component j))) ×ˢ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})) := by
    ext x
    rw [lsuE_mem_tube h₂]
    constructor
    · rintro ⟨b, hb, t, h1, h2, a, w, hba, -, rfl, hy⟩
      exact Set.mem_iUnion.mpr ⟨a, (b, w), ⟨⟨hb, hba⟩, h1, h2⟩, hy.symm⟩
    · intro hx
      obtain ⟨a, ⟨b, w⟩, ⟨⟨hb, hba⟩, h1, h2⟩, hy⟩ := Set.mem_iUnion.mp hx
      exact ⟨b, hb, ‖w‖, h1, h2, a, w, hba, h2.trans_le h₂, rfl, hy.symm⟩
  rw [h]
  refine IsOpen.preimage (lsuE_inclusion_continuous N) (isOpen_iUnion fun a => ?_)
  apply OpenPartialHomeomorph.isOpen_image_of_subset_source
  · exact (hs.inter ((N.tube j).base a).isOpen).prod
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  · rw [(N.tube j).source_eq]
    rintro ⟨b, w⟩ ⟨⟨-, hb⟩, -, hw⟩
    exact ⟨hb, by simpa using hw.trans_le h₂⟩

theorem lsuE_tube_measurable [MeasurableSpace M] [BorelSpace M] {j : Fin B.numComponents}
    {s : Set (B.component j)} (hs : @MeasurableSet _ (borel _) s) {r₁ r₂ : ℝ}
    (h₂ : r₂ ≤ 1) : MeasurableSet (lsuTube N j s r₁ r₂) := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  letI : MeasurableSpace (B.component j) := borel _
  haveI : BorelSpace (B.component j) := ⟨rfl⟩
  have hO : IsOpen (lsuTube N j Set.univ r₁ r₂) := lsuE_tube_isOpen isOpen_univ h₂
  have hreg : ∀ x : lsuTube N j Set.univ r₁ r₂, C.inclusion x.1 ∈ (N.tube j).region := fun x => by
    obtain ⟨b, -, t, -, -, h⟩ := (lsuE_mem_tube h₂).mp x.2
    exact (lsuE_at_region (N.tube j) h).1
  let pr : lsuTube N j Set.univ r₁ r₂ → B.component j :=
    fun x => (N.tube j).projection ⟨C.inclusion x.1, hreg x⟩
  have hpr : Continuous pr := (N.tube j).projection.continuous.comp
    (((lsuE_inclusion_continuous N).comp continuous_subtype_val).subtype_mk _)
  have h : lsuTube N j s r₁ r₂ = Subtype.val '' (pr ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, t, h1, h2, h⟩ := (lsuE_mem_tube h₂).mp hx
      refine ⟨⟨x, (lsuE_mem_tube h₂).mpr ⟨b, trivial, t, h1, h2, h⟩⟩, ?_, rfl⟩
      change (N.tube j).projection _ ∈ s
      rw [(lsuE_at_region (N.tube j) h).2]; exact hb
    · rintro ⟨⟨x, hx⟩, hx', rfl⟩
      obtain ⟨b, -, t, h1, h2, h⟩ := (lsuE_mem_tube h₂).mp hx
      refine (lsuE_mem_tube h₂).mpr ⟨b, ?_, t, h1, h2, h⟩
      have h3 : (N.tube j).projection _ ∈ s := hx'
      rwa [(lsuE_at_region (N.tube j) h).2] at h3
  rw [h]
  exact hO.measurableSet.subtype_image (hpr.measurable hs)

theorem lsuE_crossingRegion_measurable [MeasurableSpace M] [BorelSpace M] (p : B.crossings) (R r₁ r₂ : ℝ) :
    MeasurableSet (crossingBaseRegion N p (crossingShell R r₁ r₂)) := by
  have ho : ∀ s : ℝ, IsOpen (crossingTruncatedBidisk R s) := fun s =>
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).prod
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have h : crossingBaseRegion N p (crossingShell R r₁ r₂) =
      crossingBaseRegion N p (crossingTruncatedBidisk R r₁) \
        crossingBaseRegion N p (crossingTruncatedBidisk R r₂) := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun h => h3 h.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩
  rw [h]
  exact (crossingBaseRegion_isOpen p (ho r₁)).measurableSet.diff
    (crossingBaseRegion_isOpen p (ho r₂)).measurableSet

/-- A tube piece described from a fixed frame centre. -/
theorem lsuE_image_eq_tube {j : Fin B.numComponents} {s : Set (B.component j)} (a : B.component j)
    (ha : letI := N.ambientCharts; letI := N.componentCharts j
      s ⊆ ((N.tube j).base a : Set (B.component j))) {r₁ r₂ : ℝ} (h₂ : r₂ ≤ 1) :
    (letI := N.ambientCharts; letI := N.componentCharts j
      C.inclusion ⁻¹' ((N.tube j).productChart a '' (s ×ˢ complexAnnulus r₁ r₂))) = lsuTube N j s r₁ r₂ := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  ext x
  rw [lsuE_mem_tube h₂]
  constructor
  · rintro ⟨⟨b, w⟩, ⟨hb, h1, h2⟩, hy⟩
    exact ⟨b, hb, ‖w‖, h1, h2, a, w, ha hb, h2.trans_le h₂, rfl, hy.symm⟩
  · rintro ⟨b, hb, t, h1, h2, h⟩
    have h3 := lsuE_at_target (N.tube j) h (ha hb)
    refine ⟨((N.tube j).productChart a).symm (C.inclusion x), ⟨?_, ?_, ?_⟩,
      ((N.tube j).productChart a).right_inv h3.1⟩
    · rw [h3.2.1]; exact hb
    · rw [h3.2.2]; exact h1
    · rw [h3.2.2]; exact h2

/-- A boundary component meets a crossing chart only along its own axis. -/
theorem lsuE_component_source {j : Fin B.numComponents} (x : B.component j) {p : B.crossings}
    (hp : x.1 ∈ lsuE_source N p) :
    letI := N.ambientCharts
    ∃ hj : p.1 ∈ B.component j,
      (if (N.crossingChart p).axis ⟨j, hj⟩ then ((N.crossingChart p).chart x.1).2
        else ((N.crossingChart p).chart x.1).1) = 0 := by
  letI := N.ambientCharts
  have hj : p.1 ∈ B.component j := by
    by_contra hj
    exact Set.disjoint_left.mp ((N.crossingChart p).absent j hj) x.2 hp
  exact ⟨hj, ((N.crossingChart p).component_eq ⟨j, hj⟩ ⟨x.1, hp⟩).mp x.2⟩

/-- At a smooth point of a component the remaining crossing coordinate does not vanish. -/
theorem lsuE_smooth_coord {j : Fin B.numComponents} (x : B.component j) (hx : x ∈ B.smoothComponent j)
    {p : B.crossings} (hp : x.1 ∈ lsuE_source N p) (hj : p.1 ∈ B.component j) :
    letI := N.ambientCharts
    (if (N.crossingChart p).axis ⟨j, hj⟩ then ((N.crossingChart p).chart x.1).1
        else ((N.crossingChart p).chart x.1).2) ≠ 0 ∧
    ∃ j' : {i : Fin B.numComponents // p.1 ∈ B.component i}, j'.1 ≠ j ∧
      (N.crossingChart p).axis j' = !(N.crossingChart p).axis ⟨j, hj⟩ := by
  letI := N.ambientCharts
  let j' := (N.crossingChart p).axis.symm (!(N.crossingChart p).axis ⟨j, hj⟩)
  have ha : (N.crossingChart p).axis j' = !(N.crossingChart p).axis ⟨j, hj⟩ := Equiv.apply_symm_apply _ _
  have hne : j'.1 ≠ j := by
    intro h
    have h' : j' = ⟨j, hj⟩ := Subtype.ext h
    rw [h'] at ha
    simp at ha
  refine ⟨fun h0 => ?_, j', hne, ha⟩
  have h1 := ((N.crossingChart p).component_eq j' ⟨x.1, hp⟩).mpr (by
    rw [ha]
    cases h : (N.crossingChart p).axis ⟨j, hj⟩ <;> simp_all)
  exact hx (Set.mem_iUnion.mpr ⟨⟨j'.1, hne⟩, h1⟩)

theorem lsuE_mem_range {y : C.analyticSpace} {p : B.crossings} (hp : y ∈ lsuE_source N p)
    (h1 : letI := N.ambientCharts; ((N.crossingChart p).chart y).1 ≠ 0)
    (h2 : letI := N.ambientCharts; ((N.crossingChart p).chart y).2 ≠ 0) : y ∈ Set.range C.inclusion := by
  letI := N.ambientCharts
  by_contra hy
  have hb : y ∈ C.boundary := hy
  rw [B.boundary_eq] at hb
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hb
  obtain ⟨hj, h⟩ := lsuE_component_source (N := N) (⟨y, hl⟩ : B.component l) hp
  split_ifs at h
  · exact h2 h
  · exact h1 h

theorem lsuE_subset_core {j : Fin B.numComponents} {s : Set (B.component j)} (hs : IsOpen s)
    (hsm : s ⊆ (B.smoothComponent j : Set (B.component j))) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hRr : letI := N.ambientCharts
      ∀ p : B.crossings, R ≤ (N.crossingChart p).firstRadius ∧ R ≤ (N.crossingChart p).secondRadius)
    (hsub : ∀ r₁, 0 < r₁ → r₁ < R → ∀ O : Set M, IsOpen O → O ⊆ lsuTube N j s r₁ R →
      O ⊆ closure (N.openTubeUnion r₁) → O = ∅) : s ⊆ lsuCore N j R := by
  letI := N.ambientCharts
  letI := N.componentCharts
  intro x hx p hp
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hj, h0⟩ := lsuE_component_source x hp
  obtain ⟨hz, j', hj', ha'⟩ := lsuE_smooth_coord x (hsm hx) hp hj
  set c := (N.crossingChart p).chart with hc
  set a := (N.crossingChart p).axis ⟨j, hj⟩ with ha
  set z : ℂ := if a then (c x.1).1 else (c x.1).2 with hzdef
  have hsize : lsuE_size N p x.1 = ‖z‖ := by
    unfold lsuE_size
    rw [hzdef]
    split_ifs with h
    · rw [if_pos h] at h0; rw [← hc, h0]; simp
    · rw [if_neg h] at h0; rw [← hc, h0]; simp
  rw [hsize] at hlt
  have hxc : c x.1 = if a then (z, 0) else (0, z) := by
    rw [hzdef]
    split_ifs with h
    · rw [if_pos h] at h0; exact Prod.ext rfl h0
    · rw [if_neg h] at h0; exact Prod.ext h0 rfl
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set r₁ := (‖z‖ + R) / 2 with hr₁
  set ρ := (r₁ + R) / 2 with hρ
  have hρ1 : r₁ < ρ := by rw [hρ, hr₁]; linarith
  have hρ2 : ρ < R := by rw [hρ, hr₁]; linarith
  have hr1z : ‖z‖ < r₁ := by rw [hr₁]; linarith
  have hr1R : r₁ < R := by rw [hr₁]; linarith
  have hρ0 : 0 < ρ := by linarith
  let w : ℂ := (ρ : ℂ)
  have hw : ‖w‖ = ρ := by simp [w, abs_of_pos hρ0]
  let q : ℂ × ℂ := if a then (z, w) else (w, z)
  have hq1 : ‖q.1‖ < R ∧ ‖q.2‖ < R := by
    simp only [q]; split_ifs
    · exact ⟨hlt, hw ▸ hρ2⟩
    · exact ⟨hw ▸ hρ2, hlt⟩
  have hqt : q ∈ c.target := by
    rw [hc, (N.crossingChart p).target_eq]
    exact ⟨by simpa using hq1.1.trans_le (hRr p).1, by simpa using hq1.2.trans_le (hRr p).2⟩
  have hys : c.symm q ∈ lsuE_source N p := c.map_target hqt
  have hcy : c (c.symm q) = q := c.right_inv hqt
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hw]; exact hρ0
  have hqne : q.1 ≠ 0 ∧ q.2 ≠ 0 := by
    simp only [q]; split_ifs
    · exact ⟨hz, hw0⟩
    · exact ⟨hw0, hz⟩
  obtain ⟨x', hx'⟩ := lsuE_mem_range (N := N) hys (by rw [← hc, hcy]; exact hqne.1) (by rw [← hc, hcy]; exact hqne.2)
  have hrad := (N.crossing_radius p ⟨j, hj⟩ R hR0 hR1 (c.symm q) hys).mpr (by
    rw [← hc, ← ha, hcy]
    simp only [q]; split_ifs
    · exact hw ▸ hρ2
    · exact hw ▸ hρ2)
  obtain ⟨b, t, hbt, htR⟩ := lsuE_mem_radiusRegion (N.tube j) hrad
  rw [← hx'] at hbt
  obtain ⟨_, h1, h2, -, -⟩ := lsuE_crossing (N := N) (j := j) hbt (p := p) (by rw [hx']; exact hys)
  rw [← hc, ← ha, hx', hcy] at h1 h2
  have ht : t = ρ := by
    rw [← h1]; simp only [q]; split_ifs <;> exact hw
  have hbx : b = x := by
    apply Subtype.ext
    rw [h2]
    have : (if a = true then (q.1, (0:ℂ)) else (0, q.2)) = c x.1 := by
      rw [hxc]; simp only [q]; split_ifs <;> rfl
    rw [this]; exact c.left_inv hp
  subst hbx
  have hmem1 : x' ∈ lsuTube N j s r₁ R :=
    (lsuE_mem_tube hR1).mpr ⟨b, hx, t, by rw [ht]; exact hρ1, by rw [ht]; exact hρ2, hbt⟩
  have hrad' := (N.crossing_radius p j' r₁ (by linarith) (by linarith) (c.symm q) hys).mpr (by
    rw [← hc, ha', hcy]
    simp only [q]
    cases a <;> simpa using hr1z)
  obtain ⟨b', t', hbt', htR'⟩ := lsuE_mem_radiusRegion (N.tube j'.1) hrad'
  rw [← hx'] at hbt'
  have hmem2 : x' ∈ N.openTubeUnion r₁ := lsuE_mem_openTubeUnion.mpr ⟨j'.1, b', t', hbt', htR'⟩
  have := hsub r₁ (by linarith) hr1R (lsuTube N j s r₁ R ∩ N.openTubeUnion r₁)
    ((lsuE_tube_isOpen hs hR1).inter (uvShell_openTube N r₁)) Set.inter_subset_left
    (Set.inter_subset_right.trans subset_closure)
  exact Set.notMem_empty x' (this ▸ ⟨hmem1, hmem2⟩)

theorem lsuE_size_continuousOn (N : C.NormalTubes B) (p : B.crossings) :
    ContinuousOn (lsuE_size N p) (lsuE_source N p) := by
  letI := N.ambientCharts
  have h := (N.crossingChart p).chart.continuousOn
  exact (continuous_fst.comp_continuousOn h).norm.add (continuous_snd.comp_continuousOn h).norm

theorem lsuE_disc_isOpen (N : C.NormalTubes B) (p : B.crossings) (R : ℝ) :
    IsOpen {y | y ∈ lsuE_source N p ∧ lsuE_size N p y < R} := by
  letI := N.ambientCharts
  exact (lsuE_size_continuousOn N p).isOpen_inter_preimage (N.crossingChart p).chart.open_source
    (isOpen_Iio (a := R))

theorem lsuE_core_isClosed (N : C.NormalTubes B) (j : Fin B.numComponents) (R : ℝ) :
    IsClosed (lsuCore N j R) := by
  have h : (lsuCore N j R)ᶜ = ⋃ p : B.crossings, (Subtype.val : B.component j → C.analyticSpace) ⁻¹'
      {y | y ∈ lsuE_source N p ∧ lsuE_size N p y < R} := by
    ext x
    simp [lsuCore]
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun p => (lsuE_disc_isOpen N p R).preimage continuous_subtype_val

theorem lsuE_component_compact (j : Fin B.numComponents) : CompactSpace (B.component j) :=
  isCompact_iff_compactSpace.mp (B.component_closed j).isCompact

theorem lsuE_core_isCompact (N : C.NormalTubes B) (j : Fin B.numComponents) (R : ℝ) :
    IsCompact (lsuCore N j R) := by
  haveI := lsuE_component_compact (B := B) j
  exact (lsuE_core_isClosed N j R).isCompact

theorem lsuE_core_smooth {j : Fin B.numComponents} {R : ℝ} (hR : 0 < R) :
    lsuCore N j R ⊆ (B.smoothComponent j : Set (B.component j)) := by
  letI := N.ambientCharts
  intro x hx
  by_contra h
  have h' : x ∈ (⋃ l : {l : Fin B.numComponents // l ≠ j},
      (Subtype.val : B.component j → C.analyticSpace) ⁻¹' B.component l.1) := by
    by_contra h2; exact h h2
  obtain ⟨⟨l, hl⟩, hxl⟩ := Set.mem_iUnion.mp h'
  let p : B.crossings := ⟨x.1, l, j, hl, hxl, x.2⟩
  have h1 := hx p (N.crossingChart p).center_mem
  have h2 : lsuE_size N p x.1 = 0 := by
    unfold lsuE_size
    rw [show (N.crossingChart p).chart x.1 = 0 from (N.crossingChart p).center_eq]
    simp
  linarith

theorem lsuE_smooth_cover {j : Fin B.numComponents} {R : ℝ} (x : B.component j)
    (hx : x ∈ B.smoothComponent j) {p : B.crossings} (hp : x.1 ∈ lsuE_source N p)
    (hR : lsuE_size N p x.1 < R) {R₀ : ℝ} (hR₀ : R₀ ≤ lsuE_size N p x.1) :
    x ∈ lsuAxis₁ N p j {z | R₀ ≤ ‖z‖ ∧ 0 < ‖z‖ ∧ ‖z‖ < R} ∪ lsuAxis₂ N p j {z | R₀ ≤ ‖z‖ ∧ 0 < ‖z‖ ∧ ‖z‖ < R} := by
  letI := N.ambientCharts
  obtain ⟨hj, h0⟩ := lsuE_component_source x hp
  obtain ⟨hz, -⟩ := lsuE_smooth_coord x hx hp hj
  unfold lsuE_size at hR hR₀
  have hl := (N.crossingChart p).chart.left_inv hp
  by_cases h : (N.crossingChart p).axis ⟨j, hj⟩ = true
  · rw [if_pos h] at h0 hz
    rw [h0, norm_zero, add_zero] at hR hR₀
    refine Or.inl ⟨((N.crossingChart p).chart x.1).1, ⟨hR₀, norm_pos_iff.mpr hz, hR⟩, ?_⟩
    rw [← h0]; exact hl.symm
  · rw [if_neg h] at h0 hz
    rw [h0, norm_zero, zero_add] at hR hR₀
    refine Or.inr ⟨((N.crossingChart p).chart x.1).2, ⟨hR₀, norm_pos_iff.mpr hz, hR⟩, ?_⟩
    rw [← h0]; exact hl.symm

theorem lsuE_axis₁_empty {p : B.crossings} {R₀ : ℝ} (A : CrossingAxisParametrizations N p R₀)
    {j : Fin B.numComponents} (hj : j ≠ A.j.1) {V : Set ℂ} (hV : ∀ z ∈ V, 0 < ‖z‖ ∧ ‖z‖ < R₀) :
    lsuAxis₁ N p j V = ∅ := by
  letI := N.ambientCharts
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨z, hz, hx⟩
  obtain ⟨h1, h2⟩ := hV z hz
  have ht : (z, (0:ℂ)) ∈ (N.crossingChart p).chart.target := by
    rw [(N.crossingChart p).target_eq]
    exact ⟨by simpa using h2.trans_le A.radius_first, Metric.mem_ball_self (N.crossingChart p).secondRadius_pos⟩
  have hp : x.1 ∈ lsuE_source N p := by rw [hx]; exact (N.crossingChart p).chart.map_target ht
  obtain ⟨hj', h0⟩ := lsuE_component_source x hp
  rw [hx, (N.crossingChart p).chart.right_inv ht] at h0
  split_ifs at h0 with h
  · exact hj (congrArg (fun q => q.1) ((N.crossingChart p).axis.injective (h.trans A.axis_j.symm)))
  · simp only at h0; rw [h0] at h1; simp at h1

theorem lsuE_axis₂_empty {p : B.crossings} {R₀ : ℝ} (A : CrossingAxisParametrizations N p R₀)
    {j : Fin B.numComponents} (hj : j ≠ A.i.1) {V : Set ℂ} (hV : ∀ z ∈ V, 0 < ‖z‖ ∧ ‖z‖ < R₀) :
    lsuAxis₂ N p j V = ∅ := by
  letI := N.ambientCharts
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨z, hz, hx⟩
  obtain ⟨h1, h2⟩ := hV z hz
  have ht : ((0:ℂ), z) ∈ (N.crossingChart p).chart.target := by
    rw [(N.crossingChart p).target_eq]
    exact ⟨Metric.mem_ball_self (N.crossingChart p).firstRadius_pos, by simpa using h2.trans_le A.radius_second⟩
  have hp : x.1 ∈ lsuE_source N p := by rw [hx]; exact (N.crossingChart p).chart.map_target ht
  obtain ⟨hj', h0⟩ := lsuE_component_source x hp
  rw [hx, (N.crossingChart p).chart.right_inv ht] at h0
  split_ifs at h0 with h
  · simp only at h0; rw [h0] at h1; simp at h1
  · exact hj (congrArg (fun q => q.1) ((N.crossingChart p).axis.injective
      ((Bool.eq_false_iff.mpr h).trans A.axis_i.symm)))

theorem lsuE_shell_mono {R R' r₁ r₂ : ℝ} (h : R' ≤ R) : crossingShell R' r₁ r₂ ⊆ crossingShell R r₁ r₂ := by
  rintro z ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
  exact ⟨⟨⟨h1, h2.trans_le h⟩, h3, h4.trans_le h⟩, fun h6 => h5 ⟨⟨h6.1.1, h2⟩, h6.2.1, h4⟩⟩

theorem lsuE_region_mono {p : B.crossings} {V W : Set (ℂ × ℂ)} (h : V ⊆ W) :
    crossingBaseRegion N p V ⊆ crossingBaseRegion N p W := fun _ hx => ⟨hx.1, h hx.2⟩

theorem lsuE_wing_measurable (N : C.NormalTubes B) (p : B.crossings) (j : Fin B.numComponents) (R' ρ : ℝ) :
    @MeasurableSet _ (borel _) (lsuCore N j R' ∩ {x | x.1 ∈ lsuE_source N p ∧ lsuE_size N p x.1 < ρ}) := by
  letI : MeasurableSpace (B.component j) := borel _
  haveI : BorelSpace (B.component j) := ⟨rfl⟩
  exact (lsuE_core_isClosed N j R').measurableSet.inter
    ((lsuE_disc_isOpen N p ρ).preimage continuous_subtype_val).measurableSet

end PartE

section PartF
set_option linter.style.haveILetI false
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
  {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

/-- The energy measure dominates the crossing model on the shells of small crossing bidisks. -/
theorem lsuF_crossing_lower [MeasurableSpace M] [BorelSpace M] (K : C.PoincareKahler P)
    {p : B.crossings} {R : ℝ} (A : CrossingAxisParametrizations N p R) (k : FlatBundleSection ρ X)
    (V : PrototypeSectionData («π» := proj) N k) (hR : R ≤ V.innerRadius)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (u : FlatBundleSection ρ X) (hu : HasLocallyFiniteKSEnergy 𝓘(ℝ, E) Set.univ (u : X → Z)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      A.modelMeasure K (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂) (crossingShell R r₁ r₂) ≤
        uvShell_energyMeasure proj F hu (crossingBaseRegion N p (crossingShell R r₁ r₂)) +
          ENNReal.ofReal L := by
  obtain ⟨L, hL, hv, h⟩ := crossingShell_estimates K A k V hR hproj hsmooth hmetric hF
  refine ⟨L, hL, fun r₁ r₂ h₁ h₁₂ h₂ => ?_⟩
  have hcont : Continuous proj := hproj.toIsQuotientMap.continuous
  have hU := (crossingBidisk_isOpen (N := N) p R).preimage hcont
  have hf' := HasLocallyFiniteKSEnergy.restrict 𝓘(ℝ, E) hu hU (Set.subset_univ _)
  refine ((h r₁ r₂ h₁ h₁₂ h₂).2 u hf').trans (add_le_add (le_of_eq ?_) le_rfl)
  have hWm := lsuE_crossingRegion_measurable (N := N) p R r₁ r₂
  have hsub : crossingBaseRegion N p (crossingShell R r₁ r₂) ⊆
      crossingBaseRegion N p (crossingTruncatedBidisk R 0) := by
    refine lsuE_region_mono ?_
    rintro z ⟨⟨⟨h3, h4⟩, h5, h6⟩, -⟩
    exact ⟨⟨h₁.trans h3, h4⟩, h₁.trans h5, h6⟩
  rw [sectionEnergyOpen_eq_ksEnergy 𝓘(ℝ, E) proj _ _ hf' hF hsub,
    uvShell_energyMeasure_apply hcont.measurable hu hWm]
  unfold ksEnergy
  have hae := ksEnergyDensity_restrict 𝓘(ℝ, E) hu hU (Set.subset_univ _)
  refine lintegral_congr_ae ?_
  have hsub' : proj ⁻¹' crossingBaseRegion N p (crossingShell R r₁ r₂) ∩ F ⊆
      proj ⁻¹' crossingBaseRegion N p (crossingTruncatedBidisk R 0) := fun x hx => hsub hx.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hae] with x hx
  rw [hx]

end PartF

section PartG
set_option linter.style.haveILetI false

/-- Shifting the logarithmic scale changes the logarithmic term by a bounded amount. -/
theorem lsuG_log_shift {σ t₁ t₂ : ℝ} (hσ : 0 ≤ σ) (h2 : 2 * σ ≤ t₂) (h0 : 0 < t₂) (h12 : t₂ ≤ t₁) :
    |Real.log ((t₁ - σ) / (t₂ - σ)) - Real.log (t₁ / t₂)| ≤ Real.log 2 := by
  have key : ∀ t, 2 * σ ≤ t → 0 < t → Real.log t - Real.log 2 ≤ Real.log (t - σ) ∧
      Real.log (t - σ) ≤ Real.log t := by
    intro t ht ht0
    have h3 : 0 < t - σ := by linarith
    refine ⟨?_, Real.log_le_log h3 (by linarith)⟩
    rw [← Real.log_div ht0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have h1 := key t₁ (h2.trans h12) (h0.trans_le h12)
  have h2' := key t₂ h2 h0
  have h3 : 0 < t₁ - σ := by linarith
  have h4 : 0 < t₂ - σ := by linarith
  rw [Real.log_div h3.ne' h4.ne', Real.log_div (h0.trans_le h12).ne' h0.ne', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2'.1, h2'.2]

theorem lsuG_diskLog_div {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    diskLogRadius (r / ε) = diskLogRadius r - Real.log (1 / ε) := by
  unfold diskLogRadius
  rw [← Real.log_div (one_div_pos.mpr hr).ne' (one_div_pos.mpr hε).ne']
  congr 1
  field_simp

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
  {X G Z : Type*} [EMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X] [SimplyConnectedSpace X]
  [Group G] [MulAction G X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {proj : X → M} {ρ : G →* (Z ≃ᵢ Z)}

/-- The localized curvature statement in the form used below. -/
def LsuCurv (P : C.PoincareKahlerInput N) (j : Fin B.numComponents)
    (μ : @Measure (B.component j) (borel _)) (φ : B.component j → ℝ) : Prop :=
  letI := N.ambientCharts
  letI := N.componentCharts j
  letI : MeasurableSpace (B.component j) := borel _
  Integrable φ μ ∧
  (∀ c : OpenPartialHomeomorph (B.component j) ℂ,
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source →
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target →
        ∀ (i : (P.sectionNorm j).line.Index) (U : Set ℂ), MeasurableSet U → U ⊆ c.target →
          (∀ z ∈ U, ((c.symm z).1 : C.analyticSpace) ∈ (P.sectionNorm j).line.domain i) →
          ∫ x in c.symm '' U, φ x ∂μ = ∫ z in U, lsuBaseKappa P j i c z)

/-- Local lower bound for the energy of a harmonic section around a smooth point. -/
theorem lsuG_local_lower [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hfin : B.crossings.Finite) (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (j : Fin B.numComponents) (μ : @Measure (B.component j) (borel _)) (φ : B.component j → ℝ)
    (hφ : LsuCurv P j μ φ) (p : B.component j) (hp : p ∈ B.smoothComponent j) :
    ∃ (O : Set (B.component j)) (g : G) (r₀ C₀ : ℝ), IsOpen O ∧ p ∈ O ∧ LsuCircle N proj j g ∧
      0 < r₀ ∧ 0 ≤ C₀ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ circleEnergy (ρ g) →
        ∀ s ⊆ O, @MeasurableSet _ (borel _) s → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ r₀ →
          ENNReal.ofReal (c * (lsuAreaMeasure K j s).toReal * (diskLogRadius r₁ - diskLogRadius r₂)
            - c / 2 * (@integral _ _ _ _ (borel _) (@Measure.restrict _ (borel _) μ s) φ) *
              Real.log (diskLogRadius r₁ / diskLogRadius r₂) - C₀) ≤
          uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy (lsuTube N j s r₁ r₂) := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  letI := N.componentComplex j
  letI : MeasurableSpace (B.component j) := borel _
  haveI : BorelSpace (B.component j) := ⟨rfl⟩
  have hA := lsu_shrunk_patch hfin K j p hp
  dsimp only at hA
  have hpsrc₀ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hhol₀ : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) (chartAt ℂ p).source :=
    mdifferentiableOn_atlas (chart_mem_atlas ℂ p)
  have hhol₀' : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm (chartAt ℂ p).target :=
    mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ p)
  generalize hc₀ : chartAt ℂ p = c₀ at hA hpsrc₀ hhol₀ hhol₀'
  obtain ⟨N', P', K', s₀, ε, i, D, hs₀, hε, hε1, htar, hbase, hpair, hpt, hin, hlam, hkap⟩ := hA
  have hcl : closure (Metric.ball (c₀ p) s₀) = Metric.closedBall (c₀ p) s₀ := closure_ball _ hs₀.ne'
  have hmetric' : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K'.openData.pair.metric.inner (proj x) (d a) (d b) := by
    rw [hpair]; exact hmetric
  obtain ⟨f, g, Ψ, hf, hmon, hfc, hΨc, hΨp, hΨt, hen⟩ := lsu_lift_energy K' hproj hsmooth hmetric' hF u hu D
    (convex_ball _ _) ⟨c₀ p, Metric.mem_ball_self hs₀⟩ (by rw [hcl]; exact hin)
  obtain ⟨r₀, C₀, hr₀, hr₀4, hr₀p, hC₀, hlow⟩ := lsu_section_lower D f hf hfc
  have hinv : c₀.symm (c₀ p) = p := c₀.left_inv hpsrc₀
  have hbp : c₀ p ∈ Metric.ball (c₀ p) s₀ := Metric.mem_ball_self hs₀
  have hbcp := Metric.ball_subset_closedBall hbp
  have hO : IsOpen (c₀.source ∩ c₀ ⁻¹' Metric.ball (c₀ p) s₀) := c₀.isOpen_inter_preimage Metric.isOpen_ball
  have hσ : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε hε1)
  refine ⟨_, g, min (ε * r₀) (ε ^ 2), C₀ + circleEnergy (ρ g) / 2 * (∫ x, |φ x| ∂μ) * Real.log 2, hO,
    ⟨hpsrc₀, hbp⟩, ?_, by positivity, ?_, ?_⟩
  · -- the lifted circle at `p`
    refine ⟨⟨p, hp⟩, ε / 2, fun s => Ψ (normalTubeCylinderPoint (c₀ p) (Real.log 2) (2 * Real.pi * s)),
      by positivity, by linarith, ?_, ?_, ?_, ?_⟩
    · refine hΨc.comp (Continuous.continuousOn ?_) ?_
      · unfold normalTubeCylinderPoint
        fun_prop
      · intro s _
        exact ⟨by simpa [normalTubeCylinderPoint] using hbp, by simpa [normalTubeCylinderPoint] using Real.log_pos one_lt_two⟩
    · intro z hz hzr
      have h1 : ‖(ε : ℂ)⁻¹ * z‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε]
        linarith
      have h2 := hin (c₀ p) hbcp ((ε : ℂ)⁻¹ * z)
        (mul_ne_zero (inv_ne_zero (by exact_mod_cast hε.ne')) (norm_pos_iff.mp hz)) h1
      rw [hpt (c₀ p) hbcp _ h1, hinv, mul_inv_cancel_left₀ (by exact_mod_cast hε.ne')] at h2
      rw [(N.tube j).extended_agrees p (by
        rw [(N.tube j).source_eq]; exact ⟨(N.tube j).base_mem p, by simpa using by linarith⟩)]
      exact h2
    · intro s _
      have hdom : normalTubeCylinderPoint (c₀ p) (Real.log 2) (2 * Real.pi * s) ∈
          normalTubeCylinderDomain (Metric.ball (c₀ p) s₀) :=
        ⟨by simpa [normalTubeCylinderPoint] using hbp, by simpa [normalTubeCylinderPoint] using Real.log_pos one_lt_two⟩
      rw [hΨp _ hdom]
      have h1 : normalTubeCylinderProjection (normalTubeCylinderPoint (c₀ p) (Real.log 2) (2 * Real.pi * s)) =
          (c₀ p, ksLogPolarPoint (Real.log 2) (2 * Real.pi * s)) := by
        unfold normalTubeCylinderProjection normalTubeCylinderPoint ksLogPolarPoint
        simp
      have h2 : ‖ksLogPolarPoint (Real.log 2) (2 * Real.pi * s)‖ = 1 / 2 := by
        unfold ksLogPolarPoint
        have h : (-((Real.log 2 : ℝ) : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I).re = -Real.log 2 := by
          rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
          ring
        rw [Complex.norm_exp, h, Real.exp_neg, Real.exp_log two_pos]
        norm_num
      have h3 : (ε : ℂ) * ksLogPolarPoint (Real.log 2) (2 * Real.pi * s) =
          ksLogPolarPoint (diskLogRadius (ε / 2)) (2 * Real.pi * s) := by
        unfold ksLogPolarPoint diskLogRadius
        have : Real.log (1 / (ε / 2)) = Real.log 2 - Real.log ε := by
          rw [one_div_div, Real.log_div two_ne_zero hε.ne']
        rw [this, show (-((Real.log 2 - Real.log ε : ℝ) : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
          ((Real.log ε : ℝ) : ℂ) + (-((Real.log 2 : ℝ) : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_add ((Real.log ε : ℝ) : ℂ), ← Complex.ofReal_exp, Real.exp_log hε]
      rw [h1, hpt (c₀ p) hbcp _ (by rw [h2]; norm_num), hinv, h3]
      refine ((N.tube j).extended_agrees p ?_).symm
      rw [(N.tube j).source_eq]
      refine ⟨(N.tube j).base_mem p, ?_⟩
      rw [mem_ball_zero_iff, ← h3, norm_mul, h2, Complex.norm_real, Real.norm_of_nonneg hε.le]
      linarith
    · have := hΨt (c₀ p) hbp (Real.log 2) (Real.log_pos one_lt_two) 0
      simpa using this
  · have h1 : 0 ≤ circleEnergy (ρ g) := by unfold circleEnergy; positivity
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h3 : 0 ≤ ∫ x, |φ x| ∂μ := integral_nonneg fun _ => abs_nonneg _
    positivity
  · intro c hc hcg s hsO hsm r₁ r₂ h₁ h₁₂ h₂
    set U : Set ℂ := c₀.target ∩ c₀.symm ⁻¹' s with hU
    have hsU : c₀.symm '' U = s := by
      ext x
      constructor
      · rintro ⟨z, ⟨-, hz⟩, rfl⟩; exact hz
      · intro hx
        exact ⟨c₀ x, ⟨c₀.map_source (hsO hx).1, by
          change c₀.symm (c₀ x) ∈ s; rw [c₀.left_inv (hsO hx).1]; exact hx⟩, c₀.left_inv (hsO hx).1⟩
    have hUball : U ⊆ Metric.ball (c₀ p) s₀ := by
      rintro z ⟨hz, hzs⟩
      have := (hsO hzs).2
      rwa [Set.mem_preimage, c₀.right_inv hz] at this
    have hUm : MeasurableSet U := by
      obtain ⟨f', hf'm, hf'⟩ : ∃ f' : ℂ → B.component j, Measurable f' ∧ Set.EqOn f' c₀.symm c₀.target := by
        classical
        refine ⟨c₀.target.piecewise c₀.symm (fun _ => p), ?_, fun z hz => Set.piecewise_eq_of_mem _ _ _ hz⟩
        exact (c₀.continuousOn_symm.measurable_piecewise continuousOn_const c₀.open_target.measurableSet)
      have : U = c₀.target ∩ f' ⁻¹' s := by
        ext z
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [Set.mem_preimage, hf' h1]; exact h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [Set.mem_preimage, hf' h1] at h2; exact h2⟩
      rw [this]
      exact c₀.open_target.measurableSet.inter (hf'm hsm)
    have hUcb : U ⊆ Metric.closedBall (c₀ p) s₀ := hUball.trans Metric.ball_subset_closedBall
    have hr2a : r₂ ≤ ε * r₀ := h₂.trans (min_le_left _ _)
    have hr2b : r₂ ≤ ε ^ 2 := h₂.trans (min_le_right _ _)
    have hB := hlow c hc (by rw [hmon]; exact hcg) U hUball hUm (r₁ / ε) (r₂ / ε) (by positivity)
      (by gcongr) (by rw [div_le_iff₀ hε]; linarith)
    have hVsub : poincareTubeShellChart U r₀ 0 ∩
        normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus (r₁ / ε) (r₂ / ε)) ⊆
        poincareTubeShellChart (Metric.ball (c₀ p) s₀) r₀ 0 := by
      rintro q ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩
      exact ⟨⟨⟨hUball h1, h2⟩, h3⟩, h4⟩
    have hVm : MeasurableSet (poincareTubeShellChart U r₀ 0 ∩
        normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus (r₁ / ε) (r₂ / ε))) := by
      have hpr : Continuous normalTubeCylinderProjection := smoothDensity_projection_smooth.continuous
      have : poincareTubeShellChart U r₀ 0 = poincareTubeShellChart Set.univ r₀ 0 ∩
          normalTubeCylinderProjection ⁻¹' (U ×ˢ Set.univ) := by
        ext q
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨⟨trivial, h2⟩, h3⟩, h4⟩, h1, trivial⟩
        · rintro ⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h1, -⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rw [this]
      exact ((smoothDensity_shellChart_open isOpen_univ r₀ 0).measurableSet.inter
        (hpr.measurable (hUm.prod MeasurableSet.univ))).inter (hpr.measurable (hUm.prod
          ((measurableSet_lt measurable_const measurable_norm).inter
            (measurableSet_lt measurable_norm measurable_const))))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hB.trans ((hen r₀ hr₀ hr₀p _ hVsub hVm).trans
      (measure_mono ?_)))
    · obtain ⟨hac, hap, haU⟩ := lsu_area_chart K j c₀ hhol₀ hhol₀'
      have hUsub : U ⊆ c₀.target ∩ c₀.symm ⁻¹' (B.smoothComponent j : Set (B.component j)) :=
        fun z hz => ⟨hz.1, (hbase z (hUcb hz)).1⟩
      have hI1 : ∫ z in U, D.lambda z = (lsuAreaMeasure K j s).toReal := by
        rw [setIntegral_congr_fun hUm (fun z hz => hlam z (hUball hz)),
          integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem hUm).mono fun z hz => (hap z (hUsub hz)).le)
            ((hac.mono hUsub).aestronglyMeasurable hUm), ← haU U hUm hUsub, hsU]
      have hI2 : ∫ z in U, D.kappa z = ∫ x in s, φ x ∂μ := by
        rw [setIntegral_congr_fun hUm (fun z hz => hkap z (hUball hz)),
          ← hφ.2 c₀ hhol₀ hhol₀' i U hUm (fun z hz => hz.1) (fun z hz => (hbase z (hUcb hz)).2.2), hsU]
      rw [hI1, hI2, lsuG_diskLog_div h₁ hε, lsuG_diskLog_div (h₁.trans h₁₂) hε]
      have hr2 : 0 < r₂ := h₁.trans h₁₂
      have hr21 : r₂ < 1 := by nlinarith
      have ht2 : 0 < diskLogRadius r₂ := Real.log_pos ((one_lt_div hr2).mpr hr21)
      have ht12 : diskLogRadius r₂ ≤ diskLogRadius r₁ :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le h₁ h₁₂.le)
      have ht2' : 2 * Real.log (1 / ε) ≤ diskLogRadius r₂ := by
        have : 2 * Real.log (1 / ε) = Real.log (1 / ε ^ 2) := by
          rw [show (1 / ε ^ 2 : ℝ) = (1 / ε) ^ 2 by ring, Real.log_pow]; norm_num
        rw [this]
        exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr2 hr2b)
      have hsh := lsuG_log_shift hσ ht2' ht2 ht12
      set L := Real.log (diskLogRadius r₁ / diskLogRadius r₂)
      set L' := Real.log ((diskLogRadius r₁ - Real.log (1 / ε)) / (diskLogRadius r₂ - Real.log (1 / ε)))
      set k := ∫ x in s, φ x ∂μ
      have hk : |k| ≤ ∫ x, |φ x| ∂μ :=
        (abs_integral_le_integral_abs).trans
          (setIntegral_le_integral hφ.1.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _))
      have h4 : c / 2 * k * (L' - L) ≤ circleEnergy (ρ g) / 2 * (∫ x, |φ x| ∂μ) * Real.log 2 := by
        calc c / 2 * k * (L' - L) ≤ |c / 2 * k * (L' - L)| := le_abs_self _
          _ = c / 2 * |k| * |L' - L| := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
          _ ≤ _ := by
            have h5 : 0 ≤ ∫ x, |φ x| ∂μ := integral_nonneg fun _ => abs_nonneg _
            have h6 : 0 ≤ circleEnergy (ρ g) := hc.trans hcg
            gcongr
      have h7 : c / 2 * k * (L' - L) = c / 2 * k * L' - c / 2 * k * L := by ring
      have h8 : diskLogRadius r₁ - Real.log (1 / ε) - (diskLogRadius r₂ - Real.log (1 / ε)) =
        diskLogRadius r₁ - diskLogRadius r₂ := by ring
      rw [h8]
      linarith
    · rintro x ⟨_, ⟨q, ⟨-, hq1, hq2⟩, rfl⟩, hx⟩
      have hr2 : r₂ / ε ≤ r₀ := by rw [div_le_iff₀ hε]; linarith
      have hz1 : ‖(normalTubeCylinderProjection q).2‖ < 1 := by
        have := hq2.2; linarith
      have hx' := (hpt _ (hUcb hq1) _ hz1).symm.trans hx
      have hn : ‖(ε : ℂ) * (normalTubeCylinderProjection q).2‖ = ε * ‖(normalTubeCylinderProjection q).2‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      refine (lsuE_mem_tube (by nlinarith)).mpr ⟨c₀.symm (normalTubeCylinderProjection q).1, hq1.2,
        ε * ‖(normalTubeCylinderProjection q).2‖, ?_, ?_, p, (ε : ℂ) * (normalTubeCylinderProjection q).2,
        (hbase _ (hUcb hq1)).2.1, ?_, hn, hx'.symm⟩
      · have := hq2.1; rwa [div_lt_iff₀ hε, mul_comm] at this
      · have := hq2.2; rwa [lt_div_iff₀ hε, mul_comm] at this
      · rw [hn]; nlinarith [norm_nonneg (normalTubeCylinderProjection q).2]

theorem lsuG_tube_mono {j : Fin B.numComponents} {s s' : Set (B.component j)} (h : s ⊆ s') (r₁ r₂ : ℝ) :
    lsuTube N j s r₁ r₂ ⊆ lsuTube N j s' r₁ r₂ := fun _ ⟨b, hb, z⟩ => ⟨b, h hb, z⟩

/-- Uniform lower bound over all measurable subsets of the part of a component away from the crossings. -/
theorem lsuG_core_lower [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hfin : B.crossings.Finite) (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (j : Fin B.numComponents) (μ : @Measure (B.component j) (borel _)) (φ : B.component j → ℝ)
    (hφ : LsuCurv P j μ φ) {R : ℝ} (hR : 0 < R) :
    ∃ (𝒢 : Set G) (r₀ C₀ : ℝ), 𝒢.Finite ∧ (∀ g ∈ 𝒢, LsuCircle N proj j g) ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 ≤ C₀ ∧
      ∀ c : ℝ, 0 ≤ c → (∀ g ∈ 𝒢, c ≤ circleEnergy (ρ g)) →
        ∀ s ⊆ lsuCore N j R, @MeasurableSet _ (borel _) s →
          ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ r₀ →
          ENNReal.ofReal (c * (lsuAreaMeasure K j s).toReal * (diskLogRadius r₁ - diskLogRadius r₂)
            - c / 2 * (@integral _ _ _ _ (borel _) (@Measure.restrict _ (borel _) μ s) φ) *
              Real.log (diskLogRadius r₁ / diskLogRadius r₂) - C₀) ≤
          uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy (lsuTube N j s r₁ r₂) := by
  letI : MeasurableSpace (B.component j) := borel _
  haveI : BorelSpace (B.component j) := ⟨rfl⟩
  have hfinA : lsuAreaMeasure K j (lsuCore N j R) < ⊤ :=
    lsu_area_compact K j (lsuE_core_isCompact N j R) (lsuE_core_smooth hR)
  have key := (lsuE_core_isCompact N j R).induction_on (p := fun T => ∃ T' : Set (B.component j), T ⊆ T' ∧
    MeasurableSet T' ∧ ∃ (𝒢 : Set G) (r₀ C₀ : ℝ), 𝒢.Finite ∧ (∀ g ∈ 𝒢, LsuCircle N proj j g) ∧ 0 < r₀ ∧
      r₀ ≤ 1 ∧ 0 ≤ C₀ ∧
      ∀ c : ℝ, 0 ≤ c → (∀ g ∈ 𝒢, c ≤ circleEnergy (ρ g)) →
        ∀ s ⊆ T' ∩ lsuCore N j R, MeasurableSet s →
          ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ r₀ →
          ENNReal.ofReal (c * (lsuAreaMeasure K j s).toReal * (diskLogRadius r₁ - diskLogRadius r₂)
            - c / 2 * (∫ x in s, φ x ∂μ) * Real.log (diskLogRadius r₁ / diskLogRadius r₂) - C₀) ≤
          uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy (lsuTube N j s r₁ r₂)) ?_ ?_ ?_ ?_
  · obtain ⟨T', hT, hTm, 𝒢, r₀, C₀, h1, h2, h3, h4, h5, h6⟩ := key
    exact ⟨𝒢, r₀, C₀, h1, h2, h3, h4, h5, fun c hc hcg s hs => h6 c hc hcg s (Set.subset_inter (hs.trans hT) hs)⟩
  · refine ⟨∅, le_rfl, MeasurableSet.empty, ∅, 1, 0, Set.finite_empty, by simp, one_pos, le_rfl, le_rfl, ?_⟩
    intro c hc _ s hs _ r₁ r₂ _ _ _
    have : s = ∅ := by simpa using hs
    subst this
    simp
  · rintro s t hst ⟨T', hT, h⟩
    exact ⟨T', hst.trans hT, h⟩
  · rintro s t ⟨T₁, hT₁, hm₁, 𝒢₁, r₁', C₁, a1, a2, a3, a4, a5, a6⟩ ⟨T₂, hT₂, hm₂, 𝒢₂, r₂', C₂, b1, b2, b3, b4, b5, b6⟩
    refine ⟨T₁ ∪ T₂, Set.union_subset_union hT₁ hT₂, hm₁.union hm₂, 𝒢₁ ∪ 𝒢₂, min r₁' r₂', C₁ + C₂,
      a1.union b1, ?_, lt_min a3 b3, (min_le_left _ _).trans a4, add_nonneg a5 b5, ?_⟩
    · rintro g (hg | hg)
      · exact a2 g hg
      · exact b2 g hg
    · intro c hc hcg s hs hsm r₁ r₂ h₁ h₁₂ h₂
      have e1 := a6 c hc (fun g hg => hcg g (Or.inl hg)) (s ∩ T₁) (fun x hx => ⟨hx.2, (hs hx.1).2⟩)
        (hsm.inter hm₁) r₁ r₂ h₁ h₁₂ (h₂.trans (min_le_left _ _))
      have e2 := b6 c hc (fun g hg => hcg g (Or.inr hg)) (s \ T₁)
        (fun x hx => ⟨(hs hx.1).1.resolve_left hx.2, (hs hx.1).2⟩)
        (hsm.diff hm₁) r₁ r₂ h₁ h₁₂ (h₂.trans (min_le_right _ _))
      have hfs : lsuAreaMeasure K j s < ⊤ := (measure_mono (fun x hx => (hs hx).2)).trans_lt hfinA
      have hA : (lsuAreaMeasure K j s).toReal = (lsuAreaMeasure K j (s ∩ T₁)).toReal +
          (lsuAreaMeasure K j (s \ T₁)).toReal := by
        rw [← measure_inter_add_diff s hm₁, ENNReal.toReal_add]
        · exact ((measure_mono Set.inter_subset_left).trans_lt hfs).ne
        · exact ((measure_mono Set.diff_subset).trans_lt hfs).ne
      have hk : ∫ x in s, φ x ∂μ = (∫ x in s ∩ T₁, φ x ∂μ) + ∫ x in s \ T₁, φ x ∂μ :=
        (integral_inter_add_diff hm₁ hφ.1.integrableOn).symm
      have h1 : r₂ ≤ 1 := h₂.trans ((min_le_left _ _).trans a4)
      have hdis : Disjoint (lsuTube N j (s ∩ T₁) r₁ r₂) (lsuTube N j (s \ T₁) r₁ r₂) :=
        lsuE_tube_disjoint_same Set.disjoint_sdiff_inter.symm h1
      calc _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := by
            refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
            rw [hA, hk]; ring
        _ ≤ _ := add_le_add e1 e2
        _ = _ := (measure_union hdis (lsuE_tube_measurable (hsm.diff hm₁) h1)).symm
        _ ≤ _ := measure_mono (Set.union_subset (lsuG_tube_mono Set.inter_subset_left _ _)
            (lsuG_tube_mono Set.diff_subset _ _))
  · intro p hp
    obtain ⟨O, g, r₀, C₀, hO, hpO, hg, hr₀, hC₀, h⟩ := lsuG_local_lower hfin K hproj hsmooth hmetric hF u hu j μ φ hφ p
      (lsuE_core_smooth hR hp)
    refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO), O, le_rfl, hO.measurableSet, {g}, min r₀ 1, C₀,
      Set.finite_singleton g, by simpa using hg, lt_min hr₀ one_pos, min_le_right _ _, hC₀, ?_⟩
    intro c hc hcg s hs hsm r₁ r₂ h₁ h₁₂ h₂
    exact h c hc (hcg g rfl) s (hs.trans Set.inter_subset_left) hsm r₁ r₂ h₁ h₁₂ (h₂.trans (min_le_left _ _))

theorem lsuG_exists_radius {ι : Type*} [Finite ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ i, r₀ ≤ r i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
    exact ⟨r i₀, hr i₀, hi₀⟩

/-- The area of a component is at most the area away from the crossings plus the crossing disks. -/
theorem lsuG_total_area (hfin : B.crossings.Finite) (K : C.PoincareKahler P) (j : Fin B.numComponents)
    {R : ℝ} (hR : 0 < R) :
    haveI := hfin.fintype
    poincareComponentArea K j ≤ (lsuAreaMeasure K j (lsuCore N j R)).toReal +
      ∑ p : B.crossings, ((lsuAreaMeasure K j (lsuAxis₁ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal +
        (lsuAreaMeasure K j (lsuAxis₂ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal) := by
  classical
  letI := hfin.fintype
  letI : MeasurableSpace (B.component j) := borel _
  haveI : BorelSpace (B.component j) := ⟨rfl⟩
  have hval : @Measurable _ _ (borel _) (borel _) (Subtype.val : B.smoothComponent j → B.component j) := by
    letI : MeasurableSpace (B.smoothComponent j) := borel _
    haveI : BorelSpace (B.smoothComponent j) := ⟨rfl⟩
    exact continuous_subtype_val.measurable
  have h1 : poincareComponentArea K j = (lsuAreaMeasure K j Set.univ).toReal := by
    unfold poincareComponentArea lsuAreaMeasure
    dsimp only
    rw [Measure.map_apply hval MeasurableSet.univ, Set.preimage_univ]
  have h2 : lsuAreaMeasure K j (B.smoothComponent j : Set (B.component j))ᶜ = 0 := by
    unfold lsuAreaMeasure
    dsimp only
    rw [Measure.map_apply hval (B.smoothComponent j).isOpen.measurableSet.compl]
    have : (Subtype.val : B.smoothComponent j → B.component j) ⁻¹'
        (B.smoothComponent j : Set (B.component j))ᶜ = ∅ := by
      ext x; simp
    rw [this, measure_empty]
  have h3 : (Set.univ : Set (B.component j)) ⊆ (B.smoothComponent j : Set (B.component j))ᶜ ∪ (lsuCore N j R ∪
      ⋃ p ∈ (Finset.univ : Finset B.crossings), (lsuAxis₁ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R} ∪
        lsuAxis₂ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R})) := by
    intro x _
    by_cases hx : x ∈ (B.smoothComponent j : Set (B.component j))
    · refine Or.inr ?_
      by_cases hc : x ∈ lsuCore N j R
      · exact Or.inl hc
      · refine Or.inr ?_
        simp only [lsuCore, Set.mem_setOf_eq, not_forall, not_le] at hc
        obtain ⟨p, hp, hlt⟩ := hc
        have h0 : 0 ≤ lsuE_size N p x.1 := by unfold lsuE_size; positivity
        have := lsuE_smooth_cover x hx hp hlt h0
        refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ p)) ?_
        rcases this with ⟨z, hz, h⟩ | ⟨z, hz, h⟩
        · exact Or.inl ⟨z, hz.2, h⟩
        · exact Or.inr ⟨z, hz.2, h⟩
    · exact Or.inl hx
  rw [h1]
  by_cases hinf : lsuAreaMeasure K j Set.univ = ⊤
  · rw [hinf, ENNReal.toReal_top]
    exact add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun p _ =>
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hf : ∀ s, lsuAreaMeasure K j s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hinf (measure_mono (Set.subset_univ s))
  have h4 : lsuAreaMeasure K j Set.univ ≤ lsuAreaMeasure K j (lsuCore N j R) +
      ∑ p : B.crossings, (lsuAreaMeasure K j (lsuAxis₁ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R}) +
        lsuAreaMeasure K j (lsuAxis₂ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R})) := by
    calc _ ≤ _ := measure_mono h3
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [h2, zero_add]
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun p _ => measure_union_le _ _))
  refine (ENNReal.toReal_mono (by
    refine ENNReal.add_ne_top.mpr ⟨hf _, (ENNReal.sum_ne_top.mpr fun p _ => ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩)⟩) h4).trans
      (le_of_eq ?_)
  rw [ENNReal.toReal_add (hf _) (ENNReal.sum_ne_top.mpr fun p _ => ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩),
    ENNReal.toReal_sum (fun p _ => ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => ENNReal.toReal_add (hf _) (hf _)

/-- Upper bound for a piece: the total energy minus the lower bounds on all other pieces. -/
theorem lsuG_subtract [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hfin : B.crossings.Finite) (K : C.PoincareKahler P)
    (hproj : IsQuotientCoveringMap proj G)
    (hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 proj)
    (hmetric : ∀ (x : X) (a b : TangentSpace 𝓘(ℝ, E) x),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) proj x
      inner ℝ a b = K.openData.pair.metric.inner (proj x) (d a) (d b))
    {F : Set X} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) X))
    (u : FlatBundleSection ρ X) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ normalTubeCutoffRadius)
    (μ : ∀ j, @Measure (B.component j) (borel _)) (φ : ∀ j, B.component j → ℝ)
    (hφ : ∀ j, LsuCurv P j (μ j) (φ j)) (hφ0 : ∀ j x, x ∉ lsuCore N j R → φ j x = 0)
    (σ : Fin B.numComponents → ℝ)
    (hφt : ∀ j, @integral _ _ _ _ (borel _) (μ j) (φ j) = Real.pi * σ j)
    (hexp : ∀ meridian : Fin B.numComponents → G, (∀ j, LsuCircle N proj j (meridian j)) →
      ∃ C₁ : ℝ, ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
        uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy (N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂) < ⊤ ∧
        (uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy (N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂)).toReal ≤
          (∑ j, circleEnergy (ρ (meridian j)) * poincareComponentArea K j) *
            (diskLogRadius r₁ - diskLogRadius r₂) -
          (Real.pi / 2 * ∑ j, circleEnergy (ρ (meridian j)) * σ j) *
            Real.log (diskLogRadius r₁ / diskLogRadius r₂) + C₁)
    (A : ∀ p : B.crossings, CrossingAxisParametrizations N p R) (γ₁ γ₂ : B.crossings → G)
    (hγ₁ : ∀ p, LsuCircle N proj (A p).j.1 (γ₁ p)) (hγ₂ : ∀ p, LsuCircle N proj (A p).i.1 (γ₂ p))
    (hcr : ∀ p, ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      (circleEnergy (ρ (γ₁ p)) *
          (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal +
        circleEnergy (ρ (γ₂ p)) *
          (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal) *
        (diskLogRadius r₁ - diskLogRadius r₂) - L ≤
      (uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy
        (crossingBaseRegion N p (crossingShell R r₁ r₂))).toReal)
    (𝒬 : Fin B.numComponents → Set G) (h𝒬f : ∀ j, (𝒬 j).Finite) (h𝒬 : ∀ j, ∀ g ∈ 𝒬 j, LsuCircle N proj j g) :
    ∃ (c : Fin B.numComponents → ℝ) (r₀ C₀ : ℝ), (∀ j, 0 ≤ c j) ∧
      (∀ j, ∀ g ∈ 𝒬 j, c j ≤ circleEnergy (ρ g)) ∧
      (∀ p, c (A p).j.1 ≤ circleEnergy (ρ (γ₁ p)) ∧ c (A p).i.1 ≤ circleEnergy (ρ (γ₂ p))) ∧
      0 < r₀ ∧ r₀ ≤ R ∧ 0 ≤ C₀ ∧
      ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (_ : r₂ ≤ r₀) (h₂ : r₂ ≤ normalTubeCutoffRadius),
        (∀ p, uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy
          (crossingBaseRegion N p (crossingShell R r₁ r₂) \ N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂) = 0) →
        ∀ (s : ∀ j, Set (B.component j)) (e : Option B.crossings) (W : Set M),
          (∀ j, @MeasurableSet _ (borel _) (s j)) → (∀ j, s j ⊆ lsuCore N j R) → MeasurableSet W →
          uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy (W \ N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂) = 0 →
          (∀ j, Disjoint W (lsuTube N j (lsuCore N j R \ s j) r₁ r₂)) →
          (∀ p, some p ≠ e → Disjoint W (crossingBaseRegion N p (crossingShell R r₁ r₂))) →
          uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy W < ⊤ ∧
          (uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy W).toReal ≤
            ∑ j, (c j * (lsuAreaMeasure K j (s j)).toReal * (diskLogRadius r₁ - diskLogRadius r₂) -
              c j / 2 * (@integral _ _ _ _ (borel _) (@Measure.restrict _ (borel _) (μ j) (s j)) (φ j)) *
                Real.log (diskLogRadius r₁ / diskLogRadius r₂)) +
            e.elim 0 (fun p => (c (A p).j.1 *
              (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal +
              c (A p).i.1 *
              (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal) *
              (diskLogRadius r₁ - diskLogRadius r₂)) + C₀ := by
  classical
  letI : Fintype B.crossings := hfin.fintype
  set ν := uvShell_energyMeasure proj F hu.hasLocallyFiniteKSEnergy with hν
  have hR1' : R ≤ 1 := hR1.trans (by unfold normalTubeCutoffRadius; norm_num)
  choose 𝒢 rr CC g1 g2 g3 g4 g5 g6 using fun j =>
    lsuG_core_lower hfin K hproj hsmooth hmetric hF u hu j (μ j) (φ j) (hφ j) hR
  choose L hL using hcr
  obtain ⟨m₀, hm₀⟩ := uvShell_meridians N hproj
  let H : Fin B.numComponents → Set G := fun j =>
    𝒢 j ∪ 𝒬 j ∪ (γ₁ '' {p | (A p).j.1 = j} ∪ γ₂ '' {p | (A p).i.1 = j}) ∪ {m₀ j}
  have hHf : ∀ j, (H j).Finite := fun j => (((g1 j).union (h𝒬f j)).union
    (((Set.toFinite _).image _).union ((Set.toFinite _).image _))).union (Set.finite_singleton _)
  have hHc : ∀ j, ∀ g ∈ H j, LsuCircle N proj j g := by
    rintro j g (((hg | hg) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)) | hg)
    · exact g2 j g hg
    · exact h𝒬 j g hg
    · exact hp ▸ hγ₁ p
    · exact hp ▸ hγ₂ p
    · rw [Set.mem_singleton_iff.mp hg]; exact hm₀ j
  choose m hmH hmin using fun j => Set.exists_min_image (H j) (fun g => circleEnergy (ρ g)) (hHf j)
    ⟨m₀ j, Or.inr rfl⟩
  obtain ⟨C₁, hC₁⟩ := hexp m fun j => hHc j _ (hmH j)
  obtain ⟨r₀, hr₀, hr₀le⟩ := lsuG_exists_radius rr g3
  have hc0 : ∀ j, 0 ≤ circleEnergy (ρ (m j)) := fun j => by unfold circleEnergy; positivity
  have hcγ : ∀ p, circleEnergy (ρ (m (A p).j.1)) ≤ circleEnergy (ρ (γ₁ p)) ∧
      circleEnergy (ρ (m (A p).i.1)) ≤ circleEnergy (ρ (γ₂ p)) := fun p =>
    ⟨hmin _ _ (Or.inl (Or.inr (Or.inl ⟨p, rfl, rfl⟩))), hmin _ _ (Or.inl (Or.inr (Or.inr ⟨p, rfl, rfl⟩)))⟩
  refine ⟨fun j => circleEnergy (ρ (m j)), min r₀ R, |C₁| + ∑ j, CC j + ∑ p, |L p|, hc0,
    fun j g hg => hmin j g (Or.inl (Or.inl (Or.inr hg))), hcγ, lt_min hr₀ hR, min_le_right _ _,
    add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => g5 j))
      (Finset.sum_nonneg fun p _ => abs_nonneg _), ?_⟩
  intro r₁ r₂ h₁ h₁₂ h₂r h₂ hshell s e W hsm hsc hWm hWD hW1 hW2
  obtain ⟨hDfin, hDle⟩ := hC₁ r₁ r₂ h₁ h₁₂ h₂
  set D := N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂ with hD
  set t := diskLogRadius r₁ - diskLogRadius r₂ with ht
  set ℓ := Real.log (diskLogRadius r₁ / diskLogRadius r₂) with hℓ
  have h2R : r₂ ≤ R := h₂r.trans (min_le_right _ _)
  have ht0 : 0 ≤ t := sub_nonneg.mpr
    (Real.log_le_log (one_div_pos.mpr (h₁.trans h₁₂)) (one_div_le_one_div_of_le h₁ h₁₂.le))
  let U : Fin B.numComponents → Set M := fun j => lsuTube N j (lsuCore N j R \ s j) r₁ r₂
  let Sh : B.crossings → Set M := fun p => crossingBaseRegion N p (crossingShell R r₁ r₂)
  let T : Finset B.crossings := Finset.univ.filter fun p => some p ≠ e
  have hUm : ∀ j, MeasurableSet (U j) := fun j =>
    lsuE_tube_measurable (@MeasurableSet.diff _ (borel _) _ _
      (by letI : MeasurableSpace (B.component j) := borel _
          haveI : BorelSpace (B.component j) := ⟨rfl⟩
          exact (lsuE_core_isClosed N j R).measurableSet) (hsm j)) (h2R.trans hR1')
  have hShm : ∀ p, MeasurableSet (Sh p) := fun p => lsuE_crossingRegion_measurable p R r₁ r₂
  have hUU : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hij =>
    lsuE_tube_disjoint_ne hij Set.diff_subset hR1' h2R
  have hUS : ∀ j p, Disjoint (U j) (Sh p) := fun j p =>
    (lsuE_tube_disjoint_bidisk (s := lsuCore N j R \ s j) (r := r₁) (fun x hx => hx.1 p) (h2R.trans hR1')).mono_right
      (lsuE_region_mono Set.diff_subset)
  have hSS : ∀ p q, p ≠ q → Disjoint (Sh p) (Sh q) := fun p q hpq => lsuE_crossing_disjoint hpq _ _
  have hUD : ∀ j, U j ⊆ D := fun j =>
    lsuE_tube_subset_annulus Set.diff_subset hR1' h2R h₁ h₁₂ h₂
  -- total mass of the disjoint pieces
  have hsum : ν W + (∑ j, ν (U j) + ∑ p ∈ T, ν (Sh p)) ≤ ν D := by
    have e1 : ν (⋃ j ∈ (Finset.univ : Finset (Fin B.numComponents)), U j) = ∑ j, ν (U j) :=
      measure_biUnion_finset (fun i _ j _ hij => hUU i j hij) fun j _ => hUm j
    have e2 : ν (⋃ p ∈ T, Sh p) = ∑ p ∈ T, ν (Sh p) :=
      measure_biUnion_finset (fun i _ j _ hij => hSS i j hij) fun j _ => hShm j
    have m2 : MeasurableSet (⋃ p ∈ T, Sh p) := T.measurableSet_biUnion fun p _ => hShm p
    have m1 : MeasurableSet (⋃ j ∈ (Finset.univ : Finset (Fin B.numComponents)), U j) :=
      Finset.measurableSet_biUnion _ fun j _ => hUm j
    have d1 : Disjoint (⋃ j ∈ (Finset.univ : Finset (Fin B.numComponents)), U j) (⋃ p ∈ T, Sh p) := by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun j _ p _ => hUS _ _
    have d2 : Disjoint W ((⋃ j ∈ (Finset.univ : Finset (Fin B.numComponents)), U j) ∪ ⋃ p ∈ T, Sh p) := by
      rw [Set.disjoint_union_right]
      simp only [Set.disjoint_iUnion_right]
      exact ⟨fun j _ => hW1 j, fun p hp => hW2 p (Finset.mem_filter.mp hp).2⟩
    rw [← e1, ← e2, ← measure_union d1 m2, ← measure_union d2 (m1.union m2)]
    have hnull : ν ((W ∪ ((⋃ j ∈ (Finset.univ : Finset (Fin B.numComponents)), U j) ∪ ⋃ p ∈ T, Sh p)) \ D) = 0 := by
      rw [Set.union_diff_distrib, Set.union_diff_distrib]
      refine measure_union_null hWD (measure_union_null ?_ ?_)
      · rw [Set.diff_eq_empty.mpr (Set.iUnion₂_subset fun j _ => hUD j), measure_empty]
      · refine measure_mono_null (t := ⋃ p ∈ T, (Sh p \ D)) (fun x hx => ?_)
          ((measure_biUnion_null_iff T.countable_toSet).mpr fun p _ => hshell p)
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx.1
        exact Set.mem_iUnion₂.mpr ⟨p, hp, hxp, hx.2⟩
    refine (measure_le_inter_add_diff ν _ D).trans ?_
    rw [hnull, add_zero]
    exact measure_mono Set.inter_subset_right
  have hWle : ν W ≤ ν D := le_self_add.trans hsum
  have hrest : ∑ j, ν (U j) + ∑ p ∈ T, ν (Sh p) ≤ ν D := le_add_self.trans hsum
  have hUf : ∀ j, ν (U j) ≠ ⊤ := fun j => ne_top_of_le_ne_top hDfin.ne
    ((Finset.single_le_sum (f := fun j => ν (U j)) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (le_self_add.trans hrest))
  have hSf : ∀ p ∈ T, ν (Sh p) ≠ ⊤ := fun p hp => ne_top_of_le_ne_top hDfin.ne
    ((Finset.single_le_sum (f := fun p => ν (Sh p)) (fun _ _ => zero_le) hp).trans
      (le_add_self.trans hrest))
  have hreal : (ν W).toReal + (∑ j, (ν (U j)).toReal + ∑ p ∈ T, (ν (Sh p)).toReal) ≤ (ν D).toReal := by
    rw [← ENNReal.toReal_sum fun j _ => hUf j, ← ENNReal.toReal_sum hSf,
      ← ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun j _ => hUf j) (ENNReal.sum_ne_top.mpr hSf),
      ← ENNReal.toReal_add (hWle.trans_lt hDfin).ne (hrest.trans_lt hDfin).ne]
    exact ENNReal.toReal_mono hDfin.ne hsum
  refine ⟨hWle.trans_lt hDfin, ?_⟩
  let c : Fin B.numComponents → ℝ := fun j => circleEnergy (ρ (m j))
  let a₁ : ∀ (_ : B.crossings) (j : Fin B.numComponents), ℝ := fun p j =>
    (lsuAreaMeasure K j (lsuAxis₁ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal
  let a₂ : ∀ (_ : B.crossings) (j : Fin B.numComponents), ℝ := fun p j =>
    (lsuAreaMeasure K j (lsuAxis₂ N p j {z | 0 < ‖z‖ ∧ ‖z‖ < R})).toReal
  let κ : B.crossings → ℝ := fun p => c (A p).j.1 * a₁ p (A p).j.1 + c (A p).i.1 * a₂ p (A p).i.1
  let Y : Fin B.numComponents → ℝ := fun j => c j * (lsuAreaMeasure K j (lsuCore N j R)).toReal * t -
    c j / 2 * (Real.pi * σ j) * ℓ
  let Xj : Fin B.numComponents → ℝ := fun j => c j * (lsuAreaMeasure K j (s j)).toReal * t -
    c j / 2 * (@integral _ _ _ _ (borel _) (@Measure.restrict _ (borel _) (μ j) (s j)) (φ j)) * ℓ
  have hUlow : ∀ j, Y j - Xj j - CC j ≤ (ν (U j)).toReal := by
    intro j
    letI : MeasurableSpace (B.component j) := borel _
    haveI : BorelSpace (B.component j) := ⟨rfl⟩
    have hcm := (lsuE_core_isClosed N j R).measurableSet
    have h := g6 j (c j) (hc0 j) (fun g hg => hmin j g (Or.inl (Or.inl (Or.inl hg)))) (lsuCore N j R \ s j)
      Set.diff_subset (hcm.diff (hsm j)) r₁ r₂ h₁ h₁₂ ((h₂r.trans (min_le_left _ _)).trans (hr₀le j))
    have h' := (ENNReal.ofReal_le_iff_le_toReal (hUf j)).mp h
    have hcf : lsuAreaMeasure K j (lsuCore N j R) < ⊤ :=
      lsu_area_compact K j (lsuE_core_isCompact N j R) (lsuE_core_smooth hR)
    have e1 : (lsuAreaMeasure K j (lsuCore N j R \ s j)).toReal =
        (lsuAreaMeasure K j (lsuCore N j R)).toReal - (lsuAreaMeasure K j (s j)).toReal := by
      have := measure_inter_add_diff (μ := lsuAreaMeasure K j) (lsuCore N j R) (hsm j)
      rw [Set.inter_eq_self_of_subset_right (hsc j)] at this
      rw [← this, ENNReal.toReal_add ((measure_mono (hsc j)).trans_lt hcf).ne
        ((measure_mono Set.diff_subset).trans_lt hcf).ne]
      ring
    have e2 : ∫ x in lsuCore N j R \ s j, φ j x ∂(μ j) = Real.pi * σ j - ∫ x in s j, φ j x ∂(μ j) := by
      rw [setIntegral_diff (hsm j) (hφ j).1.integrableOn (hsc j),
        setIntegral_eq_integral_of_forall_compl_eq_zero (hφ0 j), hφt j]
    rw [e1, e2] at h'
    refine le_trans (le_of_eq ?_) h'
    simp only [Y, Xj]
    ring
  have hSlow : ∀ p, κ p * t - |L p| ≤ (ν (Sh p)).toReal := by
    intro p
    have h := hL p r₁ r₂ h₁ h₁₂ h2R
    have h1 : κ p ≤ circleEnergy (ρ (γ₁ p)) * a₁ p (A p).j.1 + circleEnergy (ρ (γ₂ p)) * a₂ p (A p).i.1 :=
      add_le_add (mul_le_mul_of_nonneg_right (hcγ p).1 ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_right (hcγ p).2 ENNReal.toReal_nonneg)
    have h2 := mul_le_mul_of_nonneg_right h1 ht0
    have h3 := le_abs_self (L p)
    simp only [a₁, a₂] at h2
    linarith
  have hareas : ∑ j, c j * poincareComponentArea K j ≤
      ∑ j, c j * (lsuAreaMeasure K j (lsuCore N j R)).toReal + ∑ p, κ p := by
    have e1 : ∀ j, c j * poincareComponentArea K j ≤ c j * (lsuAreaMeasure K j (lsuCore N j R)).toReal +
        ∑ p, (c j * a₁ p j + c j * a₂ p j) := by
      intro j
      have h := mul_le_mul_of_nonneg_left (lsuG_total_area hfin K j hR) (hc0 j)
      rw [mul_add, Finset.mul_sum] at h
      simpa only [mul_add] using h
    refine (Finset.sum_le_sum fun j _ => e1 j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_eq_single _ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      simp only [a₁]
      rw [lsuE_axis₁_empty (A p) hj fun z hz => hz]
      simp
    · refine Finset.sum_eq_single _ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      simp only [a₂]
      rw [lsuE_axis₂_empty (A p) hj fun z hz => hz]
      simp
  have hup : (ν D).toReal ≤ ∑ j, Y j + ∑ p, κ p * t + C₁ := by
    refine hDle.trans ?_
    have h1 := mul_le_mul_of_nonneg_right hareas ht0
    have h2 : ∑ j, Y j = (∑ j, c j * (lsuAreaMeasure K j (lsuCore N j R)).toReal) * t -
        (Real.pi / 2 * ∑ j, c j * σ j) * ℓ := by
      simp only [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, ← Finset.sum_mul]
    rw [add_mul] at h1
    linarith
  have hsplit : ∑ p, κ p * t = ∑ p ∈ T, κ p * t + e.elim 0 (fun p => κ p * t) := by
    cases e with
    | none => simp [T]
    | some q =>
      have : T = Finset.univ.erase q := by
        ext p; simp [T]
      rw [this, Option.elim_some, Finset.sum_erase_add _ _ (Finset.mem_univ q)]
  have hs1 : ∑ j, Y j - ∑ j, Xj j - ∑ j, CC j ≤ ∑ j, (ν (U j)).toReal := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hUlow j
  have hs2 : ∑ p ∈ T, κ p * t - ∑ p, |L p| ≤ ∑ p ∈ T, (ν (Sh p)).toReal := by
    have h1 : ∑ p ∈ T, (κ p * t - |L p|) ≤ ∑ p ∈ T, (ν (Sh p)).toReal := Finset.sum_le_sum fun p _ => hSlow p
    have h2 : ∑ p ∈ T, |L p| ≤ ∑ p, |L p| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => abs_nonneg _
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hC1 := le_abs_self C₁
  change _ ≤ ∑ j, Xj j + e.elim 0 (fun p => κ p * t) + _
  linarith

end PartG

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {N : C.NormalTubes B} {P : C.PoincareKahlerInput N}
  {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
  {proj : X → M}

/-- Fixed relatively compact base patch in a unitary normal-tube chart, with
its positive meridian read on the lifted logarithmic disk product. The base
may meet an original crossing chart outside the chosen smaller bidisk. -/
structure SmoothShellPatch (P : C.PoincareKahlerInput N) (proj : X → M) (G : Type*)
    [Group G] [MulAction G X] (R : ℝ) where
  component : Fin B.numComponents
  center : B.component component
  chart : OpenPartialHomeomorph (B.component component) ℂ
  holomorphic : letI := N.componentCharts component
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart chart.source
  holomorphic_inv : letI := N.componentCharts component
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) chart.symm chart.target
  base : Set ℂ
  base_open : IsOpen base
  base_compact : IsCompact (closure base)
  base_target : closure base ⊆ chart.target
  base_smooth : ∀ z ∈ closure base, chart.symm z ∈ B.smoothComponent component
  base_tube : letI := N.ambientCharts; letI := N.componentCharts component
    ∀ z ∈ closure base, chart.symm z ∈ (N.tube component).base center
  frame : letI := N.ambientCharts; (P.sectionNorm component).line.Index
  frame_covers : letI := N.ambientCharts; letI := N.componentCharts component
    ∀ z ∈ closure base, ∀ w : ℂ, ‖w‖ ≤ R →
      (N.tube component).productChart center (chart.symm z, w) ∈
        (P.sectionNorm component).line.domain frame
  meridian : G
  liftPoint : ℂ × ℂ → X
  lift_continuous : ContinuousOn liftPoint (base ×ˢ {w : ℂ | diskLogRadius R < w.re})
  lift_projection : letI := N.ambientCharts; letI := N.componentCharts component
    ∀ z ∈ base, ∀ w : ℂ, diskLogRadius R < w.re →
      C.inclusion (proj (liftPoint (z, w))) =
        (N.tube component).productChart center (chart.symm z, ksLogPolarPoint w.re w.im)
  lift_shift : ∀ z ∈ base, ∀ w : ℂ, diskLogRadius R < w.re →
    liftPoint (z, w + ⟨0, 2 * Real.pi⟩) = meridian • liftPoint (z, w)

variable {R : ℝ}

noncomputable def SmoothShellPatch.point (Q : SmoothShellPatch P proj G R)
    (z : ℂ × ℂ) : C.analyticSpace :=
  letI := N.ambientCharts
  letI := N.componentCharts Q.component
  (N.tube Q.component).productChart Q.center (Q.chart.symm z.1, z.2)

noncomputable def SmoothShellPatch.annulus (Q : SmoothShellPatch P proj G R)
    (r₁ r₂ : ℝ) : Set M :=
  C.inclusion ⁻¹' (Q.point '' (Q.base ×ˢ complexAnnulus r₁ r₂))

noncomputable def SmoothShellPatch.model (Q : SmoothShellPatch P proj G R)
    (K : C.PoincareKahler P) {Z : Type*} [MetricSpace Z]
    (g : Z ≃ᵢ Z) (r₁ r₂ : ℝ) : ℝ := by
  classical
  letI := N.ambientCharts
  letI := N.componentCharts Q.component
  letI := N.componentComplex Q.component
  letI := N.componentReal Q.component
  let I := 𝓘(ℝ, ℂ)
  let H := P.sectionNorm Q.component
  let d : PoincareTubeScalars :=
    { c₀ := P.c₀
      a₀ := fun z => (mfderiv 𝓘(ℝ, ℂ × ℂ) I (H.equation Q.frame ∘ Q.point) (z, 0) (0, 1))⁻¹
      weight := H.weight Q.frame ∘ Q.point }
  let area : ℂ → ℝ := fun z =>
    if h : Q.chart.symm z ∈ B.smoothComponent Q.component then
      let v := mfderiv I I Q.chart.symm z (1 : ℂ)
      (K.curvePair Q.component).metric.inner ⟨Q.chart.symm z, h⟩ v v
    else 0
  exact d.modelAnnulusIntegral area g Q.base r₁ r₂

section PartH
set_option linter.style.haveILetI false

theorem lsuH_log {a k : ℝ} (ha : 0 ≤ a) (hak : a = 0 → k = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t₁ t₂ : ℝ, 1 ≤ t₂ → t₂ ≤ t₁ → -C₀ ≤ a * (t₁ - t₂) - k * Real.log (t₁ / t₂) := by
  rcases ha.eq_or_lt with h | h
  · exact ⟨0, le_rfl, fun t₁ t₂ _ _ => by rw [← h, hak h.symm]; simp⟩
  · set m := |k| / a + 1 with hm
    have hm1 : 1 ≤ m := by rw [hm]; have := div_nonneg (abs_nonneg k) h.le; linarith
    have hm0 : 0 < m := by linarith
    refine ⟨|k| * (1 / m + Real.log m), mul_nonneg (abs_nonneg k)
      (add_nonneg (by positivity) (Real.log_nonneg hm1)), fun t₁ t₂ h2 h12 => ?_⟩
    have ht2 : 0 < t₂ := by linarith
    have hx : 0 < t₁ / t₂ := div_pos (by linarith) ht2
    have h1 : t₁ / t₂ ≤ t₁ - t₂ + 1 := by
      rw [div_le_iff₀ ht2]; nlinarith
    have hx1 : 1 ≤ t₁ / t₂ := (one_le_div ht2).mpr h12
    have h3 : Real.log (t₁ / t₂) ≤ (t₁ - t₂ + 1) / m + Real.log m := by
      have h4 : Real.log (t₁ / t₂) = Real.log (t₁ / t₂ / m) + Real.log m := by
        rw [← Real.log_mul (by positivity) hm0.ne', div_mul_cancel₀ _ hm0.ne']
      rw [h4]
      have h5 := Real.log_le_sub_one_of_pos (show 0 < t₁ / t₂ / m by positivity)
      have h6 : t₁ / t₂ / m ≤ (t₁ - t₂ + 1) / m := by gcongr
      linarith
    have h0 : 0 ≤ Real.log (t₁ / t₂) := Real.log_nonneg hx1
    have h7 : k * Real.log (t₁ / t₂) ≤ |k| * ((t₁ - t₂ + 1) / m + Real.log m) :=
      (mul_le_mul_of_nonneg_right (le_abs_self k) h0).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg k))
    have h8 : |k| / m ≤ a := by
      rw [div_le_iff₀ hm0, hm, mul_add, mul_one, mul_div_cancel₀ _ h.ne']
      linarith
    have h9 : |k| * ((t₁ - t₂ + 1) / m + Real.log m) = |k| / m * (t₁ - t₂) + |k| * (1 / m + Real.log m) := by
      ring
    have h10 := mul_le_mul_of_nonneg_right h8 (sub_nonneg.mpr h12)
    linarith

theorem lsuH_diskLog_ge {r R : ℝ} (hr : 0 < r) (h : r ≤ R) (hR : R ≤ normalTubeCutoffRadius) :
    1 ≤ diskLogRadius r := by
  unfold normalTubeCutoffRadius at hR
  unfold diskLogRadius
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hr]
  have := Real.exp_one_lt_d9
  nlinarith

theorem lsuH_diskLog_mono {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h : r₁ ≤ r₂) : diskLogRadius r₂ ≤ diskLogRadius r₁ :=
  Real.log_le_log (one_div_pos.mpr (h₁.trans_le h)) (one_div_le_one_div_of_le h₁ h)

/-- The model of a smooth patch in terms of the coordinate densities. -/
theorem lsuH_model (Q : SmoothShellPatch P proj G R) (hR : 0 < R) (K : C.PoincareKahler P)
    {Z : Type*} [MetricSpace Z] (g : Z ≃ᵢ Z) (r₁ r₂ : ℝ) :
    Q.model K g r₁ r₂ = circleEnergy g * (∫ z in Q.base, lsuBaseArea K Q.component Q.chart z) *
        (diskLogRadius r₁ - diskLogRadius r₂) -
      circleEnergy g / 2 * (∫ z in Q.base, lsuBaseKappa P Q.component Q.frame Q.chart z) *
        Real.log (diskLogRadius r₁ / diskLogRadius r₂) := by
  letI := N.ambientCharts
  letI := N.componentCharts Q.component
  unfold SmoothShellPatch.model PoincareTubeScalars.modelAnnulusIntegral diskLogRadius
  dsimp only
  congr 1
  congr 2
  refine setIntegral_congr_fun Q.base_open.measurableSet fun z hz => ?_
  unfold PoincareTubeScalars.kappa lsuBaseKappa leviForm
  have h : PoincareTubeScalars.logBaseB
      { c₀ := P.c₀
        a₀ := fun z => (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ((P.sectionNorm Q.component).equation Q.frame ∘ Q.point) (z, 0) (0, 1))⁻¹
        weight := (P.sectionNorm Q.component).weight Q.frame ∘ Q.point } =ᶠ[nhds z]
      fun w : ℂ => Real.log (((P.sectionNorm Q.component).weight Q.frame (Q.chart.symm w).1)⁻¹) := by
    filter_upwards [Q.base_open.mem_nhds hz] with w hw
    unfold PoincareTubeScalars.logBaseB PoincareTubeScalars.b SmoothShellPatch.point
    dsimp only [Function.comp]
    rw [(N.tube Q.component).zero_section _ _ (Q.base_tube w (subset_closure hw))]
  exact congrArg (fun T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => (T.toBilinForm.leviForm 1 1).re)
    ((h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))

/-- Off the crossing disks nothing is lost: the curvature density vanishes on every crossing chart. -/
theorem lsuH_curv_zero {j : Fin B.numComponents} {φ : B.component j → ℝ}
    (h : letI := N.ambientCharts; ∀ (x : B.component j) (i : (P.sectionNorm j).line.Index),
        (x.1 : C.analyticSpace) ∈ (P.sectionNorm j).line.domain i →
        (∀ᶠ y in nhds (x.1 : C.analyticSpace), (P.sectionNorm j).weight i y = 1) → φ x = 0)
    (x : B.component j) {p : B.crossings} (hp : x.1 ∈ lsuE_source N p) : φ x = 0 := by
  letI := N.ambientCharts
  obtain ⟨hj, -⟩ := lsuE_component_source x hp
  obtain ⟨i, hi, hw⟩ := P.crossing_unit p ⟨j, hj⟩
  refine h x i (by rw [hi]; exact hp) ?_
  filter_upwards [(N.crossingChart p).chart.open_source.mem_nhds hp] with y hy
  exact (hw y hy).1

/-- Punctured normal disks over smooth points stay in the open manifold. -/
theorem lsuH_fiber_range {j : Fin B.numComponents} (p : B.smoothComponent j) {z : ℂ} (hz : z ≠ 0)
    (hz1 : ‖z‖ < 1) :
    (letI := N.ambientCharts; letI := N.componentCharts j
      (N.tube j).productChart p.1 (p.1, z)) ∈ Set.range C.inclusion := by
  letI := N.ambientCharts
  letI := N.componentCharts
  set y : C.analyticSpace := (N.tube j).productChart p.1 (p.1, z) with hy
  have hat : lsuE_at (N.tube j) y p.1 ‖z‖ := ⟨p.1, z, (N.tube j).base_mem p.1, hz1, rfl, rfl⟩
  by_contra hr
  have hb : y ∈ C.boundary := hr
  rw [B.boundary_eq] at hb
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hb
  have hat' : lsuE_at (N.tube l) y ⟨y, hl⟩ 0 :=
    ⟨⟨y, hl⟩, 0, (N.tube l).base_mem _, by simp, by simp, ((N.tube l).zero_section ⟨y, hl⟩ ⟨y, hl⟩ ((N.tube l).base_mem _)).symm⟩
  by_cases hjl : j = l
  · subst hjl
    exact hz (norm_eq_zero.mp (lsuE_at_unique (N.tube j) hat hat').2)
  · obtain ⟨q, hq, hsz⟩ := lsuE_overlap_amb hjl hat hat'
    obtain ⟨hj, h0⟩ := lsuE_component_source p.1 hq
    obtain ⟨h1, -⟩ := lsuE_smooth_coord p.1 p.2 hq hj
    unfold lsuE_size at hsz
    have h2 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg ((N.crossingChart q).chart p.1.1).2]) (norm_nonneg ((N.crossingChart q).chart p.1.1).1))
    have h3 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg ((N.crossingChart q).chart p.1.1).1]) (norm_nonneg ((N.crossingChart q).chart p.1.1).2))
    split_ifs at h1
    · exact h1 h2
    · exact h1 h3

/-- A lifted normal circle seen in any unitary frame gives a circle in the sense of `LsuCircle`. -/
theorem lsuH_circle {j : Fin B.numComponents} (p : B.smoothComponent j) (d : B.component j)
    (hd : letI := N.ambientCharts; letI := N.componentCharts j; p.1 ∈ (N.tube j).base d)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (l₀ : ℝ → X) (hl₀ : Continuous l₀) {g : G}
    (hl : letI := N.ambientCharts; letI := N.componentCharts j
      ∀ θ, C.inclusion (proj (l₀ θ)) =
        (N.tube j).productChart d (p.1, ksLogPolarPoint (diskLogRadius r) θ))
    (hg : ∀ θ, l₀ (θ + 2 * Real.pi) = g • l₀ θ) : LsuCircle N proj j g := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  have hP : ∀ θ, ‖ksLogPolarPoint (diskLogRadius r) θ‖ = r := by
    intro θ
    unfold ksLogPolarPoint diskLogRadius
    have h : (-((Real.log (1 / r) : ℝ) : ℂ) + (θ : ℂ) * Complex.I).re = Real.log r := by
      rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        one_div, Real.log_inv]
      ring
    rw [Complex.norm_exp, h, Real.exp_log hr]
  have hp' := (N.tube j).base_mem p.1
  set L : ℂ →ₗ[ℂ] ℂ := (((N.tube j).frame d ⟨p.1, hd⟩).trans ((N.tube j).frame p.1 ⟨p.1, hp'⟩).symm).toLinearMap
  have hLn : ∀ z, ‖L z‖ = ‖z‖ := by
    intro z
    have h1 := (N.tube j).normSq_frame p.1 ⟨p.1, hp'⟩ (L z)
    have h2 : (N.tube j).frame p.1 ⟨p.1, hp'⟩ (L z) = (N.tube j).frame d ⟨p.1, hd⟩ z :=
      LinearEquiv.apply_symm_apply _ _
    rw [h2, (N.tube j).normSq_frame d ⟨p.1, hd⟩ z] at h1
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1).symm
  have hLz : ∀ z, L z = L 1 * z := fun z => by
    have := L.map_smul z 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff (L 1)).mp (by rw [hLn]; simp)
  have hsrc : ∀ (a : B.component j) (_ : p.1 ∈ (N.tube j).base a) (z : ℂ), ‖z‖ < 1 →
      (p.1, z) ∈ ((N.tube j).productChart a).source := fun a ha z hz => by
    rw [(N.tube j).source_eq]; exact ⟨ha, by simpa using hz⟩
  refine ⟨p, r, fun s => l₀ (2 * Real.pi * s - φ), hr, hr1, (hl₀.comp (by fun_prop)).continuousOn, ?_, ?_, ?_⟩
  · intro z hz hzr
    rw [(N.tube j).extended_agrees p.1 (hsrc _ hp' z (by linarith))]
    exact lsuH_fiber_range p (norm_pos_iff.mp hz) (by linarith)
  · intro s _
    rw [hl, ← (N.tube j).extended_agrees d (hsrc d hd _ (by rw [hP]; exact hr1)),
      (N.tube j).extended_transition d p.1 p.1 hd hp' _ (by rw [hP]; exact hr1.trans (N.tube j).one_lt_extensionRadius)]
    congr 2
    change L _ = _
    rw [hLz, ← hφ]
    unfold ksLogPolarPoint
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h := hg (-φ)
    simp only
    rw [show 2 * Real.pi * 1 - φ = -φ + 2 * Real.pi by ring, h]
    congr 2
    ring

theorem lsuH_circle_patch (Q : SmoothShellPatch P proj G R) (hR : 0 < R) (hR1 : R ≤ 1)
    (hne : Q.base.Nonempty) : LsuCircle N proj Q.component Q.meridian := by
  letI := N.ambientCharts
  letI := N.componentCharts Q.component
  obtain ⟨z₀, hz₀⟩ := hne
  have hlt : diskLogRadius R < diskLogRadius (R / 2) := by
    unfold diskLogRadius
    exact Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hcl := subset_closure hz₀
  refine lsuH_circle (N := N) (r := R / 2) ⟨Q.chart.symm z₀, Q.base_smooth z₀ hcl⟩ Q.center (Q.base_tube z₀ hcl)
    (by positivity) (by linarith) (fun θ => Q.liftPoint (z₀, ⟨diskLogRadius (R / 2), θ⟩)) ?_ ?_ ?_
  · have hc : Continuous fun θ : ℝ => ((z₀, (⟨diskLogRadius (R / 2), θ⟩ : ℂ)) : ℂ × ℂ) := by
      exact continuous_const.prodMk ((show Continuous fun θ : ℝ =>
        ((diskLogRadius (R / 2) : ℝ) : ℂ) + (θ : ℂ) * Complex.I by fun_prop).congr
          fun θ => by simp [Complex.ext_iff])
    exact Q.lift_continuous.comp_continuous hc fun θ => ⟨hz₀, hlt⟩
  · intro θ
    exact Q.lift_projection z₀ hz₀ ⟨diskLogRadius (R / 2), θ⟩ hlt
  · intro θ
    have := Q.lift_shift z₀ hz₀ ⟨diskLogRadius (R / 2), θ⟩ hlt
    rw [← this]
    congr 2
    apply Complex.ext <;> simp

/-- Outside the compact core only the part of a tube piece below radius `r₀` survives. -/
theorem lsuH_tube_split {j : Fin B.numComponents} {s : Set (B.component j)} {R₁ r₀ r₁ r₂ : ℝ}
    (hs : s ⊆ lsuCore N j R₁) (hr₀ : r₀ ≤ R₁) (hR₁ : R₁ ≤ 1) (h₂ : r₂ ≤ 1) :
    lsuTube N j s r₁ r₂ ⊆ lsuTube N j s r₁ r₀ ∪ N.truncatedManifold r₀ := by
  letI := N.ambientCharts
  letI := N.componentCharts
  intro x hx
  by_cases hc : x ∈ N.openTubeUnion r₀
  · left
    obtain ⟨b, hb, t, h1, h2, h⟩ := (lsuE_mem_tube h₂).mp hx
    obtain ⟨j', b', t', h', ht'⟩ := lsuE_mem_openTubeUnion.mp hc
    by_cases hj : j = j'
    · subst hj
      have := (lsuE_at_unique (N.tube j) h h').2
      exact (lsuE_mem_tube (hr₀.trans hR₁)).mpr ⟨b, hb, t, h1, by linarith, h⟩
    · obtain ⟨p, hp, hsz⟩ := lsuE_overlap hj h h'
      have := hs hb p hp
      linarith
  · exact Or.inr hc

theorem lsuH_shell_split {p : B.crossings} {ρ₀ r₀ r₁ r₂ : ℝ} :
    crossingBaseRegion N p (crossingShell ρ₀ r₁ r₂) ⊆
      crossingBaseRegion N p (crossingShell ρ₀ r₁ r₀) ∪ N.truncatedManifold r₀ := by
  letI := N.ambientCharts
  intro x hx
  by_cases hc : x ∈ N.openTubeUnion r₀
  · left
    refine ⟨hx.1, hx.2.1, fun h => ?_⟩
    obtain ⟨l, b, t, h', ht⟩ := lsuE_mem_openTubeUnion.mp hc
    obtain ⟨hj, h1, -⟩ := lsuE_crossing h' hx.1
    have h2 : r₀ < ‖((N.crossingChart p).chart (C.inclusion x)).1‖ := h.1.1
    have h3 : r₀ < ‖((N.crossingChart p).chart (C.inclusion x)).2‖ := h.2.1
    split_ifs at h1 <;> linarith
  · exact Or.inr hc

theorem lsuH_axis_finite (K : C.PoincareKahler P) {b : B.crossings} {R₀ : ℝ}
    (A : CrossingAxisParametrizations N b R₀) (j : Fin B.numComponents) {r : ℝ} (hr : 0 < r) {W : Set ℂ}
    (hW : ∀ z ∈ W, r < ‖z‖ ∧ ‖z‖ < R₀) :
    lsuAreaMeasure K j (lsuAxis₁ N b j W) < ⊤ ∧ lsuAreaMeasure K j (lsuAxis₂ N b j W) < ⊤ := by
  letI := N.ambientCharts
  constructor
  · refine lsuD_axis_area_finite K j b (fun z => (z, 0)) (fun z => by simp [Prod.norm_def]) hr
      (fun z hz => (hW z hz).1) fun z hz => ?_
    rw [(N.crossingChart b).target_eq]
    exact ⟨by simpa using (hW z hz).2.trans_le A.radius_first, Metric.mem_ball_self (N.crossingChart b).secondRadius_pos⟩
  · refine lsuD_axis_area_finite K j b (fun z => (0, z)) (fun z => by simp [Prod.norm_def]) hr
      (fun z hz => (hW z hz).1) fun z hz => ?_
    rw [(N.crossingChart b).target_eq]
    exact ⟨Metric.mem_ball_self (N.crossingChart b).firstRadius_pos, by simpa using (hW z hz).2.trans_le A.radius_second⟩

theorem lsuH_model_finite (K : C.PoincareKahler P) {b : B.crossings} {R₀ : ℝ}
    (A : CrossingAxisParametrizations N b R₀) {Y : Type*} [MetricSpace Y] (gi gj : Y ≃ᵢ Y) {r : ℝ}
    (hr : 0 < r) (hrR : r < R₀) (r₂ : ℝ) : A.modelMeasure K gi gj (crossingShell R₀ r r₂) < ⊤ := by
  refine (measure_mono Set.diff_subset).trans_lt ?_
  obtain ⟨hm1, hm2, hd⟩ := lsu_axis_density K A
  have hS : MeasurableSet (complexAnnulus r R₀) :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
  have hsub : complexAnnulus r R₀ ⊆ (crossingPuncturedDisk R₀ : Set ℂ) := fun z hz => ⟨hr.trans hz.1, hz.2⟩
  have hfin := fun j => lsuH_axis_finite K A j hr (W := complexAnnulus r R₀) fun z hz => hz
  have hμ : crossingLogPolarMeasure (complexAnnulus r R₀) < ⊤ := by
    rw [lsuD_logPolar_annulus hr hrR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  unfold CrossingAxisParametrizations.modelMeasure crossingTruncatedBidisk
  rw [lsuD_model_rect gi gj hm1 hm2 hS hS, (hd _ hS hsub).1, (hd _ hS hsub).2]
  refine ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩).ne
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (hfin _).1 hμ)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hμ (hfin _).2)

variable {Z' : Type*}

/-- The crossing meridian around the component with axis value `true`. -/
theorem lsuH_circle_crossing_true [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z']
    {ρ' : G →* (Z' ≃ᵢ Z')} {b : B.crossings}
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ') N b) (j : Fin B.numComponents)
    (hj : b.1 ∈ B.component j)
    (ha : letI := N.ambientCharts; (N.crossingChart b).axis ⟨j, hj⟩ = true) :
    LsuCircle N proj j H.meridian₂ := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  set c := (N.crossingChart b).chart with hc
  obtain ⟨r, hr, hr1, hrf, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < (N.crossingChart b).firstRadius ∧
      r < (N.crossingChart b).secondRadius := by
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min one_pos (lt_min (N.crossingChart b).firstRadius_pos
      (N.crossingChart b).secondRadius_pos))
    exact ⟨r, h1, h2.trans_le (min_le_left _ _), h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hT : ∀ R₀ : ℝ, r < R₀ → diskLogRadius R₀ < diskLogRadius r := fun R₀ h => by
    unfold diskLogRadius
    exact Real.log_lt_log (one_div_pos.mpr (hr.trans h)) (one_div_lt_one_div_of_lt hr h)
  have hP0 : ksLogPolarPoint (diskLogRadius r) 0 = (r : ℂ) := by
    unfold ksLogPolarPoint diskLogRadius
    rw [one_div, Real.log_inv, Complex.ofReal_neg, neg_neg, Complex.ofReal_zero, zero_mul, add_zero,
      ← Complex.ofReal_exp, Real.exp_log hr]
  have hP : ∀ θ, ‖ksLogPolarPoint (diskLogRadius r) θ‖ = r := by
    intro θ
    unfold ksLogPolarPoint diskLogRadius
    have h : (-((Real.log (1 / r) : ℝ) : ℂ) + (θ : ℂ) * Complex.I).re = Real.log r := by
      rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        one_div, Real.log_inv]
      ring
    rw [Complex.norm_exp, h, Real.exp_log hr]
  have hrn : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have htar : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ r → ‖q.2‖ ≤ r → q ∈ c.target := fun q h1 h2 => by
    rw [hc, (N.crossingChart b).target_eq]
    exact ⟨by simpa using h1.trans_lt hrf, by simpa using h2.trans_lt hrs⟩
  have h0t : ((r : ℂ), (0 : ℂ)) ∈ c.target := htar _ (by simp [abs_of_pos hr, hr.le]) (by simp [abs_of_pos hr, hr.le])
  have h0s : c.symm ((r : ℂ), (0 : ℂ)) ∈ c.source := c.map_target h0t
  have hcomp : c.symm ((r : ℂ), (0 : ℂ)) ∈ B.component j := by
    refine ((N.crossingChart b).component_eq ⟨j, hj⟩ ⟨_, h0s⟩).mpr ?_
    rw [ha]
    change (c (c.symm ((r : ℂ), (0 : ℂ)))).2 = 0
    rw [c.right_inv h0t]
  let p : B.component j := ⟨c.symm ((r : ℂ), (0 : ℂ)), hcomp⟩
  have hsm : p ∈ B.smoothComponent j := by
    intro hp
    obtain ⟨⟨l, hl⟩, hpl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hl', h0⟩ := lsuE_component_source (N := N) (⟨p.1, hpl⟩ : B.component l) (p := b) h0s
    have hax : (N.crossingChart b).axis ⟨l, hl'⟩ ≠ true := fun h =>
      hl (congrArg (fun q => q.1) ((N.crossingChart b).axis.injective (h.trans ha.symm)))
    have h1 : (c (c.symm ((r : ℂ), (0 : ℂ)))).1 = 0 := by
      cases h2 : (N.crossingChart b).axis ⟨l, hl'⟩
      · rw [h2] at h0; exact h0
      · exact absurd h2 hax
    rw [c.right_inv h0t] at h1
    simp [hr.ne'] at h1
  let w : ℝ → ℂ × ℂ := fun θ => (⟨diskLogRadius r, 0⟩, ⟨diskLogRadius r, θ⟩)
  have hw : Continuous w := by
    have h1 : Continuous fun θ : ℝ => ((diskLogRadius r : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by fun_prop
    have h2 : Continuous fun θ : ℝ => (⟨diskLogRadius r, θ⟩ : ℂ) := h1.congr fun θ => by simp [Complex.ext_iff]
    exact continuous_const.prodMk h2
  have hproj : ∀ θ, C.inclusion (proj (H.liftPoint (w θ))) =
      c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ) := by
    intro θ
    rw [H.projection_eq (w θ) (hT _ hrf) (hT _ hrs), ← hP0]
  have hkey : ∀ θ, p ∈ (N.tube j).base (N.crossingProductBase b ⟨j, hj⟩) ∧ c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ) =
      (N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩) (p, ksLogPolarPoint (diskLogRadius r) θ) := by
    intro θ
    have hqt : ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ) ∈ c.target := htar _ (by simp [hP, abs_of_pos hr]) (by simp [hP, abs_of_pos hr])
    have hqs := c.map_target hqt
    have hrad := (N.crossing_radius b ⟨j, hj⟩ 1 one_pos le_rfl _ hqs).mpr (by
      rw [ha]
      change ‖(c (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ))).2‖ < 1
      rw [c.right_inv hqt, hP]; exact hr1)
    obtain ⟨b', t', hat, -⟩ := lsuE_mem_radiusRegion (N.tube j) hrad
    have hreg := (lsuE_at_region (N.tube j) hat).1
    have hm := N.crossing_product_mem b ⟨j, hj⟩ ⟨_, hqs⟩ hreg
    have h := N.crossing_product b ⟨j, hj⟩ ⟨_, hqs⟩ hreg
    dsimp only at h
    rw [ha] at h
    have h1 : (((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ))).2 =
        (c (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ))).2 := h.1
    have h2 : (((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ))).1.1 =
        c.symm ((c (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ))).1, 0) := h.2
    rw [c.right_inv hqt] at h1 h2
    have h3 : ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ)) =
        (p, ksLogPolarPoint (diskLogRadius r) θ) := Prod.ext (Subtype.ext h2) h1
    have h4 := ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).map_target hm
    have h5 := ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).right_inv hm
    change ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ)) ∈ _ at h4
    change (N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)
      (((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ))) = c.symm ((r : ℂ), ksLogPolarPoint (diskLogRadius r) θ) at h5
    rw [h3] at h4 h5
    rw [(N.tube j).source_eq] at h4
    exact ⟨h4.1, h5.symm⟩
  refine lsuH_circle (N := N) ⟨p, hsm⟩ (N.crossingProductBase b ⟨j, hj⟩) (hkey 0).1 hr hr1
    (fun θ => H.liftPoint (w θ)) (H.continuous_lift.comp_continuous hw fun θ => ⟨hT _ hrf, hT _ hrs⟩)
    (fun θ => (hproj θ).trans (hkey θ).2) fun θ => ?_
  rw [← (H.shifts (w θ) (hT _ hrf) (hT _ hrs)).2]
  congr 1
  simp only [w]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp

/-- The crossing meridian around the component with axis value `false`. -/
theorem lsuH_circle_crossing_false [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z']
    {ρ' : G →* (Z' ≃ᵢ Z')} {b : B.crossings}
    (H : PrototypeCrossingModel («π» := proj) (ρ := ρ') N b) (j : Fin B.numComponents)
    (hj : b.1 ∈ B.component j)
    (ha : letI := N.ambientCharts; (N.crossingChart b).axis ⟨j, hj⟩ = false) :
    LsuCircle N proj j H.meridian₁ := by
  letI := N.ambientCharts
  letI := N.componentCharts j
  set c := (N.crossingChart b).chart with hc
  obtain ⟨r, hr, hr1, hrf, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < (N.crossingChart b).firstRadius ∧
      r < (N.crossingChart b).secondRadius := by
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min one_pos (lt_min (N.crossingChart b).firstRadius_pos
      (N.crossingChart b).secondRadius_pos))
    exact ⟨r, h1, h2.trans_le (min_le_left _ _), h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hT : ∀ R₀ : ℝ, r < R₀ → diskLogRadius R₀ < diskLogRadius r := fun R₀ h => by
    unfold diskLogRadius
    exact Real.log_lt_log (one_div_pos.mpr (hr.trans h)) (one_div_lt_one_div_of_lt hr h)
  have hP0 : ksLogPolarPoint (diskLogRadius r) 0 = (r : ℂ) := by
    unfold ksLogPolarPoint diskLogRadius
    rw [one_div, Real.log_inv, Complex.ofReal_neg, neg_neg, Complex.ofReal_zero, zero_mul, add_zero,
      ← Complex.ofReal_exp, Real.exp_log hr]
  have hP : ∀ θ, ‖ksLogPolarPoint (diskLogRadius r) θ‖ = r := by
    intro θ
    unfold ksLogPolarPoint diskLogRadius
    have h : (-((Real.log (1 / r) : ℝ) : ℂ) + (θ : ℂ) * Complex.I).re = Real.log r := by
      rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        one_div, Real.log_inv]
      ring
    rw [Complex.norm_exp, h, Real.exp_log hr]
  have hrn : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have htar : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ r → ‖q.2‖ ≤ r → q ∈ c.target := fun q h1 h2 => by
    rw [hc, (N.crossingChart b).target_eq]
    exact ⟨by simpa using h1.trans_lt hrf, by simpa using h2.trans_lt hrs⟩
  have h0t : ((0 : ℂ), (r : ℂ)) ∈ c.target := htar _ (by simp [abs_of_pos hr, hr.le]) (by simp [abs_of_pos hr, hr.le])
  have h0s : c.symm ((0 : ℂ), (r : ℂ)) ∈ c.source := c.map_target h0t
  have hcomp : c.symm ((0 : ℂ), (r : ℂ)) ∈ B.component j := by
    refine ((N.crossingChart b).component_eq ⟨j, hj⟩ ⟨_, h0s⟩).mpr ?_
    rw [ha]
    change (c (c.symm ((0 : ℂ), (r : ℂ)))).1 = 0
    rw [c.right_inv h0t]
  let p : B.component j := ⟨c.symm ((0 : ℂ), (r : ℂ)), hcomp⟩
  have hsm : p ∈ B.smoothComponent j := by
    intro hp
    obtain ⟨⟨l, hl⟩, hpl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hl', h0⟩ := lsuE_component_source (N := N) (⟨p.1, hpl⟩ : B.component l) (p := b) h0s
    have hax : (N.crossingChart b).axis ⟨l, hl'⟩ ≠ false := fun h =>
      hl (congrArg (fun q => q.1) ((N.crossingChart b).axis.injective (h.trans ha.symm)))
    have h1 : (c (c.symm ((0 : ℂ), (r : ℂ)))).2 = 0 := by
      cases h2 : (N.crossingChart b).axis ⟨l, hl'⟩
      · exact absurd h2 hax
      · rw [h2] at h0; exact h0
    rw [c.right_inv h0t] at h1
    simp [hr.ne'] at h1
  let w : ℝ → ℂ × ℂ := fun θ => (⟨diskLogRadius r, θ⟩, ⟨diskLogRadius r, 0⟩)
  have hw : Continuous w := by
    have h1 : Continuous fun θ : ℝ => ((diskLogRadius r : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by fun_prop
    have h2 : Continuous fun θ : ℝ => (⟨diskLogRadius r, θ⟩ : ℂ) := h1.congr fun θ => by simp [Complex.ext_iff]
    exact h2.prodMk continuous_const
  have hproj : ∀ θ, C.inclusion (proj (H.liftPoint (w θ))) =
      c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)) := by
    intro θ
    rw [H.projection_eq (w θ) (hT _ hrf) (hT _ hrs), ← hP0]
  have hkey : ∀ θ, p ∈ (N.tube j).base (N.crossingProductBase b ⟨j, hj⟩) ∧ c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)) =
      (N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩) (p, ksLogPolarPoint (diskLogRadius r) θ) := by
    intro θ
    have hqt : (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)) ∈ c.target := htar _ (by simp [hP, abs_of_pos hr]) (by simp [hP, abs_of_pos hr])
    have hqs := c.map_target hqt
    have hrad := (N.crossing_radius b ⟨j, hj⟩ 1 one_pos le_rfl _ hqs).mpr (by
      rw [ha]
      change ‖(c (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)))).1‖ < 1
      rw [c.right_inv hqt, hP]; exact hr1)
    obtain ⟨b', t', hat, -⟩ := lsuE_mem_radiusRegion (N.tube j) hrad
    have hreg := (lsuE_at_region (N.tube j) hat).1
    have hm := N.crossing_product_mem b ⟨j, hj⟩ ⟨_, hqs⟩ hreg
    have h := N.crossing_product b ⟨j, hj⟩ ⟨_, hqs⟩ hreg
    dsimp only at h
    rw [ha] at h
    have h1 : (((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)))).2 =
        (c (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)))).1 := h.1
    have h2 : (((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)))).1.1 =
        c.symm (0, (c (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)))).2) := h.2
    rw [c.right_inv hqt] at h1 h2
    have h3 : ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ))) =
        (p, ksLogPolarPoint (diskLogRadius r) θ) := Prod.ext (Subtype.ext h2) h1
    have h4 := ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).map_target hm
    have h5 := ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).right_inv hm
    change ((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ))) ∈ _ at h4
    change (N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)
      (((N.tube j).productChart (N.crossingProductBase b ⟨j, hj⟩)).symm (c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)))) = c.symm (ksLogPolarPoint (diskLogRadius r) θ, (r : ℂ)) at h5
    rw [h3] at h4 h5
    rw [(N.tube j).source_eq] at h4
    exact ⟨h4.1, h5.symm⟩
  refine lsuH_circle (N := N) ⟨p, hsm⟩ (N.crossingProductBase b ⟨j, hj⟩) (hkey 0).1 hr hr1
    (fun θ => H.liftPoint (w θ)) (H.continuous_lift.comp_continuous hw fun θ => ⟨hT _ hrf, hT _ hrs⟩)
    (fun θ => (hproj θ).trans (hkey θ).2) fun θ => ?_
  rw [← (H.shifts (w θ) (hT _ hrf) (hT _ hrs)).1]
  congr 1
  simp only [w]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp

end PartH

omit [TopologicalSpace X] in
/-- The upper local shell estimate for the surface-existence section, uniformly
on all pieces of a fixed finite adapted covering of the shells. -/
theorem harmonicSection_local_shell_upper
    (_hSurface : Module.finrank ℂ E = 2) (_hBoundary : C.boundary.Nonempty)
    (K : C.PoincareKahler P)
    {Y : Type*} [EMetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) 1 Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E) y)]
    [IsContinuousRiemannianBundle E (fun y : Y => TangentSpace 𝓘(ℝ, E) y)]
    [IsRiemannianManifold 𝓘(ℝ, E) Y] [SimplyConnectedSpace Y] [MulAction G Y]
    {projY : Y → M} (hproj : IsQuotientCoveringMap projY G)
    (_hsmooth : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 projY)
    (_hmetric : ∀ (y : Y) (a b : TangentSpace 𝓘(ℝ, E) y),
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) projY y
      inner ℝ a b = K.openData.pair.metric.inner (projY y) (d a) (d b))
    {F : Set Y} (hF : IsFundamentalDomain G F (riemannianVolume 𝓘(ℝ, E) Y))
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {ρ : G →* (Z ≃ᵢ Z)} {Λ : Finset G} {hgen : Subgroup.closure (Λ : Set G) = ⊤}
    (_hproper : IsProperNPCRepresentation ρ Λ hgen)
    (hss : ∀ g : G, Metric.IsSemisimple (ρ g))
    (k : FlatBundleSection ρ Y) (hk : PrototypeLocallyLipschitz E projY (k : Y → Z))
    (u : FlatBundleSection ρ Y) (hu : IsHarmonicSection 𝓘(ℝ, E) u)
    (_hR : 0 < R) (hRmax : R ≤ normalTubeCutoffRadius)
    {n : ℕ} (Q : Fin n → SmoothShellPatch P projY G R)
    (_finiteCrossings : Set.Finite B.crossings)
    (outer : B.crossings → ℝ) (_houter : ∀ b, R ≤ outer b)
    (A : ∀ b, CrossingAxisParametrizations N b (outer b))
    (_cover : ∀ r₁ r₂ (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ R),
      (projY ⁻¹' N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax)) =ᵐ[riemannianVolume 𝓘(ℝ, E) Y]
        projY ⁻¹' ((⋃ i, (Q i).annulus r₁ r₂) ∪
          ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂))) :
    let I := 𝓘(ℝ, E)
    let hper : PrototypePeripheralSemisimple N projY ρ := by
      intro j a p hp r hr hr' θ l g hl he hg
      exact hss g
    let V := buildPrototypeSection N k hproj hk hper
    let v := prototypeSection N k V
    let Eu := sectionEnergy I projY (ρ := ρ) (fun g y => u.map_smul' g y)
      hu.hasLocallyFiniteKSEnergy hF
    ∀ (hv : HasLocallyFiniteKSEnergy I Set.univ (v : Y → Z)),
      let Ev := sectionEnergy I projY (ρ := ρ) (prototypeSection_equivariant V) hv hF
      (∃ L : NNReal, ∀ s : ℝ, 0 < s → s ≤ normalTubeCutoffRadius →
        Eu (N.truncatedManifold s) ≤ Ev (N.truncatedManifold s) + (L : ℝ≥0∞)) →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
        (∀ i, let W := (Q i).annulus r₁ r₂
          Eu W < ⊤ ∧ (Eu W).toReal ≤ (Q i).model K (ρ (Q i).meridian) r₁ r₂ + C₀) ∧
        (∀ b, let D := crossingShell (outer b) r₁ r₂
          let W := crossingBaseRegion N b D
          let m := (A b).modelMeasure K (ρ (V.crossing b).meridian₁) (ρ (V.crossing b).meridian₂) D
          Eu W < ⊤ ∧ (Eu W).toReal ≤ m.toReal + C₀) := by
  classical
  intro I hper V v Eu hv Ev hL
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have hcont : Continuous projY := hproj.toIsQuotientMap.continuous
  have hsurj : Function.Surjective projY := hproj.toIsQuotientMap.surjective
  haveI : LindelofSpace M := by
    have h := (isLindelof_univ (X := Y)).image hcont
    rw [Set.image_univ, hsurj.range_eq] at h
    exact isLindelof_univ_iff.mp h
  set ν := uvShell_energyMeasure projY F hu.hasLocallyFiniteKSEnergy with hν
  have hEu : ∀ W, MeasurableSet W → Eu W = ν W := fun W hW =>
    (uvShell_energyMeasure_apply hcont.measurable hu.hasLocallyFiniteKSEnergy hW).symm
  have hRc : R ≤ 1 := hRmax.trans (by unfold normalTubeCutoffRadius; norm_num)
  have hrad : letI := N.ambientCharts
      ∀ p : B.crossings, R ≤ (N.crossingChart p).firstRadius ∧ R ≤ (N.crossingChart p).secondRadius :=
    fun p => ⟨(_houter p).trans (A p).radius_first, (_houter p).trans (A p).radius_second⟩
  -- null sets coming from the covering
  have hnull : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ R) (W : Set M),
      W ⊆ (⋃ i, (Q i).annulus r₁ r₂) ∪ ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂) →
      riemannianVolume 𝓘(ℝ, E) Y (projY ⁻¹' (W \ N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax))) = 0 := by
    intro r₁ r₂ h₁ h₁₂ h₂ W hW
    refine measure_mono_null ?_ (ae_eq_set.mp (_cover r₁ r₂ h₁ h₁₂ h₂)).2
    exact fun y hy => ⟨hW hy.1, hy.2⟩
  have hνnull : ∀ W : Set M, MeasurableSet W → riemannianVolume 𝓘(ℝ, E) Y (projY ⁻¹' W) = 0 → ν W = 0 := by
    intro W hW h
    rw [hν, uvShell_energyMeasure_apply hcont.measurable hu.hasLocallyFiniteKSEnergy hW]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left h)
  have hAm : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
      MeasurableSet (N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂) := fun r₁ r₂ h₁ h₁₂ h₂ =>
    (normalTubeAnnulus_isOpen N h₁ h₁₂ h₂).measurableSet
  -- the smooth pieces as tube pieces
  let Es : ∀ i, Set (B.component (Q i).component) := fun i => (Q i).chart.symm '' (Q i).base
  have hEo : ∀ i, IsOpen (Es i) := fun i =>
    (Q i).chart.symm.isOpen_image_of_subset_source (Q i).base_open (subset_closure.trans (Q i).base_target)
  have hEsm : ∀ i, Es i ⊆ (B.smoothComponent (Q i).component : Set (B.component (Q i).component)) := by
    rintro i _ ⟨z, hz, rfl⟩
    exact (Q i).base_smooth z (subset_closure hz)
  have hQa : ∀ i (r₁ r₂ : ℝ), r₂ ≤ 1 → (Q i).annulus r₁ r₂ = lsuTube N (Q i).component (Es i) r₁ r₂ := by
    intro i r₁ r₂ h₂
    letI := N.ambientCharts
    letI := N.componentCharts (Q i).component
    rw [← lsuE_image_eq_tube (N := N) (Q i).center (by
      rintro _ ⟨z, hz, rfl⟩; exact (Q i).base_tube z (subset_closure hz)) h₂]
    unfold SmoothShellPatch.annulus
    congr 1
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      exact ⟨((Q i).chart.symm z, w), ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
    · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      exact ⟨(z, w), ⟨hz, hw⟩, rfl⟩
  have hEcore : ∀ i, Es i ⊆ lsuCore N (Q i).component R := by
    intro i
    refine lsuE_subset_core (hEo i) (hEsm i) _hR hRc hrad fun r₁ h₁ h₁₂ O hO hO1 hO2 => ?_
    by_contra hne
    have hne' := Set.nonempty_iff_ne_empty.mpr hne
    have h0 : riemannianVolume 𝓘(ℝ, E) Y (projY ⁻¹' O) = 0 := by
      refine measure_mono_null (fun y hy => ?_) (hnull r₁ R h₁ h₁₂ le_rfl
        (lsuTube N (Q i).component (Es i) r₁ R) ?_)
      · exact ⟨hO1 hy, fun h => h.2 (hO2 hy)⟩
      · rw [← hQa i r₁ R hRc]
        exact (Set.subset_iUnion (fun i => (Q i).annulus r₁ R) i).trans Set.subset_union_left
    exact ((hO.preimage hcont).measure_pos _ (hne'.preimage hsurj)).ne' h0
  -- the smaller radius used for the crossings
  obtain ⟨R', hR'0, hR'R, hR'V⟩ : ∃ R' : ℝ, 0 < R' ∧ R' ≤ R ∧ R' ≤ V.innerRadius :=
    ⟨min R V.innerRadius, lt_min _hR V.inner_pos, min_le_left _ _, min_le_right _ _⟩
  have hstrict : letI := N.ambientCharts
      ∀ p : B.crossings, R' < (N.crossingChart p).firstRadius ∧ R' < (N.crossingChart p).secondRadius := by
    letI := N.ambientCharts
    intro p
    have h1 := V.model_small_crossing p
    have h2 := V.inner_small
    have h3 := (N.crossingChart p).firstRadius_pos
    have h4 := (N.crossingChart p).secondRadius_pos
    constructor <;> linarith [h1.1, h1.2]
  let A' : ∀ p, CrossingAxisParametrizations N p R' := fun p =>
    lsuRestrictAxis (A p) hR'0 (hR'R.trans (_houter p))
  have hcoremono : ∀ j, lsuCore N j R ⊆ lsuCore N j R' := fun j x hx p hp => hR'R.trans (hx p hp)
  -- curvature
  have hC := fun j => lsu_curvature_total P j
  choose μ φ c1 c2 c3 c4 using hC
  have hφs : ∀ j (x : B.component j) (p : B.crossings), x.1 ∈ lsuE_source N p → φ j x = 0 :=
    fun j x p hp => lsuH_curv_zero (c4 j) x hp
  have hφ0 : ∀ j x, x ∉ lsuCore N j R' → φ j x = 0 := by
    intro j x hx
    simp only [lsuCore, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨p, hp, -⟩ := hx
    exact hφs j x p hp
  -- the expansion of the total energy
  let σ : Fin B.numComponents → ℝ := fun j =>
    letI := N.ambientCharts
    letI := N.componentCharts j
    ((uvShell_divisorRestriction N P j).selfIntersection : ℝ)
  have hexp : ∀ meridian : Fin B.numComponents → G, (∀ j, LsuCircle N projY j (meridian j)) →
      ∃ C₁ : ℝ, ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ normalTubeCutoffRadius),
        ν (N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂) < ⊤ ∧ (ν (N.tubeAnnulus r₁ r₂ h₁ h₁₂ h₂)).toReal ≤
          (∑ j, circleEnergy (ρ (meridian j)) * poincareComponentArea K j) *
            (diskLogRadius r₁ - diskLogRadius r₂) -
          (Real.pi / 2 * ∑ j, circleEnergy (ρ (meridian j)) * σ j) *
            Real.log (diskLogRadius r₁ / diskLogRadius r₂) + C₁ := by
    intro meridian hm
    obtain ⟨C₁, -, h⟩ := harmonicSection_shell_expansion _hSurface N _hBoundary K hproj _hsmooth _hmetric hF
      _hproper hss k hk (uvShell_divisorRestriction N P) meridian hm u hu hv hL
    refine ⟨C₁, fun r₁ r₂ h₁ h₁₂ h₂ => ?_⟩
    have h' := h r₁ r₂ h₁ h₁₂ h₂
    rw [← hEu _ (hAm r₁ r₂ h₁ h₁₂ h₂)]
    exact ⟨h'.1, sub_le_iff_le_add'.mp (abs_le.mp h'.2).2⟩
  -- finiteness on pieces of the covering
  obtain ⟨m₀, hm₀⟩ := uvShell_meridians N hproj
  obtain ⟨C₂, hC₂⟩ := hexp m₀ hm₀
  have hWnull : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ R) (W : Set M), MeasurableSet W →
      W ⊆ (⋃ i, (Q i).annulus r₁ r₂) ∪ ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂) →
      ν (W \ N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax)) = 0 := fun r₁ r₂ h₁ h₁₂ h₂ W hWm hW =>
    hνnull _ (hWm.diff (hAm _ _ _ _ _)) (hnull r₁ r₂ h₁ h₁₂ h₂ W hW)
  have hWfin : ∀ (r₁ r₂ : ℝ) (_ : 0 < r₁) (_ : r₁ < r₂) (_ : r₂ ≤ R) (W : Set M), MeasurableSet W →
      W ⊆ (⋃ i, (Q i).annulus r₁ r₂) ∪ ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂) →
      ν W < ⊤ := by
    intro r₁ r₂ h₁ h₁₂ h₂ W hWm hW
    calc ν W ≤ ν (W ∩ N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax)) +
          ν (W \ N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax)) := measure_le_inter_add_diff ν W _
      _ ≤ ν (N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax)) + 0 :=
        add_le_add (measure_mono Set.inter_subset_right) (hWnull r₁ r₂ h₁ h₁₂ h₂ W hWm hW).le
      _ < ⊤ := by rw [add_zero]; exact (hC₂ r₁ r₂ h₁ h₁₂ _).1
  have hQsub : ∀ i r₁ r₂, (Q i).annulus r₁ r₂ ⊆ (⋃ i, (Q i).annulus r₁ r₂) ∪
      ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂) := fun i r₁ r₂ =>
    (Set.subset_iUnion (fun i => (Q i).annulus r₁ r₂) i).trans Set.subset_union_left
  have hBsub : ∀ p r₁ r₂, crossingBaseRegion N p (crossingShell (outer p) r₁ r₂) ⊆
      (⋃ i, (Q i).annulus r₁ r₂) ∪ ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂) :=
    fun p r₁ r₂ => (Set.subset_iUnion (fun b => crossingBaseRegion N b (crossingShell (outer b) r₁ r₂)) p).trans
      Set.subset_union_right
  have hShsub : ∀ p r₁ r₂, crossingBaseRegion N p (crossingShell R' r₁ r₂) ⊆
      (⋃ i, (Q i).annulus r₁ r₂) ∪ ⋃ b, crossingBaseRegion N b (crossingShell (outer b) r₁ r₂) :=
    fun p r₁ r₂ => (lsuE_region_mono (lsuE_shell_mono (hR'R.trans (_houter p)))).trans (hBsub p r₁ r₂)
  -- lower bound on the small crossing shells
  have hcr : ∀ p, ∃ L : ℝ, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R' →
      (circleEnergy (ρ (V.crossing p).meridian₂) *
          (lsuAreaMeasure K (A' p).j.1 (lsuAxis₁ N p (A' p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal +
        circleEnergy (ρ (V.crossing p).meridian₁) *
          (lsuAreaMeasure K (A' p).i.1 (lsuAxis₂ N p (A' p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal) *
        (diskLogRadius r₁ - diskLogRadius r₂) - L ≤
      (ν (crossingBaseRegion N p (crossingShell R' r₁ r₂))).toReal := by
    intro p
    obtain ⟨L₁, hL₁, h1⟩ := lsuF_crossing_lower K (A' p) k V hR'V hproj _hsmooth _hmetric hF u
      hu.hasLocallyFiniteKSEnergy
    obtain ⟨L₂, hL₂, h2⟩ := lsu_crossing_model_lower K (A' p) hR'0 le_rfl (hstrict p)
      (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂)
    refine ⟨L₁ + L₂, fun r₁ r₂ h₁ h₁₂ h₂ => ?_⟩
    have e1 := h1 r₁ r₂ h₁ h₁₂ h₂
    have e2 := (h2 r₁ r₂ h₁ h₁₂ h₂).2
    have hf := hWfin r₁ r₂ h₁ h₁₂ (h₂.trans hR'R) _ (lsuE_crossingRegion_measurable p R' r₁ r₂) (hShsub p r₁ r₂)
    have e3 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf, ENNReal.ofReal_lt_top⟩).ne e1
    rw [ENNReal.toReal_add hf.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hL₁] at e3
    have hempty : {z : ℂ | R' ≤ ‖z‖ ∧ ‖z‖ < R'} = ∅ := by
      ext z; simp
    have e4 : ∀ j, lsuAxis₁ N p j (∅ : Set ℂ) = ∅ := fun j => by ext x; simp [lsuAxis₁]
    have e5 : ∀ j, lsuAxis₂ N p j (∅ : Set ℂ) = ∅ := fun j => by ext x; simp [lsuAxis₂]
    rw [hempty, e4, e5, measure_empty, measure_empty, ENNReal.toReal_zero, zero_add, zero_add] at e2
    linarith
  -- circles of the smooth patches
  let 𝒬 : Fin B.numComponents → Set G := fun j =>
    {g | ∃ i, (Q i).component = j ∧ (Q i).base.Nonempty ∧ (Q i).meridian = g}
  have h𝒬f : ∀ j, (𝒬 j).Finite := fun j => (Set.finite_range fun i => (Q i).meridian).subset (by
    rintro g ⟨i, -, -, rfl⟩; exact ⟨i, rfl⟩)
  have h𝒬 : ∀ j, ∀ g ∈ 𝒬 j, LsuCircle N projY j g := by
    rintro _ g ⟨i, rfl, hne, rfl⟩
    exact lsuH_circle_patch (Q i) _hR hRc hne
  obtain ⟨c, r₀, C₀, hc0, hc𝒬, hcγ, hr₀, hr₀R, hC₀, hmain⟩ := lsuG_subtract _finiteCrossings K hproj _hsmooth
    _hmetric hF u hu hR'0 (hR'R.trans hRmax) μ φ (fun j => ⟨c1 j, c3 j⟩) hφ0
    σ c2 hexp A'
    (fun p => (V.crossing p).meridian₂) (fun p => (V.crossing p).meridian₁)
    (fun p => lsuH_circle_crossing_true (V.crossing p) (A' p).j.1 (A' p).j.2 (A' p).axis_j)
    (fun p => lsuH_circle_crossing_false (V.crossing p) (A' p).i.1 (A' p).i.2 (A' p).axis_i) hcr 𝒬 h𝒬f h𝒬
  -- the compact core
  have hTm : MeasurableSet (N.truncatedManifold r₀) := (uvShell_openTube N r₀).measurableSet.compl
  have hTf : ν (N.truncatedManifold r₀) < ⊤ := by
    rw [← hEu _ hTm]
    exact uvShell_sectionEnergy_compact N K hproj _hsmooth _hmetric hF hu.hasLocallyFiniteKSEnergy
      (fun g y => u.map_smul' g y) (uvShell_coreCompact N r₀ hr₀)
  set M₀ := (ν (N.truncatedManifold r₀)).toReal with hM₀
  have hM₀0 : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hr₀1 : r₀ ≤ 1 := (hr₀R.trans hR'R).trans hRc
  have hshnull : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ R) (p : B.crossings),
      ν (crossingBaseRegion N p (crossingShell R' r₁ r₂) \ N.tubeAnnulus r₁ r₂ h₁ h₁₂ (h₂.trans hRmax)) = 0 :=
    fun r₁ r₂ h₁ h₁₂ h₂ p => hWnull r₁ r₂ h₁ h₁₂ h₂ _ (lsuE_crossingRegion_measurable p R' r₁ r₂) (hShsub p r₁ r₂)
  have hI : ∀ i, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      ν ((Q i).annulus r₁ r₂) < ⊤ ∧ (ν ((Q i).annulus r₁ r₂)).toReal ≤
        (Q i).model K (ρ (Q i).meridian) r₁ r₂ + C' := by
    intro i
    rcases (Q i).base.eq_empty_or_nonempty with hb | hb
    · refine ⟨0, le_rfl, fun r₁ r₂ h₁ h₁₂ h₂ => ?_⟩
      have hW : (Q i).annulus r₁ r₂ = ∅ := by
        rw [hQa i r₁ r₂ (h₂.trans hRc)]
        have h0 : Es i = ∅ := by simp only [Es, hb, Set.image_empty]
        rw [h0]; ext x; simp [lsuTube]
      rw [hW, lsuH_model (Q i) _hR K, hb]
      simp
    letI : MeasurableSpace (B.component (Q i).component) := borel _
    haveI : BorelSpace (B.component (Q i).component) := ⟨rfl⟩
    obtain ⟨hac, hap, haU⟩ := lsu_area_chart K (Q i).component (Q i).chart (Q i).holomorphic (Q i).holomorphic_inv
    have hbsub : (Q i).base ⊆ (Q i).chart.target ∩ (Q i).chart.symm ⁻¹'
        (B.smoothComponent (Q i).component : Set (B.component (Q i).component)) := fun z hz =>
      ⟨(Q i).base_target (subset_closure hz), (Q i).base_smooth z (subset_closure hz)⟩
    have hbm := (Q i).base_open.measurableSet
    have hArea := haU (Q i).base hbm hbsub
    have hEm : MeasurableSet (Es i) := (hEo i).measurableSet
    have hcoreE' : Es i ⊆ lsuCore N (Q i).component R' := (hEcore i).trans (hcoremono _)
    have hfE : lsuAreaMeasure K (Q i).component (Es i) < ⊤ := (measure_mono hcoreE').trans_lt
      (lsu_area_compact K _ (lsuE_core_isCompact N _ R') (lsuE_core_smooth hR'0))
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (lsuAreaMeasure K (Q i).component (Es i)).toReal := ⟨_, rfl⟩
    obtain ⟨kk, hkk⟩ : ∃ kk : ℝ, kk = ∫ x in Es i, φ (Q i).component x ∂(μ (Q i).component) := ⟨_, rfl⟩
    have hIa : ∫ z in (Q i).base, lsuBaseArea K (Q i).component (Q i).chart z = a := by
      rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem hbm).mono fun z hz => (hap z (hbsub hz)).le)
        ((hac.mono hbsub).aestronglyMeasurable hbm), ← hArea, ha]
    have hIk : ∫ z in (Q i).base, lsuBaseKappa P (Q i).component (Q i).frame (Q i).chart z = kk := by
      rw [hkk]
      refine (c3 (Q i).component (Q i).chart (Q i).holomorphic (Q i).holomorphic_inv (Q i).frame (Q i).base hbm
        (fun z hz => (hbsub hz).1) fun z hz => ?_).symm
      letI := N.ambientCharts
      letI := N.componentCharts (Q i).component
      have h := (Q i).frame_covers z (subset_closure hz) 0 (by simpa using _hR.le)
      rwa [(N.tube (Q i).component).zero_section _ _ ((Q i).base_tube z (subset_closure hz))] at h
    have hapos : 0 < a := by
      rw [ha]
      refine ENNReal.toReal_pos (fun h0 => ?_) hfE.ne
      rw [hArea, lintegral_eq_zero_iff' ((hac.mono hbsub).aemeasurable hbm).ennreal_ofReal] at h0
      have h1 : volume (Q i).base = 0 := by
        have h2 : ∀ᵐ z ∂(volume.restrict (Q i).base), False := by
          filter_upwards [h0, ae_restrict_mem hbm] with z hz hzb
          have h3 := hap z (hbsub hzb)
          have h4 : ENNReal.ofReal (lsuBaseArea K (Q i).component (Q i).chart z) = 0 := hz
          rw [ENNReal.ofReal_eq_zero] at h4
          linarith
        have h5 := ae_iff.mp h2
        simpa using h5
      exact ((Q i).base_open.measure_pos _ hb).ne' h1
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = circleEnergy (ρ (Q i).meridian) := ⟨_, rfl⟩
    have hg0 : 0 ≤ g := by rw [hg]; unfold circleEnergy; positivity
    have hcg : c (Q i).component ≤ g := hg ▸ hc𝒬 _ _ ⟨i, rfl, hb, rfl⟩
    obtain ⟨C₃, hC₃, h3⟩ := lsuH_log (a := g * a) (k := g / 2 * kk) (by positivity) (fun h => by
      rcases mul_eq_zero.mp h with h | h
      · rw [h]; simp
      · exact absurd h hapos.ne')
    obtain ⟨C₄, hC₄, h4⟩ := lsuH_log (a := (g - c (Q i).component) * a) (k := (g - c (Q i).component) / 2 * kk)
      (mul_nonneg (sub_nonneg.mpr hcg) hapos.le) (fun h => by
        rcases mul_eq_zero.mp h with h | h
        · rw [h]; simp
        · exact absurd h hapos.ne')
    have small : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ r₀ →
        (ν (lsuTube N (Q i).component (Es i) r₁ r₂)).toReal ≤ g * a * (diskLogRadius r₁ - diskLogRadius r₂) -
          g / 2 * kk * Real.log (diskLogRadius r₁ / diskLogRadius r₂) + C₄ + C₀ := by
      intro r₁ r₂ h₁ h₁₂ h₂
      have h2R' : r₂ ≤ R' := h₂.trans hr₀R
      have h2R : r₂ ≤ R := h2R'.trans hR'R
      have hW := hQsub i r₁ r₂
      rw [hQa i r₁ r₂ (h2R.trans hRc)] at hW
      have hWm : MeasurableSet (lsuTube N (Q i).component (Es i) r₁ r₂) := lsuE_tube_measurable hEm (h2R.trans hRc)
      have h := (hmain r₁ r₂ h₁ h₁₂ h₂ (h2R.trans hRmax) (hshnull r₁ r₂ h₁ h₁₂ h2R)
        (Function.update (fun l => (∅ : Set (B.component l))) (Q i).component (Es i)) none _
        (fun l => by
          rcases eq_or_ne l (Q i).component with rfl | hl
          · rw [Function.update_self]; exact hEm
          · rw [Function.update_of_ne hl]; exact @MeasurableSet.empty _ (borel _))
        (fun l => by
          rcases eq_or_ne l (Q i).component with rfl | hl
          · rw [Function.update_self]; exact hcoreE'
          · rw [Function.update_of_ne hl]; exact Set.empty_subset _)
        hWm (hWnull r₁ r₂ h₁ h₁₂ h2R _ hWm hW)
        (fun l => by
          rcases eq_or_ne l (Q i).component with rfl | hl
          · rw [Function.update_self]
            exact lsuE_tube_disjoint_same Set.disjoint_sdiff_right (h2R.trans hRc)
          · exact lsuE_tube_disjoint_ne hl.symm hcoreE' (hR'R.trans hRc) h2R')
        (fun p _ => (lsuE_tube_disjoint_bidisk (r := r₁) (fun x hx => hcoreE' hx p) (h2R.trans hRc)).mono_right
          (lsuE_region_mono Set.diff_subset))).2
      rw [Finset.sum_eq_single (Q i).component (fun l _ hl => by rw [Function.update_of_ne hl]; simp)
        (fun h => (h (Finset.mem_univ _)).elim), Function.update_self, Option.elim_none, add_zero, ← ha] at h
      change _ ≤ c (Q i).component * a * _ - c (Q i).component / 2 * (∫ x in Es i, φ (Q i).component x ∂(μ (Q i).component)) *
        _ + C₀ at h
      rw [← hkk] at h
      have e := h4 (diskLogRadius r₁) (diskLogRadius r₂) (lsuH_diskLog_ge (h₁.trans h₁₂) h2R hRmax)
        (lsuH_diskLog_mono h₁ h₁₂.le)
      have e' : (g - c (Q i).component) * a * (diskLogRadius r₁ - diskLogRadius r₂) -
          (g - c (Q i).component) / 2 * kk * Real.log (diskLogRadius r₁ / diskLogRadius r₂) =
          (g * a * (diskLogRadius r₁ - diskLogRadius r₂) -
            g / 2 * kk * Real.log (diskLogRadius r₁ / diskLogRadius r₂)) -
          (c (Q i).component * a * (diskLogRadius r₁ - diskLogRadius r₂) -
            c (Q i).component / 2 * kk * Real.log (diskLogRadius r₁ / diskLogRadius r₂)) := by ring
      linarith
    refine ⟨C₀ + C₃ + C₄ + M₀, by positivity, fun r₁ r₂ h₁ h₁₂ h₂ => ?_⟩
    have hW := hQsub i r₁ r₂
    rw [lsuH_model (Q i) _hR K, hIa, hIk, ← hg]
    rw [hQa i r₁ r₂ (h₂.trans hRc)] at hW ⊢
    have hWm : MeasurableSet (lsuTube N (Q i).component (Es i) r₁ r₂) := lsuE_tube_measurable hEm (h₂.trans hRc)
    refine ⟨hWfin r₁ r₂ h₁ h₁₂ h₂ _ hWm hW, ?_⟩
    have hT2 := lsuH_diskLog_ge (h₁.trans h₁₂) h₂ hRmax
    by_cases h2 : r₂ ≤ r₀
    · have := small r₁ r₂ h₁ h₁₂ h2
      linarith
    · rw [not_le] at h2
      have hsplit := lsuH_tube_split (N := N) (r₁ := r₁) (r₂ := r₂) hcoreE' hr₀R (hR'R.trans hRc) (h₂.trans hRc)
      by_cases h1 : r₁ < r₀
      · have hW1 := hQsub i r₁ r₀
        rw [hQa i r₁ r₀ hr₀1] at hW1
        have hf1 := hWfin r₁ r₀ h₁ h1 (hr₀R.trans hR'R) _ (lsuE_tube_measurable hEm hr₀1) hW1
        have hle : (ν (lsuTube N (Q i).component (Es i) r₁ r₂)).toReal ≤
            (ν (lsuTube N (Q i).component (Es i) r₁ r₀)).toReal + M₀ := by
          rw [hM₀, ← ENNReal.toReal_add hf1.ne hTf.ne]
          exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf1, hTf⟩).ne
            ((measure_mono hsplit).trans (measure_union_le _ _))
        have hs := small r₁ r₀ h₁ h1 le_rfl
        have hT0 := lsuH_diskLog_mono hr₀ h2.le
        have hT1 := lsuH_diskLog_mono h₁ h1.le
        have e := h3 (diskLogRadius r₀) (diskLogRadius r₂) hT2 hT0
        have hlog : Real.log (diskLogRadius r₁ / diskLogRadius r₂) =
            Real.log (diskLogRadius r₁ / diskLogRadius r₀) + Real.log (diskLogRadius r₀ / diskLogRadius r₂) := by
          have p2 : 0 < diskLogRadius r₂ := by linarith
          have p0 : 0 < diskLogRadius r₀ := by linarith
          have p1 : 0 < diskLogRadius r₁ := by linarith
          rw [Real.log_div p1.ne' p2.ne', Real.log_div p1.ne' p0.ne', Real.log_div p0.ne' p2.ne']
          ring
        rw [hlog]
        have e' : g * a * (diskLogRadius r₁ - diskLogRadius r₂) - g / 2 * kk *
            (Real.log (diskLogRadius r₁ / diskLogRadius r₀) + Real.log (diskLogRadius r₀ / diskLogRadius r₂)) =
            (g * a * (diskLogRadius r₁ - diskLogRadius r₀) - g / 2 * kk * Real.log (diskLogRadius r₁ / diskLogRadius r₀)) +
            (g * a * (diskLogRadius r₀ - diskLogRadius r₂) - g / 2 * kk * Real.log (diskLogRadius r₀ / diskLogRadius r₂)) := by
          ring
        rw [e']
        linarith
      · rw [not_lt] at h1
        have hemp : lsuTube N (Q i).component (Es i) r₁ r₀ = ∅ := by
          ext x
          simp only [lsuTube, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨b, -, z, h5, h6, -⟩
          linarith
        rw [hemp, Set.empty_union] at hsplit
        have hle := ENNReal.toReal_mono hTf.ne (measure_mono (μ := ν) hsplit)
        have e := h3 (diskLogRadius r₁) (diskLogRadius r₂) hT2 (lsuH_diskLog_mono h₁ h₁₂.le)
        linarith
  have hII : ∀ p, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      ν (crossingBaseRegion N p (crossingShell (outer p) r₁ r₂)) < ⊤ ∧
      (ν (crossingBaseRegion N p (crossingShell (outer p) r₁ r₂))).toReal ≤
        ((A p).modelMeasure K (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂)
          (crossingShell (outer p) r₁ r₂)).toReal + C' := by
    intro p
    obtain ⟨L, hL0, hLm⟩ := lsu_crossing_model_lower K (A p) hR'0 (hR'R.trans (_houter p)) (hstrict p)
      (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂)
    have hwing : ∀ z ∈ {z : ℂ | R' ≤ ‖z‖ ∧ ‖z‖ < outer p}, R' / 2 < ‖z‖ ∧ ‖z‖ < outer p := fun z hz =>
      ⟨by linarith [hz.1], hz.2⟩
    have hwf := fun j => lsuH_axis_finite K (A p) j (half_pos hR'0) hwing
    have small : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ r₀ →
        (ν (crossingBaseRegion N p (crossingShell (outer p) r₁ r₂))).toReal ≤
          ((A p).modelMeasure K (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂)
            (crossingShell (outer p) r₁ r₂)).toReal + L + C₀ := by
      intro r₁ r₂ h₁ h₁₂ h₂
      have h2R' : r₂ ≤ R' := h₂.trans hr₀R
      have h2R : r₂ ≤ R := h2R'.trans hR'R
      have hWm := lsuE_crossingRegion_measurable (N := N) p (outer p) r₁ r₂
      let s : ∀ l, Set (B.component l) := fun l =>
        lsuCore N l R' ∩ {x | x.1 ∈ lsuE_source N p ∧ lsuE_size N p x.1 < outer p}
      have ht0 : 0 ≤ diskLogRadius r₁ - diskLogRadius r₂ := sub_nonneg.mpr (lsuH_diskLog_mono h₁ h₁₂.le)
      have h := (hmain r₁ r₂ h₁ h₁₂ h₂ (h2R.trans hRmax) (hshnull r₁ r₂ h₁ h₁₂ h2R) s (some p) _
        (fun l => lsuE_wing_measurable N p l R' (outer p)) (fun l => Set.inter_subset_left)
        hWm (hWnull r₁ r₂ h₁ h₁₂ h2R _ hWm (hBsub p r₁ r₂))
        (fun l => ((lsuE_tube_disjoint_bidisk (s := lsuCore N l R' \ s l) (r := r₁)
          (fun x hx hxp => not_lt.mp fun hlt => hx.2 ⟨hx.1, hxp, hlt⟩) (h2R.trans hRc)).mono_right
            (lsuE_region_mono Set.diff_subset)).symm)
        (fun q hq => lsuE_crossing_disjoint (fun h => hq (congrArg some h.symm)) _ _)).2
      have hsum : ∑ l, (c l * (lsuAreaMeasure K l (s l)).toReal * (diskLogRadius r₁ - diskLogRadius r₂) -
          c l / 2 * (@integral _ _ _ _ (borel _) (@Measure.restrict _ (borel _) (μ l) (s l)) (φ l)) *
            Real.log (diskLogRadius r₁ / diskLogRadius r₂)) ≤
          (c (A p).j.1 * (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal +
            c (A p).i.1 * (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal) *
          (diskLogRadius r₁ - diskLogRadius r₂) := by
        have e1 : ∀ l, c l * (lsuAreaMeasure K l (s l)).toReal * (diskLogRadius r₁ - diskLogRadius r₂) -
            c l / 2 * (@integral _ _ _ _ (borel _) (@Measure.restrict _ (borel _) (μ l) (s l)) (φ l)) *
              Real.log (diskLogRadius r₁ / diskLogRadius r₂) ≤
            (c l * (lsuAreaMeasure K l (lsuAxis₁ N p l {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal +
              c l * (lsuAreaMeasure K l (lsuAxis₂ N p l {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal) *
            (diskLogRadius r₁ - diskLogRadius r₂) := by
          intro l
          letI : MeasurableSpace (B.component l) := borel _
          have e2 : ∫ x in s l, φ l x ∂(μ l) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx => hφs l x p hx.2.1
          have e3 : s l ⊆ lsuAxis₁ N p l {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p} ∪
              lsuAxis₂ N p l {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p} := by
            intro x hx
            rcases lsuE_smooth_cover x (lsuE_core_smooth hR'0 hx.1) hx.2.1 hx.2.2 (hx.1 p hx.2.1) with
              ⟨z, hz, h⟩ | ⟨z, hz, h⟩
            · exact Or.inl ⟨z, ⟨hz.1, hz.2.2⟩, h⟩
            · exact Or.inr ⟨z, ⟨hz.1, hz.2.2⟩, h⟩
          have e4 : (lsuAreaMeasure K l (s l)).toReal ≤
              (lsuAreaMeasure K l (lsuAxis₁ N p l {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal +
              (lsuAreaMeasure K l (lsuAxis₂ N p l {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal := by
            rw [← ENNReal.toReal_add (hwf l).1.ne (hwf l).2.ne]
            exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr (hwf l)).ne
              ((measure_mono e3).trans (measure_union_le _ _))
          rw [e2, mul_zero, zero_mul, sub_zero, ← mul_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 (hc0 l)) ht0
        refine (Finset.sum_le_sum fun l _ => e1 l).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        congr 2
        · refine Finset.sum_eq_single _ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          rw [lsuE_axis₁_empty (A p) (V := {z : ℂ | R' ≤ ‖z‖ ∧ ‖z‖ < outer p}) hj
            fun z hz => ⟨hR'0.trans_le hz.1, hz.2⟩]
          simp
        · refine Finset.sum_eq_single _ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          rw [lsuE_axis₂_empty (A p) (V := {z : ℂ | R' ≤ ‖z‖ ∧ ‖z‖ < outer p}) hj
            fun z hz => ⟨hR'0.trans_le hz.1, hz.2⟩]
          simp
      rw [Option.elim_some] at h
      have hm := (hLm r₁ r₂ h₁ h₁₂ h2R').2
      have h7 := h.trans (add_le_add_left (add_le_add_left hsum _) _)
      obtain ⟨g1, g2⟩ := hcγ p
      change c (A p).j.1 ≤ _ at g1
      change c (A p).i.1 ≤ _ at g2
      set w₁ := (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal
      set w₂ := (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p})).toReal
      have h8 : (c (A p).j.1 * w₁ + c (A p).i.1 * w₂) * (diskLogRadius r₁ - diskLogRadius r₂) +
          (c (A p).j.1 * (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal +
            c (A p).i.1 * (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal) *
          (diskLogRadius r₁ - diskLogRadius r₂) ≤
          (circleEnergy (ρ (V.crossing p).meridian₂) * (w₁ +
            (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal) +
            circleEnergy (ρ (V.crossing p).meridian₁) * (w₂ +
            (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal)) *
          (diskLogRadius r₁ - diskLogRadius r₂) := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ ht0
        have q1 := mul_le_mul_of_nonneg_right g1 (add_nonneg (ENNReal.toReal_nonneg (a := lsuAreaMeasure K (A p).j.1
          (lsuAxis₁ N p (A p).j.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p}))) (ENNReal.toReal_nonneg (a := lsuAreaMeasure K (A p).j.1
          (lsuAxis₁ N p (A p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'}))))
        have q2 := mul_le_mul_of_nonneg_right g2 (add_nonneg (ENNReal.toReal_nonneg (a := lsuAreaMeasure K (A p).i.1
          (lsuAxis₂ N p (A p).i.1 {z | R' ≤ ‖z‖ ∧ ‖z‖ < outer p}))) (ENNReal.toReal_nonneg (a := lsuAreaMeasure K (A p).i.1
          (lsuAxis₂ N p (A p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'}))))
        refine le_trans (le_of_eq ?_) (add_le_add q1 q2)
        ring
      change _ ≤ (c (A p).j.1 * w₁ + c (A p).i.1 * w₂) * (diskLogRadius r₁ - diskLogRadius r₂) +
          (c (A p).j.1 * (lsuAreaMeasure K (A p).j.1 (lsuAxis₁ N p (A p).j.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal +
            c (A p).i.1 * (lsuAreaMeasure K (A p).i.1 (lsuAxis₂ N p (A p).i.1 {z | 0 < ‖z‖ ∧ ‖z‖ < R'})).toReal) *
          (diskLogRadius r₁ - diskLogRadius r₂) + C₀ at h7
      linarith
    refine ⟨C₀ + L + M₀, by positivity, fun r₁ r₂ h₁ h₁₂ h₂ => ?_⟩
    have hWm := lsuE_crossingRegion_measurable (N := N) p (outer p) r₁ r₂
    refine ⟨hWfin r₁ r₂ h₁ h₁₂ h₂ _ hWm (hBsub p r₁ r₂), ?_⟩
    by_cases h2 : r₂ ≤ r₀
    · have := small r₁ r₂ h₁ h₁₂ h2
      linarith
    · rw [not_le] at h2
      have hsplit := lsuH_shell_split (N := N) (p := p) (ρ₀ := outer p) (r₀ := r₀) (r₁ := r₁) (r₂ := r₂)
      by_cases h1 : r₁ < r₀
      · have hf1 := hWfin r₁ r₀ h₁ h1 (hr₀R.trans hR'R) _ (lsuE_crossingRegion_measurable p (outer p) r₁ r₀)
          (hBsub p r₁ r₀)
        have hle : (ν (crossingBaseRegion N p (crossingShell (outer p) r₁ r₂))).toReal ≤
            (ν (crossingBaseRegion N p (crossingShell (outer p) r₁ r₀))).toReal + M₀ := by
          rw [hM₀, ← ENNReal.toReal_add hf1.ne hTf.ne]
          exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf1, hTf⟩).ne
            ((measure_mono hsplit).trans (measure_union_le _ _))
        have hs := small r₁ r₀ h₁ h1 le_rfl
        have hmono := ENNReal.toReal_mono (lsuH_model_finite K (A p) (ρ (V.crossing p).meridian₁)
          (ρ (V.crossing p).meridian₂) h₁ (h₁₂.trans_le (h₂.trans (_houter p))) r₂).ne
          (measure_mono (μ := (A p).modelMeasure K (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂))
            (show crossingShell (outer p) r₁ r₀ ⊆ crossingShell (outer p) r₁ r₂ from fun z hz =>
              ⟨hz.1, fun h => hz.2 ⟨⟨h2.trans h.1.1, h.1.2⟩, h2.trans h.2.1, h.2.2⟩⟩))
        linarith
      · rw [not_lt] at h1
        have hemp : crossingBaseRegion N p (crossingShell (outer p) r₁ r₀) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨-, h5, h6⟩
          exact h6 ⟨⟨h1.trans_lt h5.1.1, h5.1.2⟩, h1.trans_lt h5.2.1, h5.2.2⟩
        rw [hemp, Set.empty_union] at hsplit
        have hle := ENNReal.toReal_mono hTf.ne (measure_mono (μ := ν) hsplit)
        have hm0 : 0 ≤ ((A p).modelMeasure K (ρ (V.crossing p).meridian₁) (ρ (V.crossing p).meridian₂)
          (crossingShell (outer p) r₁ r₂)).toReal := ENNReal.toReal_nonneg
        linarith
  choose CI hCI0 hCI using hI
  choose CII hCII0 hCII using hII
  letI := _finiteCrossings.fintype
  refine ⟨∑ i, CI i + ∑ p, CII p, add_nonneg (Finset.sum_nonneg fun i _ => hCI0 i)
    (Finset.sum_nonneg fun p _ => hCII0 p), fun r₁ r₂ h₁ h₁₂ h₂ => ⟨fun i => ?_, fun p => ?_⟩⟩
  · have hm : MeasurableSet ((Q i).annulus r₁ r₂) := by
      rw [hQa i r₁ r₂ (h₂.trans hRc)]
      exact lsuE_tube_measurable (by
        letI : MeasurableSpace (B.component (Q i).component) := borel _
        haveI : BorelSpace (B.component (Q i).component) := ⟨rfl⟩
        exact (hEo i).measurableSet) (h₂.trans hRc)
    have h := hCI i r₁ r₂ h₁ h₁₂ h₂
    have h1 : CI i ≤ ∑ i, CI i := Finset.single_le_sum (fun i _ => hCI0 i) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ p, CII p := Finset.sum_nonneg fun p _ => hCII0 p
    intro W
    rw [hEu _ hm]
    exact ⟨h.1, by linarith [h.2]⟩
  · have hm := lsuE_crossingRegion_measurable (N := N) p (outer p) r₁ r₂
    have h := hCII p r₁ r₂ h₁ h₁₂ h₂
    have h1 : CII p ≤ ∑ p, CII p := Finset.single_le_sum (fun p _ => hCII0 p) (Finset.mem_univ p)
    have h2 : 0 ≤ ∑ i, CI i := Finset.sum_nonneg fun i _ => hCI0 i
    intro D W m
    rw [hEu _ hm]
    exact ⟨h.1, by linarith [h.2]⟩
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_442f69e0ad_c08cf641"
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
