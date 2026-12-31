import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs
import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Topology.FiberBundle.Principal.Basic
import TauCeti.Topology.MetricSpace.CATZero
import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Chart
import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.Analysis.Harmonic.DistributionalSubharmonic
import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.Nagata
import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.FiberBundle.Associated.Basic
import TauCeti.Topology.FiberBundle.Associated.Pullback
import TauCeti.Topology.FiberBundle.Pullback
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_sobolev_54e3a2bd
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_ks_energy_64371795
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_sobolev_local_6c08f16d
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_7443efc657_d10edff4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_smooth_projective_submanifold_3bca3176
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_harmonic_npc_dba07206
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_disk_section_model_43198584
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_finite_energy_db1df66b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_normal_tubes_afd98934
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_685e20bc70_56933aba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_e81e27b157_20b3c592
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_sh_puncture_7dd56d23
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_conformal_b076a6b3
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_lipschitz_0c7308b8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_disk_growth_c005e032
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_prototype_b8ff21a0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_ks_subharmonic_distance_ff1adfa7
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_proper_npc_939156fa
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_exhaustion_ec71be9f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_a7b464b829_8b145f33
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_disk_dirichlet_fb0b4e7f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_curve_growth_ef28d1a5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_c775244cea_1949ca86
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_projective_subvariety_9c306d4f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_annulus_85516126
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_wp_metric_007a3e64
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_multicurve_4fc7c857
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_curve_existence_95aa8092
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ntheorem_prose_790a85cf85_e1ab85b5
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_stratum_cb8913e4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_c6c96a0b6e_0fefa04b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_mcg_completion_action_d17bc919
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_stratum_kahler_1608427c
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ncorollary_disk_converse_91d958d6
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_algebraic_morphism_7905f9fc
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_609c1e573e_05f1df4f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_9ae0464f73_4c9a3542
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_local_monodromy_89e68250
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_wolpert_semisimple_c9428ea0
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_df33b6c81d_cf27caf4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_ff15d3a2db_114a4281
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_serre_global_generation_40efaaee
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_base_locus_dff2b1d8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_curve_normalization_49e9b8e4
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_1bbe43ac30_69fee7b1
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_eee61ee2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_evaluation_23e4464b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_8ff3f412e2_b14cb0b2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_lefschetz_d5ed0486
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_ci_curve_lefschetz_39774a46
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_bertini_family_d3caf991
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_8e73408c32_5896b896
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_boundary_blowup_e5b66564
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_a1d7756e32_1e88c5f6
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_blowup_local_model_2da8e655
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_adapted_coordinates_c83be9b9
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_growth_general_b882db50
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_removable_singularity_75b0af33
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_246ccb3a97_fac8b219
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_branch_smooth_criterion_e3f3f410
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_disk_lifting_65e297ed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_snc_blowup_950b98ed
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_3bf9acde7c_ddfd55ef
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nproposition_global_regularity_831af964
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_all_disks_ccc79ab5 : String := "1f90387ad2e04e8f9fdb58c1168726dc"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open Bundle Manifold TauCeti WeilPetersson UniformSpace MulOpposite
open scoped Manifold ENNReal Bundle
attribute [local instance] wpCompletion_isCATZeroSpace IsometryEquiv.instMulAction

/-- Renormalized annular energy is nonnegative and bounded at each fixed outer radius. -/
def DiskSection.AllAnnuliLogarithmicEstimate {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {I : Z ≃ᵢ Z} (s : DiskSection 1 I) : Prop :=
  (∃ hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient,
    ∀ R : ℝ, 0 < R → R < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < R →
      let a := circleEnergy I * Real.log (R / r)
      let E := ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R)
      ENNReal.ofReal a ≤ E ∧ E ≤ ENNReal.ofReal (a + C)) ∧ s.HasLogarithmicEnergyGrowth

theorem ladMemHalf {R : ℝ} {p : ℂ} : p ∈ diskHalfCylinder R ↔ diskLogRadius R < p.re := Iff.rfl

theorem ladHalfSub {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    diskHalfCylinder R ⊆ diskHalfCylinder 1 :=
  fun p hp => (diskHalfCylinderInclusion hR hR1 ⟨p, hp⟩).2

/-- Energy of the rescaled representative on `[r/R, 1]` is the energy of the section on `[r, R]`. -/
theorem ladEnergyShift {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) {U : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U)
    (hU : ∀ p : diskHalfCylinder R,
      U ⟨p.1.re - diskLogRadius R, p.1.im⟩ = (s.restrict hR hR1).toFun p)
    {r : ℝ} (hr : 0 < r) :
    ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect (r / R) 1) =
      ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R) := by
  have hopen : IsOpen (diskHalfCylinder R) := lgHalfCylinder_isOpen R
  have hsub := ladHalfSub hR hR1
  have hlog1 : diskLogRadius 1 = 0 := diskProto_log_one
  have hlogr : diskLogRadius (r / R) = diskLogRadius r - diskLogRadius R := by
    simp only [diskLogRadius, one_div]
    rw [Real.log_inv, Real.log_inv, Real.log_inv, Real.log_div hr.ne' hR.ne']
    ring
  have h1 : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder R) s.ambient :=
    lgLocallyFinite_congr hs hopen hsub (fun _ _ => rfl)
  obtain ⟨h2, hE⟩ := pbn_energy_transform (U' := diskHalfCylinder 1) h1 (IsometryEquiv.refl Z)
    (diskLogRadius R : ℂ) (by
      ext w
      simp [diskHalfCylinder, hlog1])
  have e1 := hE (diskAnnulusRect r R) (diskAnnulusRect (r / R) 1) (by
      ext w
      simp only [diskAnnulusRect, diskCylinderRect, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_Ioo, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
        add_zero, hlog1, hlogr]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨⟨by linarith, by linarith⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨⟨by linarith, by linarith⟩, c⟩)
    (diskAnnulusRect_subset_halfCylinder r R)
  have e2 : ksEnergy 𝓘(ℝ, ℂ) h2 (diskAnnulusRect (r / R) 1) =
      ksEnergy 𝓘(ℝ, ℂ) hf (diskAnnulusRect (r / R) 1) := by
    refine lgEnergy_congr_open hf (lgHalfCylinder_isOpen 1) le_rfl h2 ?_
      (diskAnnulusRect_subset_halfCylinder _ _)
    intro w hw
    have hw0 : 0 < w.re := by
      have := ladMemHalf.1 hw
      rwa [hlog1] at this
    have hw' : w + (diskLogRadius R : ℂ) ∈ diskHalfCylinder R := by
      rw [ladMemHalf]
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    have := hU ⟨w + (diskLogRadius R : ℂ), hw'⟩
    have hww : (⟨(w + (diskLogRadius R : ℂ)).re - diskLogRadius R,
        (w + (diskLogRadius R : ℂ)).im⟩ : ℂ) = w := by
      apply Complex.ext <;> simp
    rw [hww] at this
    rw [this, DiskSection.restrict_apply]
    change _ = s.ambient (w + (diskLogRadius R : ℂ))
    rw [diskProto_ambient_eq s (hsub hw')]
    rfl
  have e3 : ksEnergy 𝓘(ℝ, ℂ) h1 (diskAnnulusRect r R) =
      ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R) :=
    lgEnergy_congr_open hs hopen hsub h1 (fun _ _ => rfl) (diskAnnulusRect_subset_halfCylinder r R)
  rw [← e2, e1, e3]

/-- Sub-logarithmic growth of an interior harmonic section gives all annular estimates. -/
theorem ladAllAnnuli_of_sublog {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I) (s : DiskSection 1 I)
    (hh : s.IsInteriorHarmonic) (hg : s.HasSublogarithmicGrowth) :
    s.AllAnnuliLogarithmicEstimate := by
  refine ⟨⟨lgLocallyFinite_of_interiorHarmonic s hh, ?_⟩,
    lgHasLogarithmicEnergyGrowth_of_sublogarithmic hI s hh hg⟩
  intro R hR hR1
  obtain ⟨U, hf, hU, C, hC, hann, -, -⟩ :=
    DiskSection.dirichlet_converse_smaller hI s hh hg hR hR1
  refine ⟨C, hC.le, ?_⟩
  intro r hr hrR
  have h := hann (r / R) 1 (div_pos hr hR) ((div_lt_one hR).2 hrR) le_rfl
  rw [ladEnergyShift s (lgLocallyFinite_of_interiorHarmonic s hh) hR hR1 hf hU hr] at h
  rwa [one_div_div] at h

/-- Sub-logarithmic growth of a function on a half plane, along horizontal strips. -/
def LadSL {Z : Type*} [MetricSpace Z] (h : ℂ → Z) : Prop :=
  ∀ (P : Z) (B ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ s : ℂ, T ≤ s.re → |s.im| ≤ B →
    dist (h s) P ≤ ε * s.re

theorem ladSL_of_exists {Z : Type*} [MetricSpace Z] {h : ℂ → Z} {P : Z}
    (H : ∀ B ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ s : ℂ, T ≤ s.re → |s.im| ≤ B →
      dist (h s) P ≤ ε * s.re) : LadSL h := by
  intro Q B ε hε
  obtain ⟨T, hT⟩ := H B (ε / 2) (half_pos hε)
  refine ⟨max T (2 * dist P Q / ε), fun s hs hB => ?_⟩
  have h1 := hT s ((le_max_left _ _).trans hs) hB
  have h2 : 2 * dist P Q / ε ≤ s.re := (le_max_right _ _).trans hs
  have h3 : dist P Q ≤ ε / 2 * s.re := by
    rw [div_le_iff₀ hε] at h2
    linarith
  linarith [dist_triangle (h s) P Q]

theorem ladPeriodic_bound {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) {m : ℝ}
    (hm : ∀ θ, |θ| ≤ Real.pi → f θ ≤ m) (θ : ℝ) : f θ ≤ m := by
  obtain ⟨y, hy, hfy⟩ := hf.exists_mem_Ico Real.two_pi_pos θ (-Real.pi)
  rw [hfy]
  exact hm y (abs_le.2 ⟨hy.1, by linarith [hy.2]⟩)

/-- Maximum principle for two sections on a half plane with the same holonomy. -/
theorem ladMaxPrinciple {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {h₁ h₂ : ℂ → Z} {T T₁ m : ℝ} (hT₁ : T < T₁)
    (H₁ : IsKSHarmonicLocallyOnComplex {s : ℂ | T < s.re} h₁)
    (H₂ : IsKSHarmonicLocallyOnComplex {s : ℂ | T < s.re} h₂) (J : Z ≃ᵢ Z)
    (hJ₁ : ∀ s : ℂ, T < s.re → h₁ (s + ⟨0, 2 * Real.pi⟩) = J (h₁ s))
    (hJ₂ : ∀ s : ℂ, T < s.re → h₂ (s + ⟨0, 2 * Real.pi⟩) = J (h₂ s))
    (S₁ : LadSL h₁) (S₂ : LadSL h₂)
    (hm : ∀ s : ℂ, s.re = T₁ → |s.im| ≤ Real.pi → dist (h₁ s) (h₂ s) ≤ m)
    (s : ℂ) (hs : T₁ ≤ s.re) : dist (h₁ s) (h₂ s) ≤ m := by
  have hsub : SubharmonicOn (fun s => dist (h₁ s) (h₂ s)) {s : ℂ | T < s.re} := by
    refine subharmonicOn_of_locally_subharmonicOn fun x hx => ?_
    obtain ⟨V₁, F₁, hV₁, hx₁, hs₁, he₁, hF₁⟩ := H₁ x hx
    obtain ⟨V₂, F₂, hV₂, hx₂, hs₂, he₂, hF₂⟩ := H₂ x hx
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hx₁, hx₂⟩, ?_⟩
    have hV := hV₁.inter hV₂
    have key := (IsKSHarmonicOn.subharmonic_dist_euclidean
      (Ω := ⟨V₁ ∩ V₂, hV⟩)
      (diskExhaustion_harmonicRestrict hF₁ hV Set.inter_subset_left)
      (diskExhaustion_harmonicRestrict hF₂ hV Set.inter_subset_right)).1
    have key2 : SubharmonicOn (fun s => dist (h₁ s) (h₂ s)) (V₁ ∩ V₂) :=
      key.congr hV (fun y hy => by simp only [he₁ hy.1, he₂ hy.2])
    exact key2.mono Set.inter_subset_right
  have hm0 : 0 ≤ m := dist_nonneg.trans (hm ⟨T₁, 0⟩ rfl (by simp [Real.pi_pos.le]))
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε : ℝ := η / (s.re - T₁ + 1) with hεdef
  have hden : 0 < s.re - T₁ + 1 := by linarith
  have hε : 0 < ε := div_pos hη hden
  obtain ⟨R₁, hR₁⟩ := S₁ (h₁ 0) Real.pi (ε / 4) (by positivity)
  obtain ⟨R₂, hR₂⟩ := S₂ (h₁ 0) Real.pi (ε / 4) (by positivity)
  set right : ℝ := max (max R₁ R₂) (max (2 * T₁) (max (s.re + 1) (T₁ + 1))) with hright
  have hr1 : R₁ ≤ right := (le_max_left _ _).trans (le_max_left _ _)
  have hr2 : R₂ ≤ right := (le_max_right _ _).trans (le_max_left _ _)
  have hr3 : 2 * T₁ ≤ right := (le_max_left _ _).trans (le_max_right _ _)
  have hr4 : s.re + 1 ≤ right :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hr5 : T₁ + 1 ≤ right :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hharm : InnerProductSpace.HarmonicOnNhd (fun p : ℂ => ((ε : ℂ) * (p - T₁)).re) Set.univ := by
    intro x _
    apply AnalyticAt.harmonicAt_re
    fun_prop
  have hopen : IsOpen {s : ℂ | T < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hgsub := hsub.sub_harmonicOnNhd (hharm.mono (Set.subset_univ {s : ℂ | T < s.re})) hopen
  have hval : ∀ p : ℂ, ((ε : ℂ) * (p - T₁)).re = ε * (p.re - T₁) := by
    intro p
    simp
  have hper0 : ∀ time : ℝ, T < time →
      Function.Periodic (fun angle : ℝ => dist (h₁ ⟨time, angle⟩) (h₂ ⟨time, angle⟩))
        (2 * Real.pi) := by
    intro time ht angle
    have e : (⟨time, angle + 2 * Real.pi⟩ : ℂ) = ⟨time, angle⟩ + ⟨0, 2 * Real.pi⟩ := by
      apply Complex.ext <;> simp
    simp only [e]
    rw [hJ₁ ⟨time, angle⟩ ht, hJ₂ ⟨time, angle⟩ ht, J.dist_eq]
  have hcomp := diskDirichlet_shiftedComparison (gap := (fun s => dist (h₁ s) (h₂ s)) -
      fun p : ℂ => ((ε : ℂ) * (p - T₁)).re) (left := T₁) (right := right) (bound := m)
    (by linarith) (hgsub.mono (fun p hp => hT₁.trans hp.1))
    (hgsub.continuousOn.mono (fun p hp => lt_of_lt_of_le hT₁ hp.1))
    (by
      intro time ht angle
      have := hper0 time (lt_of_lt_of_le hT₁ ht.1) angle
      simp only [Pi.sub_apply, hval]
      simp only at this
      rw [this])
    (by
      intro time ht angle
      simp only [Pi.sub_apply, hval]
      rcases ht with rfl | ht
      · have := ladPeriodic_bound (hper0 time hT₁) (m := m)
          (fun θ hθ => hm ⟨time, θ⟩ rfl hθ) angle
        beta_reduce at this
        linarith
      · have ht' : time = right := ht
        subst ht'
        have := ladPeriodic_bound (hper0 right (by linarith)) (m := ε / 2 * right)
          (fun θ hθ => by
            have a1 := hR₁ ⟨right, θ⟩ hr1 hθ
            have a2 := hR₂ ⟨right, θ⟩ hr2 hθ
            have a3 := dist_triangle_right (h₁ ⟨right, θ⟩) (h₂ ⟨right, θ⟩) (h₁ 0)
            simp only at a1 a2
            linarith) angle
        beta_reduce at this
        nlinarith)
    s ⟨hs, by linarith⟩
  simp only [Pi.sub_apply, hval] at hcomp
  have : ε * (s.re - T₁) ≤ η := by
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  linarith

/-- The logarithmic box over a punctured polydisk. -/
def ladBox {n : ℕ} (I : Finset (Fin n)) (T δ : ℝ) : Set (Fin n → ℂ) :=
  {ζ | (∀ a ∈ I, T < (ζ a).re) ∧ ∀ a ∉ I, ‖ζ a‖ < δ}

theorem ladBox_update {n : ℕ} {I : Finset (Fin n)} {T δ : ℝ} {ζ : Fin n → ℂ}
    (hζ : ζ ∈ ladBox I T δ) {b : Fin n} (hb : b ∈ I) {s : ℂ} (hs : T < s.re) :
    Function.update ζ b s ∈ ladBox I T δ := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases h : a = b
    · subst h; simpa using hs
    · simpa [Function.update_of_ne h] using hζ.1 a ha
  · have h : a ≠ b := fun h => ha (h ▸ hb)
    simpa [Function.update_of_ne h] using hζ.2 a ha

theorem ladMulti_bound {Z : Type*} [MetricSpace Z] {h : ℂ → Z} {T₁ B : ℝ} (hT₁ : 0 ≤ T₁)
    (hc : ContinuousOn h {s : ℂ | T₁ ≤ s.re}) (hS : LadSL h) (P : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, T₁ ≤ s.re → |s.im| ≤ B → dist (h s) P ≤ C + ε * s.re := by
  obtain ⟨T', hT'⟩ := hS P B ε hε
  have hcomp := diskExhaustion_compactBox T₁ T' (-B) B
  have hcont : ContinuousOn (fun s => dist (h s) P)
      {p : ℂ | p.re ∈ Set.Icc T₁ T' ∧ p.im ∈ Set.Icc (-B) B} :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (hc.mono (fun p (hp : p.re ∈ Set.Icc T₁ T' ∧ p.im ∈ Set.Icc (-B) B) => hp.1.1))
  obtain ⟨C, hC⟩ := (hcomp.bddAbove_image hcont)
  refine ⟨max C 0, fun s hs hB => ?_⟩
  have hεs : 0 ≤ ε * s.re := mul_nonneg hε.le (hT₁.trans hs)
  rcases le_total T' s.re with h1 | h1
  · linarith [hT' s h1 hB, le_max_right C 0]
  · have := hC ⟨s, ⟨⟨hs, h1⟩, abs_le.1 hB⟩, rfl⟩
    simp only at this
    linarith [le_max_left C 0]

/-- Growth in several logarithmic variables from growth along the coordinate slices. -/
theorem ladMultiGrowth {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {n : ℕ} (I : Finset (Fin n)) {T δ : ℝ} (hT : 0 ≤ T) (w : (Fin n → ℂ) → Z)
    (hc : ContinuousOn w (ladBox I T δ))
    (hJ : ∀ a ∈ I, ∃ J : Z ≃ᵢ Z, ∀ ζ ∈ ladBox I T δ,
      w (Function.update ζ a (ζ a + ⟨0, 2 * Real.pi⟩)) = J (w ζ))
    (hH : ∀ a ∈ I, ∀ ζ ∈ ladBox I T δ,
      IsKSHarmonicLocallyOnComplex {s : ℂ | T < s.re} (fun s => w (Function.update ζ a s)))
    (hS : ∀ a ∈ I, ∀ ζ ∈ ladBox I T δ, LadSL (fun s => w (Function.update ζ a s)))
    {T₁ δ₁ B : ℝ} (hT₁ : T < T₁) (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ) (hB : Real.pi ≤ B) (P : Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ ζ : Fin n → ℂ, (∀ a ∈ I, T₁ ≤ (ζ a).re ∧ |(ζ a).im| ≤ B) →
      (∀ a ∉ I, ‖ζ a‖ ≤ δ₁) → dist (w ζ) P ≤ C + ε * ∑ a ∈ I, (ζ a).re := by
  classical
  have hT0 : 0 < T₁ := lt_of_le_of_lt hT hT₁
  have hmem : ∀ ζ : Fin n → ℂ, (∀ a ∈ I, T₁ ≤ (ζ a).re ∧ |(ζ a).im| ≤ B) →
      (∀ a ∉ I, ‖ζ a‖ ≤ δ₁) → ζ ∈ ladBox I T δ := fun ζ h1 h2 =>
    ⟨fun a ha => lt_of_lt_of_le hT₁ (h1 a ha).1, fun a ha => lt_of_le_of_lt (h2 a ha) hδ⟩
  suffices H : ∀ K : Finset (Fin n), K ⊆ I → ∃ C : ℝ, ∀ ζ : Fin n → ℂ,
      (∀ a ∈ I, T₁ ≤ (ζ a).re ∧ |(ζ a).im| ≤ B) → (∀ a ∉ I, ‖ζ a‖ ≤ δ₁) →
      (∀ a ∈ I, a ∉ K → (ζ a).re = T₁) → dist (w ζ) P ≤ C + ε * ∑ a ∈ K, (ζ a).re by
    obtain ⟨C, hC⟩ := H I subset_rfl
    exact ⟨C, fun ζ h1 h2 => hC ζ h1 h2 (fun a ha ha' => absurd ha ha')⟩
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _
    let S : Set (Fin n → ℂ) := Set.pi Set.univ (fun a =>
      if a ∈ I then {p : ℂ | p.re ∈ Set.Icc T₁ T₁ ∧ p.im ∈ Set.Icc (-B) B}
      else Metric.closedBall 0 δ₁)
    have hScomp : IsCompact S := by
      refine isCompact_univ_pi fun a => ?_
      by_cases ha : a ∈ I
      · simp only [ha, ite_true]; exact diskExhaustion_compactBox _ _ _ _
      · simp only [ha, ite_false]; exact isCompact_closedBall _ _
    have hSsub : S ⊆ ladBox I T δ := by
      intro ζ hζ
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have := hζ a (Set.mem_univ a)
        simp only [ha, ite_true] at this
        exact lt_of_lt_of_le hT₁ this.1.1
      · have := hζ a (Set.mem_univ a)
        simp only [ha, ite_false, mem_closedBall_zero_iff] at this
        exact lt_of_le_of_lt this hδ
    obtain ⟨C, hC⟩ := hScomp.bddAbove_image
      (f := fun ζ => dist (w ζ) P)
      ((continuous_id.dist continuous_const).comp_continuousOn (hc.mono hSsub))
    refine ⟨C, fun ζ h1 h2 h3 => ?_⟩
    have hζS : ζ ∈ S := by
      intro a _
      by_cases ha : a ∈ I
      · simp only [ha, ite_true]
        exact ⟨⟨(h1 a ha).1, (h3 a ha (Finset.notMem_empty a)).le⟩, abs_le.1 (h1 a ha).2⟩
      · simp only [ha, ite_false, mem_closedBall_zero_iff]
        exact h2 a ha
    have := hC ⟨ζ, hζS, rfl⟩
    simpa using this
  | insert b K hbK IH =>
    intro hKI
    have hbI : b ∈ I := hKI (Finset.mem_insert_self b K)
    have hKI' : K ⊆ I := fun a ha => hKI (Finset.mem_insert_of_mem ha)
    obtain ⟨C, hC⟩ := IH hKI'
    let η : Fin n → ℂ := fun a => if a ∈ I then (T₁ : ℂ) else 0
    have hB0 : 0 ≤ B := Real.pi_pos.le.trans hB
    have hη1 : ∀ a ∈ I, T₁ ≤ (η a).re ∧ |(η a).im| ≤ B := by
      intro a ha; simp [η, ha, hB0]
    have hη2 : ∀ a ∉ I, ‖η a‖ ≤ δ₁ := by intro a ha; simp [η, ha, hδ₁]
    have hη := hmem η hη1 hη2
    have hcont : ∀ ζ ∈ ladBox I T δ,
        ContinuousOn (fun s : ℂ => w (Function.update ζ b s)) {s : ℂ | T₁ ≤ s.re} := by
      intro ζ hζ
      refine hc.comp (by fun_prop) (fun s hs => ladBox_update hζ hbI (lt_of_lt_of_le hT₁ hs))
    obtain ⟨C₂, hC₂⟩ := ladMulti_bound (B := B) hT0.le (hcont η hη) (hS b hbI η hη) P hε
    refine ⟨2 * C + ε * (K.card * T₁) + C₂, fun ζ h1 h2 h3 => ?_⟩
    have hζ := hmem ζ h1 h2
    obtain ⟨J, hJb⟩ := hJ b hbI
    have hJ' : ∀ ζ ∈ ladBox I T δ, ∀ s : ℂ, T < s.re →
        w (Function.update ζ b (s + ⟨0, 2 * Real.pi⟩)) = J (w (Function.update ζ b s)) := by
      intro ζ hζ s hs
      have := hJb _ (ladBox_update hζ hbI hs)
      simpa using this
    have hsumK : ∀ (ξ : Fin n → ℂ) (s : ℂ),
        ∑ a ∈ K, (Function.update ξ b s a).re = ∑ a ∈ K, (ξ a).re := by
      intro ξ s
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (fun h : a = b => hbK (h ▸ ha))]
    have hηsum : ∑ a ∈ K, (η a).re = K.card * T₁ := by
      rw [Finset.sum_congr rfl (fun a ha => by simp [η, hKI' ha] : ∀ a ∈ K, (η a).re = T₁)]
      simp
    have hstep : ∀ ξ : Fin n → ℂ, (∀ a ∈ I, T₁ ≤ (ξ a).re ∧ |(ξ a).im| ≤ B) →
        (∀ a ∉ I, ‖ξ a‖ ≤ δ₁) → (∀ a ∈ I, a ∉ insert b K → (ξ a).re = T₁) →
        ∀ s : ℂ, s.re = T₁ → |s.im| ≤ Real.pi →
          dist (w (Function.update ξ b s)) P ≤ C + ε * ∑ a ∈ K, (ξ a).re := by
      intro ξ k1 k2 k3 s hs hsi
      rw [← hsumK ξ s]
      refine hC _ (fun a ha => ?_) (fun a ha => ?_) (fun a ha haK => ?_)
      · by_cases h : a = b
        · subst h; simp [hs, hsi.trans hB]
        · rw [Function.update_of_ne h]; exact k1 a ha
      · rw [Function.update_of_ne (fun h : a = b => ha (h ▸ hbI))]; exact k2 a ha
      · by_cases h : a = b
        · subst h; simp [hs]
        · rw [Function.update_of_ne h]
          exact k3 a ha (by simp [h, haK])
    have hmax := ladMaxPrinciple (m := 2 * C + ε * (K.card * T₁) + ε * ∑ a ∈ K, (ζ a).re)
      hT₁ (hH b hbI ζ hζ) (hH b hbI η hη) J (hJ' ζ hζ) (hJ' η hη) (hS b hbI ζ hζ)
      (hS b hbI η hη) (fun s hs hsi => by
        have a1 := hstep ζ h1 h2 h3 s hs hsi
        have a2 := hstep η hη1 hη2 (fun a ha _ => by simp [η, ha]) s hs hsi
        rw [hηsum] at a2
        have a3 := dist_triangle_right (w (Function.update ζ b s)) (w (Function.update η b s)) P
        linarith) (ζ b) (h1 b hbI).1
    beta_reduce at hmax
    rw [Function.update_eq_self] at hmax
    have a4 := hC₂ (ζ b) (h1 b hbI).1 (h1 b hbI).2
    have a5 := dist_triangle (w ζ) (w (Function.update η b (ζ b))) P
    rw [Finset.sum_insert hbK]
    linarith

section LadCover
variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]
  {q : X → Y}

theorem ladLift_exists {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (hq : IsQuotientCoveringMap q G) (f : C(A, Y)) :
    ∃ F : C(A, X), ∀ a, q (F a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := hq.toIsQuotientMap.surjective (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts f a₀ e₀ he₀
  exact ⟨F, fun a => congrFun hF a⟩

theorem ladLift_agree {A : Type*} [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S)
    (hne : S.Nonempty) (hq : IsQuotientCoveringMap q G) {F₁ F₂ : A → X}
    (h₁ : ContinuousOn F₁ S) (h₂ : ContinuousOn F₂ S) (h : ∀ a ∈ S, q (F₁ a) = q (F₂ a)) :
    ∃ g : G, ∀ a ∈ S, F₁ a = g • F₂ a := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (h a₀ ha₀)
  have := hq.toContinuousConstSMul
  refine ⟨g, hq.isCoveringMap.eqOn_of_comp_eqOn hS h₁ (h₂.const_smul g) (fun a ha => ?_) ha₀ hg.symm⟩
  change q (F₁ a) = q (g • F₂ a)
  rw [h a ha]
  exact (hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).symm

theorem ladHalf_convex (T : ℝ) : Convex ℝ {s : ℂ | T < s.re} :=
  convex_halfSpace_re_gt T

/-- Growth along a punctured disk `θ`, measured on some lift in the coordinate `exp (-s)`. -/
def LadDiscSL {Z : Type*} [MetricSpace Z] (q : X → Y) (u : X → Z) (θ : ℂ → Y) : Prop :=
  ∃ (T : ℝ) (β : ℂ → X), ContinuousOn β {s : ℂ | T < s.re} ∧
    (∀ s : ℂ, T < s.re → q (β s) = θ (Complex.exp (-s))) ∧ LadSL (fun s => u (β s))

theorem ladSL_of_lift {Z : Type*} [MetricSpace Z] (hq : IsQuotientCoveringMap q G)
    {ρ : G →* (Z ≃ᵢ Z)} {u : X → Z} (hu : ∀ g x, u (g • x) = ρ g (u x)) {θ : ℂ → Y}
    (hθ : LadDiscSL q u θ) {T' : ℝ} {β' : ℂ → X} (hc : ContinuousOn β' {s : ℂ | T' < s.re})
    (hp : ∀ s : ℂ, T' < s.re → q (β' s) = θ (Complex.exp (-s))) :
    LadSL (fun s => u (β' s)) := by
  obtain ⟨T, β, hβ, hqβ, hSL⟩ := hθ
  set R := max T T'
  have hR : ∀ s ∈ {s : ℂ | R < s.re}, T < s.re ∧ T' < s.re :=
    fun s hs => ⟨lt_of_le_of_lt (le_max_left _ _) hs, lt_of_le_of_lt (le_max_right _ _) hs⟩
  obtain ⟨g, hg⟩ := ladLift_agree (ladHalf_convex R).isPreconnected
    ⟨((R + 1 : ℝ) : ℂ), by simp⟩ hq (hc.mono fun s hs => (hR s hs).2)
    (hβ.mono fun s hs => (hR s hs).1)
    (fun s hs => (hp s (hR s hs).2).trans (hqβ s (hR s hs).1).symm)
  refine ladSL_of_exists (P := ρ g (u (β 0))) fun B ε hε => ?_
  obtain ⟨T₂, hT₂⟩ := hSL (u (β 0)) B ε hε
  refine ⟨max T₂ (R + 1), fun s hs hB => ?_⟩
  have h1 : R < s.re := by linarith [(le_max_right T₂ (R + 1)).trans hs]
  rw [hg s h1, hu, (ρ g).dist_eq]
  exact hT₂ s ((le_max_left _ _).trans hs) hB

theorem ladDiscSL_congr {Z : Type*} [MetricSpace Z] {u : X → Z} {θ θ' : ℂ → Y}
    (h : LadDiscSL q u θ) (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), θ' z = θ z) : LadDiscSL q u θ' := by
  obtain ⟨T, β, hβ, hqβ, hSL⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at he
  obtain ⟨r, hr, he⟩ := he
  refine ⟨max T (-Real.log r), β, hβ.mono fun s (hs : _ < s.re) =>
    show T < s.re from lt_of_le_of_lt (le_max_left _ _) hs, fun s hs => ?_, hSL⟩
  rw [hqβ s (lt_of_le_of_lt (le_max_left _ _) hs)]
  refine (he ?_ (Complex.exp_ne_zero _)).symm
  rw [dist_zero_right, Complex.norm_exp, Complex.neg_re, ← Real.lt_log_iff_exp_lt hr]
  linarith [lt_of_le_of_lt (le_max_right T (-Real.log r)) hs]

end LadCover

/-- The punctured polydisk: coordinates in `I` are nonzero. -/
def ladPoly {n : ℕ} (I : Finset (Fin n)) (δ : ℝ) : Set (Fin n → ℂ) :=
  {z | (∀ a, ‖z a‖ < δ) ∧ ∀ a ∈ I, z a ≠ 0}

/-- Exponential covering of the punctured polydisk by the logarithmic box. -/
def ladExp {n : ℕ} (I : Finset (Fin n)) (ζ : Fin n → ℂ) : Fin n → ℂ :=
  fun a => if a ∈ I then Complex.exp (-ζ a) else ζ a

theorem ladExp_mem {n : ℕ} {I : Finset (Fin n)} {δ : ℝ} (hδ : 0 < δ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ ladBox I (-Real.log δ) δ) : ladExp I ζ ∈ ladPoly I δ := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · by_cases ha : a ∈ I
    · simp only [ladExp, ha, ite_true]
      rw [Complex.norm_exp, Complex.neg_re, ← Real.lt_log_iff_exp_lt hδ]
      linarith [hζ.1 a ha]
    · simpa [ladExp, ha] using hζ.2 a ha
  · simp [ladExp, ha, Complex.exp_ne_zero]

theorem ladExp_update {n : ℕ} {I : Finset (Fin n)} (ζ : Fin n → ℂ) {a : Fin n} (ha : a ∈ I)
    (s : ℂ) : ladExp I (Function.update ζ a s) =
      Function.update (ladExp I ζ) a (Complex.exp (-s)) := by
  funext c
  by_cases h : c = a
  · subst h; simp [ladExp, ha]
  · simp [ladExp, Function.update_of_ne h]

theorem ladExp_continuous {n : ℕ} (I : Finset (Fin n)) : Continuous (ladExp I) := by
  refine continuous_pi fun a => ?_
  by_cases ha : a ∈ I
  · simp only [ladExp, ha, ite_true]; fun_prop
  · simp only [ladExp, ha, ite_false]; fun_prop

theorem ladBox_eq_pi {n : ℕ} (I : Finset (Fin n)) (T δ : ℝ) : ladBox I T δ =
    Set.pi Set.univ (fun a => if a ∈ I then {s : ℂ | T < s.re} else Metric.ball 0 δ) := by
  ext ζ
  constructor
  · intro h a _
    by_cases ha : a ∈ I
    · simp only [ha, ite_true]; exact h.1 a ha
    · simp only [ha, ite_false, mem_ball_zero_iff]; exact h.2 a ha
  · intro h
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have := h a (Set.mem_univ a)
      simp only [ha, ite_true] at this; exact this
    · have := h a (Set.mem_univ a)
      simpa only [ha, ite_false, mem_ball_zero_iff] using this

theorem ladBox_convex {n : ℕ} (I : Finset (Fin n)) (T δ : ℝ) : Convex ℝ (ladBox I T δ) := by
  rw [ladBox_eq_pi]
  refine convex_pi fun a _ => ?_
  by_cases ha : a ∈ I
  · simp only [ha, ite_true]; exact ladHalf_convex T
  · simp only [ha, ite_false]; exact convex_ball _ _

theorem ladBox_open {n : ℕ} (I : Finset (Fin n)) (T δ : ℝ) : IsOpen (ladBox I T δ) := by
  rw [ladBox_eq_pi]
  refine isOpen_set_pi Set.finite_univ fun a _ => ?_
  by_cases ha : a ∈ I
  · simp only [ha, ite_true]; exact isOpen_lt continuous_const Complex.continuous_re
  · simp only [ha, ite_false]; exact Metric.isOpen_ball

theorem ladBox_nonempty {n : ℕ} (I : Finset (Fin n)) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (ladBox I T δ).Nonempty :=
  ⟨fun a => if a ∈ I then ((T + 1 : ℝ) : ℂ) else 0, fun a ha => by simp [ha],
    fun a ha => by simp [ha, hδ]⟩

/-- A continuous lift of a holomorphic map through a holomorphic local diffeomorphism. -/
theorem ladMDiff_of_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y S : Type*} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    [ChartedSpace E Y] [TopologicalSpace S] [ChartedSpace ℂ S] {q : X → Y}
    (hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ q) {φ : S → X} (hφ : Continuous φ)
    (h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun s => q (φ s))) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ := by
  intro s
  have hp := hq (φ s)
  have h1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) hp.localInverse (q (φ s)) :=
    hp.mdifferentiableAt_localInverse (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (hp.localInverse ∘ fun s => q (φ s)) s :=
    h1.comp s (h s)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hφ.continuousAt.eventually hp.localInverse_eventuallyEq_left] with t ht
  exact ht.symm

section LadChart
variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V M : Type*} [TopologicalSpace V] [ChartedSpace E V] [TopologicalSpace M] [ChartedSpace E M]
  {q : V → M} {G : Type*} [Group G] [MulAction G V] {ρ : G →* (Z ≃ᵢ Z)} {u : V → Z}

omit [ChartedSpace E V] [ChartedSpace E M] in
/-- A punctured polydisk chart lifts to the logarithmic box. -/
theorem ladChartLift (hq : IsQuotientCoveringMap q G) {n : ℕ} {I : Finset (Fin n)} {δ : ℝ}
    (hδ : 0 < δ) {Φ : (Fin n → ℂ) → M} (hΦc : ContinuousOn Φ (ladPoly I δ)) :
    ∃ Ψ : (Fin n → ℂ) → V, ContinuousOn Ψ (ladBox I (-Real.log δ) δ) ∧
      ∀ ζ ∈ ladBox I (-Real.log δ) δ, q (Ψ ζ) = Φ (ladExp I ζ) := by
  classical
  set T := -Real.log δ
  have hne := ladBox_nonempty I T hδ
  have hcontr : ContractibleSpace (ladBox I T δ) := (ladBox_convex I T δ).contractibleSpace hne
  have hlpc : LocallyPathConnectedSpace (ladBox I T δ) :=
    (ladBox_open I T δ).locallyPathConnectedSpace
  have hsc : SimplyConnectedSpace (ladBox I T δ) := inferInstance
  let f : C(ladBox I T δ, M) := ⟨fun ζ => Φ (ladExp I ζ.1),
    hΦc.comp_continuous ((ladExp_continuous I).comp continuous_subtype_val)
      (fun ζ => ladExp_mem hδ ζ.2)⟩
  obtain ⟨F, hF⟩ := ladLift_exists hq f
  obtain ⟨ζ₀, hζ₀⟩ := hne
  have hΨ : ∀ ζ (h : ζ ∈ ladBox I T δ),
      (if h : ζ ∈ ladBox I T δ then F ⟨ζ, h⟩ else F ⟨ζ₀, hζ₀⟩) = F ⟨ζ, h⟩ :=
    fun ζ h => dite_eq_left h
  refine ⟨fun ζ => if h : ζ ∈ ladBox I T δ then F ⟨ζ, h⟩ else F ⟨ζ₀, hζ₀⟩, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr (fun ζ => (hΨ ζ.1 ζ.2).symm)
  · intro ζ h
    exact (congrArg q (hΨ ζ h)).trans (hF ⟨ζ, h⟩)

omit [ChartedSpace E V] [ChartedSpace E M] [CompleteSpace Z] [IsCATZeroSpace Z] in
/-- The angular translation in one coordinate acts on the lift by a deck transformation. -/
theorem ladChartDeck (hq : IsQuotientCoveringMap q G) (hu : ∀ g x, u (g • x) = ρ g (u x))
    {n : ℕ} {I : Finset (Fin n)} {T δ : ℝ} (hδ : 0 < δ) {Φ : (Fin n → ℂ) → M}
    {Ψ : (Fin n → ℂ) → V} (hΨc : ContinuousOn Ψ (ladBox I T δ))
    (hΨq : ∀ ζ ∈ ladBox I T δ, q (Ψ ζ) = Φ (ladExp I ζ)) {a : Fin n} (ha : a ∈ I) :
    ∃ J : Z ≃ᵢ Z, ∀ ζ ∈ ladBox I T δ,
      u (Ψ (Function.update ζ a (ζ a + ⟨0, 2 * Real.pi⟩))) = J (u (Ψ ζ)) := by
  let sh : (Fin n → ℂ) → (Fin n → ℂ) := fun ζ => Function.update ζ a (ζ a + ⟨0, 2 * Real.pi⟩)
  have hshift : ∀ ζ : Fin n → ℂ, ζ ∈ ladBox I T δ → sh ζ ∈ ladBox I T δ := by
    intro ζ hζ
    refine ladBox_update hζ ha ?_
    simpa using hζ.1 a ha
  have hshiftc : Continuous sh :=
    continuous_id.update a ((continuous_apply a).add continuous_const)
  have hexp : ∀ ζ : Fin n → ℂ, ladExp I (sh ζ) = ladExp I ζ := by
    intro ζ
    change ladExp I (Function.update ζ a (ζ a + ⟨0, 2 * Real.pi⟩)) = _
    rw [ladExp_update ζ ha, Function.update_eq_iff]
    refine ⟨?_, fun _ _ => rfl⟩
    have e : (-(ζ a + ⟨0, 2 * Real.pi⟩) : ℂ) = -ζ a - 2 * Real.pi * Complex.I := by
      apply Complex.ext <;> simp
      ring
    simp only [ladExp, ha, ite_true]
    rw [e, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hc : ContinuousOn (fun ζ => Ψ (sh ζ)) (ladBox I T δ) :=
    ContinuousOn.comp (g := Ψ) (f := sh) hΨc hshiftc.continuousOn (fun ζ hζ => hshift ζ hζ)
  obtain ⟨g, hg⟩ := ladLift_agree (F₁ := fun ζ => Ψ (sh ζ)) (F₂ := Ψ)
    (ladBox_convex I T δ).isPreconnected (ladBox_nonempty I T hδ) hq hc hΨc
    (fun ζ hζ => by
      change q (Ψ (sh ζ)) = _
      rw [hΨq _ (hshift ζ hζ), hΨq _ hζ, hexp])
  exact ⟨ρ g, fun ζ hζ => (congrArg u (hg ζ hζ)).trans (hu g _)⟩

/-- Growth over a punctured polydisk from growth along its coordinate disks. -/
theorem ladChartGrowth (hqhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ q)
    (hq : IsQuotientCoveringMap q G) (hu : ∀ g x, u (g • x) = ρ g (u x)) (huc : Continuous u)
    (hharm : ∀ (S : TopologicalSpace.Opens ℂ) (φ : S → V), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ →
      ∀ F : ℂ → Z, (∀ z : S, F z = u (φ z)) → IsKSHarmonicLocallyOnComplex S F)
    {n : ℕ} {I : Finset (Fin n)} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Φ : (Fin n → ℂ) → M}
    (hΦc : ContinuousOn Φ (ladPoly I δ))
    (hΦh : ∀ z ∈ ladPoly I δ, ∀ a ∈ I, ∀ t : ℂ, t ≠ 0 → ‖t‖ < δ →
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun t => Φ (Function.update z a t)) t)
    (hΦs : ∀ z ∈ ladPoly I δ, ∀ a ∈ I, LadDiscSL q u (fun t => Φ (Function.update z a t))) :
    ∃ Ψ : (Fin n → ℂ) → V, ContinuousOn Ψ (ladBox I (-Real.log δ) δ) ∧
      (∀ ζ ∈ ladBox I (-Real.log δ) δ, q (Ψ ζ) = Φ (ladExp I ζ)) ∧
      ∀ T₁ δ₁ B : ℝ, -Real.log δ < T₁ → 0 ≤ δ₁ → δ₁ < δ → Real.pi ≤ B → ∀ (P : Z) (ε : ℝ), 0 < ε →
        ∃ C : ℝ, ∀ ζ : Fin n → ℂ, (∀ a ∈ I, T₁ ≤ (ζ a).re ∧ |(ζ a).im| ≤ B) →
          (∀ a ∉ I, ‖ζ a‖ ≤ δ₁) → dist (u (Ψ ζ)) P ≤ C + ε * ∑ a ∈ I, (ζ a).re := by
  obtain ⟨Ψ, hΨc, hΨq⟩ := ladChartLift hq hδ hΦc
  have hT : 0 ≤ -Real.log δ := by
    have := Real.log_nonpos hδ.le hδ1
    linarith
  have hslice : ∀ ζ ∈ ladBox I (-Real.log δ) δ, ∀ a ∈ I,
      ContinuousOn (fun s : ℂ => Ψ (Function.update ζ a s)) {s : ℂ | -Real.log δ < s.re} := by
    intro ζ hζ a ha
    exact ContinuousOn.comp (g := Ψ) (f := fun s : ℂ => Function.update ζ a s) hΨc
      (by fun_prop) (fun s hs => ladBox_update hζ ha hs)
  have hsliceq : ∀ ζ ∈ ladBox I (-Real.log δ) δ, ∀ a ∈ I, ∀ s : ℂ, -Real.log δ < s.re →
      q (Ψ (Function.update ζ a s)) =
        Φ (Function.update (ladExp I ζ) a (Complex.exp (-s))) := by
    intro ζ hζ a ha s hs
    rw [hΨq _ (ladBox_update hζ ha hs), ladExp_update ζ ha]
  refine ⟨Ψ, hΨc, hΨq, ?_⟩
  intro T₁ δ₁ B hT₁ hδ₁ hδ₁' hB P ε hε
  refine ladMultiGrowth I hT (fun ζ => u (Ψ ζ)) (huc.comp_continuousOn hΨc)
    (fun a ha => ladChartDeck hq hu hδ hΨc hΨq ha) ?_ ?_ hT₁ hδ₁ hδ₁' hB P hε
  · intro a ha ζ hζ
    let S : TopologicalSpace.Opens ℂ :=
      ⟨{s : ℂ | -Real.log δ < s.re}, isOpen_lt continuous_const Complex.continuous_re⟩
    refine hharm S (fun s => Ψ (Function.update ζ a (s : ℂ))) ?_ _ (fun _ => rfl)
    refine ladMDiff_of_lift hqhol ?_ ?_
    · exact continuousOn_iff_continuous_domRestrict.1 (hslice ζ hζ a ha)
    · intro s
      have hs : -Real.log δ < (s : ℂ).re := s.2
      have h1 := hΦh (ladExp I ζ) (ladExp_mem hδ hζ) a ha (Complex.exp (-(s : ℂ)))
        (Complex.exp_ne_zero _) (by
          rw [Complex.norm_exp, Complex.neg_re, ← Real.lt_log_iff_exp_lt hδ]
          linarith)
      have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : S => Complex.exp (-(s : ℂ))) s := by
        have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Complex.exp (-s)) (s : ℂ) :=
          (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-s)) (s : ℂ)).mdifferentiableAt
        exact h3.comp s
          ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := 1) (U := S)).mdifferentiableAt (by simp))
      have h4 := h1.comp s h2
      refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      exact hsliceq ζ hζ a ha t t.2
  · intro a ha ζ hζ
    exact ladSL_of_lift hq hu (hΦs _ (ladExp_mem hδ hζ) a ha) (hslice ζ hζ a ha)
      (hsliceq ζ hζ a ha)

set_option maxHeartbeats 1000000 in
/-- Growth along an analytic disk through the center of a polydisk chart. -/
theorem ladDiscGrowth (hqhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ q)
    (hq : IsQuotientCoveringMap q G) (hu : ∀ g x, u (g • x) = ρ g (u x)) (huc : Continuous u)
    (hharm : ∀ (S : TopologicalSpace.Opens ℂ) (φ : S → V), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ →
      ∀ F : ℂ → Z, (∀ z : S, F z = u (φ z)) → IsKSHarmonicLocallyOnComplex S F)
    {n : ℕ} {I : Finset (Fin n)} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Φ : (Fin n → ℂ) → M}
    (hΦc : ContinuousOn Φ (ladPoly I δ))
    (hΦh : ∀ z ∈ ladPoly I δ, ∀ a ∈ I, ∀ t : ℂ, t ≠ 0 → ‖t‖ < δ →
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun t => Φ (Function.update z a t)) t)
    (hΦs : ∀ z ∈ ladPoly I δ, ∀ a ∈ I, LadDiscSL q u (fun t => Φ (Function.update z a t)))
    {g : ℂ → Fin n → ℂ} (hg : ∀ a, AnalyticAt ℂ (fun t => g t a) 0) (hg0 : ∀ a, g 0 a = 0)
    (hgI : ∀ a ∈ I, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t a ≠ 0) :
    LadDiscSL q u (fun t => Φ (g t)) := by
  classical
  obtain ⟨Ψ, hΨc, hΨq, hΨb⟩ := ladChartGrowth hqhol hq hu huc hharm hδ hδ1 hΦc hΦh hΦs
  have H : ∀ a, ∃ (k : ℕ) (b : ℂ → ℂ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧ (a ∈ I → ∀ᶠ t in 𝓝 (0 : ℂ),
      g t a = t ^ k * Complex.exp (b t) ∧ ContinuousAt b t ∧ ‖b t‖ ≤ B) := by
    intro a
    by_cases ha : a ∈ I
    · obtain ⟨k, b, B, hk, hB, h⟩ := curveGrowthDisk_log_factor (hg a) (hg0 a) (fun hz => by
        have h1 := (hz.filter_mono nhdsWithin_le_nhds).and (hgI a ha)
        obtain ⟨t, ht1, ht2⟩ := h1.exists
        exact ht2 ht1)
      exact ⟨k, b, B, hk, hB, fun _ => h⟩
    · exact ⟨1, fun _ => 0, 0, one_pos, le_rfl, fun h => absurd h ha⟩
  choose k b B hk hB hfac using H
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, ‖g t a‖ < δ / 2 ∧ ContinuousAt (fun t => g t a) t := by
    rw [Filter.eventually_all]
    intro a
    have h1 : Filter.Tendsto (fun t => ‖g t a‖) (𝓝 0) (𝓝 0) := by
      have := (hg a).continuousAt.norm
      simpa [ContinuousAt, hg0 a] using this
    exact (h1.eventually_lt_const (half_pos hδ)).and
      ((hg a).eventually_analyticAt.mono fun t ht => ht.continuousAt)
  have hfac' : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, a ∈ I → g t a = t ^ k a * Complex.exp (b a t) ∧
      ContinuousAt (b a) t ∧ ‖b a t‖ ≤ B a := by
    rw [Filter.eventually_all]
    intro a
    by_cases ha : a ∈ I
    · exact (hfac a ha).mono fun t ht _ => ht
    · exact Filter.Eventually.of_forall fun t h => absurd h ha
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hsmall.and hfac')
  set T₀ := -Real.log δ
  set SB := ∑ a, B a with hSB
  have hBle : ∀ a, B a ≤ SB := fun a =>
    Finset.single_le_sum (f := B) (fun c _ => hB c) (Finset.mem_univ a)
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun c _ => hB c
  set T := max (-Real.log r) (max 0 (T₀ + 1 + SB)) with hTdef
  let ζ : ℂ → Fin n → ℂ := fun s a =>
    if a ∈ I then (k a : ℂ) * s - b a (Complex.exp (-s)) else g (Complex.exp (-s)) a
  have hTs : ∀ s : ℂ, T < s.re → 0 < s.re ∧ T₀ + 1 + SB < s.re ∧
      dist (Complex.exp (-s)) 0 < r := by
    intro s hs
    refine ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs,
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs, ?_⟩
    rw [dist_zero_right, Complex.norm_exp, Complex.neg_re, ← Real.lt_log_iff_exp_lt hr]
    linarith [lt_of_le_of_lt (le_max_left (-Real.log r) _) hs]
  have hζI : ∀ s : ℂ, T < s.re → ∀ a ∈ I, T₀ + 1 ≤ (ζ s a).re ∧
      (ζ s a).re ≤ k a * s.re + B a ∧ |(ζ s a).im| ≤ k a * |s.im| + B a := by
    intro s hs a ha
    obtain ⟨h0, h1, h2⟩ := hTs s hs
    have hb := ((hball h2).2 a ha).2.2
    have hre := (Complex.abs_re_le_norm _).trans hb
    have him := (Complex.abs_im_le_norm _).trans hb
    have hk1 : (1 : ℝ) ≤ k a := by exact_mod_cast hk a
    have e1 : (ζ s a).re = k a * s.re - (b a (Complex.exp (-s))).re := by
      simp [ζ, ha]
    have e2 : (ζ s a).im = k a * s.im - (b a (Complex.exp (-s))).im := by
      simp [ζ, ha]
    rw [abs_le] at hre
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      nlinarith [hBle a, hre.2]
    · rw [e1]; linarith [hre.1]
    · rw [e2]
      calc |k a * s.im - (b a (Complex.exp (-s))).im|
          ≤ |k a * s.im| + |(b a (Complex.exp (-s))).im| := abs_sub _ _
        _ ≤ k a * |s.im| + B a := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k a)]
          linarith
  have hζN : ∀ s : ℂ, T < s.re → ∀ a ∉ I, ‖ζ s a‖ ≤ δ / 2 := by
    intro s hs a ha
    obtain ⟨h0, h1, h2⟩ := hTs s hs
    simpa [ζ, ha] using ((hball h2).1 a).1.le
  have hζmem : ∀ s : ℂ, T < s.re → ζ s ∈ ladBox I T₀ δ := fun s hs =>
    ⟨fun a ha => by linarith [(hζI s hs a ha).1],
      fun a ha => by linarith [hζN s hs a ha]⟩
  have hζexp : ∀ s : ℂ, T < s.re → ladExp I (ζ s) = g (Complex.exp (-s)) := by
    intro s hs
    obtain ⟨h0, h1, h2⟩ := hTs s hs
    funext a
    by_cases ha : a ∈ I
    · rw [((hball h2).2 a ha).1]
      simp only [ladExp, ζ, ha, ite_true]
      rw [neg_sub, sub_eq_neg_add, Complex.exp_add, ← Complex.exp_nat_mul]
      congr 2
      ring
    · simp [ladExp, ζ, ha]
  refine ⟨T, fun s => Ψ (ζ s), ?_, fun s hs => ?_, ?_⟩
  · refine hΨc.comp ?_ (fun s hs => hζmem s hs)
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_pi]
    intro a
    obtain ⟨h0, h1, h2⟩ := hTs s hs
    have hexp : ContinuousAt (fun s : ℂ => Complex.exp (-s)) s := by fun_prop
    by_cases ha : a ∈ I
    · simp only [ζ, ha, ite_true]
      have := ContinuousAt.comp (f := fun s : ℂ => Complex.exp (-s)) (g := b a)
        ((hball h2).2 a ha).2.1 hexp
      exact (continuousAt_const.mul continuousAt_id).sub this
    · simp only [ζ, ha, ite_false]
      exact ContinuousAt.comp (f := fun s : ℂ => Complex.exp (-s)) (g := fun t => g t a)
        ((hball h2).1 a).2 hexp
  · rw [hΨq _ (hζmem s hs), hζexp s hs]
  · refine ladSL_of_exists (P := u (Ψ 0)) fun B' ε hε => ?_
    set N : ℝ := ∑ a ∈ I, (k a : ℝ) with hN
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
    set KB : ℝ := ∑ a, ((k a : ℝ) * |B'| + B a) with hKB
    have hKBle : ∀ a, (k a : ℝ) * |B'| + B a ≤ KB := fun a =>
      Finset.single_le_sum (f := fun a => (k a : ℝ) * |B'| + B a)
        (fun c _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hB c))
        (Finset.mem_univ a)
    set ε' : ℝ := ε / (2 * (N + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨C, hC⟩ := hΨb (T₀ + 1) (δ / 2) (max Real.pi KB) (by linarith) (by linarith)
      (by linarith) (le_max_left _ _) (u (Ψ 0)) ε' hε'0
    refine ⟨max (T + 1) (2 * (C + ε' * SB) / ε), fun s hs him => ?_⟩
    have hs1 : T < s.re := by linarith [(le_max_left _ _).trans hs]
    have hs2 : 2 * (C + ε' * SB) / ε ≤ s.re := (le_max_right _ _).trans hs
    have h0 := (hTs s hs1).1
    have h := hC (ζ s) (fun a ha => ⟨(hζI s hs1 a ha).1, ?_⟩) (hζN s hs1)
    · have hsum : ∑ a ∈ I, (ζ s a).re ≤ N * s.re + SB := by
        calc ∑ a ∈ I, (ζ s a).re ≤ ∑ a ∈ I, ((k a : ℝ) * s.re + B a) :=
              Finset.sum_le_sum fun a ha => (hζI s hs1 a ha).2.1
          _ = N * s.re + ∑ a ∈ I, B a := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ ≤ N * s.re + SB := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := B) (Finset.subset_univ I)
                (fun a _ _ => hB a)
              linarith
      have h3 : C + ε' * SB ≤ ε / 2 * s.re := by
        rw [div_le_iff₀ hε] at hs2; linarith
      have h4 : ε' * N ≤ ε / 2 := by
        rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have h5 : ε' * ∑ a ∈ I, (ζ s a).re ≤ ε' * (N * s.re + SB) :=
        mul_le_mul_of_nonneg_left hsum hε'0.le
      nlinarith [mul_le_mul_of_nonneg_right h4 h0.le]
    · refine (hζI s hs1 a ha).2.2.trans (le_trans ?_ (le_max_right _ _))
      refine le_trans ?_ (hKBle a)
      have : |s.im| ≤ |B'| := him.trans (le_abs_self _)
      nlinarith [(Nat.cast_nonneg (k a) : (0 : ℝ) ≤ k a)]

end LadChart

section LadCompact
open TopologicalSpace
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

/-- A polydisk chart of a compactification whose boundary is a union of coordinate hyperplanes. -/
structure LadChart (C : QPCompactification Q) (x₀ : C.analyticSpace) (n : ℕ) where
  idx : Finset (Fin n)
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  σ : (Fin n → ℂ) → C.analyticSpace
  κ : C.analyticSpace → Fin n → ℂ
  src : Set C.analyticSpace
  src_open : IsOpen src
  center_mem : x₀ ∈ src
  center_zero : κ x₀ = 0
  σκ : ∀ y ∈ src, σ (κ y) = y
  σ_mem : ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ < δ) → σ z ∈ src
  κσ : ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ < δ) → κ (σ z) = z
  bdry : ∀ y ∈ src, y ∈ C.boundary ↔ ∃ a ∈ idx, κ y a = 0
  σ_hol : ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ < δ) →
    MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin C.N → ℂ) (fun z => (σ z).val) z
  κ_hol : ∀ (U : Opens ℂ) (b : U → C.analyticSpace), C.IsHolomorphic (F := ℂ) b →
    ∀ (t : U), b t ∈ src → ∀ G : ℂ → Fin n → ℂ, (∀ s : U, b s ∈ src → G s = κ (b s)) →
      ∀ a, AnalyticAt ℂ (fun s => G s a) t

/-- Forward holomorphy of a chart, tested on holomorphic disks. -/
theorem ladForward (C : QPCompactification Q) (hs : C.IsSmooth) {n : ℕ}
    (ref : QPProjectiveSubmanifoldChart C.N (qpProjectiveZeroLocus C.equations))
    {κ : C.analyticSpace → Fin n → ℂ} {src : Set C.analyticSpace} (hsrc : IsOpen src)
    (hsub : src ⊆ ref.intrinsic.source)
    (hκ : MDifferentiableOn 𝓘(ℂ, Fin ref.dim → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (fun a => κ (ref.intrinsic.symm a)) (ref.intrinsic.target ∩ ref.intrinsic.symm ⁻¹' src))
    (U : Opens ℂ) (b : U → C.analyticSpace) (hb : C.IsHolomorphic (F := ℂ) b)
    (t : U) (ht : b t ∈ src) (G : ℂ → Fin n → ℂ) (hG : ∀ s : U, b s ∈ src → G s = κ (b s))
    (a : Fin n) : AnalyticAt ℂ (fun s => G s a) t := by
  obtain ⟨hbc, hbi⟩ := (qpSmoothProjective_holomorphic_iff C hs (F := ℂ) b).2 hb
  have hbi := hbi ref
  have hO : IsOpen (ref.intrinsic.target ∩ ref.intrinsic.symm ⁻¹' src) :=
    ref.intrinsic.isOpen_inter_preimage_symm hsrc
  have hdiff : ∀ s : U, b s ∈ src → DifferentiableAt ℂ G s := by
    intro s hs'
    have hsO : ref.intrinsic (b s) ∈ ref.intrinsic.target ∩ ref.intrinsic.symm ⁻¹' src := by
      refine ⟨ref.intrinsic.map_source (hsub hs'), ?_⟩
      change ref.intrinsic.symm (ref.intrinsic (b s)) ∈ src
      rw [ref.intrinsic.left_inv (hsub hs')]
      exact hs'
    have h1 := (hκ _ hsO).mdifferentiableAt (hO.mem_nhds hsO)
    have h2 := (hbi s (hsub hs')).mdifferentiableAt
      ((ref.intrinsic.open_source.preimage hbc).mem_nhds (hsub hs'))
    have h3 := h1.comp s h2
    have h4 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (G ∘ (Subtype.val : U → ℂ)) s := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(hsrc.preimage hbc).mem_nhds hs'] with s' hs''
      change G s' = κ (ref.intrinsic.symm (ref.intrinsic (b s')))
      rw [ref.intrinsic.left_inv (hsub hs''), hG s' hs'']
    exact (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 h4).differentiableAt
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hopen : IsOpen ((Subtype.val : U → ℂ) '' (b ⁻¹' src)) :=
    U.isOpen.isOpenMap_subtype_val _ (hsrc.preimage hbc)
  filter_upwards [hopen.mem_nhds ⟨t, ht, rfl⟩] with s hs'
  obtain ⟨s', hs'', rfl⟩ := hs'
  exact differentiableAt_pi.1 (hdiff s' hs'') a

/-- The polydisk chart given by simple normal crossing coordinates. -/
theorem ladChart_snc (C : QPCompactification Q) (B : C.SNCBoundary) (x₀ : C.analyticSpace)
    (hx₀ : x₀ ∈ C.boundary) :
    ∃ (n : ℕ) (c : LadChart C x₀ n), ∀ y ∈ c.src, ∀ a ∈ c.idx, c.κ y a = 0 →
      (∀ b ∈ c.idx, b ≠ a → c.κ y b ≠ 0) → ∃! j : Fin B.numComponents, y ∈ B.component j := by
  classical
  obtain ⟨S⟩ := B.localChart x₀ hx₀
  have h0 : (0 : Fin S.reference.dim → ℂ) ∈ S.chart.target := by
    rw [← S.center_zero]; exact S.chart.map_source S.center_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 S.chart.open_target 0 h0
  have hpoly : ∀ z : Fin S.reference.dim → ℂ, (∀ a, ‖z a‖ < min r 1) → z ∈ S.chart.target := by
    intro z hz
    refine hball ?_
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    exact fun a => (hz a).trans_le (min_le_left _ _)
  have hbdry : ∀ y ∈ S.chart.source, y ∈ C.boundary ↔
      ∃ a ∈ Finset.univ.image S.coordinate, S.chart y a = 0 := by
    intro y hy
    rw [B.boundary_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjx : x₀ ∈ B.component j
      · exact ⟨S.coordinate ⟨j, hjx⟩, by simp, (S.component_eq ⟨j, hjx⟩ y).1 (fun _ => hj)⟩
      · exact absurd hy (Set.disjoint_left.1 (S.absent j hjx) hj)
    · rintro ⟨a, ha, hya⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨j.1, (S.component_eq j y).2 hya hy⟩
  refine ⟨S.reference.dim,
    { idx := Finset.univ.image S.coordinate
      δ := min r 1
      δ_pos := lt_min hr one_pos
      δ_le := min_le_right _ _
      σ := S.chart.symm
      κ := S.chart
      src := S.chart.source
      src_open := S.chart.open_source
      center_mem := S.center_mem
      center_zero := S.center_zero
      σκ := fun y hy => S.chart.left_inv hy
      σ_mem := fun z hz => S.chart.map_target (hpoly z hz)
      κσ := fun z hz => S.chart.right_inv (hpoly z hz)
      bdry := hbdry
      σ_hol := fun z hz => (S.inverse_holomorphic z (hpoly z hz)).mdifferentiableAt
        (S.chart.open_target.mem_nhds (hpoly z hz))
      κ_hol := fun U b hb t ht G hG a => ladForward C B.smooth S.reference S.chart.open_source
        S.source_subset S.forward_holomorphic U b hb t ht G hG a }, ?_⟩
  intro y hy a ha hya hne
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
  refine ⟨j.1, (S.component_eq j y).2 hya hy, fun j' hj' => ?_⟩
  by_cases hjx : x₀ ∈ B.component j'
  · by_contra hjj
    refine hne (S.coordinate ⟨j', hjx⟩) (by simp) (fun h => hjj ?_)
      ((S.component_eq ⟨j', hjx⟩ y).1 (fun _ => hj'))
    exact congrArg Subtype.val (S.coordinate.injective h)
  · exact absurd hy (Set.disjoint_left.1 (S.absent j' hjx) hj')

end LadCompact

section LadGeometry
open TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

theorem ladTransverse_ne {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (j : Fin (n - 1)) :
    bertiniTransverseIndex hn i j ≠ i := by
  intro h
  have h1 := congrArg (Fin.cast (Nat.sub_add_cancel hn).symm) h
  simp only [bertiniTransverseIndex, Fin.cast_cast, Fin.cast_eq_self] at h1
  exact Fin.succAbove_ne _ _ h1

set_option maxHeartbeats 1000000 in
/-- The Bertini coordinates at a smooth boundary point, as a polydisk chart whose slices
transverse to the boundary lie on good complete-intersection curves. -/
theorem ladChart_bertini (C : QPCompactification Q) (B : C.SNCBoundary)
    (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ) (hn : 2 ≤ Module.finrank ℂ E)
    (k : ℕ) (hk : 3 ≤ k) (x₀ : C.analyticSpace)
    (hx₀ : ∃! j : Fin B.numComponents, x₀ ∈ B.component j) :
    ∃ (i₀ : Fin (Module.finrank ℂ E)) (c : LadChart C x₀ (Module.finrank ℂ E)),
      c.idx = {i₀} ∧ c.δ = 1 ∧ ∀ z : Fin (Module.finrank ℂ E) → ℂ, (∀ a, ‖z a‖ < 1) →
        ∃ t ∈ C.bertiniGoodTuples B L k, ∀ s : ℂ, ‖s‖ < 1 →
          c.σ (Function.update z i₀ s) ∈ C.bertiniCurve (L := L) (k := k) t := by
  classical
  obtain ⟨U, hx, z, ref, hsub, hfwd, hinv, hcen, hbd, hcurve⟩ :=
    C.exists_bertini_boundary_adapted_coordinates B L hL hn k hk x₀ hx₀
  let i₀ : Fin (Module.finrank ℂ E) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  have hpoly : ∀ w : Fin (Module.finrank ℂ E) → ℂ, w ∈ bertiniAdaptedPolydisk (Module.finrank ℂ E) ↔ ∀ a, ‖w a‖ < 1 := by
    intro w
    change w ∈ Set.pi Set.univ (fun _ => Metric.ball (0 : ℂ) 1) ↔ _
    simp [Set.mem_pi]
  let σ : (Fin (Module.finrank ℂ E) → ℂ) → C.analyticSpace := fun w =>
    @dite _ (w ∈ bertiniAdaptedPolydisk (Module.finrank ℂ E)) (Classical.propDecidable _)
      (fun h => (z.symm ⟨w, h⟩).1) (fun _ => x₀)
  let κ : C.analyticSpace → Fin (Module.finrank ℂ E) → ℂ := fun y =>
    @dite _ (y ∈ U) (Classical.propDecidable _) (fun h => (z ⟨y, h⟩).1) (fun _ => 0)
  have hσ : ∀ w (h : w ∈ bertiniAdaptedPolydisk (Module.finrank ℂ E)), σ w = (z.symm ⟨w, h⟩).1 :=
    fun w h => dite_eq_left h
  have hκ : ∀ y (h : y ∈ U), κ y = (z ⟨y, h⟩).1 := fun y h => dite_eq_left h
  have hκσ : ∀ w : Fin (Module.finrank ℂ E) → ℂ, (∀ a, ‖w a‖ < 1) → κ (σ w) = w := by
    intro w hw
    have hw' := (hpoly w).2 hw
    rw [hσ w hw', hκ _ (z.symm ⟨w, hw'⟩).2]
    simp
  have hσmem : ∀ w : Fin (Module.finrank ℂ E) → ℂ, (∀ a, ‖w a‖ < 1) → σ w ∈ (U : Set C.analyticSpace) := by
    intro w hw
    rw [hσ w ((hpoly w).2 hw)]
    exact (z.symm ⟨w, (hpoly w).2 hw⟩).2
  refine ⟨i₀,
    { idx := {i₀}
      δ := 1
      δ_pos := one_pos
      δ_le := le_rfl
      σ := σ
      κ := κ
      src := U
      src_open := U.isOpen
      center_mem := hx
      center_zero := by rw [hκ x₀ hx, hcen]; rfl
      σκ := fun y hy => by
        have h1 : κ y ∈ bertiniAdaptedPolydisk (Module.finrank ℂ E) := by rw [hκ y hy]; exact (z ⟨y, hy⟩).2
        rw [hσ _ h1]
        have h2 : (⟨κ y, h1⟩ : bertiniAdaptedPolydisk (Module.finrank ℂ E)) = z ⟨y, hy⟩ := Subtype.ext (hκ y hy)
        rw [h2]; simp
      σ_mem := hσmem
      κσ := hκσ
      bdry := fun y hy => by
        have := hbd ⟨y, hy⟩
        simp only [Finset.mem_singleton, exists_eq_left]
        rw [hκ y hy]; exact this
      σ_hol := fun w hw => by
        have hw' := (hpoly w).2 hw
        have h1 := hinv ⟨w, hw'⟩
        have h2 : MDifferentiableAt 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, Fin C.N → ℂ)
            ((fun w => (σ w).val) ∘ (Subtype.val : bertiniAdaptedPolydisk (Module.finrank ℂ E) → Fin (Module.finrank ℂ E) → ℂ))
            ⟨w, hw'⟩ := by
          refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => ?_)
          change (σ w'.1).val = (z.symm w').1.val
          rw [hσ w'.1 w'.2]
        exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 h2
      κ_hol := fun V b hb t ht G hG a => ladForward C B.smooth ref U.isOpen hsub hfwd
        V b hb t ht G hG a }, rfl, rfl, ?_⟩
  intro w hw
  have hn' : 1 ≤ Module.finrank ℂ E := le_trans (by decide : 1 ≤ 2) hn
  obtain ⟨t, ht, htc⟩ := hcurve ⟨fun j => w (bertiniTransverseIndex hn' i₀ j),
    fun j _ => by simpa using hw _⟩
  refine ⟨t, ht, fun s hs => ?_⟩
  have hw' : ∀ a, ‖Function.update w i₀ s a‖ < 1 := by
    intro a
    by_cases h : a = i₀
    · subst h; simpa using hs
    · simpa [Function.update_of_ne h] using hw a
  refine htc ⟨σ (Function.update w i₀ s), hσmem _ hw'⟩ (fun j => ?_)
  have := hκσ _ hw'
  rw [hκ _ (hσmem _ hw')] at this
  rw [this, Function.update_of_ne (ladTransverse_ne hn' i₀ j)]

/-- The interior point of a compactification point. -/
def ladInt (C : QPCompactification Q) (y : C.analyticSpace) : M := Function.invFun C.inclusion y

theorem ladIncl_open (C : QPCompactification Q) : Topology.IsOpenEmbedding C.inclusion :=
  ⟨C.interior_embedding, C.interior_open⟩

theorem ladInt_spec (C : QPCompactification Q) {y : C.analyticSpace} (hy : y ∉ C.boundary) :
    C.inclusion (ladInt C y) = y := by
  have : y ∈ Set.range C.inclusion := by
    by_contra h; exact hy h
  exact Function.invFun_eq this

theorem ladInt_incl (C : QPCompactification Q) (x : M) : ladInt C (C.inclusion x) = x :=
  Function.leftInverse_invFun (ladIncl_open C).injective x

theorem ladIncl_not_mem (C : QPCompactification Q) (x : M) : C.inclusion x ∉ C.boundary :=
  fun h => h ⟨x, rfl⟩

theorem ladInt_continuousOn (C : QPCompactification Q) :
    ContinuousOn (ladInt C) C.boundaryᶜ := by
  intro y hy
  obtain ⟨x, rfl⟩ : y ∈ Set.range C.inclusion := by
    by_contra h; exact hy h
  refine ContinuousAt.continuousWithinAt ?_
  rw [← (ladIncl_open C).continuousAt_iff]
  have : ladInt C ∘ C.inclusion = id := funext (ladInt_incl C)
  rw [this]
  exact continuousAt_id

/-- A map into the interior is holomorphic if its composition with the inclusion is. -/
theorem ladHol_iff (C : QPCompactification Q) {U : Opens ℂ} (b : U → M) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) b ↔ C.IsHolomorphic (F := ℂ) (fun s => C.inclusion (b s)) :=
  C.interior_test_holomorphic (F := ℂ) b

variable {C : QPCompactification Q} {x₀ : C.analyticSpace} {n : ℕ} (c : LadChart C x₀ n)

theorem LadChart.notMem {z : Fin n → ℂ} (hz : z ∈ ladPoly c.idx c.δ) : c.σ z ∉ C.boundary := by
  rw [c.bdry _ (c.σ_mem z hz.1), c.κσ z hz.1]
  rintro ⟨a, ha, h⟩
  exact hz.2 a ha h

theorem LadChart.σ_cont {z : Fin n → ℂ} (hz : ∀ a, ‖z a‖ < c.δ) : ContinuousAt c.σ z :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.2 (c.σ_hol z hz).continuousAt

theorem LadChart.phi_cont : ContinuousOn (fun z => ladInt C (c.σ z)) (ladPoly c.idx c.δ) :=
  (ladInt_continuousOn C).comp
    (fun z hz => (c.σ_cont hz.1).continuousWithinAt) (fun z hz => c.notMem hz)

theorem LadChart.update_lt {z : Fin n → ℂ} (hz : ∀ a, ‖z a‖ < c.δ) (a : Fin n) {t : ℂ}
    (ht : ‖t‖ < c.δ) : ∀ b, ‖Function.update z a t b‖ < c.δ := by
  intro b
  by_cases h : b = a
  · subst h; simpa using ht
  · simpa [Function.update_of_ne h] using hz b

theorem LadChart.update_mem {z : Fin n → ℂ} (hz : z ∈ ladPoly c.idx c.δ) (a : Fin n) {t : ℂ}
    (ht0 : t ≠ 0) (ht : ‖t‖ < c.δ) : Function.update z a t ∈ ladPoly c.idx c.δ := by
  refine ⟨c.update_lt hz.1 a ht, fun b hb => ?_⟩
  by_cases h : b = a
  · subst h; simpa using ht0
  · simpa [Function.update_of_ne h] using hz.2 b hb

/-- The disk of radius `r` as an open set. -/
def ladBall (r : ℝ) : Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

theorem LadChart.slice_hol {z : Fin n → ℂ} (hz : ∀ a, ‖z a‖ < c.δ) (a : Fin n) (U : Opens ℂ)
    (hU : ∀ s ∈ U, ‖s‖ < c.δ) :
    C.IsHolomorphic (F := ℂ) (fun s : U => c.σ (Function.update z a (s : ℂ))) := by
  intro s
  have h1 := c.σ_hol _ (c.update_lt hz a (hU s s.2))
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) (fun s : ℂ => Function.update z a s) s :=
    ((hasFDerivAt_update z (s : ℂ)).differentiableAt).mdifferentiableAt
  have h3 := h1.comp (s : ℂ) h2
  exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.2 h3

theorem LadChart.phi_slice {z : Fin n → ℂ} (hz : z ∈ ladPoly c.idx c.δ) (a : Fin n) {t : ℂ}
    (ht0 : t ≠ 0) (ht : ‖t‖ < c.δ) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun t => ladInt C (c.σ (Function.update z a t))) t := by
  let U : Opens ℂ := ⟨Metric.ball 0 c.δ \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hU : ∀ s ∈ U, ‖s‖ < c.δ := fun s hs => by simpa using hs.1
  have h1 := c.slice_hol hz.1 a U hU
  have h2 : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
      (fun s : U => ladInt C (c.σ (Function.update z a (s : ℂ)))) := by
    rw [ladHol_iff C]
    have : (fun s : U => C.inclusion (ladInt C (c.σ (Function.update z a (s : ℂ))))) =
        fun s : U => c.σ (Function.update z a (s : ℂ)) :=
      funext fun s => ladInt_spec C (c.notMem (c.update_mem hz a s.2.2 (hU s s.2)))
    rw [this]; exact h1
  have htU : t ∈ U := ⟨by simpa using ht, ht0⟩
  exact (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff
    (f := fun t : ℂ => ladInt C (c.σ (Function.update z a t))) (x := (⟨t, htU⟩ : U))).1 (h2 ⟨t, htU⟩)

end LadGeometry

section LadGrowth
open TopologicalSpace
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M} {C : QPCompactification Q}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V] {q : V → M}
  {G : Type*} [Group G] [MulAction G V] {ρ : G →* (Z ≃ᵢ Z)} {u : V → Z}

/-- Growth along a holomorphic disk through the center of a chart with growing slices. -/
theorem ladDisc_of_chart (hqhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ q)
    (hq : IsQuotientCoveringMap q G) (hu : ∀ g x, u (g • x) = ρ g (u x)) (huc : Continuous u)
    (hharm : ∀ (S : Opens ℂ) (φ : S → V), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ →
      ∀ F : ℂ → Z, (∀ z : S, F z = u (φ z)) → IsKSHarmonicLocallyOnComplex S F)
    {x₀ : C.analyticSpace} {n : ℕ} (c : LadChart C x₀ n)
    (hs : ∀ z ∈ ladPoly c.idx c.δ, ∀ a ∈ c.idx,
      LadDiscSL q u (fun t => ladInt C (c.σ (Function.update z a t))))
    (U : Opens ℂ) (h0U : (0 : ℂ) ∈ U) (b : U → C.analyticSpace) (hb : C.IsHolomorphic (F := ℂ) b)
    (hb0 : b ⟨0, h0U⟩ = x₀) (hbi : ∀ s : U, (s : ℂ) ≠ 0 → b s ∉ C.boundary)
    {θ : ℂ → M} (hθ : ∀ s : U, (s : ℂ) ≠ 0 → C.inclusion (θ s) = b s) : LadDiscSL q u θ := by
  classical
  let g : ℂ → Fin n → ℂ := fun s => if h : s ∈ U then c.κ (b ⟨s, h⟩) else 0
  have hg : ∀ s : U, g s = c.κ (b s) := fun s => dite_eq_left s.2
  have hbc : Continuous b :=
    Topology.IsInducing.subtypeVal.continuous_iff.2 hb.continuous
  have hsrc0 : b ⟨0, h0U⟩ ∈ c.src := by rw [hb0]; exact c.center_mem
  have hopen : IsOpen ((Subtype.val : U → ℂ) '' (b ⁻¹' c.src)) :=
    U.isOpen.isOpenMap_subtype_val _ (c.src_open.preimage hbc)
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ h : t ∈ U, b ⟨t, h⟩ ∈ c.src := by
    filter_upwards [hopen.mem_nhds ⟨⟨0, h0U⟩, hsrc0, rfl⟩] with t ht
    obtain ⟨s, hs', rfl⟩ := ht
    exact ⟨s.2, hs'⟩
  have hdisc := ladDiscGrowth hqhol hq hu huc hharm c.δ_pos c.δ_le
    (Φ := fun z => ladInt C (c.σ z)) c.phi_cont
    (fun z hz a _ t ht0 ht => c.phi_slice hz a ht0 ht) hs (g := g)
    (fun a => c.κ_hol U b hb ⟨0, h0U⟩ hsrc0 g (fun s _ => hg s) a)
    (fun a => by
      have := hg ⟨0, h0U⟩
      simp only at this
      rw [this, hb0, c.center_zero]; rfl)
    (fun a ha => by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hev] with t ht ht0 hz
      obtain ⟨h, hmem⟩ := ht
      refine hbi ⟨t, h⟩ ht0 ((c.bdry _ hmem).2 ⟨a, ha, ?_⟩)
      rw [← hg ⟨t, h⟩]; exact hz)
  refine ladDiscSL_congr hdisc ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev] with t ht ht0
  obtain ⟨h, hmem⟩ := ht
  have h1 : g t = c.κ (b ⟨t, h⟩) := hg ⟨t, h⟩
  rw [h1, c.σκ _ hmem, ← hθ ⟨t, h⟩ ht0, ladInt_incl]

/-- Growth along every holomorphic disk through the boundary, from growth along the slices of
charts at the smooth boundary points. -/
theorem ladDisc_boundary (hqhol : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ q)
    (hq : IsQuotientCoveringMap q G) (hu : ∀ g x, u (g • x) = ρ g (u x)) (huc : Continuous u)
    (hharm : ∀ (S : Opens ℂ) (φ : S → V), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) φ →
      ∀ F : ℂ → Z, (∀ z : S, F z = u (φ z)) → IsKSHarmonicLocallyOnComplex S F)
    (B : C.SNCBoundary)
    (hsm : ∀ x₁ : C.analyticSpace, (∃! j : Fin B.numComponents, x₁ ∈ B.component j) →
      ∃ (m : ℕ) (c : LadChart C x₁ m), ∀ z ∈ ladPoly c.idx c.δ, ∀ a ∈ c.idx,
        LadDiscSL q u (fun t => ladInt C (c.σ (Function.update z a t))))
    (U : Opens ℂ) (h0U : (0 : ℂ) ∈ U) (b : U → C.analyticSpace) (hb : C.IsHolomorphic (F := ℂ) b)
    (hb0 : b ⟨0, h0U⟩ ∈ C.boundary) (hbi : ∀ s : U, (s : ℂ) ≠ 0 → b s ∉ C.boundary)
    {θ : ℂ → M} (hθ : ∀ s : U, (s : ℂ) ≠ 0 → C.inclusion (θ s) = b s) : LadDiscSL q u θ := by
  obtain ⟨n, c, hc⟩ := ladChart_snc C B _ hb0
  refine ladDisc_of_chart hqhol hq hu huc hharm c ?_ U h0U b hb rfl hbi hθ
  intro z hz a ha
  have hball : ∀ s ∈ ladBall c.δ, ‖s‖ < c.δ := fun s hs => mem_ball_zero_iff.1 hs
  have h0 : (0 : ℂ) ∈ ladBall c.δ := Metric.mem_ball_self c.δ_pos
  have h0lt := c.update_lt hz.1 a (t := 0) (by simpa using c.δ_pos)
  have hκ := c.κσ _ h0lt
  obtain ⟨m, c', hc'⟩ := hsm (c.σ (Function.update z a 0))
    (hc _ (c.σ_mem _ h0lt) a ha (by rw [hκ]; simp) (fun b hb hba => by
      rw [hκ, Function.update_of_ne hba]; exact hz.2 b hb))
  have hne : ∀ s : ladBall c.δ, (s : ℂ) ≠ 0 →
      c.σ (Function.update z a (s : ℂ)) ∉ C.boundary := fun s hs =>
    c.notMem (c.update_mem hz a hs (hball s s.2))
  exact ladDisc_of_chart hqhol hq hu huc hharm c' hc' (ladBall c.δ) h0
    (fun s => c.σ (Function.update z a (s : ℂ))) (c.slice_hol hz.1 a _ hball) rfl hne
    (fun s hs => ladInt_spec C (hne s hs))

end LadGrowth

/-- A continuous local inverse through an injective analytic curve is analytic. -/
theorem ladAnalytic_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {τ : ℂ → ℂ} {s₀ : ℂ} (hf : AnalyticAt ℂ f (τ s₀))
    (hinj : ∃ O ∈ 𝓝 (τ s₀), Set.InjOn f O)
    (hτc : ∀ᶠ s in 𝓝 s₀, ContinuousAt τ s) (hτne : ∀ᶠ s in 𝓝[≠] s₀, τ s ≠ τ s₀)
    (hd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℂ (fun s => f (τ s)) s) : AnalyticAt ℂ τ s₀ := by
  have hτ0 : ContinuousAt τ s₀ := hτc.self_of_nhds
  have hderiv : ∀ᶠ z in 𝓝[≠] (τ s₀), deriv f z ≠ 0 := by
    rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨O, hO, hinj⟩ := hinj
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
        ((h.and hf.eventually_analyticAt).and hO)
      have hconst : ∀ z ∈ Metric.ball (τ s₀) r, f z = f (τ s₀) := by
        intro z hz
        refine (convex_ball (τ s₀) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := f)
          (fun w hw => ((hball w hw).1.2.differentiableAt).differentiableWithinAt)
          (fun w hw => ?_) hz (Metric.mem_ball_self hr)
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
        ext
        simpa using (hball w hw).1.1
      have hmem : τ s₀ + (r / 2 : ℝ) ∈ Metric.ball (τ s₀) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (half_pos hr)]
        linarith
      have := hinj (hball _ hmem).2 (hball _ (Metric.mem_ball_self hr)).2 (hconst _ hmem)
      have h2 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using this
      have h3 : (r / 2 : ℝ) = 0 := by exact_mod_cast h2
      linarith
    · exact h
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hτ0
  have h1 : ∀ᶠ s in 𝓝[≠] s₀, deriv f (τ s) ≠ 0 := by
    have ht : Filter.Tendsto τ (𝓝[≠] s₀) (𝓝[≠] (τ s₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hτ0.tendsto.mono_left nhdsWithin_le_nhds, hτne⟩
    exact ht.eventually hderiv
  have h2 : ∀ᶠ s in 𝓝[≠] s₀, AnalyticAt ℂ f (τ s) :=
    nhdsWithin_le_nhds (hτ0.eventually hf.eventually_analyticAt)
  filter_upwards [h1, h2, nhdsWithin_le_nhds hτc, nhdsWithin_le_nhds hd] with s hs1 hs2 hs3 hs4
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℂ (deriv f (τ s)) (norm_ne_zero_iff.2 hs1)
  have hℓ0 : ℓ (deriv f (τ s)) ≠ 0 := by
    rw [hℓ]
    simpa using hs1
  have hg : HasStrictDerivAt (fun z => ℓ (f z)) (ℓ (deriv f (τ s))) (τ s) :=
    ℓ.hasStrictFDerivAt.comp_hasStrictDerivAt (τ s) hs2.hasStrictDerivAt
  have hleft := hg.eventually_left_inverse hℓ0
  have hinvd : DifferentiableAt ℂ (hg.localInverse _ _ _ hℓ0) (ℓ (f (τ s))) :=
    (hg.to_localInverse hℓ0).hasDerivAt.differentiableAt
  have hcomp : DifferentiableAt ℂ (fun s' => hg.localInverse _ _ _ hℓ0 (ℓ (f (τ s')))) s :=
    hinvd.comp s (ℓ.differentiableAt.comp s hs4)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hs3.eventually hleft] with s' hs'
  exact hs'.symm

section LadCurveDisk
open TopologicalSpace
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ⊤ T] {n : ℕ}

/-- The unit disk without its center. -/
def ladPunc : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ < 1}

theorem ladPunc_open : IsOpen ladPunc :=
  (isOpen_ne_fun continuous_id continuous_const).inter (isOpen_lt continuous_norm continuous_const)

/-- The coordinate of a disk on a curve, valued in the compact completion. -/
def ladTau (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R) (θ : ℂ → M)
    (s : ℂ) : T := by
  classical
  exact if h : θ s ∈ R then (e.symm ⟨θ s, h⟩ : T) else (Classical.arbitrary T)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] in
theorem ladTau_eq (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R) {θ : ℂ → M}
    {s : ℂ} (h : θ s ∈ R) : ladTau S e θ s = (e.symm ⟨θ s, h⟩ : T) := dite_eq_left h

theorem ladRegular_open (S : PuncturedRiemannSurface T n) : IsOpen S.regularSet :=
  (Set.finite_range S.puncture).isClosed.isOpen_compl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] in
theorem ladTau_continuousOn (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R)
    {θ : ℂ → M} (hR : ∀ s ∈ ladPunc, θ s ∈ R) (hc : ContinuousOn θ ladPunc) :
    ContinuousOn (ladTau S e θ) ladPunc := by
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  have h1 : Continuous (fun s : ladPunc => (e.symm ⟨θ s, hR s s.2⟩ : T)) :=
    continuous_subtype_val.comp (e.symm.continuous.comp (hc.subtype_mk _))
  exact h1.congr (fun s => (ladTau_eq S e (hR s s.2)).symm)

set_option maxHeartbeats 800000 in
theorem ladTau_hol (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R)
    (hhol : ∃ f : T → M, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f S.regularSet ∧
      ∀ x : S.carrier, f x = (e x : M))
    {θ : ℂ → M} (hR : ∀ s ∈ ladPunc, θ s ∈ R)
    (hθ : ∀ s ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) θ s)
    (hinj : Set.InjOn θ ladPunc) {s₀ : ℂ} (hs₀ : s₀ ∈ ladPunc) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (ladTau S e θ) s₀ := by
  obtain ⟨f, hf, hfe⟩ := hhol
  set τ := ladTau S e θ with hτdef
  have hreg : ∀ s ∈ ladPunc, τ s ∈ S.regularSet := fun s hs => by
    rw [hτdef, ladTau_eq S e (hR s hs)]; exact (e.symm ⟨θ s, hR s hs⟩).2
  have hfτ : ∀ s ∈ ladPunc, f (τ s) = θ s := fun s hs => by
    rw [hτdef, ladTau_eq S e (hR s hs), hfe]; simp
  have hfinj : Set.InjOn f S.regularSet := by
    intro x hx y hy hxy
    have h1 : (e ⟨x, hx⟩ : M) = e ⟨y, hy⟩ := by rw [← hfe ⟨x, hx⟩, ← hfe ⟨y, hy⟩]; exact hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext h1))
  have hτc : ∀ s ∈ ladPunc, ContinuousAt τ s := fun s hs =>
    (ladTau_continuousOn S e hR
      (fun s hs => (hθ s hs).continuousAt.continuousWithinAt)).continuousAt (ladPunc_open.mem_nhds hs)
  have hregO := ladRegular_open S
  have hfd : ∀ x ∈ S.regularSet, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f x := fun x hx =>
    (hf x hx).mdifferentiableAt (hregO.mem_nhds hx)
  set t₀ := τ s₀ with ht₀
  have ht₀r : t₀ ∈ S.regularSet := hreg s₀ hs₀
  let c := extChartAt 𝓘(ℂ, ℂ) t₀
  let c' := extChartAt 𝓘(ℂ, E) (f t₀)
  rw [mdifferentiableAt_iff_target]
  refine ⟨hτc s₀ hs₀, ?_⟩
  have hsrcO : IsOpen c.source := isOpen_extChartAt_source t₀
  have hsrcO' : IsOpen c'.source := isOpen_extChartAt_source (f t₀)
  have hz₀ : c.symm (c t₀) = t₀ := c.left_inv (mem_extChartAt_source t₀)
  -- the domain where all chart expressions are valid
  have hdom : ∀ᶠ z in 𝓝 (c t₀), z ∈ c.target ∧ c.symm z ∈ S.regularSet ∧ f (c.symm z) ∈ c'.source := by
    have h1 : c.target ∈ 𝓝 (c t₀) := extChartAt_target_mem_nhds t₀
    have h2 : ContinuousAt c.symm (c t₀) := continuousAt_extChartAt_symm t₀
    have h3 : ContinuousAt (fun z => f (c.symm z)) (c t₀) := by
      refine ContinuousAt.comp (g := f) (f := c.symm) ?_ h2
      rw [hz₀]; exact (hfd t₀ ht₀r).continuousAt
    have h4 : ∀ᶠ z in 𝓝 (c t₀), c.symm z ∈ S.regularSet :=
      h2.eventually (by rw [hz₀]; exact hregO.mem_nhds ht₀r)
    have h5 : ∀ᶠ z in 𝓝 (c t₀), f (c.symm z) ∈ c'.source :=
      h3.eventually (by
        change ∀ᶠ y in 𝓝 (f (c.symm (c t₀))), y ∈ c'.source
        rw [hz₀]; exact extChartAt_source_mem_nhds (f t₀))
    filter_upwards [h1, h4, h5] with z a b d using ⟨a, b, d⟩
  have hsnear : ∀ᶠ s in 𝓝 s₀, s ∈ ladPunc ∧ τ s ∈ c.source ∧ θ s ∈ c'.source := by
    have h1 := (hτc s₀ hs₀).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) t₀)
    have h2 : ∀ᶠ s in 𝓝 s₀, θ s ∈ c'.source :=
      (hθ s₀ hs₀).continuousAt.eventually (by
        rw [← hfτ s₀ hs₀]; exact extChartAt_source_mem_nhds (f t₀))
    filter_upwards [ladPunc_open.mem_nhds hs₀, h1, h2] with s a b d using ⟨a, b, d⟩
  have key := ladAnalytic_of_comp (f := fun z => c' (f (c.symm z))) (τ := fun s => c (τ s))
    (s₀ := s₀) (by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hdom.eventually_nhds] with z hz
      obtain ⟨h1, h2, h3⟩ := hz.self_of_nhds
      have k1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm z :=
        (mdifferentiableOn_extChartAt_symm z h1).mdifferentiableAt
          (by filter_upwards [hz] with w hw using hw.1)
      have k2 := (hfd _ h2).comp z k1
      have k3 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c' (f (c.symm z)) :=
        mdifferentiableAt_extChartAt (by simpa [c'] using h3)
      exact (k3.comp z k2).differentiableAt)
    ⟨_, hdom, fun z hz w hw hzw => by
      have h1 := (c'.injOn hz.2.2 hw.2.2 hzw)
      exact c.symm.injOn hz.1 hw.1 (hfinj hz.2.1 hw.2.1 h1)⟩
    (by
      filter_upwards [hsnear] with s hs
      exact ContinuousAt.comp (g := c) (continuousAt_extChartAt' (I := 𝓘(ℂ, ℂ)) hs.2.1) (hτc s hs.1))
    (by
      filter_upwards [nhdsWithin_le_nhds hsnear, self_mem_nhdsWithin] with s hs hne heq
      have h1 := c.injOn hs.2.1 (mem_extChartAt_source t₀) heq
      refine hne (hinj hs.1 hs₀ ?_)
      rw [← hfτ s hs.1, ← hfτ s₀ hs₀, h1])
    (by
      filter_upwards [hsnear.eventually_nhds] with s hs'
      have hs := hs'.self_of_nhds
      have h1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c' (θ s) :=
        mdifferentiableAt_extChartAt (by simpa [c'] using hs.2.2)
      have h2 : DifferentiableAt ℂ (fun s => c' (θ s)) s :=
        (h1.comp s (hθ s hs.1)).differentiableAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hs'] with w hw
      change c' (f (c.symm (c (τ w)))) = c' (θ w)
      rw [c.left_inv hw.2.1, hfτ w hw.1])
  exact key.differentiableAt.mdifferentiableAt

/-- Near the puncture of a disk approaching the boundary, its curve coordinate leaves every
compact set, hence enters the coordinate disks of the punctures. -/
theorem ladTau_disks [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification Q) (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R)
    {θ : ℂ → M} (hR : ∀ s ∈ ladPunc, θ s ∈ R) {y₁ : C.analyticSpace} (hy₁ : y₁ ∈ C.boundary)
    (hlim : Filter.Tendsto (fun s => C.inclusion (θ s)) (𝓝[≠] 0) (𝓝 y₁)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ladPunc ∧ ∃ j, ladTau S e θ s ∈ S.disk j r := by
  have hdiskO : ∀ j, IsOpen (S.disk j r) := fun j =>
    (S.coordinate j).isOpen_inter_preimage Metric.isOpen_ball
  let K : Set T := (⋃ j, S.disk j r)ᶜ
  have hKc : IsCompact K := (isOpen_iUnion hdiskO).isClosed_compl.isCompact
  have hKr : K ⊆ S.regularSet := by
    rintro x hx ⟨j, rfl⟩
    refine hx (Set.mem_iUnion.2 ⟨j, S.puncture_mem j, ?_⟩)
    change S.coordinate j (S.puncture j) ∈ Metric.ball (0 : ℂ) r
    rw [S.centered j]; exact Metric.mem_ball_self hr
  let K' : Set S.carrier := Subtype.val ⁻¹' K
  have hK'c : IsCompact K' := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    rwa [Subtype.image_preimage_val, Set.inter_eq_self_of_subset_right hKr]
  let L : Set C.analyticSpace := (fun x : S.carrier => C.inclusion (e x : M)) '' K'
  have hLc : IsCompact L := hK'c.image
    ((ladIncl_open C).continuous.comp (continuous_subtype_val.comp e.continuous))
  have hy : y₁ ∉ L := by
    rintro ⟨x, -, rfl⟩
    exact ladIncl_not_mem C _ hy₁
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.inclusion (θ s) ∉ L :=
    hlim.eventually (hLc.isClosed.isOpen_compl.mem_nhds hy)
  have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ladPunc := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs hne
    exact ⟨hne, mem_ball_zero_iff.1 hs⟩
  filter_upwards [h1, h2] with s hs1 hs2
  refine ⟨hs2, ?_⟩
  by_contra hcon
  refine hs1 ⟨e.symm ⟨θ s, hR s hs2⟩, ?_, by simp⟩
  change (e.symm ⟨θ s, hR s hs2⟩ : T) ∈ K
  rw [← ladTau_eq S e (hR s hs2)]
  intro h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
  exact hcon ⟨j, hj⟩

theorem ladPuncturedBall_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected {s : ℂ | s ≠ 0 ∧ ‖s‖ < r} := by
  have h : {s : ℂ | s ≠ 0 ∧ ‖s‖ < r} =
      (fun s : ℂ => Complex.exp (-s)) '' {s : ℂ | -Real.log r < s.re} := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨-Complex.log z, ?_, by simp [Complex.exp_log h0]⟩
      change -Real.log r < (-Complex.log z).re
      rw [Complex.neg_re, Complex.log_re]
      exact neg_lt_neg (Real.log_lt_log (norm_pos_iff.2 h0) h1)
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      have hs' : -Real.log r < s.re := hs
      rw [Complex.norm_exp, Complex.neg_re, ← Real.lt_log_iff_exp_lt hr]
      linarith
  rw [h]
  exact (ladHalf_convex _).isPreconnected.image _ (by fun_prop)

/-- The curve coordinate of a disk approaching the boundary converges to one puncture. -/
theorem ladTau_puncture [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification Q) (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R)
    {θ : ℂ → M} (hR : ∀ s ∈ ladPunc, θ s ∈ R) (hc : ContinuousOn θ ladPunc)
    {y₁ : C.analyticSpace} (hy₁ : y₁ ∈ C.boundary)
    (hlim : Filter.Tendsto (fun s => C.inclusion (θ s)) (𝓝[≠] 0) (𝓝 y₁)) :
    ∃ j, ∀ r : ℝ, 0 < r → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ladTau S e θ s ∈ S.disk j r := by
  have h1 := ladTau_disks C S e hR hy₁ hlim one_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h1
  obtain ⟨r₀, hr₀, h1⟩ := h1
  let D : Set ℂ := {s : ℂ | s ≠ 0 ∧ ‖s‖ < r₀}
  have hD : ∀ s ∈ D, s ∈ ladPunc ∧ ∃ j, ladTau S e θ s ∈ S.disk j 1 := fun s hs =>
    h1 s (mem_ball_zero_iff.2 hs.2) hs.1
  have hdiskO : ∀ j, IsOpen (S.disk j 1) := fun j =>
    (S.coordinate j).isOpen_inter_preimage Metric.isOpen_ball
  have hdisj : ∀ {i j : Fin n} {x : T} {r r' : ℝ}, x ∈ S.disk i r → x ∈ S.disk j r' → i = j := by
    intro i j x r r' hi hj
    by_contra hne
    exact Set.disjoint_left.1 (S.disjoint_sources hne) hi.1 hj.1
  have hDconn : IsPreconnected D := ladPuncturedBall_preconnected hr₀
  have hs₀ : ((r₀ / 2 : ℝ) : ℂ) ∈ D := by
    refine ⟨by exact_mod_cast (half_pos hr₀).ne', ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr₀)]
    linarith
  obtain ⟨-, j, hj⟩ := hD _ hs₀
  have hcont : ContinuousOn (ladTau S e θ) D :=
    (ladTau_continuousOn S e hR hc).mono (fun s hs => (hD s hs).1)
  have himg : IsPreconnected (ladTau S e θ '' D) := hDconn.image _ hcont
  have hsub : ladTau S e θ '' D ⊆ S.disk j 1 := by
    refine himg.subset_left_of_subset_union (hdiskO j)
      (isOpen_iUnion fun i : {i // i ≠ j} => hdiskO i) ?_ ?_ ⟨_, ⟨_, hs₀, rfl⟩, hj⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'
      exact i.2 (hdisj hi hx)
    · rintro x ⟨s, hs, rfl⟩
      obtain ⟨-, i, hi⟩ := hD s hs
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩)
  refine ⟨j, fun r hr => ?_⟩
  have hDn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ D := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with s hs hne
    exact ⟨hne, mem_ball_zero_iff.1 hs⟩
  filter_upwards [ladTau_disks C S e hR hy₁ hlim hr, hDn] with s hs hsD
  obtain ⟨-, i, hi⟩ := hs
  have := hdisj hi (hsub ⟨s, hsD, rfl⟩)
  exact this ▸ hi

/-- Holomorphic extension of the curve coordinate over the puncture. -/
theorem ladTau_extend [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    (C : QPCompactification Q) (S : PuncturedRiemannSurface T n) {R : Set M} (e : S.carrier ≃ₜ R)
    (hhol : ∃ f : T → M, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f S.regularSet ∧
      ∀ x : S.carrier, f x = (e x : M))
    {θ : ℂ → M} (hR : ∀ s ∈ ladPunc, θ s ∈ R)
    (hθ : ∀ s ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) θ s)
    (hinj : Set.InjOn θ ladPunc) {y₁ : C.analyticSpace} (hy₁ : y₁ ∈ C.boundary)
    (hlim : Filter.Tendsto (fun s => C.inclusion (θ s)) (𝓝[≠] 0) (𝓝 y₁)) :
    ∃ (j : Fin n) (F : GrowthDisc → T),
      (letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
       MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) F) ∧
      F curveGrowthOrigin = S.puncture j ∧
      ∀ a : LocalMonodromyDisc 1, F (growthDiscInclusion a) = ladTau S e θ (a : ℂ) := by
  classical
  obtain ⟨j, hj⟩ := ladTau_puncture C S e hR
    (fun s hs => (hθ s hs).continuousAt.continuousWithinAt) hy₁ hlim
  let F' : ℂ → T := Function.update (ladTau S e θ) 0 (S.puncture j)
  have hF'0 : F' 0 = S.puncture j := Function.update_self _ _ _
  have hF'ne : ∀ s : ℂ, s ≠ 0 → F' s = ladTau S e θ s := fun s hs => Function.update_of_ne hs _ _
  have hF'hol : ∀ s ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F' s := by
    intro s hs
    refine (ladTau_hol S e hhol hR hθ hinj hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs.1] with w hw using hF'ne w hw
  have hPn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ladPunc := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs hne
    exact ⟨hne, mem_ball_zero_iff.1 hs⟩
  have hnear : ∀ r : ℝ, 0 < r → ∀ᶠ s in 𝓝 (0 : ℂ), F' s ∈ S.disk j r := by
    intro r hr
    have h := hj r hr
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with s hs
    by_cases h0 : s = 0
    · subst h0
      rw [hF'0]
      refine ⟨S.puncture_mem j, ?_⟩
      change S.coordinate j (S.puncture j) ∈ Metric.ball (0 : ℂ) r
      rw [S.centered j]; exact Metric.mem_ball_self hr
    · rw [hF'ne s h0]; exact hs h0
  let g : ℂ → ℂ := fun s => S.coordinate j (F' s)
  have hg0 : g 0 = 0 := by change S.coordinate j (F' 0) = 0; rw [hF'0, S.centered j]
  have hgc : ContinuousAt g 0 := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [hnear ε hε] with s hs
    rw [hg0]; exact hs.2
  have hsrcO : IsOpen (S.coordinate j).source := (S.coordinate j).open_source
  have hgd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g s := by
    filter_upwards [hPn, nhdsWithin_le_nhds (hnear 1 one_pos)] with s hs hs'
    have h1 := (S.holomorphic j _ hs'.1).mdifferentiableAt (hsrcO.mem_nhds hs'.1)
    exact (h1.comp s (hF'hol s hs)).differentiableAt
  have hga := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgd hgc
  have hF'z : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F' 0 := by
    have h0t : g 0 ∈ (S.coordinate j).target := by
      rw [hg0, S.target_eq j]; exact Metric.mem_ball_self one_pos
    have h1 := (S.inverse_holomorphic j _ h0t).mdifferentiableAt
      ((S.coordinate j).open_target.mem_nhds h0t)
    refine (h1.comp (0 : ℂ) hga.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hnear 1 one_pos] with s hs
    exact ((S.coordinate j).left_inv hs.1).symm
  refine ⟨j, fun z => F' z, ?_, hF'0, fun a => hF'ne a a.2.2⟩
  refine curveGrowthDisk_subtype_holomorphic (O := curveGrowthDiscOpen) (U := Metric.ball 0 1)
    Metric.isOpen_ball subset_rfl (fun s hs => ?_)
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  by_cases h0 : s = 0
  · subst h0; exact hF'z
  · exact hF'hol s ⟨h0, mem_ball_zero_iff.1 hs⟩

end LadCurveDisk

section LadCurveGrowth
open TopologicalSpace
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {Q : SmoothQuasiProjectiveStructure E M}
  {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ⊤ T] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation T Z n}
  {W : Type*} [EMetricSpace W] [SimplyConnectedSpace W]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) W]
  [ChartedSpace ℂ W] [IsManifold (𝓘(ℝ, ℂ)) 1 W]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
  [RiemannianBundle (fun x : W => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : W => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) W]

theorem ladLogExp_conj {s : ℂ} (hs : s ∈ {s : ℂ | 0 < s.re}) :
    (starRingEnd ℂ) s ∈ diskHalfCylinder 1 := by
  rw [ladMemHalf, diskProto_log_one]
  simpa using hs

theorem ladLogExp_val {s : ℂ} (h : (starRingEnd ℂ) s ∈ diskHalfCylinder 1) :
    (curveGrowthLogExp ⟨(starRingEnd ℂ) s, h⟩ : ℂ) = Complex.exp (-s) := by
  change Complex.exp (⟨-((starRingEnd ℂ) s).re, ((starRingEnd ℂ) s).im⟩ : ℂ) = _
  congr 1

/-- Growth along a disk on a curve approaching the boundary. -/
theorem ladCurve_growth (C : QPCompactification Q) {U : PuncturedSurfaceCover A W}
    (h : PuncturedSurfaceSection U) (hh : h.HasSublogarithmicGrowth) {R : Set M}
    (e : A.surface.carrier ≃ₜ R)
    (hhol : ∃ f : T → M, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f A.surface.regularSet ∧
      ∀ x : A.surface.carrier, f x = (e x : M))
    {V : Type*} [TopologicalSpace V] {q : V → M} {u : V → Z} (L : C(W, V))
    (hL : ∀ y, q (L y) = (e (U.projection y) : M)) (hLu : ∀ y, u (L y) = h.toFun y)
    {θ : ℂ → M} (hR : ∀ s ∈ ladPunc, θ s ∈ R)
    (hθ : ∀ s ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) θ s)
    (hinj : Set.InjOn θ ladPunc) {y₁ : C.analyticSpace} (hy₁ : y₁ ∈ C.boundary)
    (hlim : Filter.Tendsto (fun s => C.inclusion (θ s)) (𝓝[≠] 0) (𝓝 y₁)) :
    LadDiscSL q u θ := by
  classical
  obtain ⟨j, F, hF, hF0, hFa⟩ := ladTau_extend C A.surface e hhol hR hθ hinj hy₁ hlim
  have hpunc : ∀ a : LocalMonodromyDisc 1, (a : ℂ) ∈ ladPunc := fun a =>
    ⟨a.2.2, mem_ball_zero_iff.1 a.2.1⟩
  obtain ⟨k, B, T₀, φ, hk, hB, hφc, hφ⟩ := curveGrowthDisk_puncture_param A.surface j hF hF0
    (fun a => by
      rw [hFa a, ladTau_eq A.surface e (hR _ (hpunc a))]
      exact (e.symm _).2)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let zz : {s : ℂ | max T₀ 0 < s.re} → diskHalfCylinder 1 := fun s =>
    ⟨(starRingEnd ℂ) (s : ℂ), ladLogExp_conj
      (show (0 : ℝ) < (s : ℂ).re from
        lt_of_le_of_lt (le_max_right T₀ 0) (show max T₀ 0 < (s : ℂ).re from s.2))⟩
  have hzzc : Continuous zz :=
    (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  have hzzT : ∀ s, T₀ < (zz s).1.re := fun s => by
    have h1 : max T₀ 0 < (s : ℂ).re := s.2
    simpa [zz] using lt_of_le_of_lt (le_max_left _ _) h1
  let β : ℂ → V := fun s => if hs : s ∈ {s : ℂ | max T₀ 0 < s.re} then
    L (U.diskLift j (φ (zz ⟨s, hs⟩))) else L (U.diskLift j curveDiskBaseLift)
  have hβ : ∀ s (hs : s ∈ {s : ℂ | max T₀ 0 < s.re}), β s = L (U.diskLift j (φ (zz ⟨s, hs⟩))) :=
    fun s hs => dite_eq_left hs
  refine ⟨max T₀ 0, β, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun s => L (U.diskLift j (φ (zz s)))) :=
      L.continuous.comp ((U.diskLift j).continuous.comp (hφc.comp_continuous hzzc hzzT))
    exact h1.congr (fun s => (hβ s.1 s.2).symm)
  · intro s hs
    rw [hβ s hs, hL, U.diskLift_projects]
    obtain ⟨h1, -, -⟩ := hφ (zz ⟨s, hs⟩) (hzzT ⟨s, hs⟩)
    rw [hFa, ladTau_eq A.surface e (hR _ (hpunc _))] at h1
    rw [Subtype.ext h1, e.apply_symm_apply]
    change θ (curveGrowthLogExp (zz ⟨s, hs⟩) : ℂ) = _
    rw [ladLogExp_val]
  · have hP : ∃ P : Z, True := ⟨h.toFun (U.diskLift j curveDiskBaseLift), trivial⟩
    obtain ⟨P, -⟩ := hP
    refine ladSL_of_exists (P := P) fun B' ε hε => ?_
    have hkB : 0 < (k : ℝ) + B := by linarith
    obtain ⟨T₂, hT₂⟩ := curveDiskGrowth_strip (h.restrictDisk j) (hh j) P (k * |B'| + B)
      (ε / (k + B)) (div_pos hε hkB)
    refine ⟨max (max T₀ 0 + 1) (max 1 (|T₂| + B)), fun s hs him => ?_⟩
    have hs0 : s ∈ {s : ℂ | max T₀ 0 < s.re} := by
      change max T₀ 0 < s.re
      linarith [(le_max_left _ _).trans hs]
    have hs1 : 1 ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    have hs2 : |T₂| + B ≤ s.re := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    obtain ⟨-, h2, h3⟩ := hφ (zz ⟨s, hs0⟩) (hzzT ⟨s, hs0⟩)
    have hre : (zz ⟨s, hs0⟩).1.re = s.re := by simp [zz]
    have him' : (zz ⟨s, hs0⟩).1.im = -s.im := by simp [zz]
    rw [hre, abs_le] at h2
    rw [him', abs_neg] at h3
    have h4 := hT₂ (φ (zz ⟨s, hs0⟩)) (by nlinarith [le_abs_self T₂, h2.1])
      (h3.trans (by nlinarith [him.trans (le_abs_self B')]))
    beta_reduce
    rw [hβ s hs0, hLu]
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hkB]
    nlinarith [h2.2, mul_le_mul_of_nonneg_left hs1 hB]

end LadCurveGrowth

section LadPullback
variable {G B F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, Nonempty (P b)] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (C : Set B)

theorem ladPullback_mk_aux (x : C) (y : B) (hy : (subvarietyInclusion C) x = y) (p : P y) (v : F)
    (w : TauCeti.AssociatedBundle G P F y)
    (h : w = (hy ▸ TauCeti.AssociatedBundle.pullbackEquiv (G := G) (P := P) (F := F)
      (subvarietyInclusion C) x
      (TauCeti.AssociatedBundle.mk G (P := (subvarietyInclusion C : C → B) *ᵖ P)
        (hy ▸ p : P ((subvarietyInclusion C) x)) v) : TauCeti.AssociatedBundle G P F y)) :
    w = TauCeti.AssociatedBundle.mk G p v := by
  subst hy
  rw [h]
  exact TauCeti.AssociatedBundle.pullbackEquiv_mk (subvarietyInclusion C) x p v

theorem ladPullback_mk (x : B) (hx : x ∈ C) (p : P x) (v : F) :
    TauCeti.AssociatedBundle.pullbackEquiv (G := G) (P := P) (F := F) (subvarietyInclusion C) ⟨x, hx⟩
      (TauCeti.AssociatedBundle.mk G (P := (subvarietyInclusion C : C → B) *ᵖ P) p v) =
      TauCeti.AssociatedBundle.mk G p v := by
  apply ladPullback_mk_aux C ⟨x, hx⟩ x rfl p v
  rfl

end LadPullback

set_option maxHeartbeats 1600000 in
/-- Value of a curve section in the ambient fiber, in the frame of the chosen lift. -/
theorem ladAmbient_value
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    {b : M} {g : ℕ} [Fact (2 ≤ g)] {ρ : FundamentalGroup M b →* MappingClassGroup g}
    {T W : CurveIndex Q → Type*} {n : CurveIndex Q → ℕ}
    [(c : CurveIndex Q) → TopologicalSpace (T c)] [(c : CurveIndex Q) → T2Space (T c)]
    [(c : CurveIndex Q) → CompactSpace (T c)] [(c : CurveIndex Q) → ConnectedSpace (T c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (T c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℂ, ℂ)) ⊤ (T c)]
    [(c : CurveIndex Q) → EMetricSpace (W c)] [(c : CurveIndex Q) → SimplyConnectedSpace (W c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (W c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℝ, ℂ)) 1 (W c)]
    [(c : CurveIndex Q) → MeasurableSpace (W c)] [(c : CurveIndex Q) → BorelSpace (W c)]
    [(c : CurveIndex Q) → SecondCountableTopology (W c)]
    [(c : CurveIndex Q) → RiemannianBundle (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsContinuousRiemannianBundle ℂ (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsRiemannianManifold (𝓘(ℝ, ℂ)) (W c)]
    {A : (c : CurveIndex Q) → PuncturedSurfaceRepresentation (T c) (Completion (TeichmullerSpace g)) (n c)}
    [(c : CurveIndex Q) → MulAction (FundamentalGroup (A c).surface.carrier (A c).basepoint) (W c)]
    (D : (c : CurveIndex Q) → CurveHarmonicModel Q c.val ((mcgCompletionAction g).comp ρ) (A c))
    (U : (c : CurveIndex Q) → PuncturedSurfaceCover (A c) (W c))
    (hmetric : ∀ (c : CurveIndex Q) (x : W c), ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let d := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : W c => extChartAt (𝓘(ℂ, ℂ)) ((U c).projection x : T c) ((U c).projection y : T c)) x
        inner ℝ v w = s * inner ℝ (d v) (d w))
    (hdeck : ∀ (c : CurveIndex Q) (γ : FundamentalGroup (A c).surface.carrier (A c).basepoint),
      Isometry (fun x : W c => γ • x))
    {V : Type} [TopologicalSpace V] {q : V → M}
    [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
    {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
    [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
    (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
    [PrincipalBundle (FundamentalGroup M b) P]
    (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V) (heP : ∀ a, q (eP a) = a.proj)
    (L : (c : CurveIndex Q) → ContinuousMap (W c) V)
    (hL : ∀ c z, q (L c z) = ((D c).identify ((U c).projection z) : M))
    (c : CurveIndex Q) (h : CurveHarmonicSections (D c) (U c)) (y : W c)
    (hz : (U c).projection y ∈ ({(D c).identify.symm ⟨((D c).identify ((U c).projection y) : M),
      ((D c).identify ((U c).projection y)).2⟩} : Set _)) :
    let r := (mcgCompletionAction g).comp ρ
    letI := pullbackCoverRepresentationAction r
    letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
      ⟨continuous_prod_of_discrete_left.mpr (fun γ => (r γ).isometry.continuous)⟩
    ∃ p : P ((D c).identify ((U c).projection y) : M),
      eP ⟨((D c).identify ((U c).projection y) : M), p⟩ = L c y ∧
      curveAmbientHarmonicValue D U hneP eP heP L hL c h
        ⟨((D c).identify ((U c).projection y) : M), ((D c).identify ((U c).projection y)).2⟩
        ⟨y, hz⟩ =
      TauCeti.AssociatedBundle.mk (FundamentalGroup M b) p (h.val.toFun y) := by
  intro r
  letI := pullbackCoverRepresentationAction r
  letI : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
    ⟨continuous_prod_of_discrete_left.mpr (fun γ => (r γ).isometry.continuous)⟩
  letI := hneP
  let F : TotalSpace Unit (fun _ : W c => Unit) → TotalSpace (FundamentalGroup M b) P :=
    fun a => eP.symm (L c a.proj)
  have hF : ∀ a, (F a).proj = ((D c).identify ((U c).projection a.proj) : M) := fun a =>
    (heP (eP.symm (L c a.proj))).symm.trans (by simpa using hL c a.proj)
  refine ⟨pullbackCoverFrameMap
    (fun y : W c => ((D c).identify ((U c).projection y) : M)) F hF y (), ?_, ?_⟩
  · have := pullbackCoverFrameMap_mk
      (fun y : W c => ((D c).identify ((U c).projection y) : M)) F hF y ()
    exact (congrArg eP this).trans (eP.apply_symm_apply _)
  · unfold curveAmbientHarmonicValue
    dsimp only
    have e1 : ((U c).fiberEquiv ⟨y, hz⟩) (curveHarmonicEvaluation (D c) (U c)
        ⟨((D c).identify ((U c).projection y) : M), ((D c).identify ((U c).projection y)).2⟩ h) =
        h.val.toFun y := rfl
    generalize ((U c).fiberEquiv ⟨y, hz⟩) (curveHarmonicEvaluation (D c) (U c)
        ⟨((D c).identify ((U c).projection y) : M), ((D c).identify ((U c).projection y)).2⟩ h) = w
      at e1 ⊢
    subst e1
    generalize h.val.toFun y = w
    generalize pullbackCoverFrameMap (fun y : W c => ((D c).identify ((U c).projection y) : M))
      F hF y () = p
    apply ladPullback_mk

set_option maxHeartbeats 1600000 in
/-- The glued section restricts to the harmonic section of each test curve. -/
theorem ladGlued_curve
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    {b : M} {g : ℕ} [Fact (2 ≤ g)] {ρ : FundamentalGroup M b →* MappingClassGroup g}
    {T W : CurveIndex Q → Type*} {n : CurveIndex Q → ℕ}
    [(c : CurveIndex Q) → TopologicalSpace (T c)] [(c : CurveIndex Q) → T2Space (T c)]
    [(c : CurveIndex Q) → CompactSpace (T c)] [(c : CurveIndex Q) → ConnectedSpace (T c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (T c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℂ, ℂ)) ⊤ (T c)]
    [(c : CurveIndex Q) → EMetricSpace (W c)] [(c : CurveIndex Q) → SimplyConnectedSpace (W c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (W c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℝ, ℂ)) 1 (W c)]
    [(c : CurveIndex Q) → MeasurableSpace (W c)] [(c : CurveIndex Q) → BorelSpace (W c)]
    [(c : CurveIndex Q) → SecondCountableTopology (W c)]
    [(c : CurveIndex Q) → RiemannianBundle (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsContinuousRiemannianBundle ℂ (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsRiemannianManifold (𝓘(ℝ, ℂ)) (W c)]
    {A : (c : CurveIndex Q) → PuncturedSurfaceRepresentation (T c) (Completion (TeichmullerSpace g)) (n c)}
    [(c : CurveIndex Q) → MulAction (FundamentalGroup (A c).surface.carrier (A c).basepoint) (W c)]
    (D : (c : CurveIndex Q) → CurveHarmonicModel Q c.val ((mcgCompletionAction g).comp ρ) (A c))
    (U : (c : CurveIndex Q) → PuncturedSurfaceCover (A c) (W c))
    (hmetric : ∀ (c : CurveIndex Q) (x : W c), ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let d := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : W c => extChartAt (𝓘(ℂ, ℂ)) ((U c).projection x : T c) ((U c).projection y : T c)) x
        inner ℝ v w = s * inner ℝ (d v) (d w))
    (hdeck : ∀ (c : CurveIndex Q) (γ : FundamentalGroup (A c).surface.carrier (A c).basepoint),
      Isometry (fun x : W c => γ • x))
    {V : Type} [TopologicalSpace V] {q : V → M}
    [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
    {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
    [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
    (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
    [PrincipalBundle (FundamentalGroup M b) P]
    (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V) (heP : ∀ a, q (eP a) = a.proj)
    (L : (c : CurveIndex Q) → ContinuousMap (W c) V)
    (hL : ∀ c z, q (L c z) = ((D c).identify ((U c).projection z) : M))
    [SimplyConnectedSpace V] [MulAction (FundamentalGroup M b) V]
    (hq : IsQuotientCoveringMap q (FundamentalGroup M b)) (v : q ⁻¹' {b})
    (hend : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
    (haP : ∀ x (a : P x) (γ : FundamentalGroup M b), eP ⟨x, op γ • a⟩ = γ⁻¹ • eP ⟨x, a⟩)
    (Λ : Finset (FundamentalGroup M b)) (hΛ : Subgroup.closure (Λ : Set (FundamentalGroup M b)) = ⊤)
    (hproper : IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hΛ)
    (hbase : ∀ c, L c (U c).baseLift.val =
      (hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (D c).basePath.symm) v : V))
    (K : QPCompactification Q) (B : K.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E)
    (c : CurveIndex Q) (y : W c) :
    curveGluedSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase K B hn
        (L c y) =
      (curveUltrafilterSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper
        hbase c).val.toFun y := by
  have hz : (U c).projection y ∈ ({(D c).identify.symm ⟨((D c).identify ((U c).projection y) : M),
      ((D c).identify ((U c).projection y)).2⟩} : Set _) :=
    ((D c).identify.symm_apply_apply ((U c).projection y)).symm
  obtain ⟨p, hp, hval⟩ := ladAmbient_value D U hmetric hdeck hneP eP heP L hL c
    (curveUltrafilterSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper
      hbase c) y hz
  have key := curveGluedSection_restrict D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ
    hproper hbase K B hn c _ ((D c).identify ((U c).projection y)).2 ⟨y, hz⟩ p
  rw [hp] at key
  let r := (mcgCompletionAction g).comp ρ
  let _ := pullbackCoverRepresentationAction r
  have _ : ContinuousSMul (FundamentalGroup M b) (Completion (TeichmullerSpace g)) :=
    ⟨continuous_prod_of_discrete_left.mpr (fun γ => (r γ).isometry.continuous)⟩
  have _ := hneP
  exact (TauCeti.AssociatedBundle.mk_bijective (G := FundamentalGroup M b) (P := P)
    (F := Completion (TeichmullerSpace g)) p).injective (key.trans hval)

section LadBertini
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

/-- The twisting sheaf of the quotient presentation is the tautological one. -/
theorem ladTwist_iso (N : ℕ) :
    Nonempty ((bertiniAmbientTwist N ((1 : ℕ) : ℤ)).obj ≅ (projectiveSpaceTwistingOne ℂ N).obj) := by
  have h : ∃ (g : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (N + 1) → ℂ) →+*ᵍ
      bertiniAmbientGrading N) (hg : _),
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℂ (Fin (N + 1)))).inv = Proj.map g hg :=
    ⟨_, _, Proj.mapIso_inv _ _ _ _⟩
  obtain ⟨g, hg, h⟩ := h
  rw [projectiveSpaceTwistingOne_def, h]
  have hIso : IsIso (Proj.pullbackTwistingSheafMap g hg ((1 : ℕ) : ℤ)) :=
    TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap g hg ((1 : ℕ) : ℤ)
  exact ⟨(@asIso _ _ _ _ _ hIso).symm⟩

theorem ladTwist_veryAmple (C : QPCompactification Q) : (C.bertiniTwist 1).IsVeryAmple ℂ := by
  obtain ⟨e₀⟩ := ladTwist_iso C.N
  let e : bertiniAmbientTwist C.N ((1 : ℕ) : ℤ) ≅ projectiveSpaceTwistingOne ℂ C.N :=
    ObjectProperty.isoMk _ e₀
  rw [InvertibleSheaf.isVeryAmple_iff_exists_iso]
  exact ⟨C.N, C.embedding, inferInstance, inferInstance,
    ⟨(InvertibleSheaf.pullback C.embedding).mapIso e⟩⟩

/-- Complex points are determined by their scheme points. -/
theorem ladPoint_injective {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] {p q : QPComplexPoint X} (h : p.point = q.point) :
    p = q := by
  refine (pointEquivClosedPoint (X ↘ Spec (.of ℂ))).injective (Subtype.ext ?_)
  exact h

theorem ladPoint_exists {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ p : QPComplexPoint X, p.point = x := by
  refine ⟨(pointEquivClosedPoint (X ↘ Spec (.of ℂ))).symm ⟨x, hx⟩, ?_⟩
  exact congrArg Subtype.val
    ((pointEquivClosedPoint (X ↘ Spec (.of ℂ))).apply_symm_apply ⟨x, hx⟩)

theorem ladPoint_closed {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (p : QPComplexPoint X) :
    IsClosed ({p.point} : Set X) :=
  (pointEquivClosedPoint (X ↘ Spec (.of ℂ)) p).2

/-- The complex points of a closed subscheme are those supported on its image. -/
theorem ladPoints_range {Y X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (i : Y ⟶ X) [IsClosedImmersion i] [hi : Scheme.Hom.IsOver i (Spec (.of ℂ))]
    (q : QPComplexPoint X) :
    q ∈ Set.range (QPComplexPoint.map i) ↔ q.point ∈ Set.range i := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.point, rfl⟩
  · rintro ⟨y, hy⟩
    have hyc : IsClosed ({y} : Set Y) := by
      have h1 := (ladPoint_closed q).preimage i.continuous
      convert h1 using 1
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hy]
      exact ⟨fun h => h ▸ rfl, fun h => i.isClosedEmbedding.injective h⟩
    obtain ⟨p, hp⟩ := ladPoint_exists hyc
    refine ⟨p, ladPoint_injective ?_⟩
    change i p.point = q.point
    rw [hp, hy]

theorem ladDivisor_mem (C : QPCompactification Q) (I : C.Xbar_alg.IdealSheafData)
    (q : QPComplexPoint C.Xbar_alg) :
    C.kappa q ∈ C.divisorAnalyticPoints I ↔ q.point ∈ I.support := by
  letI : I.subscheme.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))⟩
  letI : Scheme.Hom.IsOver I.subschemeι (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
  have h := ladPoints_range I.subschemeι q
  rw [Scheme.IdealSheafData.range_subschemeι] at h
  rw [← SetLike.mem_coe, ← h]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, C.kappa.injective hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg C.kappa hy⟩

theorem ladDivisor_iSup (C : QPCompactification Q) {ι : Type*} (I : ι → C.Xbar_alg.IdealSheafData) :
    C.divisorAnalyticPoints (⨆ i, I i) = ⋂ i, C.divisorAnalyticPoints (I i) := by
  ext y
  obtain ⟨q, rfl⟩ := C.kappa.surjective y
  rw [ladDivisor_mem, Set.mem_iInter]
  simp only [ladDivisor_mem]
  simp

end LadBertini

section LadDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

/-- The inverse of an intrinsic submanifold chart is holomorphic into projective space. -/
theorem ladIntrinsic_symm_hol {N : ℕ} {Y : Set (Projectivization ℂ (Fin (N + 1) → ℂ))}
    (c : QPProjectiveSubmanifoldChart N Y) {w : Fin c.dim → ℂ} (hw : w ∈ c.intrinsic.target) :
    MDifferentiableAt 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, Fin N → ℂ)
      (fun w => (c.intrinsic.symm w).val) w := by
  classical
  let ι : (Fin c.dim → ℂ) → (Fin N → ℂ) := fun w j => if h : (j : ℕ) < c.dim then w ⟨j, h⟩ else 0
  have hU : ∀ w ∈ c.intrinsic.target, (c.intrinsic.symm w).val ∈ c.U := by
    intro w hw
    have := c.intrinsic.map_target hw
    rwa [c.intrinsic_source] at this
  have hι : ∀ w (hw : w ∈ c.intrinsic.target),
      ι w = (c.flatten ⟨(c.intrinsic.symm w).val, hU w hw⟩).val := by
    intro w hw
    funext j
    by_cases h : (j : ℕ) < c.dim
    · have h1 := c.intrinsic_apply (c.intrinsic.symm w) (hU w hw) ⟨j, h⟩
      rw [c.intrinsic.right_inv hw] at h1
      simp only [ι, h, dite_true]
      exact h1
    · simp only [ι, h, dite_false]
      exact ((c.flatten_zero ⟨(c.intrinsic.symm w).val, hU w hw⟩).1
        (c.intrinsic.symm w).2 j (not_lt.1 h)).symm
  have hιV : ∀ w ∈ c.intrinsic.target, ι w ∈ c.V := fun w hw => by
    rw [hι w hw]; exact (c.flatten _).2
  let g : (Fin N → ℂ) → Projectivization ℂ (Fin (N + 1) → ℂ) := fun v =>
    if h : v ∈ c.V then (c.flatten.symm ⟨v, h⟩).val else (c.intrinsic.symm w).val
  have hg : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) g (ι w) := by
    have h1 : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ)
        (g ∘ (Subtype.val : c.V → Fin N → ℂ)) ⟨ι w, hιV w hw⟩ := by
      have h2 : g ∘ (Subtype.val : c.V → Fin N → ℂ) = Subtype.val ∘ c.flatten.symm := by
        funext v
        exact dite_eq_left v.2
      rw [h2]
      exact ((contMDiff_subtype_val (n := ⊤)).comp c.flatten.symm.contMDiff).mdifferentiableAt
        (by simp)
    exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 h1
  have hιd : Differentiable ℂ ι := by
    rw [differentiable_pi]
    intro j
    by_cases h : (j : ℕ) < c.dim
    · simp only [ι, h, dite_true]; fun_prop
    · simp only [ι, h, dite_false]; fun_prop
  refine (hg.comp w hιd.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [c.intrinsic.open_target.mem_nhds hw] with w' hw'
  change _ = g (ι w')
  have h3 : g (ι w') = (c.flatten.symm ⟨ι w', hιV w' hw'⟩).val := dite_eq_left (hιV w' hw')
  rw [h3]
  have h4 : (⟨ι w', hιV w' hw'⟩ : c.V) =
      c.flatten ⟨(c.intrinsic.symm w').val, hU w' hw'⟩ := Subtype.ext (hι w' hw')
  rw [h4, c.flatten.symm_apply_apply]

theorem ladDim_chart (C : QPCompactification Q) (hs : C.IsSmooth) (m : M)
    (c : QPProjectiveSubmanifoldChart C.N (qpProjectiveZeroLocus C.equations))
    (hc : C.inclusion m ∈ c.intrinsic.source) : c.dim = Module.finrank ℂ E := by
  let ψ₁ : M → (Fin c.dim → ℂ) := fun x => c.intrinsic (C.inclusion x)
  let ψ₂ : (Fin c.dim → ℂ) → M := fun w => ladInt C (c.intrinsic.symm w)
  have hincl : C.IsHolomorphic (F := E) C.inclusion := C.interior_holomorphic
  obtain ⟨hcont, h1⟩ := (qpSmoothProjective_holomorphic_iff C hs (F := E) C.inclusion).2 hincl
  have hsO : IsOpen (C.inclusion ⁻¹' c.intrinsic.source) := c.intrinsic.open_source.preimage hcont
  have hψ₁ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin c.dim → ℂ) ψ₁ m :=
    (h1 c m hc).mdifferentiableAt (hsO.mem_nhds hc)
  have hrange : IsOpen (Set.range C.inclusion) := (ladIncl_open C).isOpen_range
  let O : Opens (Fin c.dim → ℂ) :=
    ⟨c.intrinsic.target ∩ c.intrinsic.symm ⁻¹' Set.range C.inclusion,
      c.intrinsic.isOpen_inter_preimage_symm hrange⟩
  have hw₀ : ψ₁ m ∈ O := by
    refine ⟨c.intrinsic.map_source hc, ?_⟩
    change c.intrinsic.symm (c.intrinsic (C.inclusion m)) ∈ Set.range C.inclusion
    rw [c.intrinsic.left_inv hc]; exact ⟨m, rfl⟩
  have hO : ∀ w ∈ O, C.inclusion (ψ₂ w) = c.intrinsic.symm w := fun w hw =>
    ladInt_spec C (fun h => h hw.2)
  have hψ₂ : MDifferentiableAt 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) ψ₂ (ψ₁ m) := by
    have h2 : MDifferentiable 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) (fun w : O => ψ₂ w) := by
      rw [C.interior_test_holomorphic (F := Fin c.dim → ℂ)]
      intro w
      have h3 := ladIntrinsic_symm_hol c w.2.1
      have h4 := (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (x := w)).2 h3
      refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => ?_)
      exact congrArg Subtype.val (hO w' w'.2)
    exact (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (f := ψ₂)
      (x := (⟨ψ₁ m, hw₀⟩ : O))).1 (h2 ⟨ψ₁ m, hw₀⟩)
  have h21 : ∀ x ∈ C.inclusion ⁻¹' c.intrinsic.source, ψ₂ (ψ₁ x) = x := by
    intro x hx
    change ladInt C (c.intrinsic.symm (c.intrinsic (C.inclusion x))) = x
    rw [c.intrinsic.left_inv hx, ladInt_incl]
  have h12 : ∀ w ∈ O, ψ₁ (ψ₂ w) = w := by
    intro w hw
    change c.intrinsic (C.inclusion (ψ₂ w)) = w
    rw [hO w hw, c.intrinsic.right_inv hw.1]
  have hd1 : (mfderiv 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) ψ₂ (ψ₁ m)).comp
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin c.dim → ℂ) ψ₁ m) = ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp m hψ₂ hψ₁, ← mfderiv_id (I := 𝓘(ℂ, E)) (x := m)]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hsO.mem_nhds hc] with x hx using h21 x hx
  have hψ₁' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin c.dim → ℂ) ψ₁ (ψ₂ (ψ₁ m)) := by
    rw [h21 m hc]; exact hψ₁
  have hd2 : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin c.dim → ℂ) ψ₁ (ψ₂ (ψ₁ m))).comp
      (mfderiv 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) ψ₂ (ψ₁ m)) = ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp (ψ₁ m) hψ₁' hψ₂,
      ← mfderiv_id (I := 𝓘(ℂ, Fin c.dim → ℂ)) (x := ψ₁ m)]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [O.isOpen.mem_nhds hw₀] with w hw using h12 w hw
  rw [h21 m hc] at hd2
  have e : E ≃ₗ[ℂ] (Fin c.dim → ℂ) := LinearEquiv.ofLinearMap
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin c.dim → ℂ) ψ₁ m).toLinearMap
    (mfderiv 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) ψ₂ (ψ₁ m)).toLinearMap
    (LinearMap.ext fun v => congrArg (fun f => f v) hd2)
    (LinearMap.ext fun v => congrArg (fun f => f v) hd1)
  have := e.finrank_eq
  simpa using this.symm

theorem ladIrreducible (C : QPCompactification Q) : IrreducibleSpace C.Xbar_alg := by
  have h1 : IrreducibleSpace Q.X_alg := inferInstance
  have h2 : DenseRange C.j := C.denseCompactification.obj.j.denseRange
  have h3 : IsIrreducible (Set.range C.j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Q.X_alg).image _ C.j.continuous.continuousOn
  have h4 := h3.closure
  rw [h2.closure_range] at h4
  exact { toPreirreducibleSpace := ⟨h4.2⟩, toNonempty := h4.1.to_subtype.map Subtype.val }

/-- The compactification has the dimension of the manifold. -/
theorem ladDim (C : QPCompactification Q) (hs : C.IsSmooth) :
    topologicalKrullDim (C.Xbar_alg : Type) = Module.finrank ℂ E := by
  obtain ⟨m⟩ : Nonempty M := inferInstance
  obtain ⟨c, hcU, hdim⟩ := qpSmoothProjective_submanifold C hs (C.inclusion m)
  have hsrc : C.inclusion m ∈ c.intrinsic.source := by rw [c.intrinsic_source]; exact hcU
  have := ladIrreducible C
  let p : QPComplexPoint C.Xbar_alg := C.kappa.symm (C.inclusion m)
  have hcl : IsClosed ({p.point} : Set C.Xbar_alg) := ladPoint_closed p
  rw [← TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (C.Xbar_alg ↘ Spec (.of ℂ)) hcl, ← hdim, ladDim_chart C hs m c hsrc]

end LadDimension

section LadConnected
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

theorem ladFiber_image {T A : Type*} [TopologicalSpace T] [TopologicalSpace A]
    {F₁ F₂ marks : Set A} (φ : F₁ → A) (hφ : Continuous φ) (hF : ∀ z, φ z ∈ F₂)
    (hm : ∀ z, φ z ∈ marks ↔ (z : A) ∈ marks) (hsurj : ∀ y ∈ F₂, ∃ z, φ z = y)
    (h : IsConnected (F₁ \ marks)) : IsConnected (F₂ \ marks) := by
  have h1 : IsConnected {z : F₁ | (z : A) ∉ marks} := by
    have himg : (Subtype.val : F₁ → A) '' {z : F₁ | (z : A) ∉ marks} = F₁ \ marks := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨hy, hy'⟩; exact ⟨⟨y, hy⟩, hy', rfl⟩
    rw [← himg] at h
    exact ⟨h.nonempty.of_image, (Topology.IsInducing.subtypeVal.isPreconnected_image).1 h.2⟩
  have h2 := h1.image φ hφ.continuousOn
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, rfl⟩ := hsurj y hy
    exact ⟨z, fun hz => hy' ((hm z).2 hz), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hF z, fun h => hz ((hm z).1 h)⟩

/-- Connectedness of the unmarked part of the fiber is locally constant in a trivial family. -/
theorem ladFiber_locallyConstant {T A : Type} [TopologicalSpace T] [TopologicalSpace A]
    {fiber : T → Set A} {marks : Set A} (h : BertiniMarkedLocallyTrivial fiber marks) :
    IsLocallyConstant (fun t => IsConnected (fiber t \ marks)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  obtain ⟨U, htU, e, he⟩ := h.2 t
  refine ⟨U, U.isOpen, htU, fun t' ht' => propext ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · refine ladFiber_image (T := T) (F₁ := fiber t') (F₂ := fiber t)
      (fun y => ((e ⟨(⟨t', ht'⟩, y.1), y.2⟩).2 : A)) ?_ (fun y => (e _).2.2) (fun y => ?_) ?_ hc
    · refine continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp ?_))
      exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    · exact ((he ⟨(⟨t', ht'⟩, y.1), y.2⟩).2).symm
    · intro z hz
      have h1 := e.apply_symm_apply (⟨t', ht'⟩, ⟨z, hz⟩)
      have h2 := (he (e.symm (⟨t', ht'⟩, ⟨z, hz⟩))).1
      rw [h1] at h2
      refine ⟨⟨(e.symm (⟨t', ht'⟩, ⟨z, hz⟩)).1.2, ?_⟩, ?_⟩
      · have h3 := (e.symm (⟨t', ht'⟩, ⟨z, hz⟩)).2
        rw [← h2] at h3; exact h3
      · have h4 : (⟨(⟨t', ht'⟩, (e.symm (⟨t', ht'⟩, ⟨z, hz⟩)).1.2), by
            have h3 := (e.symm (⟨t', ht'⟩, ⟨z, hz⟩)).2
            rw [← h2] at h3; exact h3⟩ : {p : U × A // p.2 ∈ fiber p.1.1}) =
            e.symm (⟨t', ht'⟩, ⟨z, hz⟩) := Subtype.ext (Prod.ext h2 rfl)
        change ((e ⟨(⟨t', ht'⟩, (e.symm (⟨t', ht'⟩, ⟨z, hz⟩)).1.2), _⟩).2 : A) = z
        rw [h4, h1]
  · have hfst : ∀ z : fiber t, (e.symm (⟨t', ht'⟩, z)).1.1 = ⟨t', ht'⟩ := by
      intro z
      have h1 := e.apply_symm_apply (⟨t', ht'⟩, z)
      have h2 := (he (e.symm (⟨t', ht'⟩, z))).1
      rw [h1] at h2
      exact h2.symm
    refine ladFiber_image (T := T) (F₁ := fiber t) (F₂ := fiber t')
      (fun z => (e.symm (⟨t', ht'⟩, z)).1.2) ?_ (fun z => ?_) (fun z => ?_) ?_ hc
    · exact continuous_snd.comp (continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_const.prodMk continuous_id)))
    · have h3 := (e.symm (⟨t', ht'⟩, z)).2
      rw [hfst z] at h3; exact h3
    · have h4 := (he (e.symm (⟨t', ht'⟩, z))).2
      rw [e.apply_symm_apply] at h4
      exact h4
    · intro y hy
      refine ⟨(e ⟨(⟨t', ht'⟩, y), hy⟩).2, ?_⟩
      have h5 : (⟨t', ht'⟩, (e ⟨(⟨t', ht'⟩, y), hy⟩).2) = e ⟨(⟨t', ht'⟩, y), hy⟩ :=
        Prod.ext (he ⟨(⟨t', ht'⟩, y), hy⟩).1.symm rfl
      rw [h5, e.symm_apply_apply]

/-- A segment between two tuples meets the bad locus of a Zariski open set in a finite set. -/
theorem ladZariski_path {V : Type} [AddCommGroup V] [Module ℂ V] {r m : ℕ}
    (b : Module.Basis (Fin m) ℂ V) {U : Set (Fin r → Projectivization ℂ V)}
    (hU : BertiniTupleZariskiOpen b U) (s₀ s₁ : Fin r → {v : V // v ≠ 0})
    (h₀ : (fun i => Projectivization.mk' ℂ (s₀ i)) ∈ U) :
    Set.Finite {c : ℂ | ¬ ∃ h : ∀ i, (1 - c) • (s₀ i).1 + c • (s₁ i).1 ≠ 0,
      (fun i => Projectivization.mk' ℂ ⟨_, h i⟩) ∈ U} := by
  obtain ⟨P, hP⟩ := hU
  obtain ⟨F, hF, hF0⟩ := (hP s₀).1 h₀
  let g : Fin r × Fin m → Polynomial ℂ := fun ij =>
    (1 - Polynomial.X) * Polynomial.C (b.equivFun (s₀ ij.1).1 ij.2) +
      Polynomial.X * Polynomial.C (b.equivFun (s₁ ij.1).1 ij.2)
  let p : Polynomial ℂ := MvPolynomial.aeval g F
  have hp : ∀ c : ℂ, p.eval c =
      MvPolynomial.eval (fun ij => b.equivFun ((1 - c) • (s₀ ij.1).1 + c • (s₁ ij.1).1) ij.2) F := by
    intro c
    have h1 := MvPolynomial.comp_aeval_apply (φ := Polynomial.aeval (R := ℂ) c) (f := g) F
    rw [Polynomial.coe_aeval_eq_eval] at h1
    change Polynomial.eval c (MvPolynomial.aeval g F) = _
    rw [h1]
    have h2 := RingHom.congr_fun
      (MvPolynomial.coe_aeval_eq_eval (fun i => Polynomial.eval c (g i))) F
    have h3 : (fun i => Polynomial.eval c (g i)) =
        fun ij => b.equivFun ((1 - c) • (s₀ ij.1).1 + c • (s₁ ij.1).1) ij.2 := by
      funext ij
      simp [g]
      ring
    rw [← h3]
    exact h2
  have hp0 : p ≠ 0 := by
    intro h
    apply hF0
    have := hp 0
    rw [h] at this
    simpa using this.symm
  have hfin1 : Set.Finite {c : ℂ | p.IsRoot c} := Polynomial.finite_setOfPred_isRoot hp0
  have hfin2 : Set.Finite (⋃ i, {c : ℂ | (1 - c) • (s₀ i).1 + c • (s₁ i).1 = 0}) := by
    refine Set.finite_iUnion fun i => Set.Subsingleton.finite ?_
    intro c hc d hd
    have hc' : (1 - c) • (s₀ i).1 + c • (s₁ i).1 = 0 := hc
    have hd' : (1 - d) • (s₀ i).1 + d • (s₁ i).1 = 0 := hd
    by_contra hne
    have h2 : (c - d) • ((s₁ i).1 - (s₀ i).1) = 0 := by
      have : (c - d) • ((s₁ i).1 - (s₀ i).1) =
          ((1 - c) • (s₀ i).1 + c • (s₁ i).1) - ((1 - d) • (s₀ i).1 + d • (s₁ i).1) := by module
      rw [this, hc', hd', sub_zero]
    have h3 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
    rw [sub_eq_zero.1 h3, ← add_smul] at hc'
    simp only [sub_add_cancel, one_smul] at hc'
    exact (s₀ i).2 hc'
  refine (hfin1.union hfin2).subset fun c hc => ?_
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  refine hc ⟨fun i hi => hcon.2 (Set.mem_iUnion.2 ⟨i, hi⟩), ?_⟩
  exact (hP _).2 ⟨F, hF, fun h => hcon.1 ((hp c).trans h)⟩

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

/-- All good Bertini curves have connected interior as soon as one of them does. -/
theorem ladGood_connected (C : QPCompactification Q) (B : C.SNCBoundary)
    (L : InvertibleSheaf C.Xbar_alg) (hL : L.IsVeryAmple ℂ) (hn : 2 ≤ Module.finrank ℂ E)
    (k : ℕ) (hk : 3 ≤ k) {t₀ t₁ : C.BertiniTuples L k} (h₀ : t₀ ∈ C.bertiniGoodTuples B L k)
    (h₁ : t₁ ∈ C.bertiniGoodTuples B L k)
    (hc : IsConnected (C.bertiniCurve (L := L) (k := k) t₀ \ C.boundary)) :
    IsConnected (C.bertiniCurve (L := L) (k := k) t₁ \ C.boundary) := by
  obtain ⟨m, b, hb⟩ := C.bertiniGoodTuples_zariskiOpen B L hL hn k hk
  letI : TopologicalSpace (BertiniSections (L.tensorPow k)) :=
    TopologicalSpace.induced b.equivFun inferInstance
  have hloc := ladFiber_locallyConstant (C.bertini_family_locally_trivial B L hL hn k hk b)
  let s₀ : Fin (Module.finrank ℂ E - 1) → {v : BertiniSections (L.tensorPow k) // v ≠ 0} :=
    fun i => ⟨(t₀ i).rep, (t₀ i).rep_nonzero⟩
  let s₁ : Fin (Module.finrank ℂ E - 1) → {v : BertiniSections (L.tensorPow k) // v ≠ 0} :=
    fun i => ⟨(t₁ i).rep, (t₁ i).rep_nonzero⟩
  have hs₀ : (fun i => Projectivization.mk' ℂ (s₀ i)) = t₀ :=
    funext fun i => Projectivization.mk_rep (t₀ i)
  have hs₁ : (fun i => Projectivization.mk' ℂ (s₁ i)) = t₁ :=
    funext fun i => Projectivization.mk_rep (t₁ i)
  have hfin := ladZariski_path b hb s₀ s₁ (by rw [hs₀]; exact h₀)
  let Λ : Set ℂ := {c : ℂ | ∃ h : ∀ i, (1 - c) • (s₀ i).1 + c • (s₁ i).1 ≠ 0,
      (fun i => Projectivization.mk' ℂ ⟨_, h i⟩) ∈ C.bertiniGoodTuples B L k}
  have hΛ : IsPathConnected Λ := by
    have h := hfin.countable.isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    have h2 : {c : ℂ | ¬ ∃ h : ∀ i, (1 - c) • (s₀ i).1 + c • (s₁ i).1 ≠ 0,
      (fun i => Projectivization.mk' ℂ ⟨_, h i⟩) ∈ C.bertiniGoodTuples B L k}ᶜ = Λ := by
      ext c; exact not_not
    rwa [h2] at h
  have : PreconnectedSpace Λ := isPreconnected_iff_preconnectedSpace.1 hΛ.isConnected.isPreconnected
  let γ : Λ → ↥(C.bertiniGoodTuples B L k) := fun c =>
    ⟨fun i => Projectivization.mk' ℂ ⟨_, c.2.choose i⟩, c.2.choose_spec⟩
  have hbc : Continuous (b.equivFun : BertiniSections (L.tensorPow k) → (Fin m → ℂ)) :=
    continuous_induced_dom
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Projectivization.continuous_mk'.comp (Continuous.subtype_mk ?_ _)
    rw [continuous_induced_rng]
    have : (b.equivFun ∘ fun c : Λ => (1 - (c : ℂ)) • (s₀ i).1 + (c : ℂ) • (s₁ i).1) =
        fun c : Λ => (1 - (c : ℂ)) • b.equivFun (s₀ i).1 + (c : ℂ) • b.equivFun (s₁ i).1 := by
      funext c
      simp only [Function.comp, map_add, map_smul]
    rw [this]
    fun_prop
  have hlc := hloc.comp_continuous hγ
  have h0Λ : (0 : ℂ) ∈ Λ := by
    refine ⟨fun i => by simpa using (s₀ i).2, ?_⟩
    have : (fun i => Projectivization.mk' ℂ (⟨(1 - (0 : ℂ)) • (s₀ i).1 + (0 : ℂ) • (s₁ i).1,
        by simpa using (s₀ i).2⟩ : {v : BertiniSections (L.tensorPow k) // v ≠ 0})) = t₀ := by
      rw [← hs₀]; funext i; congr 1; apply Subtype.ext; simp
    rw [this]; exact h₀
  have h1Λ : (1 : ℂ) ∈ Λ := by
    refine ⟨fun i => by simpa using (s₁ i).2, ?_⟩
    have : (fun i => Projectivization.mk' ℂ (⟨(1 - (1 : ℂ)) • (s₀ i).1 + (1 : ℂ) • (s₁ i).1,
        by simpa using (s₁ i).2⟩ : {v : BertiniSections (L.tensorPow k) // v ≠ 0})) = t₁ := by
      rw [← hs₁]; funext i; congr 1; apply Subtype.ext; simp
    rw [this]; exact h₁
  have hγ0 : (γ ⟨0, h0Λ⟩).1 = t₀ := by
    rw [← hs₀]; funext i
    change Projectivization.mk' ℂ _ = Projectivization.mk' ℂ _
    congr 1; apply Subtype.ext; simp
  have hγ1 : (γ ⟨1, h1Λ⟩).1 = t₁ := by
    rw [← hs₁]; funext i
    change Projectivization.mk' ℂ _ = Projectivization.mk' ℂ _
    congr 1; apply Subtype.ext; simp
  have hfinal := hlc.apply_eq_of_preconnectedSpace ⟨0, h0Λ⟩ ⟨1, h1Λ⟩
  simp only [Function.comp] at hfinal
  rw [hγ0, hγ1] at hfinal
  exact hfinal ▸ hc

end LadConnected

section LadMember
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

/-- Restriction of a closed subvariety of the compactification to the open model. -/
def ladRestrict (C : QPCompactification Q) (R : ClosedSubvariety C.Xbar_alg) :
    ClosedSubvariety Q.X_alg :=
  ⟨Over.mk (pullback.snd R.ι C.j),
    isReduced_of_isOpenImmersion (pullback.fst R.ι C.j),
    inferInstanceAs (IsClosedImmersion (pullback.snd R.ι C.j))⟩

theorem ladRestrict_points (C : QPCompactification Q) (R : ClosedSubvariety C.Xbar_alg) (x : M) :
    Q.iota x ∈ (ladRestrict C R).complexPoints ↔
      C.inclusion x ∈ C.kappa '' R.complexPoints := by
  constructor
  · rintro ⟨p, hp⟩
    let p' : Spec (.of ℂ) ⟶ pullback R.ι C.j := p.val
    have hp' : p' ≫ pullback.snd R.ι C.j = (Q.iota x).val := congrArg Subtype.val hp
    have hpp : p' ≫ (pullback.snd R.ι C.j ≫ (Q.X_alg ↘ Spec (.of ℂ))) = 𝟙 _ := p.property
    have hj : C.j ≫ (C.Xbar_alg ↘ Spec (.of ℂ)) = Q.X_alg ↘ Spec (.of ℂ) :=
      (Scheme.Hom.isOver_iff _).mp (inferInstance : C.j.IsOver (Spec (.of ℂ)))
    let r : QPComplexPoint R.Z := ⟨p' ≫ pullback.fst R.ι C.j, by
      change (p' ≫ pullback.fst R.ι C.j) ≫ R.ι ≫ (C.Xbar_alg ↘ Spec (.of ℂ)) = 𝟙 _
      rw [Category.assoc, ← Category.assoc (pullback.fst R.ι C.j), pullback.condition,
        Category.assoc, hj]
      exact hpp⟩
    refine ⟨r.map R.ι, ⟨r, rfl⟩, ?_⟩
    refine congrArg C.kappa (Subtype.ext ?_)
    change (p' ≫ pullback.fst R.ι C.j) ≫ R.ι = (Q.iota x).val ≫ C.j
    rw [Category.assoc, pullback.condition, ← Category.assoc, hp']
  · rintro ⟨y, ⟨r, rfl⟩, hy⟩
    have h1 : r.map R.ι = (Q.iota x).map C.j := C.kappa.injective hy
    have h2 : r.val ≫ R.ι = (Q.iota x).val ≫ C.j := congrArg Subtype.val h1
    let p : Spec (.of ℂ) ⟶ pullback R.ι C.j := pullback.lift r.val (Q.iota x).val h2
    have hp : p ≫ pullback.snd R.ι C.j = (Q.iota x).val := pullback.lift_snd _ _ _
    refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
    change p ≫ pullback.snd R.ι C.j ≫ (Q.X_alg ↘ Spec (.of ℂ)) = 𝟙 _
    rw [← Category.assoc, hp]
    exact (Q.iota x).property

theorem ladRestrict_smooth (C : QPCompactification Q) (R : ClosedSubvariety C.Xbar_alg)
    (h : R.IsSmooth) : (ladRestrict C R).IsSmooth := by
  have hj : C.j ≫ (C.Xbar_alg ↘ Spec (.of ℂ)) = Q.X_alg ↘ Spec (.of ℂ) :=
    (Scheme.Hom.isOver_iff _).mp (inferInstance : C.j.IsOver (Spec (.of ℂ)))
  have h1 : Smooth (R.ι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))) := h
  change Smooth (pullback.snd R.ι C.j ≫ (Q.X_alg ↘ Spec (.of ℂ)))
  rw [← hj, ← Category.assoc, ← pullback.condition, Category.assoc]
  infer_instance

/-- A closed subvariety of dimension at most one with infinitely many points has dimension one. -/
theorem ladRestrict_dim (C : QPCompactification Q) (R : ClosedSubvariety C.Xbar_alg)
    (h : R.HasDimension 1) (hinf : (Q.iota ⁻¹' (ladRestrict C R).complexPoints).Infinite) :
    (ladRestrict C R).HasDimension 1 := by
  have hle : topologicalKrullDim ((ladRestrict C R).Z : Type) ≤ 1 := by
    have h1 := (pullback.fst R.ι C.j).isOpenEmbedding.isInducing.topologicalKrullDim_le
    exact h1.trans h.le
  refine le_antisymm hle ?_
  by_contra hlt
  have h0 : topologicalKrullDim ((ladRestrict C R).Z : Type) ≤ 0 := by
    rw [not_le] at hlt
    revert hlt
    generalize topologicalKrullDim ((ladRestrict C R).Z : Type) = a
    induction a using WithBot.recBotCoe with
    | bot => intro _; exact bot_le
    | coe a =>
      intro h
      have h1 : a < 1 := by exact_mod_cast h
      have h2 : a = 0 := ENat.lt_one_iff_eq_zero.1 h1
      rw [h2]; exact le_rfl
  have : LocallyOfFiniteType ((ladRestrict C R).Z ↘ Spec (.of ℂ)) := inferInstance
  have : IsLocallyNoetherian (ladRestrict C R).Z :=
    LocallyOfFiniteType.isLocallyNoetherian ((ladRestrict C R).Z ↘ Spec (.of ℂ))
  have : QuasiCompact ((ladRestrict C R).Z ↘ Spec (.of ℂ)) := inferInstance
  have : CompactSpace (ladRestrict C R).Z :=
    QuasiCompact.compactSpace_of_compactSpace ((ladRestrict C R).Z ↘ Spec (.of ℂ))
  have : IsLocallyArtinian (ladRestrict C R).Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero h0
  have : IsArtinianScheme (ladRestrict C R).Z := {}
  have hfin : Finite (ladRestrict C R).Z := inferInstance
  have hfinp : Finite (QPComplexPoint (ladRestrict C R).Z) :=
    Finite.of_injective (fun p => p.point) (fun p q hpq => ladPoint_injective hpq)
  refine hinf (Set.Finite.preimage Q.iota.injective.injOn ?_)
  exact Set.finite_range _

/-- Good tuples cut out curves in the family of surjective curves. -/
theorem ladMember (C : QPCompactification Q) (B : C.SNCBoundary)
    (hn : 2 ≤ Module.finrank ℂ E) (L : InvertibleSheaf C.Xbar_alg) (k : ℕ)
    (hLk : (L.tensorPow k).IsVeryAmple ℂ) {t : C.BertiniTuples L k}
    (ht : t ∈ C.bertiniGoodTuples B L k)
    (hc : IsConnected (C.bertiniCurve (L := L) (k := k) t \ C.boundary))
    (hinf : (C.inclusion ⁻¹' C.bertiniCurve (L := L) (k := k) t).Infinite) :
    C.inclusion ⁻¹' C.bertiniCurve (L := L) (k := k) t ∈ piOneSurjectiveCurves Q := by
  let s : Fin (Module.finrank ℂ E - 1) → BertiniSections (L.tensorPow k) := fun i => (t i).rep
  have hs : ∀ i, s i ≠ 0 := fun i => (t i).rep_nonzero
  have hSNC : C.IsSNCWithHypersurfaces B (fun i => (L.tensorPow k).zeroLocusIdealSheaf (s i)) := ht.2
  have hd := ladDim C B.smooth
  obtain ⟨hpts, hsm, hdim, -⟩ := C.completeIntersectionCurve_geometry B (Module.finrank ℂ E) hn hd
    (L.tensorPow k) hLk s hs ht.1 hSNC
  have hlef := C.completeIntersectionCurve_lefschetz B (Module.finrank ℂ E) hn hd
    (L.tensorPow k) hLk s hs ht.1 hSNC
  set R := C.completeIntersectionCurve (fun i => (L.tensorPow k).zeroLocusIdealSheaf (s i))
    with hR
  have hcurve : C.kappa '' R.complexPoints = C.bertiniCurve (L := L) (k := k) t := hpts
  have hopen : C.completeIntersectionCurveOpen
      (fun i => (L.tensorPow k).zeroLocusIdealSheaf (s i)) =
      C.inclusion ⁻¹' C.bertiniCurve (L := L) (k := k) t := by
    change C.inclusion ⁻¹' (C.kappa '' R.complexPoints) = _
    rw [hcurve]
  have hA : Q.iota ⁻¹' (ladRestrict C R).complexPoints =
      C.inclusion ⁻¹' C.bertiniCurve (L := L) (k := k) t := by
    ext x
    rw [Set.mem_preimage, ladRestrict_points, hcurve]
    rfl
  refine ⟨?_, ?_, ⟨ladRestrict C R, hA, ladRestrict_smooth C R hsm,
    ladRestrict_dim C R hdim (by rw [hA]; exact hinf)⟩, ?_⟩
  · rw [← hA, ← isOpen_compl_iff]
    have hcl : IsClosed (Set.range (ladRestrict C R).ι) :=
      (ladRestrict C R).ι.isClosedEmbedding.isClosed_range
    have hop := Q.isOpen_preimage ⟨(Set.range (ladRestrict C R).ι)ᶜ, hcl.isOpen_compl⟩
    convert hop using 1
    ext x
    rw [Set.mem_compl_iff, Set.mem_preimage]
    exact not_congr (ladPoints_range (ladRestrict C R).ι (Q.iota x))
  · have hcont : ContinuousOn (ladInt C) (C.bertiniCurve (L := L) (k := k) t \ C.boundary) :=
      (ladInt_continuousOn C).mono fun y hy => hy.2
    have h1 := hc.image (ladInt C) hcont
    convert h1 using 1
    ext x
    constructor
    · intro hx
      exact ⟨C.inclusion x, ⟨hx, ladIncl_not_mem C x⟩, ladInt_incl C x⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      change C.inclusion (ladInt C y) ∈ C.bertiniCurve (L := L) (k := k) t
      rw [ladInt_spec C hy']; exact hy
  · rw [hopen] at hlef
    exact hlef

end LadMember

section LadSmoothPoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}

/-- For a suitable twist, every good Bertini curve with infinite interior is a test curve. -/
theorem ladBertini_family (C : QPCompactification Q) (B : C.SNCBoundary)
    (hn : 2 ≤ Module.finrank ℂ E) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ t ∈ C.bertiniGoodTuples B (C.bertiniTwist 1) k,
      (C.inclusion ⁻¹' C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t).Infinite →
      C.inclusion ⁻¹' C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t ∈
        piOneSurjectiveCurves Q := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨k, t₀, hk, ht₀, hLk, -, -, hmem⟩ := C.exists_open_completeIntersection_through B hn x
  refine ⟨k, hk, fun t ht hinf => ?_⟩
  have hset : C.openDivisor (C.completeIntersectionIdeal
      (L := fun _ => (C.bertiniTwist 1).tensorPow k) (fun i => (t₀ i).rep)) =
      C.inclusion ⁻¹' C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t₀ := by
    change C.inclusion ⁻¹' C.divisorAnalyticPoints (⨆ i, _) = _
    rw [ladDivisor_iSup]
    rfl
  have hc₀ : IsConnected (C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t₀ \ C.boundary) := by
    have h1 : IsConnected (C.inclusion ⁻¹' C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t₀) := by
      rw [← hset]; exact hmem.2.1
    have h2 := h1.image C.inclusion (ladIncl_open C).continuous.continuousOn
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      refine ⟨ladInt C y, ?_, ladInt_spec C hy'⟩
      change C.inclusion (ladInt C y) ∈ C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t₀
      rw [ladInt_spec C hy']; exact hy
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, ladIncl_not_mem C x⟩
  exact ladMember C B hn (C.bertiniTwist 1) k hLk ht
    (ladGood_connected C B (C.bertiniTwist 1) (ladTwist_veryAmple C) hn k hk ht₀ ht hc₀) hinf

theorem ladPunc_infinite : ladPunc.Infinite := by
  have h : ladPunc = {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} := rfl
  refine infinite_of_mem_nhds ((1 / 2 : ℝ) : ℂ) (ladPunc_open.mem_nhds ⟨?_, ?_⟩)
  · exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≠ 0)
  · rw [Complex.norm_real]; norm_num

/-- Growth along the slices of Bertini charts, from growth along test curves. -/
theorem ladSmooth_growth (C : QPCompactification Q) (B : C.SNCBoundary)
    (hn : 2 ≤ Module.finrank ℂ E) {Z V : Type*} [MetricSpace Z] [TopologicalSpace V] {q : V → M}
    {u : V → Z}
    (hcurve : ∀ R ∈ piOneSurjectiveCurves Q, ∀ θ : ℂ → M, (∀ s ∈ ladPunc, θ s ∈ R) →
      (∀ s ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) θ s) → Set.InjOn θ ladPunc →
      ∀ y₁ ∈ C.boundary, Filter.Tendsto (fun s => C.inclusion (θ s)) (𝓝[≠] 0) (𝓝 y₁) →
      LadDiscSL q u θ)
    (x₁ : C.analyticSpace) (hx₁ : ∃! j : Fin B.numComponents, x₁ ∈ B.component j) :
    ∃ (m : ℕ) (c : LadChart C x₁ m), ∀ z ∈ ladPoly c.idx c.δ, ∀ a ∈ c.idx,
      LadDiscSL q u (fun t => ladInt C (c.σ (Function.update z a t))) := by
  obtain ⟨k, hk, hfam⟩ := ladBertini_family C B hn
  obtain ⟨i₀, c, hidx, hδ, hc⟩ := ladChart_bertini C B (C.bertiniTwist 1) (ladTwist_veryAmple C)
    hn k hk x₁ hx₁
  refine ⟨_, c, fun z hz a ha => ?_⟩
  have ha' : a = i₀ := by rw [hidx] at ha; exact Finset.mem_singleton.1 ha
  subst ha'
  obtain ⟨t, ht, hmem⟩ := hc z (fun b => by rw [← hδ]; exact hz.1 b)
  set θ : ℂ → M := fun t => ladInt C (c.σ (Function.update z a t)) with hθdef
  have hlt : ∀ s ∈ ladPunc, ‖s‖ < c.δ := fun s hs => by rw [hδ]; exact hs.2
  have hincl : ∀ s ∈ ladPunc, C.inclusion (θ s) = c.σ (Function.update z a s) := fun s hs =>
    ladInt_spec C (c.notMem (c.update_mem hz a hs.1 (hlt s hs)))
  have hinj : Set.InjOn θ ladPunc := by
    intro s hs s' hs' h
    have h1 : c.σ (Function.update z a s) = c.σ (Function.update z a s') := by
      rw [← hincl s hs, ← hincl s' hs', h]
    have h2 := congrArg c.κ h1
    rw [c.κσ _ (c.update_lt hz.1 a (hlt s hs)), c.κσ _ (c.update_lt hz.1 a (hlt s' hs'))] at h2
    simpa using congrFun h2 a
  have hR : ∀ s ∈ ladPunc,
      θ s ∈ C.inclusion ⁻¹' C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t := fun s hs => by
    rw [Set.mem_preimage, hincl s hs]; exact hmem s hs.2
  have hinf : (C.inclusion ⁻¹' C.bertiniCurve (L := C.bertiniTwist 1) (k := k) t).Infinite :=
    (ladPunc_infinite.image hinj).mono (by rintro _ ⟨s, hs, rfl⟩; exact hR s hs)
  have h0 : ∀ b, ‖Function.update z a 0 b‖ < c.δ :=
    c.update_lt hz.1 a (by simpa using c.δ_pos)
  refine hcurve _ (hfam t ht hinf) θ hR
    (fun s hs => c.phi_slice hz a hs.1 (hlt s hs)) hinj (c.σ (Function.update z a 0)) ?_ ?_
  · rw [c.bdry _ (c.σ_mem _ h0), c.κσ _ h0]
    exact ⟨a, ha, by simp⟩
  · have h1 : ContinuousAt (fun s : ℂ => c.σ (Function.update z a s)) 0 :=
      ContinuousAt.comp (g := c.σ) (f := fun s : ℂ => Function.update z a s) (c.σ_cont h0)
        (by fun_prop)
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs hne
    exact (hincl s ⟨hne, mem_ball_zero_iff.1 hs⟩).symm

end LadSmoothPoint

section LadReflect
open TopologicalSpace
variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]

theorem ladConj_conformal (S : Opens ℂ) : LgConformalOn (fun z : ℂ => (starRingEnd ℂ) z) S where
  inj := fun a _ b _ h => (starRingEnd ℂ).injective h
  loc := fun x _ => by
    have h := (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph x).of_le (m := 1) (by simp)
    exact h
  conf := by
    refine ⟨fun _ => 1, fun x _ => ⟨one_pos, fun v w => ?_⟩⟩
    have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (starRingEnd ℂ) z) x =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      rw [mfderiv_eq_fderiv]
      exact Complex.conjCLE.hasFDerivAt.fderiv
    rw [hd, one_mul]
    exact Complex.conjLIE.inner_map_map v w

/-- Harmonicity is invariant under complex conjugation of the domain. -/
theorem ladConj_harmonic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) ((fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' U)
      (fun z => f ((starRingEnd ℂ) z)) := by
  have key : ∀ (S : Set ℂ) (hS : IsOpen S) (w : ℂ → Z)
      (hw : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) S w),
      ∃ hw' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) ((fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' S)
        (fun z => w ((starRingEnd ℂ) z)), ∀ B ⊆ S,
        ksEnergy 𝓘(ℝ, ℂ) hw' ((fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' B) =
          ksEnergy 𝓘(ℝ, ℂ) hw B := by
    intro S hS w hw
    have himg : ∀ B : Set ℂ, (fun z : ℂ => (starRingEnd ℂ) z) '' B =
        (fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' B := by
      intro B; ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨(starRingEnd ℂ) z, hz, by simp⟩
    obtain ⟨hg, hE⟩ := (ladConj_conformal ⟨S, hS⟩).push (g := fun z => w ((starRingEnd ℂ) z))
      (fun x _ => by simp) hw
    have hopen : IsOpen ((fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' S) :=
      hS.preimage Complex.continuous_conj
    have hsub : (fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' S ⊆
        (fun z : ℂ => (starRingEnd ℂ) z) '' (((⟨S, hS⟩ : Opens ℂ)) : Set ℂ) := (himg S).ge
    refine ⟨lgLocallyFinite_congr hg hopen hsub (fun _ _ => rfl), fun B hB => ?_⟩
    rw [hE B hB, himg B]
    exact lgEnergy_congr_open hg hopen hsub _ (fun _ _ => rfl) (Set.preimage_mono hB)
  let τ : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  refine shellAux_h_transfer hf τ (Equiv.refl Z) continuous_id 1 (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨h1, h2⟩ := key U hU w hw
    exact ⟨h1, fun B hB => by rw [one_mul]; exact h2 B hB⟩
  · obtain ⟨h1, -⟩ := key _ (hU.preimage Complex.continuous_conj) w hw
    have h3 : (fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' ((fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' U) = U := by
      ext z; simp
    rw [h3] at h1
    exact h1

variable {I : Z ≃ᵢ Z}

theorem ladInterior_of_reflect (s : DiskSection 1 I) {F : ℂ → Z}
    (hF : IsKSHarmonicLocallyOnComplex {s : ℂ | 0 < s.re} F)
    (h : ∀ z : ℂ, 0 < z.re → s.ambient z = F ((starRingEnd ℂ) z)) : s.IsInteriorHarmonic := by
  intro p hp
  have hp0 : 0 < p.re := pbn_mem_half.1 hp
  obtain ⟨V, F', hV, hpV, hVs, hFF', hh⟩ := hF ((starRingEnd ℂ) p) (show 0 < ((starRingEnd ℂ) p).re by simpa using hp0)
  refine ⟨(fun z : ℂ => (starRingEnd ℂ) z) ⁻¹' V, fun z => F' ((starRingEnd ℂ) z),
    hV.preimage Complex.continuous_conj, hpV, ?_, ?_, ladConj_harmonic hV hh⟩
  · intro z hz
    have h1 : 0 < ((starRingEnd ℂ) z).re := hVs hz
    exact pbn_mem_half.2 (by simpa using h1)
  · intro z hz
    have h1 : 0 < ((starRingEnd ℂ) z).re := hVs hz
    change F' ((starRingEnd ℂ) z) = s.ambient z
    rw [hFF' hz, h z (by simpa using h1)]

omit [CompleteSpace Z] [IsCATZeroSpace Z] in
theorem ladSublog_of_reflect (s : DiskSection 1 I) {F : ℂ → Z}
    (h : ∀ z : ℂ, 0 < z.re → s.ambient z = F ((starRingEnd ℂ) z)) (hS : LadSL F) :
    s.HasSublogarithmicGrowth := by
  refine ⟨F 0, (curveDiskGrowth_iff_bound s (F 0)).2 fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hS (F 0) (2 * Real.pi) ε hε
  refine ⟨T, fun z hz hsec => ?_⟩
  have hz0 : 0 < z.1.re := pbn_mem_half.1 z.2
  have h1 := h z.1 hz0
  rw [diskProto_ambient_eq s z.2] at h1
  have h2 : s.toFun z = F ((starRingEnd ℂ) z.1) := h1
  rw [h2]
  have h3 := hT ((starRingEnd ℂ) z.1) (by simpa using hz) (by
    have hsec' : z.1.im ∈ Set.Ico 0 (2 * Real.pi) := hsec
    simp only [Complex.conj_im, abs_neg]
    rw [abs_of_nonneg hsec'.1]; exact hsec'.2.le)
  simpa using h3

end LadReflect

section LadLift
variable {G Y : Type*} {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] {p : X → Y}

/-- The lift of a punctured disk in the coordinate `exp (-s)`. -/
def ladBeta {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (l : PuncturedDiskLift f) (s : ℂ) :
    X := by
  classical
  exact if h : 0 < s.re then l.toContinuousMap ⟨-s, by simpa using h⟩ else
    l.toContinuousMap (localMonodromyLogPoint 1 zero_lt_one)

/-- The punctured disk itself, as a total function. -/
def ladTheta (hp : IsQuotientCoveringMap p G) (f : C(LocalMonodromyDisc 1, GrowthQuotient G X))
    (z : ℂ) : Y := by
  classical
  exact if h : z ∈ Metric.ball (0 : ℂ) 1 \ {0} then curveOrbitQuotientDescend hp (f ⟨z, h⟩) else
    curveOrbitQuotientDescend hp (f (localMeridianPoint 1 zero_lt_one))

omit [TopologicalSpace Y] in
theorem ladBeta_eq {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (l : PuncturedDiskLift f)
    {s : ℂ} (h : 0 < s.re) : ladBeta l s = l.toContinuousMap ⟨-s, by simpa using h⟩ := dite_eq_left h

theorem ladTheta_eq (hp : IsQuotientCoveringMap p G)
    (f : C(LocalMonodromyDisc 1, GrowthQuotient G X)) (z : LocalMonodromyDisc 1) :
    ladTheta hp f z = curveOrbitQuotientDescend hp (f z) := dite_eq_left z.2

theorem ladBeta_continuousOn {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)}
    (l : PuncturedDiskLift f) : ContinuousOn (ladBeta l) {s : ℂ | 0 < s.re} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun s : {s : ℂ | 0 < s.re} =>
      l.toContinuousMap ⟨-(s : ℂ), by simpa using (show 0 < (s : ℂ).re from s.2)⟩) :=
    l.toContinuousMap.continuous.comp ((continuous_subtype_val.neg).subtype_mk _)
  exact h1.congr (fun s => (ladBeta_eq l s.2).symm)

theorem ladBeta_proj (hp : IsQuotientCoveringMap p G)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (l : PuncturedDiskLift f) {s : ℂ}
    (h : 0 < s.re) : p (ladBeta l s) = ladTheta hp f (Complex.exp (-s)) := by
  rw [ladBeta_eq l h]
  have h1 := congrFun l.projects ⟨-s, by simpa using h⟩
  have h2 := ladTheta_eq hp f (localMonodromyExp 1 zero_lt_one ⟨-s, by simpa using h⟩)
  change _ = ladTheta hp f ((localMonodromyExp 1 zero_lt_one ⟨-s, by simpa using h⟩ :
    LocalMonodromyDisc 1) : ℂ)
  rw [h2]
  change _ = curveOrbitQuotientDescend hp ((f.comp (localMonodromyExp 1 zero_lt_one)) ⟨-s, _⟩)
  rw [← h1]
  rfl

theorem ladPullback_ambient {Z : Type*} [MetricSpace Z] (hp : IsQuotientCoveringMap p G)
    {ρ : G →* (Z ≃ᵢ Z)} {u : X → Z} (hu : IsRhoEquivariant ρ u)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)} (l : PuncturedDiskLift f) {z : ℂ}
    (hz : 0 < z.re) :
    (l.pullbackSection (curveOrbitQuotientCover hp) ρ hu).ambient z =
      u (ladBeta l ((starRingEnd ℂ) z)) := by
  have hz' : z ∈ diskHalfCylinder 1 := pbn_mem_half.2 hz
  rw [diskProto_ambient_eq _ hz', ladBeta_eq l (by simpa using hz)]
  change u (l.toContinuousMap (growthDiskLogCoordinate ⟨z, hz'⟩)) = _
  congr 2
  apply Subtype.ext
  apply Complex.ext <;> simp [growthDiskLogCoordinate]

end LadLift

section LadFinal
open TopologicalSpace

/-- The right half plane as an open set. -/
def ladHalf : Opens ℂ := ⟨{s : ℂ | 0 < s.re}, isOpen_lt continuous_const Complex.continuous_re⟩

theorem ladContinuous_of_charts {E V Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [MetricSpace Z] {f : V → Z}
    (h : ∀ x : V, ∃ (S : Set E) (a : NNReal), IsOpen S ∧ extChartAt 𝓘(ℂ, E) x x ∈ S ∧
      S ⊆ (extChartAt 𝓘(ℂ, E) x).target ∧
      LipschitzOnWith a (fun y => f ((extChartAt 𝓘(ℂ, E) x).symm y)) S) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S, a, hS, hx, -, hL⟩ := h x
  have h1 : ContinuousAt (fun y => f ((extChartAt 𝓘(ℂ, E) x).symm y)) (extChartAt 𝓘(ℂ, E) x x) :=
    hL.continuousOn.continuousAt (hS.mem_nhds hx)
  have h2 : ContinuousAt (fun y => f ((extChartAt 𝓘(ℂ, E) x).symm (extChartAt 𝓘(ℂ, E) x y))) x :=
    ContinuousAt.comp (g := fun y => f ((extChartAt 𝓘(ℂ, E) x).symm y)) h1
      (continuousAt_extChartAt (I := 𝓘(ℂ, E)) x)
  refine h2.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x] with y hy
  exact congrArg f ((extChartAt 𝓘(ℂ, E) x).left_inv hy)

theorem ladTheta_hol {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {G : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {p : X → M} (hp : IsQuotientCoveringMap p G)
    (f : C(LocalMonodromyDisc 1, GrowthQuotient G X))
    (hf : IsHolomorphicPuncturedGrowthDisc (E := E) (curveOrbitQuotientDescend hp ∘ f)) :
    ∀ z ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (ladTheta hp f) z := by
  intro z hz
  have hz' : z ∈ curveGrowthPuncturedOpen := ⟨mem_ball_zero_iff.2 hz.2, hz.1⟩
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
      (fun w : curveGrowthPuncturedOpen => curveOrbitQuotientDescend hp (f w)) ⟨z, hz'⟩ :=
    hf ⟨z, hz'⟩
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
      (ladTheta hp f ∘ (Subtype.val : curveGrowthPuncturedOpen → ℂ)) ⟨z, hz'⟩ :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ladTheta_eq hp f w)
  exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 h2

theorem ladExp_mem_punc {s : ℂ} (hs : 0 < s.re) : Complex.exp (-s) ∈ ladPunc := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
  linarith

theorem ladBeta_hol {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {G : Type*} [Group G] [TopologicalSpace X]
    [ChartedSpace E X] [MulAction G X] {p : X → M}
    (hpl : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ p) (hp : IsQuotientCoveringMap p G)
    {f : C(LocalMonodromyDisc 1, GrowthQuotient G X)}
    (hf : ∀ z ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (ladTheta hp f) z)
    (l : PuncturedDiskLift f) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun s : ladHalf => ladBeta l (s : ℂ)) := by
  refine ladMDiff_of_lift hpl
    (continuousOn_iff_continuous_domRestrict.1 (ladBeta_continuousOn l)) ?_
  intro s
  have hs : 0 < (s : ℂ).re := s.2
  have h1 := hf _ (ladExp_mem_punc hs)
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => Complex.exp (-s)) (s : ℂ) :=
    (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-s)) (s : ℂ)).mdifferentiableAt
  have h4 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
      (fun s : ℂ => ladTheta hp f (Complex.exp (-s))) (s : ℂ) :=
    MDifferentiableAt.comp (f := fun s : ℂ => Complex.exp (-s)) (s : ℂ) h1 h2
  have h3 := (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (x := s)).2 h4
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact ladBeta_proj hp l t.2

/-- A section with bounded values near the puncture has sub-logarithmic growth. -/
theorem ladSublog_of_bounded {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} (s : DiskSection 1 I)
    {P : Z} {T : ℝ} (h : ∀ z : diskHalfCylinder 1, T < z.1.re → dist (s.toFun z) P ≤ 1) :
    s.HasSublogarithmicGrowth := by
  refine ⟨P, (curveDiskGrowth_iff_bound s P).2 fun ε hε => ⟨max (T + 1) (1 / ε), fun z hz _ => ?_⟩⟩
  have h1 : T < z.1.re := by linarith [(le_max_left _ _).trans hz]
  have h2 : 1 / ε ≤ z.1.re := (le_max_right _ _).trans hz
  rw [div_le_iff₀ hε] at h2
  linarith [h z h1]

theorem ladHol_continuous {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M} (C : QPCompactification Q)
    {U : Opens ℂ} (b : U → C.analyticSpace) (hb : C.IsHolomorphic (F := ℂ) b) : Continuous b :=
  Topology.IsInducing.subtypeVal.continuous_iff.2 hb.continuous

end LadFinal

section LadTail
variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {I : Z ≃ᵢ Z}

theorem ladLogRadius_lt {r R : ℝ} (hr : 0 < r) (h : r < R) : diskLogRadius R < diskLogRadius r := by
  simp only [diskLogRadius, one_div]
  exact Real.log_lt_log (inv_pos.2 (hr.trans h)) (inv_strictAnti₀ hr h)

theorem ladLogRadius_pos {R : ℝ} (hR : 0 < R) (hR1 : R < 1) : 0 < diskLogRadius R := by
  rw [← diskProto_log_one]; exact ladLogRadius_lt hR hR1

theorem ladAnnulus_finite (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient) {R : ℝ} (hR : 0 < R)
    (hR1 : R < 1) (r : ℝ) : ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R) < ⊤ :=
  ksEnergy_lt_top_of_locallyFinite 𝓘(ℝ, ℂ) hs (diskCylinderRect_isOpen _ _)
    (diskCylinderRect_isCompact_closure _ _) (pbn_closure_rect_half (ladLogRadius_pos hR hR1))

theorem ladRestrict_ambient (s : DiskSection 1 I) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) {p : ℂ}
    (hp : p ∈ diskHalfCylinder R) : (s.restrict hR hR1).ambient p = s.ambient p := by
  rw [diskProto_ambient_eq _ hp, DiskSection.restrict_apply,
    diskProto_ambient_eq s (ladHalfSub hR hR1 hp)]
  rfl

theorem ladAnnulus_lower (hI : Metric.IsSemisimple I) (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hR1 : R < 1) :
    ENNReal.ofReal (circleEnergy I * Real.log (R / r)) ≤
      ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R) := by
  have hR := hr.trans hrR
  have hopen : IsOpen (diskAnnulusLift r R) :=
    (lgHalfCylinder_isOpen R).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsub : diskAnnulusLift r R ⊆ diskHalfCylinder 1 := fun p hp => ladHalfSub hR hR1 hp.1
  have heq : Set.EqOn s.ambient (s.restrict hR hR1).ambient (diskAnnulusLift r R) :=
    fun p hp => (ladRestrict_ambient s hR hR1 hp.1).symm
  have h1 := lgLocallyFinite_congr hs hopen hsub heq
  have h2 := lgEnergy_congr_open hs hopen hsub h1 heq (diskAnnulusRect_subset_lift r R)
  have h3 := DiskSection.circleEnergy_mul_log_le_energy hI hr hrR (s.restrict hR hR1) h1 (by
    change ksEnergy 𝓘(ℝ, ℂ) h1 (diskAnnulusRect r R) < ⊤
    rw [h2]; exact ladAnnulus_finite s hs hR hR1 r)
  change _ ≤ ksEnergy 𝓘(ℝ, ℂ) h1 (diskAnnulusRect r R) at h3
  rwa [h2] at h3

theorem ladAnnulus_split (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient) {r R R' : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRR' : R ≤ R') :
    ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R') =
      ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect R R') + ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R) := by
  have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → diskLogRadius b ≤ diskLogRadius a := by
    intro a b ha hab
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ladLogRadius_lt ha h).le
  exact diskDirichlet_ksEnergy_split hs (hmono (hr.trans_le hrR) hRR') (hmono hr hrR)

/-- An upper bound on the annuli of one outer radius controls all smaller outer radii. -/
theorem ladAnnulus_upper (hI : Metric.IsSemisimple I) (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient) {R₁ C₁ R' : ℝ}
    (h0 : 0 < R₁) (hC₁ : 0 ≤ C₁)
    (htail : ∀ r : ℝ, 0 < r → r < R₁ → ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R₁) ≤
      ENNReal.ofReal (circleEnergy I * Real.log (R₁ / r) + C₁)) (hR' : R₁ ≤ R') (hR'1 : R' < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r R : ℝ, 0 < r → r < R → R ≤ R' →
      ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R) ≤
        ENNReal.ofReal (circleEnergy I * Real.log (R / r) + C) := by
  have hc := pbn_circleEnergy_nonneg I
  have hR'0 : 0 < R' := h0.trans_le hR'
  set K := (ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect R₁ R')).toReal with hK
  have hKe : ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect R₁ R') = ENNReal.ofReal K :=
    (ENNReal.ofReal_toReal (ladAnnulus_finite s hs hR'0 hR'1 R₁).ne).symm
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hlog : ∀ {a b : ℝ}, 0 < a → a ≤ b → 0 ≤ Real.log (b / a) := fun ha hab =>
    Real.log_nonneg ((one_le_div ha).2 hab)
  have hstep : ∀ r : ℝ, 0 < r → r < R' → ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R') ≤
      ENNReal.ofReal (circleEnergy I * Real.log (R' / r) + (C₁ + K)) := by
    intro r hr hrR'
    rcases lt_or_ge r R₁ with h | h
    · rw [ladAnnulus_split s hs hr h.le hR', hKe]
      have h1 : 0 ≤ circleEnergy I * Real.log (R₁ / r) + C₁ :=
        add_nonneg (mul_nonneg hc (hlog hr h.le)) hC₁
      refine (add_le_add le_rfl (htail r hr h)).trans ?_
      rw [← ENNReal.ofReal_add hK0 h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.log (R₁ / r) ≤ Real.log (R' / r) :=
        Real.log_le_log (div_pos h0 hr) (div_le_div_of_nonneg_right hR' hr.le)
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
    · have h1 := ladAnnulus_split s hs h0 h hrR'.le
      have h2 : ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r R') ≤ ENNReal.ofReal K := by
        rw [← hKe, h1]; exact le_self_add
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      have := mul_nonneg hc (hlog hr hrR'.le)
      linarith
  refine ⟨C₁ + K, add_nonneg hC₁ hK0, fun r R hr hrR hRR' => ?_⟩
  rcases hRR'.eq_or_lt with rfl | hlt
  · exact hstep r hr hrR
  · have hR := hr.trans hrR
    have h1 := hstep r hr (hrR.trans hlt)
    rw [ladAnnulus_split s hs hr hrR.le hlt.le] at h1
    have h2 := ladAnnulus_lower hI s hs hR hlt hR'1
    have hfin1 := ladAnnulus_finite s hs hR (hlt.trans hR'1) r
    have hfin2 := ladAnnulus_finite s hs hR'0 hR'1 R
    rw [← ENNReal.ofReal_toReal hfin1.ne] at h1 ⊢
    rw [← ENNReal.ofReal_toReal hfin2.ne] at h1 h2
    have hA : 0 ≤ circleEnergy I * Real.log (R' / r) + (C₁ + K) :=
      add_nonneg (mul_nonneg hc (hlog hr (hrR.trans hlt).le)) (add_nonneg hC₁ hK0)
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff hA] at h1
    rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h2
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.log (R' / r) = Real.log (R' / R) + Real.log (R / r) := by
      rw [← Real.log_mul (div_pos hR'0 hR).ne' (div_pos hR hr).ne']
      congr 1
      field_simp
    rw [h3, mul_add] at h1
    linarith

/-- Harmonicity near the puncture together with locally finite energy gives all annular estimates. -/
theorem ladAllAnnuli_of_tail (hI : Metric.IsSemisimple I) (s : DiskSection 1 I)
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient)
    (hg : s.HasSublogarithmicGrowth) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀1 : R₀ < 1)
    (hh : ∀ p ∈ diskHalfCylinder R₀, ∃ (V : Set ℂ) (F : ℂ → Z), IsOpen V ∧ p ∈ V ∧
      V ⊆ diskHalfCylinder R₀ ∧ Set.EqOn F s.ambient V ∧ IsKSHarmonicOn 𝓘(ℝ, ℂ) V F) :
    s.AllAnnuliLogarithmicEstimate := by
  have hhalf : R₀ / 2 < R₀ := by linarith
  have hhalf0 : 0 < R₀ / 2 := by linarith
  have hhalf1 : R₀ / 2 < 1 := by linarith
  have hg' : (s.restrict hR₀ hR₀1).HasSublogarithmicGrowth := by
    obtain ⟨P, hP⟩ := hg
    refine ⟨P, ?_⟩
    have ht : Filter.Tendsto (diskHalfCylinderInclusion hR₀ hR₀1)
        (Filter.comap (fun x : diskHalfCylinder R₀ => x.1.re) Filter.atTop ⊓
          Filter.principal (diskSector R₀))
        (Filter.comap (fun x : diskHalfCylinder 1 => x.1.re) Filter.atTop ⊓
          Filter.principal (diskSector 1)) := by
      refine Filter.tendsto_inf.2 ⟨Filter.tendsto_comap_iff.2 ?_, Filter.tendsto_principal.2 ?_⟩
      · exact Filter.tendsto_comap.mono_left inf_le_left
      · exact Filter.mem_inf_of_right (Filter.mem_principal.2 fun x hx => hx)
    exact Asymptotics.IsLittleO.comp_tendsto hP ht
  obtain ⟨U, hf, hU, C, hC, hann, -, -⟩ := DiskSection.dirichlet_converse_smaller hI
    (s.restrict hR₀ hR₀1) (fun p hp => by
      obtain ⟨V, F, hV, hpV, hVs, hFe, hFh⟩ := hh p hp
      exact ⟨V, F, hV, hpV, hVs, fun z hz => (hFe hz).trans
        (ladRestrict_ambient s hR₀ hR₀1 (hVs hz)).symm, hFh⟩) hg' hhalf0 hhalf
  have htail : ∀ r : ℝ, 0 < r → r < R₀ / 2 →
      ksEnergy 𝓘(ℝ, ℂ) hs (diskAnnulusRect r (R₀ / 2)) ≤
        ENNReal.ofReal (circleEnergy I * Real.log (R₀ / 2 / r) + C) := by
    intro r hr hrR
    have h := (hann (r / (R₀ / 2)) 1 (div_pos hr hhalf0) ((div_lt_one hhalf0).2 hrR) le_rfl).2
    rw [ladEnergyShift s hs hhalf0 hhalf1 hf (fun p => hU p) hr] at h
    rwa [one_div_div] at h
  refine ⟨⟨hs, fun R hR hR1 => ?_⟩, ?_⟩
  · obtain ⟨C', hC', hup⟩ := ladAnnulus_upper hI s hs hhalf0 hC.le htail (le_max_left _ R)
      (max_lt hhalf1 hR1)
    exact ⟨C', hC', fun r hr hrR => ⟨ladAnnulus_lower hI s hs hr hrR hR1,
      hup r R hr hrR (le_max_right _ _)⟩⟩
  · obtain ⟨C', hC', hup⟩ := ladAnnulus_upper hI s hs hhalf0 hC.le htail (le_max_left _ (1 / 2))
      (max_lt hhalf1 (by norm_num))
    refine ⟨hs, C', fun r r₀ hr hrr₀ hr₀ => ⟨?_, ?_⟩⟩
    · exact ladAnnulus_lower hI s hs hr hrr₀ (by linarith)
    · exact hup r r₀ hr hrr₀ (hr₀.trans (le_max_right _ _))

end LadTail

section LadPull
open MeasureTheory

/-- Real `C¹` regularity of a continuous lift of a holomorphic map. -/
theorem ladLift_contMDiff {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ⊤ Y] {q : X → Y}
    (hq : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ q) {φ : ℂ → X} {O : Set ℂ} (hO : IsOpen O)
    (hφ : ContinuousOn φ O)
    (h : ∀ s ∈ O, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s => q (φ s)) s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ O := by
  have h1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s => q (φ s)) O :=
    fun s hs => (h s hs).mdifferentiableWithinAt
  have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun s => q (φ s)) O := h1.contMDiffOn hO
  intro s hs
  have hp := hq (φ s)
  have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 hp.localInverse (q (φ s)) :=
    hp.contMDiffAt_localInverse.of_le (by simp)
  have h4 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (hp.localInverse ∘ fun s => q (φ s)) s :=
    h3.comp s ((h2 s hs).contMDiffAt (hO.mem_nhds hs))
  have h5 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 φ s := by
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(hφ.continuousAt (hO.mem_nhds hs)).eventually
      hp.localInverse_eventuallyEq_left] with t ht
    exact ht.symm
  exact (h5.restrictScalars ℝ).contMDiffWithinAt

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]

/-- A harmonic map precomposed with a `C¹` map of the plane is locally Lipschitz. -/
theorem ladPull_lipschitz (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    {u : Mt → Z} (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) Set.univ u) {V : ℂ → Mt} {O : Set ℂ}
    (hO : IsOpen O) (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V O) :
    ∀ p ∈ O, ∃ (W : Set ℂ) (L : NNReal), IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      LipschitzOnWith L (fun z => u (V z)) W := by
  intro p hp
  obtain ⟨Φ, Ψ, hΦ, hΦ1, hΨ, hΨΦ⟩ := evExists_halfPlaneChart U hmetric (V p)
  have h1 : (1 : ℂ) ∈ evHalf := by change (0 : ℝ) < (1 : ℂ).re; simp
  have huc : Continuous u := hu.1
  have hh := hΦ.harmonic hu (F := fun z => u (Ψ z)) (huc.comp hΨ) (fun x hx => by rw [hΨΦ x hx])
  obtain ⟨W₁, L₁, hW₁, h1W, hW₁s, hL₁⟩ := hh.locallyLipschitzOn 𝓘(ℝ, ℂ) 1 h1
  have hl := hΦ.loc 1 h1
  have hVat : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V p := (hV p hp).contMDiffAt (hO.mem_nhds hp)
  let g : ℂ → ℂ := fun z => hl.localInverse (V z)
  have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g p := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 hl.localInverse (V p) := by
      rw [← hΦ1]; exact hl.contMDiffAt_localInverse
    exact h2.comp p hVat
  have hgp : g p = 1 := by
    change hl.localInverse (V p) = 1
    rw [← hΦ1]
    exact hl.localInverse_eventuallyEq_left.self_of_nhds
  obtain ⟨K, t, ht, hK⟩ := (contMDiffAt_iff_contDiffAt.1 hg).exists_lipschitzOnWith
  have he1 : ∀ᶠ z in 𝓝 p, Φ (g z) = V z := by
    have h3 : ∀ᶠ y in 𝓝 (V p), Φ (hl.localInverse y) = y := by
      rw [← hΦ1]; exact hl.localInverse_eventuallyEq_right
    exact hVat.continuousAt.eventually h3
  have he2 : ∀ᶠ z in 𝓝 p, g z ∈ W₁ :=
    hg.continuousAt.eventually (by rw [hgp]; exact hW₁.mem_nhds h1W)
  have hN : t ∩ {z | Φ (g z) = V z} ∩ {z | g z ∈ W₁} ∩ O ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ht he1) he2) (hO.mem_nhds hp)
  refine ⟨interior (t ∩ {z | Φ (g z) = V z} ∩ {z | g z ∈ W₁} ∩ O), L₁ * K, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hN, fun z hz => (interior_subset hz).2, ?_⟩
  have hcomp : LipschitzOnWith (L₁ * K) (fun z => u (Ψ (g z)))
      (interior (t ∩ {z | Φ (g z) = V z} ∩ {z | g z ∈ W₁} ∩ O)) :=
    LipschitzOnWith.comp (g := fun z => u (Ψ z)) hL₁
      (hK.mono fun z hz => (interior_subset hz).1.1.1)
      (fun z hz => (interior_subset hz).1.2)
  have he : ∀ z ∈ interior (t ∩ {z | Φ (g z) = V z} ∩ {z | g z ∈ W₁} ∩ O),
      u (V z) = u (Ψ (g z)) := by
    intro z hz
    have hz' := interior_subset hz
    have h4 : Φ (g z) = V z := hz'.1.1.2
    have h5 : g z ∈ W₁ := hz'.1.2
    rw [hΨΦ _ (hW₁s h5), h4]
  intro x hx y hy
  have h6 := hcomp hx hy
  beta_reduce at h6 ⊢
  rw [he x hx, he y hy]
  exact h6

/-- A harmonic map precomposed with a conjugate-conformal map of the plane is harmonic. -/
theorem ladPull_harmonic (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    {u : Mt → Z} (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) Set.univ u) {V : ℂ → Mt} {O : Set ℂ}
    (hO : IsOpen O) (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V O) {G : M → ℂ} {H : ℂ → ℂ}
    (hG : ∀ x ∈ O, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (U.projection (V x) : M) ∧
      Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (U.projection (V x) : M)))
    (hGH : ∀ x ∈ O, G (U.projection (V x) : M) = H ((starRingEnd ℂ) x))
    (hH : ∀ x ∈ O, ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt H d ((starRingEnd ℂ) x)) :
    ∀ p ∈ O, ∃ (W : Set ℂ) (F : ℂ → Z), IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      Set.EqOn F (fun z => u (V z)) W ∧ IsKSHarmonicOn 𝓘(ℝ, ℂ) W F := by
  have hVat : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V x := fun x hx =>
    (hV x hx).contMDiffAt (hO.mem_nhds hx)
  let P : Mt → ℂ := fun y => G (U.projection y : M)
  have hP : ∀ x ∈ O, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (V x) := by
    intro x hx
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) P (V x) :=
      (hG x hx).1.comp (V x) ((U.projection_localBiholomorph (V x)).mdifferentiableAt (by simp))
    exact h1.restrictScalars ℝ
  -- the composed differential
  have hchain : ∀ x ∈ O, ∃ d : ℂ, d ≠ 0 ∧ ∀ a : ℂ,
      evD P (V x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x a) = d * (starRingEnd ℂ) a := by
    intro x hx
    obtain ⟨d, hd, hHd⟩ := hH x hx
    refine ⟨d, hd, fun a => ?_⟩
    have h1 : HasFDerivAt (fun z : ℂ => H ((starRingEnd ℂ) z))
        (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).comp
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x :=
      (hHd.hasFDerivAt.restrictScalars ℝ).comp x Complex.conjCLE.hasFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => P (V z)) x
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (V x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x)) :=
      HasMFDerivAt.comp (g := P) (f := V) x (hP x hx).hasMFDerivAt
        ((hVat x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (fun z => P (V z)) (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars
        ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hx] with z hz using hGH z hz
    let T : ℂ →L[ℝ] ℂ :=
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (V x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x)
    have h2' : HasFDerivAt (fun z => P (V z)) T x := h2.hasFDerivAt
    have h4 : T = _ := h2'.unique h3
    have h5 := congrArg (fun f : ℂ →L[ℝ] ℂ => f a) h4
    refine h5.trans ?_
    simp [mul_comm]
  have hinner : ∀ x ∈ O, ∃ lam : ℝ, 0 < lam ∧ ∀ a b : TangentSpace 𝓘(ℝ, ℂ) x,
      (inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x b) : ℝ) =
        lam * inner ℝ a b := by
    intro x hx
    obtain ⟨d, hd, hda⟩ := hchain x hx
    obtain ⟨c, hc, hcin⟩ := evConformal_coordinate U hmetric (V x) (hG x hx).1 (hG x hx).2
    refine ⟨‖d‖ ^ 2 / c, by positivity, fun a b => ?_⟩
    have h1 := hcin (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x b)
    have h2 : (inner ℝ (d * (starRingEnd ℂ) a) (d * (starRingEnd ℂ) b) : ℝ) =
        ‖d‖ ^ 2 * inner ℝ a b := by
      rw [evInner_mul]
      congr 1
      exact Complex.conjLIE.inner_map_map a b
    have h3 : (inner ℝ (evD P (V x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x a))
        (evD P (V x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x b)) : ℝ) = ‖d‖ ^ 2 * inner ℝ a b := by
      rw [hda a, hda b]; exact h2
    have h4 := h1.symm.trans h3
    rw [div_mul_eq_mul_div, eq_div_iff hc.ne', mul_comm]
    exact h4
  have hloc : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V x := by
    intro x hx
    refine isLocalDiffeomorphAt_of_injective_mfderiv hV hO hx
      BoundarylessManifold.isInteriorPoint le_rfl ?_ rfl
    obtain ⟨d, hd, hda⟩ := hchain x hx
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 := hda a
    have h2 : evD P (V x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V x a) = 0 := by
      rw [ha]; exact map_zero _
    rw [h2] at h1
    have h3 := (mul_eq_zero.1 h1.symm).resolve_left hd
    exact (map_eq_zero (starRingEnd ℂ)).1 h3
  intro p hp
  obtain ⟨N, hN, hNinj⟩ := (hloc p hp).exists_mem_nhds_injOn
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem hN (hO.mem_nhds hp))
  have hbO : ∀ z ∈ Metric.closedBall p ε, z ∈ O := fun z hz => (hball hz).2
  let S : TopologicalSpace.Opens ℂ := ⟨Metric.ball p ε, Metric.isOpen_ball⟩
  have hSO : ∀ z ∈ S, z ∈ O := fun z hz => hbO z (Metric.ball_subset_closedBall hz)
  have hconf : LgConformalOn V S :=
    { inj := hNinj.mono fun z hz => (hball (Metric.ball_subset_closedBall hz)).1
      loc := fun x hx => hloc x (hSO x hx)
      conf := by
        classical
        refine ⟨fun x => if h : x ∈ O then (hinner x h).choose else 1, fun x hx => ?_⟩
        have h1 := (hinner x (hSO x hx)).choose_spec
        simp only [hSO x hx, dite_true]
        exact h1 }
  have hFc : Continuous (fun z => u (V (lgRetract p ε z))) := by
    refine hu.1.comp ?_
    have h1 : ContinuousOn V (Metric.closedBall p ε) := fun z hz =>
      (hVat z (hbO z hz)).continuousAt.continuousWithinAt
    exact h1.comp_continuous (lgRetract_continuous p hε) (fun z => lgRetract_mem p hε z)
  refine ⟨Metric.ball p ε, fun z => u (V (lgRetract p ε z)), Metric.isOpen_ball,
    Metric.mem_ball_self hε, hSO, fun z hz => ?_, ?_⟩
  · change u (V (lgRetract p ε z)) = u (V z)
    rw [lgRetract_eq p hε (Metric.ball_subset_closedBall hz)]
  · exact hconf.harmonic hu hFc (fun x hx => by
      rw [lgRetract_eq p hε (Metric.ball_subset_closedBall hx)])

end LadPull

section LadCurveTail
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {A : PuncturedSurfaceRepresentation M Z n}
  {Mt : Type*} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
  [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
  [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
  [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
  [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
  [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]

theorem ladConst_harmonic (P : Z) {W : Set ℂ} (hW : IsOpen W) (hW1 : W ⊆ diskHalfCylinder 1) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) W (fun _ => P) :=
  diskExhaustion_harmonicRestrict
    (pbn_flat_harmonic (curve := fun _ => P) (σ := 0) le_rfl (fun s t => by simp)) hW hW1

theorem ladNorm_exp_lt {R : ℝ} (hR : 0 < R) {p : ℂ} (hp : p ∈ diskHalfCylinder R) :
    ‖Complex.exp (-(starRingEnd ℂ) p)‖ < R := by
  have h : diskLogRadius R < p.re := hp
  rw [Complex.norm_exp, Complex.neg_re, Complex.conj_re, ← Real.lt_log_iff_exp_lt hR]
  simp only [diskLogRadius, one_div, Real.log_inv] at h
  linarith

/-- Near the center of a holomorphic disk, the pulled-back harmonic map is harmonic. -/
theorem ladCurve_tail (U : PuncturedSurfaceCover A Mt)
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    {u : Mt → Z} (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) Set.univ u) {V : ℂ → Mt}
    (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V (diskHalfCylinder 1)) {F' : ℂ → M}
    (hF' : ∀ z : ℂ, ‖z‖ < 1 → MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F' z)
    (hVF : ∀ p ∈ diskHalfCylinder 1,
      (U.projection (V p) : M) = F' (Complex.exp (-(starRingEnd ℂ) p))) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ p ∈ diskHalfCylinder R₀, ∃ (W : Set ℂ) (F : ℂ → Z), IsOpen W ∧
      p ∈ W ∧ W ⊆ diskHalfCylinder R₀ ∧ Set.EqOn F (fun z => u (V z)) W ∧
        IsKSHarmonicOn 𝓘(ℝ, ℂ) W F := by
  let G := chartAt ℂ (F' 0)
  have hGb : IsKSBiholChart G := isKSBiholChart_chartAt _
  let h : ℂ → ℂ := fun z => G (F' z)
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), F' z ∈ G.source :=
    (hF' 0 (by simp)).continuousAt.eventually (G.open_source.mem_nhds (mem_chart_source ℂ (F' 0)))
  have hdiff : ∀ᶠ z in 𝓝 (0 : ℂ), F' z ∈ G.source ∧ DifferentiableAt ℂ h z := by
    filter_upwards [hsrc, Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hz1
    exact ⟨hz, ((evBiholChart_deriv hGb hz).1.comp z
      (hF' z (mem_ball_zero_iff.1 hz1))).differentiableAt⟩
  have hana : AnalyticAt ℂ h 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (hdiff.mono fun z hz => hz.2)
  have hsub1 : ∀ {R : ℝ}, 0 < R → R < 1 → diskHalfCylinder R ⊆ diskHalfCylinder 1 :=
    fun h0 h1 => ladHalfSub h0 h1
  rcases hana.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · -- the disk is constant near the center
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hdiff.and hz)
    have hR0 : 0 < min r (1 / 2) := lt_min hr (by norm_num)
    have hR1 : min r (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hconst : ∀ z ∈ Metric.ball (0 : ℂ) r, F' z = F' 0 := by
      intro z hz'
      have h1 : h z = h 0 := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun w hw => (hball w hw).1.2.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          ext
          simpa using (hball w hw).2) hz' (Metric.mem_ball_self hr)
      exact G.injOn (hball z hz').1.1 (hball 0 (Metric.mem_ball_self hr)).1.1 h1
    set R₀ := min r (1 / 2)
    refine ⟨R₀, hR0, hR1, fun p hp => ?_⟩
    have hopen := lgHalfCylinder_isOpen R₀
    have hVc : ContinuousOn V (diskHalfCylinder R₀) :=
      hV.continuousOn.mono (hsub1 hR0 hR1)
    have hpr : ∀ z ∈ diskHalfCylinder R₀, U.projection (V z) = U.projection (V p) := by
      intro z hz'
      apply Subtype.ext
      rw [hVF z (hsub1 hR0 hR1 hz'), hVF p (hsub1 hR0 hR1 hp),
        hconst _ (mem_ball_zero_iff.2 ((ladNorm_exp_lt hR0 hz').trans_le (min_le_left _ _))),
        hconst _ (mem_ball_zero_iff.2 ((ladNorm_exp_lt hR0 hp).trans_le (min_le_left _ _)))]
    obtain ⟨γ, hγ⟩ := ladLift_agree (F₁ := V) (F₂ := fun _ => V p)
      (ladHalf_convex (diskLogRadius R₀)).isPreconnected ⟨p, hp⟩ U.quotientCover hVc
      continuousOn_const hpr
    exact ⟨diskHalfCylinder R₀, fun _ => u (γ • V p), hopen, hp, subset_rfl,
      fun z hz' => (congrArg u (hγ z hz')).symm, ladConst_harmonic _ hopen (hsub1 hR0 hR1)⟩
  · -- the disk is noncritical in a punctured neighborhood of the center
    rw [eventually_nhdsWithin_iff] at hz
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hdiff.and hz)
    have hR0 : 0 < min r (1 / 2) := lt_min hr (by norm_num)
    have hR1 : min r (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set R₀ := min r (1 / 2)
    have hb : ∀ x ∈ diskHalfCylinder R₀,
        Complex.exp (-(starRingEnd ℂ) x) ∈ Metric.ball (0 : ℂ) r := fun x hx =>
      mem_ball_zero_iff.2 ((ladNorm_exp_lt hR0 hx).trans_le (min_le_left _ _))
    refine ⟨R₀, hR0, hR1, ladPull_harmonic U hmetric hu (lgHalfCylinder_isOpen R₀)
      (hV.mono (hsub1 hR0 hR1)) (G := G) (H := fun s => h (Complex.exp (-s))) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)⟩
    · rw [hVF x (hsub1 hR0 hR1 hx)]
      exact evBiholChart_deriv hGb (hball _ (hb x hx)).1.1
    · rw [hVF x (hsub1 hR0 hR1 hx)]
    · have h1 := (hball _ (hb x hx))
      refine ⟨deriv h (Complex.exp (-(starRingEnd ℂ) x)) * (-Complex.exp (-(starRingEnd ℂ) x)),
        mul_ne_zero (h1.2 (Complex.exp_ne_zero _)) (neg_ne_zero.2 (Complex.exp_ne_zero _)), ?_⟩
      exact h1.1.2.hasDerivAt.comp ((starRingEnd ℂ) x) (lgExpNeg_hasDerivAt _)

end LadCurveTail

/-- All extendible holomorphic disks satisfy the annular estimate for the glued section. -/
theorem curveGluedSection_all_disks
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℂ, E)) ⊤ M]
    [ConnectedSpace M] {Q : SmoothQuasiProjectiveStructure E M}
    {b : M} {g : ℕ} [Fact (2 ≤ g)] {ρ : FundamentalGroup M b →* MappingClassGroup g}
    {T W : CurveIndex Q → Type*} {n : CurveIndex Q → ℕ}
    [(c : CurveIndex Q) → TopologicalSpace (T c)] [(c : CurveIndex Q) → T2Space (T c)]
    [(c : CurveIndex Q) → CompactSpace (T c)] [(c : CurveIndex Q) → ConnectedSpace (T c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (T c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℂ, ℂ)) ⊤ (T c)]
    [(c : CurveIndex Q) → EMetricSpace (W c)] [(c : CurveIndex Q) → SimplyConnectedSpace (W c)]
    [(c : CurveIndex Q) → ChartedSpace ℂ (W c)]
    [(c : CurveIndex Q) → IsManifold (𝓘(ℝ, ℂ)) 1 (W c)]
    [(c : CurveIndex Q) → MeasurableSpace (W c)] [(c : CurveIndex Q) → BorelSpace (W c)]
    [(c : CurveIndex Q) → SecondCountableTopology (W c)]
    [(c : CurveIndex Q) → RiemannianBundle (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsContinuousRiemannianBundle ℂ (fun x : W c => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [(c : CurveIndex Q) → IsRiemannianManifold (𝓘(ℝ, ℂ)) (W c)]
    {A : (c : CurveIndex Q) → PuncturedSurfaceRepresentation (T c) (Completion (TeichmullerSpace g)) (n c)}
    [(c : CurveIndex Q) → MulAction (FundamentalGroup (A c).surface.carrier (A c).basepoint) (W c)]
    (D : (c : CurveIndex Q) → CurveHarmonicModel Q c.val ((mcgCompletionAction g).comp ρ) (A c))
    (U : (c : CurveIndex Q) → PuncturedSurfaceCover (A c) (W c))
    (hmetric : ∀ (c : CurveIndex Q) (x : W c), ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let d := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : W c => extChartAt (𝓘(ℂ, ℂ)) ((U c).projection x : T c) ((U c).projection y : T c)) x
        inner ℝ v w = s * inner ℝ (d v) (d w))
    (hdeck : ∀ (c : CurveIndex Q) (γ : FundamentalGroup (A c).surface.carrier (A c).basepoint),
      Isometry (fun x : W c => γ • x))
    {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold (𝓘(ℂ, E)) ⊤ V]
    {q : V → M} (_hqhol : IsLocalDiffeomorph (𝓘(ℂ, E)) (𝓘(ℂ, E)) ⊤ q)
    [TopologicalSpace (FundamentalGroup M b)] [DiscreteTopology (FundamentalGroup M b)]
    {P : M → Type*} [TopologicalSpace (TotalSpace (FundamentalGroup M b) P)]
    [(x : M) → TopologicalSpace (P x)] [FiberBundle (FundamentalGroup M b) P]
    (hneP : ∀ x, Nonempty (P x)) [(x : M) → MulAction (FundamentalGroup M b)ᵐᵒᵖ (P x)]
    [PrincipalBundle (FundamentalGroup M b) P]
    (eP : TotalSpace (FundamentalGroup M b) P ≃ₜ V) (heP : ∀ a, q (eP a) = a.proj)
    (L : (c : CurveIndex Q) → ContinuousMap (W c) V)
    (hL : ∀ c z, q (L c z) = ((D c).identify ((U c).projection z) : M))
    [SimplyConnectedSpace V] [MulAction (FundamentalGroup M b) V]
    (hq : IsQuotientCoveringMap q (FundamentalGroup M b)) (v : q ⁻¹' {b})
    (hend : ∀ γ, hq.fundamentalGroupEquiv v γ = op γ⁻¹)
    (haP : ∀ x (a : P x) (γ : FundamentalGroup M b), eP ⟨x, op γ • a⟩ = γ⁻¹ • eP ⟨x, a⟩)
    (Λ : Finset (FundamentalGroup M b)) (hΛ : Subgroup.closure (Λ : Set (FundamentalGroup M b)) = ⊤)
    (hproper : IsProperNPCRepresentation ((mcgCompletionAction g).comp ρ) Λ hΛ)
    (hbase : ∀ c, L c (U c).baseLift.val =
      (hq.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (D c).basePath.symm) v : V))
    (K : QPCompactification Q) (B : K.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E)
    (f : ContinuousMap (LocalMonodromyDisc 1) (GrowthQuotient (FundamentalGroup M b) V))
    (_hf : IsHolomorphicPuncturedGrowthDisc (E := E) ((curveOrbitQuotientDescend hq) ∘ f))
    (K' : QPCompactification Q) (_B' : K'.SNCBoundary) (F : GrowthDisc → K'.analyticSpace)
    (_hF : K'.IsGrowthDiscExtension ((curveOrbitQuotientDescend hq) ∘ f) F)
    (l : PuncturedDiskLift f) :
    let u := curveGluedSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase K B hn
    (l.pullbackSection (curveOrbitQuotientCover hq) ((mcgCompletionAction g).comp ρ)
      (curveGluedSection_equivariant D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper hbase K B hn)).AllAnnuliLogarithmicEstimate := by
  intro u
  obtain ⟨hlip, hharm, -⟩ := curveGluedSection_global_regularity D U hmetric hdeck _hqhol hneP eP
    heP L hL hq v hend haP Λ hΛ hproper hbase K B hn
  have hu : ∀ (γ : FundamentalGroup M b) (y : V),
      u (γ • y) = ((mcgCompletionAction g).comp ρ) γ (u y) :=
    curveGluedSection_equivariant D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper
      hbase K B hn
  have huc : Continuous (fun y : V => u y) := ladContinuous_of_charts hlip
  have hcurve : ∀ R ∈ piOneSurjectiveCurves Q, ∀ θ : ℂ → M, (∀ s ∈ ladPunc, θ s ∈ R) →
      (∀ s ∈ ladPunc, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) θ s) → Set.InjOn θ ladPunc →
      ∀ y₁ ∈ K'.boundary, Filter.Tendsto (fun s => K'.inclusion (θ s)) (𝓝[≠] 0) (𝓝 y₁) →
      LadDiscSL q (fun y : V => u y) θ := by
    intro R hR θ hθR hθd hθi y₁ hy₁ hlim
    let c : CurveIndex Q := ⟨R, hR⟩
    let h := curveUltrafilterSection D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper
      hbase c
    have hh : h.val.HasSublogarithmicGrowth :=
      (PuncturedSurfaceSection.hasLogarithmicEnergyGrowth_iff_hasSublogarithmicGrowth h.val
        (evConformalOnPunctureDisks (U c) (hmetric c)) h.property.1).1 h.property.2
    exact ladCurve_growth K' h.val hh (D c).identify (D c).holomorphic (L c) (hL c)
      (fun y => ladGlued_curve D U hmetric hdeck hneP eP heP L hL hq v hend haP Λ hΛ hproper
        hbase K B hn c y) hθR hθd hθi hy₁ hlim
  have hθhol := ladTheta_hol hq f _hf
  have hφ := ladBeta_hol _hqhol hq hθhol l
  refine ladAllAnnuli_of_sublog (mcgCompletionAction_isSemisimple _) _ ?_ ?_
  · exact ladInterior_of_reflect _
      (hharm ladHalf (fun s => ladBeta l (s : ℂ)) hφ (fun s => u (ladBeta l s)) (fun _ => rfl))
      (fun z hz => ladPullback_ambient hq hu l hz)
  · have hFcont : Continuous F := 
      ladHol_continuous K' (U := curveGrowthDiscOpen) F _hF.1
    have hFne : ∀ z : LocalMonodromyDisc 1, F (growthDiscInclusion z) ∉ K'.boundary := fun z => by
      rw [show F (growthDiscInclusion z) = _ from _hF.2 z]
      exact ladIncl_not_mem K' _
    by_cases h0 : F curveGrowthOrigin ∈ K'.boundary
    · have hdisc : LadDiscSL q (fun y : V => u y) (ladTheta hq f) :=
        ladDisc_boundary _hqhol hq hu huc hharm _B'
          (fun x₁ hx₁ => ladSmooth_growth K' _B' hn hcurve x₁ hx₁) curveGrowthDiscOpen
          (Metric.mem_ball_self one_pos) F _hF.1 h0
          (fun s hs => hFne ⟨s, s.2, hs⟩)
          (fun s hs => by
            have h1 := ladTheta_eq hq f ⟨s, s.2, hs⟩
            have h2 := _hF.2 ⟨s, s.2, hs⟩
            exact (congrArg K'.inclusion h1).trans h2.symm)
      exact ladSublog_of_reflect _ (F := fun s => u (ladBeta l s))
        (fun z hz => ladPullback_ambient hq hu l hz)
        (ladSL_of_lift hq hu hdisc (ladBeta_continuousOn l) (fun s hs => ladBeta_proj hq l hs))
    · have hFn : ∀ z, F z ∉ K'.boundary := by
        intro z
        by_cases hz : (z : ℂ) = 0
        · have : z = curveGrowthOrigin := Subtype.ext hz
          rw [this]; exact h0
        · exact hFne ⟨z, z.2, hz⟩
      have hcont : Continuous (fun z => ladInt K' (F z)) :=
        (ladInt_continuousOn K').comp_continuous hFcont hFn
      obtain ⟨P₀, T₀, hb⟩ := curveGrowthDisk_regular_bound hq ((mcgCompletionAction g).comp ρ) hu
        huc (v := fun z => l.toContinuousMap (growthDiskLogCoordinate z))
        (l.toContinuousMap.continuous.comp curveGrowthLogCoordinate_continuous)
        (fun z => ladInt K' (F z)) hcont (fun z => by
          have h1 := congrFun l.projects (growthDiskLogCoordinate z)
          have h2 := _hF.2 (curveGrowthLogExp z)
          have h3 : F (growthDiscInclusion (curveGrowthLogExp z)) =
            K'.inclusion ((curveOrbitQuotientDescend hq ∘ f) (curveGrowthLogExp z)) := h2
          rw [h3, ladInt_incl]
          change curveOrbitQuotientDescend hq ((growthProjection (FundamentalGroup M b) V ∘
            l.toContinuousMap) (growthDiskLogCoordinate z)) = _
          rw [h1]; rfl)
      exact ladSublog_of_bounded _ hb

/-- The same estimate for a harmonic section supplied by curve existence, using
 the compact Riemann surface as the smooth compactification of the curve. -/
theorem PuncturedSurfaceSection.all_disks_logarithmic_estimate
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold (𝓘(ℂ, ℂ)) ⊤ M] {n g : ℕ} [Fact (2 ≤ g)]
    {A : PuncturedSurfaceRepresentation M (Completion (TeichmullerSpace g)) n}
    {Mt : Type} [EMetricSpace Mt] [SimplyConnectedSpace Mt]
    [MulAction (FundamentalGroup A.surface.carrier A.basepoint) Mt]
    [ChartedSpace ℂ Mt] [IsManifold (𝓘(ℝ, ℂ)) 1 Mt]
    [MeasurableSpace Mt] [BorelSpace Mt] [SecondCountableTopology Mt]
    [RiemannianBundle (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : Mt => TangentSpace (𝓘(ℝ, ℂ)) x)]
    [IsRiemannianManifold (𝓘(ℝ, ℂ)) Mt]
    {U : PuncturedSurfaceCover A Mt}
    (hmetric : ∀ x : Mt, ∃ s : ℝ, 0 < s ∧
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ)) x,
        let D := mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ))
          (fun y : Mt => extChartAt (𝓘(ℂ, ℂ)) (U.projection x : M) (U.projection y : M)) x
        inner ℝ v w = s * inner ℝ (D v) (D w))
    (hdeck : ∀ γ : FundamentalGroup A.surface.carrier A.basepoint,
      Isometry (fun x : Mt => γ • x))
    (ρ : FundamentalGroup A.surface.carrier A.basepoint →* MappingClassGroup g)
    (_hρ : A.rho = (mcgCompletionAction g).comp ρ)
    (u : PuncturedSurfaceSection U)
    (_hu : IsKSHarmonicOn (𝓘(ℝ, ℂ)) Set.univ u.toFun)
    (_hg : u.HasLogarithmicEnergyGrowth)
    (f : ContinuousMap (LocalMonodromyDisc 1)
      (GrowthQuotient (FundamentalGroup A.surface.carrier A.basepoint) Mt))
    (F : GrowthDisc → M)
    (_hF : letI : ChartedSpace ℂ GrowthDisc := growthDiscCharts
      MDifferentiable growthComplexModel (𝓘(ℂ, ℂ)) F)
    (_he : ∀ z : LocalMonodromyDisc 1, F (growthDiscInclusion z) =
      (curveOrbitQuotientDescend U.quotientCover (f z) : M))
    (l : PuncturedDiskLift f) :
    (l.pullbackSection (curveOrbitQuotientCover U.quotientCover) A.rho
      u.equivariant).AllAnnuliLogarithmicEstimate := by
  classical
  have hp := U.quotientCover
  have hsemi : Metric.IsSemisimple
      (A.rho (localMonodromy (curveOrbitQuotientCover U.quotientCover) zero_lt_one f l.baseLift)) := by
    rw [_hρ]
    exact mcgCompletionAction_isSemisimple _
  let F' : ℂ → M := fun z =>
    if h : z ∈ Metric.ball (0 : ℂ) 1 then F ⟨z, h⟩ else F curveGrowthOrigin
  have hF'eq : ∀ z : GrowthDisc, F' z = F z := fun z => dite_eq_left z.2
  have hF'd : ∀ z : ℂ, ‖z‖ < 1 → MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F' z := fun z hz =>
    curveGrowthDisk_extend_MDifferentiableAt _hF hF'eq ⟨z, mem_ball_zero_iff.2 hz⟩
  have hF'f : ∀ z : LocalMonodromyDisc 1,
      F' z = (curveOrbitQuotientDescend U.quotientCover (f z) : M) := fun z =>
    (hF'eq (growthDiscInclusion z)).trans (_he z)
  have hproj : ∀ s : ℂ, 0 < s.re → (U.projection (ladBeta l s) : M) = F' (Complex.exp (-s)) := by
    intro s hs
    have h1 := ladExp_mem_punc hs
    have h2 := ladTheta_eq U.quotientCover f
      ⟨Complex.exp (-s), mem_ball_zero_iff.2 h1.2, h1.1⟩
    rw [ladBeta_proj U.quotientCover l hs]
    exact (congrArg Subtype.val h2).trans
      (hF'f ⟨Complex.exp (-s), mem_ball_zero_iff.2 h1.2, h1.1⟩).symm
  let V : ℂ → Mt := fun z => ladBeta l ((starRingEnd ℂ) z)
  have hO : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hβ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (ladBeta l) {s : ℂ | 0 < s.re} := by
    refine ladLift_contMDiff U.projection_localBiholomorph hO (ladBeta_continuousOn l) ?_
    intro s hs
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s : ℂ => F' (Complex.exp (-s))) s :=
      MDifferentiableAt.comp (g := F') (f := fun s : ℂ => Complex.exp (-s)) s
        (hF'd _ (ladExp_mem_punc hs).2)
        (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-s)) s).mdifferentiableAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hs] with t ht using hproj t ht
  have hconj : ∀ z ∈ diskHalfCylinder 1, (starRingEnd ℂ) z ∈ {s : ℂ | 0 < s.re} := by
    intro z hz
    change 0 < ((starRingEnd ℂ) z).re
    simpa using pbn_mem_half.1 hz
  have hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 V (diskHalfCylinder 1) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun z : ℂ => (starRingEnd ℂ) z) :=
      Complex.conjCLE.contDiff.contMDiff
    exact hβ.comp h1.contMDiffOn hconj
  have hamb : ∀ z ∈ diskHalfCylinder 1,
      (l.pullbackSection (curveOrbitQuotientCover U.quotientCover) A.rho u.equivariant).ambient z =
        u.toFun (V z) := fun z hz =>
    ladPullback_ambient U.quotientCover u.equivariant l (pbn_mem_half.1 hz)
  have hopen : IsOpen (diskHalfCylinder 1) := lgHalfCylinder_isOpen 1
  have hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1)
      (l.pullbackSection (curveOrbitQuotientCover U.quotientCover) A.rho u.equivariant).ambient :=
    lgLocallyFinite_congr (hasLocallyFiniteKSEnergy_of_locallyLipschitzOn 𝓘(ℝ, ℂ) hopen
      (ladPull_lipschitz U hmetric _hu hopen hV)) hopen subset_rfl (fun z hz => (hamb z hz).symm)
  have hsub : u.HasSublogarithmicGrowth :=
    (PuncturedSurfaceSection.hasLogarithmicEnergyGrowth_iff_hasSublogarithmicGrowth u
      (evConformalOnPunctureDisks U hmetric) _hu).1 _hg
  have hqd : letI : ChartedSpace ℂ (LocalMonodromyDisc 1) := growthPuncturedDiscCharts
      MDifferentiable growthComplexModel (𝓘(ℂ, ℂ))
        (fun z => (curveOrbitQuotientDescend U.quotientCover (f z) : M)) := by
    have h1 := curveGrowthDisk_subtype_holomorphic (O := curveGrowthPuncturedOpen)
      (U := Metric.ball 0 1) (F := F') Metric.isOpen_ball (fun z hz => hz.1)
      (fun z hz => (hF'd z (mem_ball_zero_iff.1 hz)).mdifferentiableWithinAt)
    have h2 : (fun z : LocalMonodromyDisc 1 =>
        (curveOrbitQuotientDescend U.quotientCover (f z) : M)) = fun z : LocalMonodromyDisc 1 => F' (z : ℂ) :=
      funext fun z => (hF'f z).symm
    rw [h2]
    exact h1
  have hg := (PuncturedSurfaceSection.hasSublogarithmicGrowth_iff_holomorphic_disks u _hu).1 hsub
    f hqd ⟨F, _hF, _he⟩ l
  obtain ⟨R₀, h0, h1, hh⟩ := ladCurve_tail U hmetric _hu hV hF'd (fun p hp =>
    hproj _ (hconj p hp))
  refine ladAllAnnuli_of_tail hsemi _ hs hg h0 h1 (fun p hp => ?_)
  obtain ⟨W, F₁, hW, hpW, hWs, hF₁, hF₁h⟩ := hh p hp
  exact ⟨W, F₁, hW, hpW, hWs,
    fun z hz => (hF₁ hz).trans (hamb z (ladHalfSub h0 h1 (hWs hz))).symm, hF₁h⟩
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_all_disks_ccc79ab5"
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
