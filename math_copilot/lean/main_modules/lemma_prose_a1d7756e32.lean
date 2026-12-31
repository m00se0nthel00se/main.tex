import AwmPrelude.M11f37a989c600ab7f1c1a6b32a71bd1c
import PaperLib.AlgebraicGeometry.Analytification.Affine
import PaperLib.AlgebraicGeometry.Analytification.Basic
import PaperLib.AlgebraicGeometry.Analytification.Morphism
import PaperLib.AlgebraicGeometry.Analytification.NonarchimedeanCurve.AnalyticMaps
import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.Etale.BertiniSectionConnected
import PaperLib.AlgebraicGeometry.Compactification.BoundaryBlowup
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Chart
import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AffineDistanceVanishing
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Picard.Basic
import PaperLib.AlgebraicGeometry.RegularLocus.Basic
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularBlowupDim
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import TauCeti.AlgebraicGeometry.Compactification.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Projectivization.AffineChart
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.GradedAlgebra.Quotient
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Catenary
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.UniversallyCatenary
import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.ClosedCover
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_structure_0807c6ba
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_qp_compactification_3d7e9949
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_smooth_projective_submanifold_3bca3176
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_snc_boundary_b784db3b
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_normal_tubes_afd98934
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_projective_subvariety_9c306d4f
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndef_algebraic_morphism_7905f9fc
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Ndefinition_prose_ff15d3a2db_114a4281
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_base_locus_dff2b1d8
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bertini_eee61ee2
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_zariski_connectedness_8814e791
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_lefschetz_d5ed0486
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_ci_curve_lefschetz_39774a46
import AwmState.P58_6208ef0f.Dmain_0d6e4079.Nfact_bddm_bertini_family_d3caf991
def AwmBuild.AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_a1d7756e32_1e88c5f6 : String := "5ac8e4cd9d954fb1b1dbd8b9744dc408"
set_option autoImplicit false
set_option autoImplicit false
open scoped Manifold Topology
noncomputable section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}

/-- The sum of the cutting ideals defines the scheme-theoretic intersection. -/
noncomputable def QPCompactification.completeIntersectionIdeal (C : QPCompactification S)
    {r : ℕ} {L : Fin r → InvertibleSheaf C.Xbar_alg}
    (s : ∀ i, BertiniSections (L i)) : C.Xbar_alg.IdealSheafData :=
  ⨆ i, (L i).zeroLocusIdealSheaf (s i)

/-- The cutting hypersurfaces and the boundary form a joint SNC divisor, and the
scheme-theoretic complete intersection is a smooth curve avoiding the boundary crossings. -/
def QPCompactification.IsSmoothTransverseCompleteIntersectionCurve
    (C : QPCompactification S) (B : C.SNCBoundary)
    {L : Fin (Module.finrank ℂ E - 1) → InvertibleSheaf C.Xbar_alg}
    (s : ∀ i, BertiniSections (L i)) : Prop :=
  let I := C.completeIntersectionIdeal s
  let Z := C.divisorAnalyticPoints I
  SmoothOfRelativeDimension 1 (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))) ∧
    C.IsSNCWithHypersurfaces B (fun i => (L i).zeroLocusIdealSheaf (s i)) ∧
    Disjoint Z B.crossings

section OciHU
open Metric Set Filter Topology

/-- A holomorphic function on a ball whose zero set is a coordinate hyperplane has either
nowhere zero or identically zero differential along that hyperplane. -/
theorem ociAux_fderiv_eq_zero_of_hyperplane {d : ℕ} (k : Fin d) (F : (Fin d → ℂ) → ℂ) {r : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r))
    (hzero : ∀ z ∈ ball (0 : Fin d → ℂ) r, (F z = 0 ↔ z k = 0))
    {a b : Fin d → ℂ} (ha : a ∈ ball (0 : Fin d → ℂ) r) (hb : b ∈ ball (0 : Fin d → ℂ) r)
    (hak : a k = 0) (hbk : b k = 0) (hFb : fderiv ℂ F b = 0) : fderiv ℂ F a = 0 := by
  classical
  by_contra hFa
  set e : Fin d → ℂ := Pi.single k 1 with he
  have hek : e k = 1 := by simp [he]
  have hen : ‖e‖ = 1 := by rw [he, Pi.norm_single]; simp
  have hFan : AnalyticOnNhd ℂ F (ball 0 r) := hF.analyticOnNhd_of_finiteDimensional isOpen_ball
  have hline : ∀ z ∈ ball (0 : Fin d → ℂ) r, z k = 0 → fderiv ℂ F z e = 0 →
      fderiv ℂ F z = 0 := by
    intro z hz hzk hze
    ext v
    have h2 : (v - v k • e) k = 0 := by simp [hek]
    have h3 : fderiv ℂ F z (v - v k • e) = 0 := by
      set w := v - v k • e
      have hd : HasFDerivAt F (fderiv ℂ F z) z :=
        (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
      have hl : HasDerivAt (fun t : ℂ => z + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0:ℂ)).smul_const w).const_add z
      have hcomp : HasDerivAt (fun t : ℂ => F (z + t • w)) (fderiv ℂ F z w) 0 := by
        have hd' : HasFDerivAt F (fderiv ℂ F z) (z + (0:ℂ) • w) := by simpa using hd
        exact hd'.comp_hasDerivAt (0:ℂ) hl
      have hev : (fun t : ℂ => F (z + t • w)) =ᶠ[𝓝 0] fun _ => (0:ℂ) := by
        have hcont : ContinuousAt (fun t : ℂ => z + t • w) 0 := hl.continuousAt
        have hmem : ∀ᶠ t in 𝓝 (0:ℂ), z + t • w ∈ ball (0 : Fin d → ℂ) r :=
          hcont.eventually_mem (isOpen_ball.mem_nhds (by simpa using hz))
        filter_upwards [hmem] with t ht
        rw [hzero _ ht]
        simp [hzk, h2]
      exact hcomp.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hev)
    have h1 : v = v k • e + (v - v k • e) := by abel
    rw [h1, map_add, map_smul, hze, h3]; simp
  set γ : ℂ → (Fin d → ℂ) := fun t => b + t • (a - b) with hγ
  have hγk : ∀ t, γ t k = 0 := by intro t; simp [hγ, hak, hbk]
  have hγ0 : γ 0 = b := by simp [hγ]
  have hγ1 : γ 1 = a := by simp [hγ]
  have hγan : ∀ t, AnalyticAt ℂ γ t := by
    intro t
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγc : Continuous γ := by fun_prop
  set Ω : Set ℂ := γ ⁻¹' ball 0 r with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.preimage hγc
  have hΩconv : Convex ℝ Ω := by
    intro x hx y hy s t hs ht hst
    have hs' : γ (s • x + t • y) = s • γ x + t • γ y := by
      have : (s : ℂ) + t = 1 := by exact_mod_cast hst
      ext j
      simp only [hγ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (-(b j)) * this
    change γ (s • x + t • y) ∈ ball 0 r
    rw [hs']
    exact (convex_ball (0 : Fin d → ℂ) r) hx hy hs ht hst
  have h0Ω : (0:ℂ) ∈ Ω := by change γ 0 ∈ ball 0 r; rw [hγ0]; exact hb
  have h1Ω : (1:ℂ) ∈ Ω := by change γ 1 ∈ ball 0 r; rw [hγ1]; exact ha
  set g : ℂ → ℂ := fun t => fderiv ℂ F (γ t) e with hg
  have hgan : AnalyticOnNhd ℂ g Ω := by
    intro t ht
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ F (γ t)) t :=
      (hFan.fderiv (γ t) ht).comp (hγan t)
    exact (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp h1
  have hg0 : g 0 = 0 := by simp [hg, hγ0, hFb]
  have hg1 : g 1 ≠ 0 := by
    intro h
    exact hFa (hline a ha hak (by simpa [hg, hγ1] using h))
  have hne : ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ≠ 0 := by
    rcases (hgan 0 h0Ω).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hΩconv.isPreconnected h0Ω h h1Ω) hg1
    · exact h
  obtain ⟨ρ, hρ, hρΩ, hρg⟩ : ∃ ρ > 0, closedBall (0:ℂ) ρ ⊆ Ω ∧
      ∀ t ∈ closedBall (0:ℂ) ρ, t ≠ 0 → g t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ Ω ∧ (t ≠ 0 → g t ≠ 0) :=
      (hΩo.eventually_mem h0Ω).and (eventually_nhdsWithin_iff.mp hne)
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h1
    exact ⟨ρ, hρ, fun t ht => (h ht).1, fun t ht => (h ht).2⟩
  have hsph : ∀ t ∈ sphere (0:ℂ) ρ, t ∈ closedBall (0:ℂ) ρ := fun t ht => sphere_subset_closedBall ht
  have hsph0 : ∀ t ∈ sphere (0:ℂ) ρ, t ≠ 0 := by
    rintro t ht rfl
    simp at ht; exact hρ.ne ht
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ t ∈ sphere (0:ℂ) ρ, δ ≤ ‖g t‖ := by
    have hcont : ContinuousOn (fun t => ‖g t‖) (sphere (0:ℂ) ρ) :=
      (hgan.continuousOn.mono fun t ht => hρΩ (hsph t ht)).norm
    obtain ⟨t0, ht0, hmin⟩ := (isCompact_sphere (0:ℂ) ρ).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hρ.le) hcont
    exact ⟨‖g t0‖, norm_pos_iff.mpr (hρg t0 (hsph t0 ht0) (hsph0 t0 ht0)), fun t ht => hmin ht⟩
  -- lower bound on the circle
  have hi : ∀ᶠ s in 𝓝 (0:ℂ), ∀ t ∈ sphere (0:ℂ) ρ, δ / 2 * ‖s‖ ≤ ‖F (γ t + s • e)‖ := by
    refine (isCompact_sphere (0:ℂ) ρ).eventually_forall_of_forall_eventually fun t0 ht0 => ?_
    have ht0Ω : γ t0 ∈ ball (0 : Fin d → ℂ) r := hρΩ (hsph t0 ht0)
    have hstr : HasStrictFDerivAt F (fderiv ℂ F (γ t0)) (γ t0) :=
      (hFan _ ht0Ω).hasStrictFDerivAt
    have hmap : Tendsto (fun p : ℂ × ℂ => (γ p.2 + p.1 • e, γ p.2)) (𝓝 (0, t0))
        (𝓝 (γ t0, γ t0)) := by
      have : Continuous (fun p : ℂ × ℂ => (γ p.2 + p.1 • e, γ p.2)) := by fun_prop
      simpa using this.tendsto (0, t0)
    have h1 := (hstr.isLittleO.comp_tendsto hmap).bound (half_pos hδ)
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t0), γ p.2 ∈ ball (0 : Fin d → ℂ) r :=
      ((hγc.comp continuous_snd).tendsto (0, t0)).eventually_mem (isOpen_ball.mem_nhds ht0Ω)
    filter_upwards [h1, h2] with p hp hp2
    have hF0 : F (γ p.2) = 0 := (hzero _ hp2).mpr (hγk _)
    simp only [Function.comp_apply, hF0, sub_zero, add_sub_cancel_left, map_smul, norm_smul,
      hen, mul_one] at hp
    have h3 : ‖p.1 • (fderiv ℂ F (γ t0)) e‖ - ‖F (γ p.2 + p.1 • e)‖ ≤ δ / 2 * ‖p.1‖ := by
      refine (norm_sub_norm_le _ _).trans ?_
      rwa [norm_sub_rev]
    have h4 : δ * ‖p.1‖ ≤ ‖p.1 • (fderiv ℂ F (γ t0)) e‖ := by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hδg t0 ht0) (norm_nonneg _)
    linarith
  have hii : ∀ᶠ s in 𝓝 (0:ℂ), ∀ t ∈ closedBall (0:ℂ) ρ, γ t + s • e ∈ ball (0 : Fin d → ℂ) r := by
    refine (isCompact_closedBall (0:ℂ) ρ).eventually_forall_of_forall_eventually fun t0 ht0 => ?_
    have hcont : Continuous (fun p : ℂ × ℂ => γ p.2 + p.1 • e) := by fun_prop
    exact (hcont.tendsto (0, t0)).eventually_mem (isOpen_ball.mem_nhds (by
      change γ t0 + (0:ℂ) • e ∈ ball 0 r
      rw [zero_smul, add_zero]; exact hρΩ ht0))
  have hiii : ∀ᶠ s in 𝓝 (0:ℂ), ‖F (b + s • e)‖ ≤ δ / 4 * ‖s‖ := by
    have hd : HasFDerivAt F (0 : (Fin d → ℂ) →L[ℂ] ℂ) (b + (0:ℂ) • e) := by
      have := (hF.differentiableAt (isOpen_ball.mem_nhds hb)).hasFDerivAt
      rw [hFb] at this
      simpa using this
    have hl : HasDerivAt (fun s : ℂ => b + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const e).const_add b
    have h1 : HasDerivAt (fun s : ℂ => F (b + s • e)) 0 0 := by
      have h := hd.comp_hasDerivAt (0:ℂ) hl
      rwa [zero_apply] at h
    have h2 := (hasDerivAt_iff_isLittleO.mp h1).bound (show (0:ℝ) < δ / 4 by positivity)
    have hFb0 : F b = 0 := (hzero b hb).mpr hbk
    filter_upwards [h2] with s hs
    simpa [hFb0] using hs
  have hex : ∃ s : ℂ, s ≠ 0 ∧ (∀ t ∈ sphere (0:ℂ) ρ, δ / 2 * ‖s‖ ≤ ‖F (γ t + s • e)‖) ∧
      (∀ t ∈ closedBall (0:ℂ) ρ, γ t + s • e ∈ ball (0 : Fin d → ℂ) r) ∧
      ‖F (b + s • e)‖ ≤ δ / 4 * ‖s‖ := by
    have h : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 ∧
        (∀ t ∈ sphere (0:ℂ) ρ, δ / 2 * ‖s‖ ≤ ‖F (γ t + s • e)‖) ∧
        (∀ t ∈ closedBall (0:ℂ) ρ, γ t + s • e ∈ ball (0 : Fin d → ℂ) r) ∧
        ‖F (b + s • e)‖ ≤ δ / 4 * ‖s‖ :=
      eventually_mem_nhdsWithin.and ((hi.filter_mono nhdsWithin_le_nhds).and
        ((hii.filter_mono nhdsWithin_le_nhds).and (hiii.filter_mono nhdsWithin_le_nhds)))
    exact h.exists
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ := hex
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hFne : ∀ t ∈ closedBall (0:ℂ) ρ, F (γ t + s • e) ≠ 0 := by
    intro t ht h
    rw [hzero _ (hs2 t ht)] at h
    simp [hγk, hek] at h
    exact hs0 h
  have hdiff : DiffContOnCl ℂ (fun t => (F (γ t + s • e))⁻¹) (ball (0:ℂ) ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hρ.ne']
    intro t ht
    have h1 : DifferentiableAt ℂ (fun t => F (γ t + s • e)) t := by
      have h2 : DifferentiableAt ℂ F (γ t + s • e) :=
        hF.differentiableAt (isOpen_ball.mem_nhds (hs2 t ht))
      exact h2.comp t ((hγan t).differentiableAt.add_const _)
    exact (h1.inv (hFne t ht)).differentiableWithinAt
  have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdiff
    (C := (δ / 2 * ‖s‖)⁻¹) (by
      intro t ht
      rw [frontier_ball _ hρ.ne'] at ht
      rw [norm_inv]
      exact inv_anti₀ (by positivity) (hs1 t ht)) (z := 0)
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv, hγ0] at hbound
  have hFbpos : 0 < ‖F (b + s • e)‖ := by
    have := hFne 0 (mem_closedBall_self hρ.le)
    rw [hγ0] at this
    exact norm_pos_iff.mpr this
  have h5 := (inv_le_inv₀ hFbpos (by positivity)).mp hbound
  nlinarith
end OciHU

section OciTOP
open Metric Set Filter Topology

/-- Removing a closed set of isolated points with connected punctured neighborhoods from a
connected set leaves a connected set. -/
theorem ociAux_isConnected_diff {Y : Type*} [TopologicalSpace Y] {Z B : Set Y}
    (hZ : _root_.IsConnected Z) (hB : IsClosed B)
    (hloc : ∀ x ∈ Z ∩ B, ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧ ((Z ∩ O) \ {x}).Nonempty ∧
      IsPreconnected ((Z ∩ O) \ {x}) ∧ Disjoint ((Z ∩ O) \ {x}) B) :
    _root_.IsConnected (Z \ B) := by
  choose! O hOo hOx hOne hOpre hOdisj using hloc
  have hsub : ∀ x ∈ Z ∩ B, (Z ∩ O x) \ {x} ⊆ Z \ B := fun x hx y hy =>
    ⟨hy.1.1, fun hyB => Set.disjoint_left.mp (hOdisj x hx) hy hyB⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := hZ.nonempty
    by_cases hzB : z ∈ B
    · exact (hOne z ⟨hz, hzB⟩).mono (hsub z ⟨hz, hzB⟩)
    · exact ⟨z, hz, hzB⟩
  · intro u v hu hv huv hneu hnev
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    let U : Set Y := (u \ B) ∪ ⋃ x ∈ {x | x ∈ Z ∩ B ∧ (Z ∩ O x) \ {x} ⊆ u}, O x
    let V : Set Y := (v \ B) ∪ ⋃ x ∈ {x | x ∈ Z ∩ B ∧ (Z ∩ O x) \ {x} ⊆ v}, O x
    have hU : IsOpen U := (hu.sdiff hB).union (isOpen_biUnion fun x hx => hOo x hx.1)
    have hV : IsOpen V := (hv.sdiff hB).union (isOpen_biUnion fun x hx => hOo x hx.1)
    have hcov : Z ⊆ U ∪ V := by
      intro z hz
      by_cases hzB : z ∈ B
      · have hsub' : (Z ∩ O z) \ {z} ⊆ u ∨ (Z ∩ O z) \ {z} ⊆ v := by
          refine isPreconnected_iff_subset_of_disjoint.mp (hOpre z ⟨hz, hzB⟩) u v hu hv
            ((hsub z ⟨hz, hzB⟩).trans huv) ?_
          rw [Set.eq_empty_iff_forall_notMem]
          intro y hy
          exact Set.eq_empty_iff_forall_notMem.mp hcon y ⟨hsub z ⟨hz, hzB⟩ hy.1, hy.2⟩
        rcases hsub' with h | h
        · exact Or.inl (Or.inr (Set.mem_biUnion (show z ∈ {x | x ∈ Z ∩ B ∧ _} from
            ⟨⟨hz, hzB⟩, h⟩) (hOx z ⟨hz, hzB⟩)))
        · exact Or.inr (Or.inr (Set.mem_biUnion (show z ∈ {x | x ∈ Z ∩ B ∧ _} from
            ⟨⟨hz, hzB⟩, h⟩) (hOx z ⟨hz, hzB⟩)))
      · rcases huv ⟨hz, hzB⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, hzB⟩)
        · exact Or.inr (Or.inl ⟨h, hzB⟩)
    have hneU : (Z ∩ U).Nonempty := by
      obtain ⟨z, hz, hzu⟩ := hneu
      exact ⟨z, hz.1, Or.inl ⟨hzu, hz.2⟩⟩
    have hneV : (Z ∩ V).Nonempty := by
      obtain ⟨z, hz, hzv⟩ := hnev
      exact ⟨z, hz.1, Or.inl ⟨hzv, hz.2⟩⟩
    obtain ⟨z, hz, hzU, hzV⟩ := hZ.isPreconnected U V hU hV hcov hneU hneV
    -- description of membership
    have key : ∀ w : Set Y, z ∈ (w \ B) ∪ ⋃ x ∈ {x | x ∈ Z ∩ B ∧ (Z ∩ O x) \ {x} ⊆ w}, O x →
        (z ∉ B ∧ z ∈ w) ∨ (z ∈ B ∧ (Z ∩ O z) \ {z} ⊆ w) := by
      intro w hw
      rcases hw with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · obtain ⟨x, ⟨hx, hxw⟩, hzx⟩ := Set.mem_iUnion₂.mp h
        by_cases hzB : z ∈ B
        · right
          have : z = x := by
            by_contra hne
            exact Set.disjoint_left.mp (hOdisj x hx) ⟨⟨hz, hzx⟩, hne⟩ hzB
          subst this
          exact ⟨hzB, hxw⟩
        · left
          refine ⟨hzB, hxw ⟨⟨hz, hzx⟩, ?_⟩⟩
          rintro rfl
          exact hzB hx.2
    rcases key u hzU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases key v hzV with ⟨_, h3⟩ | ⟨h3, _⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hcon z ⟨⟨hz, h1⟩, h2, h3⟩
      · exact h1 h3
    · rcases key v hzV with ⟨h3, _⟩ | ⟨_, h3⟩
      · exact h3 h1
      · obtain ⟨y, hy⟩ := hOne z ⟨hz, h1⟩
        exact Set.eq_empty_iff_forall_notMem.mp hcon y ⟨hsub z ⟨hz, h1⟩ hy, h2 hy, h3 hy⟩
end OciTOP

section OciALG
open IsLocalRing in
/-- Quotient of a regular local ring by elements with linearly independent classes in the
cotangent space. -/
theorem ociAux_regular_quotient {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {ι : Type*} [DecidableEq ι] (f : ι → R) (T : Finset ι)
    (hf : ∀ i ∈ T, f i ∈ maximalIdeal R)
    (hind : ∀ a : ι → R, ∑ i ∈ T, a i * f i ∈ maximalIdeal R ^ 2 →
      ∀ i ∈ T, a i ∈ maximalIdeal R) :
    IsRegularLocalRing (R ⧸ T.sup fun i => Ideal.span {f i}) ∧
      ringKrullDim (R ⧸ T.sup fun i => Ideal.span {f i}) + (T.card : WithBot ℕ∞) =
        ringKrullDim R := by
  induction T using Finset.induction_on with
  | empty =>
    have e : (R ⧸ (∅ : Finset ι).sup fun i => Ideal.span {f i}) ≃+* R :=
      (Ideal.quotEquivOfEq (Finset.sup_empty)).trans (RingEquiv.quotientBot R)
    exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, by
      rw [ringKrullDim_eq_of_ringEquiv e]; simp⟩
  | insert a T ha ih =>
    set J : Ideal R := T.sup fun i => Ideal.span {f i} with hJ
    have hJmem : ∀ j ∈ J, ∃ b : ι → R, j = ∑ i ∈ T, b i * f i := by
      intro j hj
      have h1 : J ≤ Ideal.span (f '' (T : Set ι)) := by
        rw [hJ]
        refine Finset.sup_le fun i hi => ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨i, hi, rfl⟩
      have hj' := h1 hj
      rw [Ideal.span, Submodule.mem_span_image_finset_iff_exists_fun] at hj'
      obtain ⟨c, hc⟩ := hj'
      refine ⟨fun i => if h : i ∈ T then c ⟨i, h⟩ else 0, ?_⟩
      rw [← hc, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    obtain ⟨hreg, hdim⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (by
      intro b hb i hi
      have hne : ∀ k ∈ T, k ≠ a := fun k hk h => ha (h ▸ hk)
      have h := hind (fun k => if k = a then 0 else b k) (by
        rw [Finset.sum_insert ha, Finset.sum_congr rfl (g := fun k => b k * f k)]
        · simpa using hb
        · intro k hk
          simp [hne k hk]) i (Finset.mem_insert_of_mem hi)
      simpa [hne i hi] using h)
    have hJle : J ≤ maximalIdeal R := by
      rw [hJ]
      refine Finset.sup_le fun i hi => ?_
      rw [Ideal.span_singleton_le_iff_mem]
      exact hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a T)
    have hmap : maximalIdeal (R ⧸ J) = (maximalIdeal R).map (Ideal.Quotient.mk J) :=
      (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
    set x : R ⧸ J := Ideal.Quotient.mk J (f a) with hx
    have hxm : x ∈ maximalIdeal (R ⧸ J) := by rw [hmap]; exact Ideal.mem_map_of_mem _ hfa
    have hx2 : x ∉ maximalIdeal (R ⧸ J) ^ 2 := by
      intro h
      rw [hmap, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup] at h
      obtain ⟨m, hm, j, hj, hmj⟩ := Submodule.mem_sup.mp h
      obtain ⟨b, hb⟩ := hJmem j hj
      have hne : ∀ k ∈ T, k ≠ a := fun k hk h => ha (h ▸ hk)
      have h1 := hind (fun k => if k = a then 1 else - b k) (by
        rw [Finset.sum_insert ha, Finset.sum_congr rfl (g := fun k => - (b k * f k))]
        · rw [Finset.sum_neg_distrib, ← hb, ← hmj]; simpa using hm
        · intro k hk
          simp [hne k hk]) a (Finset.mem_insert_self a T)
      simp only [ite_true] at h1
      exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal R).ne_top h1
    have hreg' : IsRegularLocalRing ((R ⧸ J) ⧸ Ideal.span {x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ Ideal.zero_mem _)
    have hdom : IsDomain (R ⧸ J) := inferInstance
    have hdim' : ringKrullDim ((R ⧸ J) ⧸ Ideal.span {x}) + 1 = ringKrullDim (R ⧸ J) :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hx0) hxm
    have hI : (insert a T).sup (fun i => Ideal.span {f i}) = J ⊔ Ideal.span {f a} := by
      rw [Finset.sup_insert, sup_comm]
    have e : ((R ⧸ J) ⧸ Ideal.span {x}) ≃+*
        (R ⧸ (insert a T).sup fun i => Ideal.span {f i}) :=
      ((Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton])).trans
        (DoubleQuot.quotQuotEquivQuotSup J (Ideal.span {f a}))).trans
        (Ideal.quotEquivOfEq hI.symm)
    refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv e, Finset.card_insert_of_notMem ha, ← hdim, ← hdim']
    push_cast
    rw [add_assoc, add_comm (1 : WithBot ℕ∞)]

open IsLocalRing in
/-- If the quotient by `m` elements drops the embedding dimension by at least `m`, then none of
the elements lies in the square of the maximal ideal. -/
theorem ociAux_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → R) {I : Ideal R}
    (hf : ∀ i, f i ∈ maximalIdeal R) (hI : I = Ideal.span (Set.range f)) [IsLocalRing (R ⧸ I)]
    (hdim : (maximalIdeal (R ⧸ I)).spanFinrank + Fintype.card ι ≤ (maximalIdeal R).spanFinrank)
    (i₀ : ι) : f i₀ ∉ maximalIdeal R ^ 2 := by
  intro h0
  have hmap : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  set k := (maximalIdeal (R ⧸ I)).spanFinrank with hk
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (R ⧸ I)))
  classical
  let lift : R ⧸ I → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hlift : ∀ y, Ideal.Quotient.mk I (lift y) = y :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  let G : Finset R := s.image lift ∪ (Finset.univ.erase i₀).image f
  have hle : maximalIdeal R ≤ Ideal.span (G : Set R) ⊔ maximalIdeal R • maximalIdeal R := by
    intro r hr
    have h1 : Ideal.Quotient.mk I r ∈ Submodule.span (R ⧸ I) (s : Set (R ⧸ I)) := by
      rw [hspan, hmap]; exact Ideal.mem_map_of_mem _ hr
    have h2 : Submodule.span (R ⧸ I) (s : Set (R ⧸ I)) =
        (Ideal.span ((s.image lift : Finset R) : Set R)).map (Ideal.Quotient.mk I) := by
      rw [Ideal.map_span]
      congr 1
      ext y
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · intro hy; exact ⟨_, ⟨y, hy, rfl⟩, hlift y⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hlift]
    rw [h2, Ideal.mem_quotient_iff_mem_sup] at h1
    have h3 : I ≤ Ideal.span (G : Set R) ⊔ maximalIdeal R • maximalIdeal R := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        refine Submodule.mem_sup_right ?_
        rwa [smul_eq_mul, ← pow_two]
      · refine Submodule.mem_sup_left (Ideal.subset_span ?_)
        simp only [G, Finset.coe_union, Finset.coe_image]
        exact Or.inr ⟨i, by simp [hi], rfl⟩
    have h4 : Ideal.span ((s.image lift : Finset R) : Set R) ≤ Ideal.span (G : Set R) :=
      Ideal.span_mono (by simp [G])
    exact (sup_le (h4.trans le_sup_left) h3) h1
  have hle' : maximalIdeal R ≤ Ideal.span (G : Set R) :=
    Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) hle
  have hge : Ideal.span (G : Set R) ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    intro r hr
    simp only [G, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hr
    rcases hr with ⟨y, hy, rfl⟩ | ⟨i, _, rfl⟩
    · by_contra hnot
      have hu : IsUnit (lift y) := by simpa using hnot
      have hy' : y ∈ maximalIdeal (R ⧸ I) := by
        rw [← hspan]; exact Submodule.subset_span hy
      have := hu.map (Ideal.Quotient.mk I)
      rw [hlift] at this
      exact (IsLocalRing.mem_maximalIdeal y).mp hy' this
    · exact hf i
  have hcard : (maximalIdeal R).spanFinrank ≤ G.card := by
    rw [← le_antisymm hge hle']
    exact Submodule.spanFinrank_span_le_ncard_of_finite G.finite_toSet |>.trans
      (by rw [Set.ncard_coe_finset])
  have hG : G.card ≤ k + (Fintype.card ι - 1) := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans hs.le
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  omega
end OciALG

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology

section OciEval
variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]

open Classical in
/-- Total evaluation of a section at a complex point (zero off its domain). -/
def ociEv (U : X.Opens) (f : Γ(X, U)) (p : X.Analytification ℂ) : ℂ :=
  if hp : ⊤ ≤ p.hom ⁻¹ᵁ U then p.evalSection U hp f else 0

theorem ociEv_of_mem {U : X.Opens} (f : Γ(X, U)) {p : X.Analytification ℂ}
    (hp : p.toScheme ∈ U) : ociEv U f p =
      p.evalSection U (Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp) f := by
  rw [ociEv, dite_eq_left]

theorem ociEv_add (U : X.Opens) (f g : Γ(X, U)) (p : X.Analytification ℂ) :
    ociEv U (f + g) p = ociEv U f p + ociEv U g p := by
  unfold ociEv; split_ifs <;> simp

theorem ociEv_mul (U : X.Opens) (f g : Γ(X, U)) (p : X.Analytification ℂ) :
    ociEv U (f * g) p = ociEv U f p * ociEv U g p := by
  unfold ociEv; split_ifs <;> simp

theorem ociEv_res {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U)) {p : X.Analytification ℂ}
    (hp : p.toScheme ∈ V) :
    ociEv V (X.presheaf.map (homOfLE h).op f) p = ociEv U f p := by
  rw [ociEv_of_mem _ hp, ociEv_of_mem _ (h hp), Scheme.Analytification.evalSection_res]

theorem ociEv_congr_of_germ_eq {U V : X.Opens} {x : X} (hU : x ∈ U) (hV : x ∈ V)
    (f : Γ(X, U)) (g : Γ(X, V))
    (h : X.presheaf.germ U x hU f = X.presheaf.germ V x hV g) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ U ∧ W ≤ V ∧
      ∀ p : X.Analytification ℂ, p.toScheme ∈ W → ociEv U f p = ociEv V g p := by
  obtain ⟨W, hxW, iU, iV, hW⟩ := X.presheaf.germ_eq x hU hV f g h
  refine ⟨W, hxW, iU.le, iV.le, fun p hp => ?_⟩
  rw [← ociEv_res iU.le f hp, ← ociEv_res iV.le g hp]
  exact congrArg (fun s => ociEv W s p) hW

theorem ociEv_eq_zero_iff {U : X.Opens} (f : Γ(X, U)) {p : X.Analytification ℂ}
    (hp : p.toScheme ∈ U) :
    ociEv U f p = 0 ↔ X.presheaf.germ U p.toScheme hp f ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk p.toScheme) := by
  rw [ociEv_of_mem _ hp, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← Scheme.mem_basicOpen (X := X) f p.toScheme hp,
    Scheme.Analytification.toScheme_mem_basicOpen_iff, not_not]

/-- Value of a germ at a complex point. -/
def ociVal (p : X.Analytification ℂ) (r : X.presheaf.stalk p.toScheme) : ℂ :=
  ociEv _ (X.presheaf.exists_germ_eq r).choose_spec.choose_spec.choose p

theorem ociVal_germ {U : X.Opens} {p : X.Analytification ℂ} (hp : p.toScheme ∈ U)
    (f : Γ(X, U)) : ociVal p (X.presheaf.germ U p.toScheme hp f) = ociEv U f p := by
  have h := X.presheaf.exists_germ_eq (X.presheaf.germ U p.toScheme hp f)
  obtain ⟨W, hxW, -, -, hW⟩ := ociEv_congr_of_germ_eq h.choose_spec.choose hp
    h.choose_spec.choose_spec.choose f h.choose_spec.choose_spec.choose_spec
  exact hW p hxW

theorem ociVal_eq_zero_iff {p : X.Analytification ℂ} (r : X.presheaf.stalk p.toScheme) :
    ociVal p r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk p.toScheme) := by
  obtain ⟨U, hU, f, rfl⟩ := X.presheaf.exists_germ_eq r
  rw [ociVal_germ, ociEv_eq_zero_iff]

/-- Two germs have representatives on a common open set. -/
theorem oci_exists_common_rep {x : X} (a b : X.presheaf.stalk x) :
    ∃ (W : X.Opens) (hW : x ∈ W) (f g : Γ(X, W)),
      X.presheaf.germ W x hW f = a ∧ X.presheaf.germ W x hW g = b := by
  obtain ⟨U, hU, f, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hVU, hV, g, rfl⟩ := X.presheaf.exists_le_germ_eq b hU
  exact ⟨V, hV, X.presheaf.map (homOfLE hVU).op f, g,
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) x hV f, rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A holomorphic parametrization of complex points near a point. -/
structure OciParam (g : V → X.Analytification ℂ) (z₀ : V) : Prop where
  cont : ContinuousAt g z₀
  diff : ∀ (U : X.Opens) (f : Γ(X, U)), (g z₀).toScheme ∈ U →
    DifferentiableAt ℂ (fun z => ociEv U f (g z)) z₀

/-- Derivative of a germ along a parametrization. -/
def ociD (g : V → X.Analytification ℂ) (z₀ : V) (r : X.presheaf.stalk (g z₀).toScheme) :
    V →L[ℂ] ℂ :=
  fderiv ℂ (fun z => ociEv _ (X.presheaf.exists_germ_eq r).choose_spec.choose_spec.choose (g z)) z₀

variable {g : V → X.Analytification ℂ} {z₀ : V}

theorem OciParam.eventually_mem (hg : OciParam g z₀) {U : X.Opens} (hU : (g z₀).toScheme ∈ U) :
    ∀ᶠ z in 𝓝 z₀, (g z).toScheme ∈ U :=
  (Scheme.Analytification.continuous_toScheme.continuousAt.comp hg.cont).eventually_mem
    (U.isOpen.mem_nhds hU)

theorem ociD_germ (hg : OciParam g z₀) {U : X.Opens} (hU : (g z₀).toScheme ∈ U) (f : Γ(X, U)) :
    ociD g z₀ (X.presheaf.germ U _ hU f) = fderiv ℂ (fun z => ociEv U f (g z)) z₀ := by
  have h := X.presheaf.exists_germ_eq (X.presheaf.germ U _ hU f)
  obtain ⟨W, hxW, -, -, hW⟩ := ociEv_congr_of_germ_eq h.choose_spec.choose hU
    h.choose_spec.choose_spec.choose f h.choose_spec.choose_spec.choose_spec
  exact Filter.EventuallyEq.fderiv_eq ((hg.eventually_mem hxW).mono fun z hz => hW _ hz)

theorem ociD_add (hg : OciParam g z₀) (a b : X.presheaf.stalk (g z₀).toScheme) :
    ociD g z₀ (a + b) = ociD g z₀ a + ociD g z₀ b := by
  obtain ⟨W, hW, f, h, rfl, rfl⟩ := oci_exists_common_rep a b
  rw [← map_add, ociD_germ hg, ociD_germ hg, ociD_germ hg, ← fderiv_add (hg.diff W f hW)
    (hg.diff W h hW)]
  exact congrArg (fun F => fderiv ℂ F z₀) (funext fun z => ociEv_add W f h (g z))

theorem ociD_mul (hg : OciParam g z₀) (a b : X.presheaf.stalk (g z₀).toScheme) :
    ociD g z₀ (a * b) = ociVal (g z₀) a • ociD g z₀ b + ociVal (g z₀) b • ociD g z₀ a := by
  obtain ⟨W, hW, f, h, rfl, rfl⟩ := oci_exists_common_rep a b
  rw [← map_mul, ociD_germ hg, ociD_germ hg, ociD_germ hg, ociVal_germ, ociVal_germ,
    ← fderiv_mul (hg.diff W f hW) (hg.diff W h hW)]
  exact congrArg (fun F => fderiv ℂ F z₀) (funext fun z => ociEv_mul W f h (g z))

theorem ociD_mul_of_mem (hg : OciParam g z₀) (a : X.presheaf.stalk (g z₀).toScheme)
    {b : X.presheaf.stalk (g z₀).toScheme}
    (hb : b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (g z₀).toScheme)) :
    ociD g z₀ (a * b) = ociVal (g z₀) a • ociD g z₀ b := by
  rw [ociD_mul hg, (ociVal_eq_zero_iff b).mpr hb]
  ext v
  simp

theorem ociD_zero (hg : OciParam g z₀) : ociD g z₀ 0 = 0 := by
  have := ociD_add hg 0 0
  simpa using this

theorem ociD_sum (hg : OciParam g z₀) {ι : Type*} (T : Finset ι)
    (a : ι → X.presheaf.stalk (g z₀).toScheme) :
    ociD g z₀ (∑ i ∈ T, a i) = ∑ i ∈ T, ociD g z₀ (a i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [ociD_zero hg]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ociD_add hg, ih]

open IsLocalRing in
theorem ociD_eq_zero_of_mem_sq (hg : OciParam g z₀) {r : X.presheaf.stalk (g z₀).toScheme}
    (hr : r ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme) ^ 2) : ociD g z₀ r = 0 := by
  rw [pow_two] at hr
  refine Submodule.mul_induction_on hr (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · rw [ociD_mul_of_mem hg m hn, (ociVal_eq_zero_iff m).mpr hm]
    ext v
    simp
  · rw [ociD_add hg, hx, hy, add_zero]

open IsLocalRing in
/-- Linear independence of differentials gives independence in the cotangent space. -/
theorem ociD_independent (hg : OciParam g z₀) {ι : Type*}
    (f : ι → X.presheaf.stalk (g z₀).toScheme) (T : Finset ι)
    (hf : ∀ i ∈ T, f i ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme))
    (hD : ∀ c : ι → ℂ, ∑ i ∈ T, c i • ociD g z₀ (f i) = 0 → ∀ i ∈ T, c i = 0)
    (a : ι → X.presheaf.stalk (g z₀).toScheme)
    (ha : ∑ i ∈ T, a i * f i ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme) ^ 2) :
    ∀ i ∈ T, a i ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme) := by
  intro i hi
  rw [← ociVal_eq_zero_iff]
  refine hD (fun i => ociVal (g z₀) (a i)) ?_ i hi
  rw [← ociD_eq_zero_of_mem_sq hg ha, ociD_sum hg]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ociD_mul_of_mem hg _ (hf j hj)]

open IsLocalRing in
/-- The cotangent comparison: a germ in the maximal ideal has zero differential exactly when
it lies in the square of the maximal ideal. -/
theorem ociD_eq_zero_iff [FiniteDimensional ℂ V] (hg : OciParam g z₀)
    [IsRegularLocalRing (X.presheaf.stalk (g z₀).toScheme)]
    (hdim : ringKrullDim (X.presheaf.stalk (g z₀).toScheme) = Module.finrank ℂ V)
    (hsurj : ∀ ℓ : V →L[ℂ] ℂ, ∃ h ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme),
      ociD g z₀ h = ℓ)
    {r : X.presheaf.stalk (g z₀).toScheme}
    (hr : r ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme)) :
    ociD g z₀ r = 0 ↔ r ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme) ^ 2 := by
  refine ⟨fun h0 => ?_, ociD_eq_zero_of_mem_sq hg⟩
  have hrank : (maximalIdeal (X.presheaf.stalk (g z₀).toScheme)).spanFinrank = Module.finrank ℂ V := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := X.presheaf.stalk (g z₀).toScheme)
    rw [hdim] at h
    exact_mod_cast h
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (X.presheaf.stalk (g z₀).toScheme)))
  have hrep : ∀ y ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme), ∃ a : s → X.presheaf.stalk (g z₀).toScheme, y = ∑ i : s, a i * (i : X.presheaf.stalk (g z₀).toScheme) := by
    intro y hy
    rw [← hspan, Submodule.mem_span_finset'] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨a, by rw [← ha]; rfl⟩
  have hsm : ∀ i : s, (i : X.presheaf.stalk (g z₀).toScheme) ∈ maximalIdeal (X.presheaf.stalk (g z₀).toScheme) := fun i => by
    rw [← hspan]; exact Submodule.subset_span i.2
  have hD : ∀ a : s → X.presheaf.stalk (g z₀).toScheme, ociD g z₀ (∑ i : s, a i * (i : X.presheaf.stalk (g z₀).toScheme)) =
      ∑ i : s, ociVal (g z₀) (a i) • ociD g z₀ (i : X.presheaf.stalk (g z₀).toScheme) := by
    intro a
    rw [ociD_sum hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ociD_mul_of_mem hg _ (hsm j)]
  have hcard : Fintype.card s = Module.finrank ℂ (V →L[ℂ] ℂ) := by
    rw [Fintype.card_coe, hs, hrank]
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm
  have hli : LinearIndependent ℂ (fun i : s => ociD g z₀ (i : X.presheaf.stalk (g z₀).toScheme)) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hcard
    intro ℓ _
    obtain ⟨h, hh, rfl⟩ := hsurj ℓ
    obtain ⟨a, rfl⟩ := hrep h hh
    rw [hD]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, rfl⟩ := hrep r hr
  rw [hD] at h0
  have hz := Fintype.linearIndependent_iff.mp hli _ h0
  rw [pow_two]
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul
    ((ociVal_eq_zero_iff _).mp (hz i)) (hsm i)

end OciEval
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology Manifold ContDiff

section OciProj

/-- Evaluation of polynomial functions on the standard affine charts of projective space. -/
theorem ociEv_chartCommRingIso (N : ℕ) (i : Fin (N + 1)) (P : MvPolynomial (Fin N) ℂ)
    (w : Fin N → ℂ) :
    ociEv (projectiveSpaceBasicOpen ℂ N i) ((projectiveSpaceChartCommRingIso ℂ N i).hom P)
      (projectiveSpaceChartEmbedding ℂ N i w) = MvPolynomial.eval w P := by
  have hmem : (projectiveSpaceChartEmbedding ℂ N i w).toScheme ∈
      projectiveSpaceBasicOpen ℂ N i := by
    have h : projectiveSpaceChartEmbedding ℂ N i w ∈
        Set.range (projectiveSpaceChartEmbedding ℂ N i) := ⟨w, rfl⟩
    rwa [range_projectiveSpaceChartEmbedding] at h
  rw [ociEv_of_mem _ hmem]
  let q : (projectiveSpaceBasicOpen ℂ N i : Scheme.{0}).Analytification ℂ :=
    (projectiveSpaceChartAnalytificationEquiv ℂ N i).symm w
  let t : Γ((projectiveSpaceBasicOpen ℂ N i : Scheme.{0}), ⊤) :=
    (projectiveSpaceChartIsoSpec ℂ N i).hom.appTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) ℂ))).inv P)
  have h1 : q.evalTop t = MvPolynomial.eval w P := by
    rw [← Scheme.Hom.evalTop_analytificationMap, ← Spec.analytificationEquivAlgHom_apply]
    have h2 : (projectiveSpaceChartIsoSpec ℂ N i).hom.analytificationMap q =
        Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w) :=
      Scheme.Iso.hom_analytificationMap_inv_analytificationMap (projectiveSpaceChartIsoSpec ℂ N i) _
    rw [h2, Equiv.apply_symm_apply]
    rfl
  rw [← h1]
  let U := projectiveSpaceBasicOpen ℂ N i
  have h3 : U.ι.app U (U.topIso.hom t) =
      (U : Scheme.{0}).presheaf.map (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op t := by
    rw [← CommRingCat.comp_apply]
    refine congrArg (fun φ => CommRingCat.Hom.hom φ t) ?_
    rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app]
    exact ((projectiveSpace ℂ N).presheaf.map_comp _ _).symm
  have hq : (⊤ : (Spec (.of ℂ)).Opens) ≤ q.hom ⁻¹ᵁ (U.ι ⁻¹ᵁ U) :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hmem
  have h4 := Scheme.Analytification.evalSection_res (le_top : U.ι ⁻¹ᵁ U ≤ ⊤) q hq
    (fun _ _ => trivial) t
  rw [← h3] at h4
  exact h4

theorem oci_differentiableAt_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p q : V → ℂ) (x : V) (hp : DifferentiableAt ℂ p x) (hq : DifferentiableAt ℂ q x)
    (h0 : q x ≠ 0) : DifferentiableAt ℂ (fun w => p w / q w) x := by
  simp only [div_eq_mul_inv]
  exact hp.fun_mul ((differentiableAt_inv h0).comp x hq)

/-- Regular functions on projective space are holomorphic in the standard affine charts. -/
theorem ociEv_chart_differentiableAt (N : ℕ) (i : Fin (N + 1)) {V : (projectiveSpace ℂ N).Opens}
    (G : Γ(projectiveSpace ℂ N, V)) (w₀ : Fin N → ℂ)
    (hw₀ : (projectiveSpaceChartEmbedding ℂ N i w₀).toScheme ∈ V) :
    DifferentiableAt ℂ (fun w => ociEv V G (projectiveSpaceChartEmbedding ℂ N i w)) w₀ := by
  let U := projectiveSpaceBasicOpen ℂ N i
  have hU : IsAffineOpen U := isAffineOpen_projectiveSpaceBasicOpen ℂ N i
  have hmem : ∀ w, (projectiveSpaceChartEmbedding ℂ N i w).toScheme ∈ U := by
    intro w
    have h : projectiveSpaceChartEmbedding ℂ N i w ∈
        Set.range (projectiveSpaceChartEmbedding ℂ N i) := ⟨w, rfl⟩
    rwa [range_projectiveSpaceChartEmbedding] at h
  set x := (projectiveSpaceChartEmbedding ℂ N i w₀).toScheme with hx
  have hcont : Continuous (fun w => (projectiveSpaceChartEmbedding ℂ N i w).toScheme) :=
    Scheme.Analytification.continuous_toScheme.comp
      (continuous_projectiveSpaceChartEmbedding ℂ N i)
  -- write the germ as a fraction
  let _ := (projectiveSpace ℂ N).presheaf.algebra_section_stalk (⟨x, hmem w₀⟩ : U)
  have hloc := hU.isLocalization_stalk ⟨x, hmem w₀⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hmem w₀⟩).asIdeal.primeCompl
    ((projectiveSpace ℂ N).presheaf.germ V x hw₀ G)
  have hab' : (projectiveSpace ℂ N).presheaf.germ V x hw₀ G *
      (projectiveSpace ℂ N).presheaf.germ U x (hmem w₀) b.1 =
        (projectiveSpace ℂ N).presheaf.germ U x (hmem w₀) a := hab
  let P := (projectiveSpaceChartCommRingIso ℂ N i).inv a
  let Q := (projectiveSpaceChartCommRingIso ℂ N i).inv b.1
  have hP : (projectiveSpaceChartCommRingIso ℂ N i).hom P = a :=
    (projectiveSpaceChartCommRingIso ℂ N i).inv_hom_id_apply a
  have hQ : (projectiveSpaceChartCommRingIso ℂ N i).hom Q = b.1 :=
    (projectiveSpaceChartCommRingIso ℂ N i).inv_hom_id_apply b.1
  have hevP : ∀ w, ociEv U a (projectiveSpaceChartEmbedding ℂ N i w) = MvPolynomial.eval w P := by
    intro w; rw [← hP]; exact ociEv_chartCommRingIso N i P w
  have hevQ : ∀ w, ociEv U b.1 (projectiveSpaceChartEmbedding ℂ N i w) =
      MvPolynomial.eval w Q := by
    intro w; rw [← hQ]; exact ociEv_chartCommRingIso N i Q w
  have hQ0 : MvPolynomial.eval w₀ Q ≠ 0 := by
    rw [← hevQ, Ne, ociEv_eq_zero_iff _ (hmem w₀)]
    have hu : IsUnit ((projectiveSpace ℂ N).presheaf.germ U x (hmem w₀) b.1) :=
      IsLocalization.map_units ((projectiveSpace ℂ N).presheaf.stalk x) b
    exact fun h => (IsLocalRing.mem_maximalIdeal _).mp h hu
  -- compare on a common open set
  let W := V ⊓ U
  have hWV : W ≤ V := inf_le_left
  have hWU : W ≤ U := inf_le_right
  have hxW : x ∈ W := ⟨hw₀, hmem w₀⟩
  let G' := (projectiveSpace ℂ N).presheaf.map (homOfLE hWV).op G
  let a' := (projectiveSpace ℂ N).presheaf.map (homOfLE hWU).op a
  let b' := (projectiveSpace ℂ N).presheaf.map (homOfLE hWU).op b.1
  have hgerm : (projectiveSpace ℂ N).presheaf.germ W x hxW (G' * b') =
      (projectiveSpace ℂ N).presheaf.germ W x hxW a' := by
    rw [map_mul]
    simp only [G', a', b', TopCat.Presheaf.germ_res_apply]
    exact hab'
  obtain ⟨O, hxO, hOW, -, hO⟩ := ociEv_congr_of_germ_eq hxW hxW _ _ hgerm
  have hev : ∀ᶠ w in 𝓝 w₀, ociEv V G (projectiveSpaceChartEmbedding ℂ N i w) =
      MvPolynomial.eval w P / MvPolynomial.eval w Q := by
    have h1 : ∀ᶠ w in 𝓝 w₀, (projectiveSpaceChartEmbedding ℂ N i w).toScheme ∈ O :=
      hcont.continuousAt.eventually_mem (O.isOpen.mem_nhds hxO)
    have h2 : ∀ᶠ w in 𝓝 w₀, MvPolynomial.eval w Q ≠ 0 :=
      (MvPolynomial.continuous_eval Q).continuousAt.eventually_ne hQ0
    filter_upwards [h1, h2] with w hw1 hw2
    have h3 := hO _ hw1
    rw [ociEv_mul, ociEv_res hWV _ (hOW hw1), ociEv_res hWU _ (hOW hw1),
      ociEv_res hWU _ (hOW hw1), hevP, hevQ] at h3
    rw [eq_div_iff hw2, h3]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hpoly : ∀ R : MvPolynomial (Fin N) ℂ,
      DifferentiableAt ℂ (fun w => MvPolynomial.eval w R) w₀ := by
    intro R
    exact (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) R w₀ (Set.mem_univ _)).differentiableAt
  have h1 : DifferentiableAt ℂ (fun w => MvPolynomial.eval w (P : MvPolynomial (Fin N) ℂ)) w₀ :=
    hpoly P
  have h2 : DifferentiableAt ℂ (fun w => MvPolynomial.eval w (Q : MvPolynomial (Fin N) ℂ)) w₀ :=
    hpoly Q
  have h3 : (fun w => MvPolynomial.eval w (Q : MvPolynomial (Fin N) ℂ)) w₀ ≠ 0 := hQ0
  exact oci_differentiableAt_div (fun w => MvPolynomial.eval w (P : MvPolynomial (Fin N) ℂ))
    (fun w => MvPolynomial.eval w (Q : MvPolynomial (Fin N) ℂ)) w₀ h1 h2 h3

end OciProj
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology Manifold ContDiff

theorem ociEv_analytificationMap {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [Y.Over (Spec (.of ℂ))] (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] (O : Y.Opens) (s : Γ(Y, O))
    (p : X.Analytification ℂ) (hp : (f.analytificationMap p).toScheme ∈ O) :
    ociEv O s (f.analytificationMap p) = ociEv (f ⁻¹ᵁ O) (f.app O s) p := by
  have hp' : p.toScheme ∈ f ⁻¹ᵁ O := by
    rw [Scheme.Analytification.toScheme_analytificationMap] at hp; exact hp
  rw [ociEv_of_mem _ hp, ociEv_of_mem _ hp']
  rfl

section OciKappa
attribute [local instance] MvPolynomial.gradedAlgebra

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

/-- The point comparison `κ`, with source the analytification. -/
def ociEquiv : C.Xbar_alg.Analytification ℂ ≃ C.analyticSpace := C.kappa

theorem oci_embedding_eq (q : C.Xbar_alg.Analytification ℂ) {v : Fin (C.N + 1) → ℂ} (hv : v ≠ 0)
    (h : Projectivization.mk ℂ v hv = (ociEquiv C q).val) :
    C.embedding.analytificationMap q =
      PaperLib.AlgebraicGeometry.projHomogPoint ℂ C.N v (Function.ne_iff.mp hv) := by
  apply Scheme.Analytification.toScheme_injective
  rw [Scheme.Analytification.toScheme_analytificationMap]
  refine ProjectiveSpectrum.ext_of_mem_pos fun d hd p hp => ?_
  obtain ⟨P, hP, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hp
  have hP' : P.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d P).mp hP
  have h1 := C.kappa_coordinates q v hv h d P hP'
  have h2 := PaperLib.AlgebraicGeometry.toScheme_projHomogPoint_mem_polyBasicOpen_iff
    (Function.ne_iff.mp hv) hP'
  rw [PaperLib.AlgebraicGeometry.projectiveSpacePolyBasicOpen_def] at h2
  have h3 := h2.not
  rw [not_not] at h3
  refine Iff.trans ?_ (Iff.trans h1 ?_)
  · rfl
  · refine Iff.trans ?_ (h3.symm.trans ?_)
    · rw [MvPolynomial.aeval_eq_eval]
    · exact not_not

theorem oci_equiv_projHomogPoint (N : ℕ) {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization N
      (PaperLib.AlgebraicGeometry.projHomogPoint ℂ N v (Function.ne_iff.mp hv)) =
        Projectivization.mk ℂ v hv := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  rw [PaperLib.AlgebraicGeometry.projHomogPoint_eq_chartEmbedding _ hi',
    AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization_chart,
    Projectivization.affineChart_symm_apply, Projectivization.mk_eq_mk_iff']
  refine ⟨(v i)⁻¹, ?_⟩
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · simp [inv_mul_cancel₀ hi']
  · simp [Fin.removeNth]

theorem oci_kappa_eq (q : C.Xbar_alg.Analytification ℂ) :
    (ociEquiv C q).val = AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization
      C.N (C.embedding.analytificationMap q) := by
  rw [oci_embedding_eq C q (ociEquiv C q).val.rep_ne_zero (Projectivization.mk_rep _),
    oci_equiv_projHomogPoint _ (ociEquiv C q).val.rep_ne_zero, Projectivization.mk_rep]

theorem oci_kappa_continuous :
    Continuous (fun q : C.Xbar_alg.Analytification ℂ => ociEquiv C q) := by
  refine continuous_induced_rng.mpr ?_
  have h : (Subtype.val ∘ fun q : C.Xbar_alg.Analytification ℂ => ociEquiv C q) =
      fun q => AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization
        C.N (C.embedding.analytificationMap q) := funext (oci_kappa_eq C)
  rw [h]
  exact (Homeomorph.continuous _).comp C.embedding.continuous_analytificationMap

theorem oci_kappa_symm_continuous :
    Continuous (fun z : C.analyticSpace => (ociEquiv C).symm z) := by
  have hemb := (Scheme.Hom.isClosedEmbedding_analytificationMap (K := ℂ) C.embedding).isInducing
  rw [hemb.continuous_iff]
  have h : (C.embedding.analytificationMap ∘
      fun z : C.analyticSpace => (ociEquiv C).symm z) =
      fun z => (AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization
        C.N).symm z.val := by
    funext z
    rw [Homeomorph.eq_symm_apply, Function.comp_apply, ← oci_kappa_eq]
    exact congrArg Subtype.val ((ociEquiv C).apply_symm_apply z)
  rw [h]
  exact (Homeomorph.continuous _).comp continuous_subtype_val

/-- The point comparison is a homeomorphism. -/
def ociHomeo : C.Xbar_alg.Analytification ℂ ≃ₜ C.analyticSpace where
  toEquiv := ociEquiv C
  continuous_toFun := oci_kappa_continuous C
  continuous_invFun := oci_kappa_symm_continuous C

/-- In the affine chart `i`, the embedded point is the standard chart point. -/
theorem oci_embedding_eq_chart (z : C.analyticSpace) {i : Fin (C.N + 1)}
    (hi : z.val ∈ Projectivization.affineOpen (K := ℂ) i) :
    C.embedding.analytificationMap ((ociEquiv C).symm z) =
      projectiveSpaceChartEmbedding ℂ C.N i (Projectivization.affineChart (K := ℂ) i z.val) := by
  apply (AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization C.N).injective
  rw [← oci_kappa_eq,
    AffineDistanceVanishing.projectiveSpaceAnalytificationEquivProjectivization_chart]
  rw [(Projectivization.affineChart (K := ℂ) i).left_inv (by simpa using hi)]
  exact congrArg Subtype.val ((ociEquiv C).apply_symm_apply z)

theorem oci_affine_differentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : V → C.analyticSpace) (z₀ : V)
    (hd : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, Fin C.N → ℂ) (fun z => C.ambientMap (h z)) z₀)
    {i : Fin (C.N + 1)} (hi : (h z₀).val ∈ Projectivization.affineOpen (K := ℂ) i) :
    DifferentiableAt ℂ (fun z => Projectivization.affineChart (K := ℂ) i (h z).val) z₀ := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin C.N → ℂ) 𝓘(ℂ, Fin C.N → ℂ)
      (Projectivization.affineChart (K := ℂ) i) (C.ambientMap (h z₀)) :=
    ((Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) i ω).contMDiffAt
      ((Projectivization.isOpen_affineOpen i).mem_nhds hi)).mdifferentiableAt (by simp)
  exact h1.comp z₀ hd

/-- Holomorphic maps to the compactification give parametrizations along which all regular
functions are holomorphic. -/
theorem oci_param_of_holomorphic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : V → C.analyticSpace) (z₀ : V) (hc : ContinuousAt h z₀)
    (hd : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, Fin C.N → ℂ) (fun z => C.ambientMap (h z)) z₀) :
    OciParam (X := C.Xbar_alg) (fun z => (ociEquiv C).symm (h z)) z₀ := by
  have hcont : ContinuousAt (fun z => ((ociEquiv C).symm (h z))) z₀ :=
    (oci_kappa_symm_continuous C).continuousAt.comp hc
  refine ⟨hcont, fun U f hU => ?_⟩
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen (K := ℂ) (h z₀).val
  set q₀ : C.Xbar_alg.Analytification ℂ := (ociEquiv C).symm (h z₀) with hq₀
  -- lift the germ to projective space
  obtain ⟨r, hr⟩ := C.embedding.stalkMap_surjective q₀.toScheme
    (C.Xbar_alg.presheaf.germ U q₀.toScheme hU f)
  obtain ⟨O, hO, G, rfl⟩ := (projectiveSpace ℂ C.N).presheaf.exists_germ_eq r
  rw [Scheme.Hom.germ_stalkMap_apply] at hr
  obtain ⟨W, hxW, hWO, -, hW⟩ := ociEv_congr_of_germ_eq _ hU _ f hr
  have hw := oci_affine_differentiableAt C h z₀ hd hi
  have hev : ∀ᶠ z in 𝓝 z₀, ociEv U f ((ociEquiv C).symm (h z)) =
      ociEv O G (projectiveSpaceChartEmbedding ℂ C.N i
        (Projectivization.affineChart (K := ℂ) i (h z).val)) := by
    have h1 : ∀ᶠ z in 𝓝 z₀,
        ((ociEquiv C).symm (h z)).toScheme ∈ W :=
      (Scheme.Analytification.continuous_toScheme.continuousAt.comp hcont).eventually_mem
        (W.isOpen.mem_nhds hxW)
    have h2 : ∀ᶠ z in 𝓝 z₀, (h z).val ∈ Projectivization.affineOpen (K := ℂ) i :=
      (continuous_subtype_val.continuousAt.comp hc).eventually_mem
        ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
    filter_upwards [h1, h2] with z hz1 hz2
    rw [← hW _ hz1, ← oci_embedding_eq_chart C (h z) hz2]
    have hm : ((ociEquiv C).symm (h z)).toScheme ∈
        C.embedding ⁻¹ᵁ O := hWO hz1
    have hm' : (C.embedding.analytificationMap
        ((ociEquiv C).symm (h z))).toScheme ∈ O := by
      rw [Scheme.Analytification.toScheme_analytificationMap]; exact hm
    exact (ociEv_analytificationMap C.embedding O G ((ociEquiv C).symm (h z)) hm').symm
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hG := ociEv_chart_differentiableAt C.N i G
    (Projectivization.affineChart (K := ℂ) i (h z₀).val) (by
      rw [← oci_embedding_eq_chart C (h z₀) hi, Scheme.Analytification.toScheme_analytificationMap]
      exact hO)
  exact hG.comp z₀ hw

end OciKappa
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology Manifold ContDiff

section OciChart

/-- The intrinsic coordinates of a projective submanifold chart, extended to an ambient map. -/
def ociProj {N : ℕ} {Z : Set (Projectivization ℂ (Fin (N + 1) → ℂ))}
    (c : QPProjectiveSubmanifoldChart N Z) (u : Projectivization ℂ (Fin (N + 1) → ℂ)) :
    Fin c.dim → ℂ :=
  open Classical in
  if h : u ∈ c.U then fun j => (c.flatten ⟨u, h⟩).val (Fin.castLE c.dim_le j) else 0

theorem ociProj_apply {N : ℕ} {Z : Set (Projectivization ℂ (Fin (N + 1) → ℂ))}
    (c : QPProjectiveSubmanifoldChart N Z) (z : Z) (hz : z.val ∈ c.U) :
    ociProj c z.val = c.intrinsic z := by
  funext j
  rw [ociProj, dite_eq_left hz, c.intrinsic_apply z hz j]

theorem ociProj_mdifferentiableAt {N : ℕ} {Z : Set (Projectivization ℂ (Fin (N + 1) → ℂ))}
    (c : QPProjectiveSubmanifoldChart N Z) {u : Projectivization ℂ (Fin (N + 1) → ℂ)}
    (hu : u ∈ c.U) :
    MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin c.dim → ℂ) (ociProj c) u := by
  have h := TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (I := 𝓘(ℂ, Fin c.dim → ℂ))
    (J := 𝓘(ℂ, Fin N → ℂ)) (f := ociProj c) (x := (⟨u, hu⟩ : c.U))
  refine h.mp ?_
  let L : (Fin N → ℂ) →L[ℂ] (Fin c.dim → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE c.dim_le j)
  have h1 : (ociProj c ∘ (Subtype.val : c.U → _)) = L ∘ (Subtype.val : c.V → _) ∘ c.flatten := by
    funext y
    simp only [Function.comp_apply, ociProj, dite_eq_left y.2]
    rfl
  rw [h1]
  have h2 : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) c.flatten ⟨u, hu⟩ :=
    (c.flatten.contMDiff _).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ)
      (Subtype.val : c.V → (Fin N → ℂ)) (c.flatten ⟨u, hu⟩) :=
    ((contMDiff_subtype_val (n := ω)) _).mdifferentiableAt (by simp)
  exact (L.differentiableAt.mdifferentiableAt).comp _ (h3.comp _ h2)

/-- The inverse of the intrinsic chart is holomorphic into projective space. -/
theorem oci_intrinsic_symm_mdifferentiableAt {N : ℕ}
    {Z : Set (Projectivization ℂ (Fin (N + 1) → ℂ))}
    (c : QPProjectiveSubmanifoldChart N Z) {a : Fin c.dim → ℂ} (ha : a ∈ c.intrinsic.target) :
    MDifferentiableAt 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, Fin N → ℂ)
      (fun a => (c.intrinsic.symm a).val) a := by
  classical
  let ext : (Fin c.dim → ℂ) →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun j =>
    if h : j.val < c.dim then ContinuousLinearMap.proj (⟨j.val, h⟩ : Fin c.dim) else 0
  let G : (Fin N → ℂ) → Projectivization ℂ (Fin (N + 1) → ℂ) := fun v =>
    if h : v ∈ c.V then (c.flatten.symm ⟨v, h⟩).val else (c.intrinsic.symm a).val
  have key : ∀ b ∈ c.intrinsic.target, ∃ hb : ext b ∈ c.V,
      (c.flatten.symm ⟨ext b, hb⟩).val = (c.intrinsic.symm b).val := by
    intro b hb
    set y := c.intrinsic.symm b with hy
    have hys : y ∈ c.intrinsic.source := c.intrinsic.map_target hb
    have hyU : y.val ∈ c.U := by rw [c.intrinsic_source] at hys; exact hys
    have hext : ext b = (c.flatten ⟨y.val, hyU⟩).val := by
      funext j
      by_cases hj : j.val < c.dim
      · have h1 := c.intrinsic_apply y hyU ⟨j.val, hj⟩
        have h0 : c.intrinsic y = b := c.intrinsic.right_inv hb
        rw [h0] at h1
        simp only [ext, ContinuousLinearMap.coe_pi', hj, dite_true, ContinuousLinearMap.proj_apply]
        rw [h1]
        rfl
      · have h1 := (c.flatten_zero ⟨y.val, hyU⟩).mp y.2 j (not_lt.mp hj)
        simp only [ext, ContinuousLinearMap.coe_pi', hj, dite_false]
        rw [h1]; rfl
    have hbV : ext b ∈ c.V := by rw [hext]; exact (c.flatten ⟨y.val, hyU⟩).2
    refine ⟨hbV, ?_⟩
    have h2 : (⟨ext b, hbV⟩ : c.V) = c.flatten ⟨y.val, hyU⟩ := Subtype.ext hext
    rw [h2]
    exact congrArg Subtype.val (c.flatten.symm_apply_apply ⟨y.val, hyU⟩)
  have hG : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) G (ext a) := by
    obtain ⟨haV, -⟩ := key a ha
    have h := TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (I := 𝓘(ℂ, Fin N → ℂ))
      (J := 𝓘(ℂ, Fin N → ℂ)) (f := G) (x := (⟨ext a, haV⟩ : c.V))
    refine h.mp ?_
    have h1 : (G ∘ (Subtype.val : c.V → _)) = (Subtype.val : c.U → _) ∘ c.flatten.symm := by
      funext y
      simp only [Function.comp_apply, G, dite_eq_left y.2]
    rw [h1]
    have h2 : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) c.flatten.symm ⟨ext a, haV⟩ :=
      (c.flatten.symm.contMDiff _).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ)
        (Subtype.val : c.U → _) (c.flatten.symm ⟨ext a, haV⟩) :=
      ((contMDiff_subtype_val (n := ω)) _).mdifferentiableAt (by simp)
    exact h3.comp _ h2
  refine (hG.comp a ext.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [c.intrinsic.open_target.mem_nhds ha] with b hb
  obtain ⟨hbV, h⟩ := key b hb
  simp only [Function.comp_apply, G, dite_eq_left hbV, h]

/-- Mutually inverse differentiable maps identify dimensions. -/
theorem oci_finrank_eq_of_local_inverse {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {f : V → W} {g : W → V} {x : V} (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (f x)) (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (hfg : ∀ᶠ y in 𝓝 (f x), f (g y) = y) : Module.finrank ℂ V = Module.finrank ℂ W := by
  have hx : g (f x) = x := hgf.self_of_nhds
  have h1 : (fderiv ℂ g (f x)).comp (fderiv ℂ f x) = ContinuousLinearMap.id ℂ V :=
    (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq hgf)
  have hf' : DifferentiableAt ℂ f (g (f x)) := by rw [hx]; exact hf
  have h2 : (fderiv ℂ f x).comp (fderiv ℂ g (f x)) = ContinuousLinearMap.id ℂ W := by
    have h3 := (hf'.hasFDerivAt.comp (f x) hg.hasFDerivAt).unique
      ((hasFDerivAt_id (f x)).congr_of_eventuallyEq hfg)
    rwa [hx] at h3
  exact (LinearEquiv.ofLinearMap (fderiv ℂ f x).toLinearMap (fderiv ℂ g (f x)).toLinearMap
    (by ext v; exact congrArg (fun L : W →L[ℂ] W => L v) h2)
    (by ext v; exact congrArg (fun L : V →L[ℂ] V => L v) h1)).finrank_eq

end OciChart
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology Manifold ContDiff

section OciSNC
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)
  {m : ℕ} {D : Fin m → Set C.analyticSpace} {x : C.analyticSpace} (ch : C.SNCBoundaryChart D x)

/-- The holomorphic parametrization of complex points given by an SNC chart. -/
def ociPar (z : Fin ch.reference.dim → ℂ) : C.Xbar_alg.Analytification ℂ :=
  (ociEquiv C).symm (ch.chart.symm z)

theorem oci_chart_symm_mdifferentiableAt {z₀ : Fin ch.reference.dim → ℂ}
    (hz : z₀ ∈ ch.chart.target) :
    MDifferentiableAt 𝓘(ℂ, Fin ch.reference.dim → ℂ) 𝓘(ℂ, Fin C.N → ℂ)
      (fun z => C.ambientMap (ch.chart.symm z)) z₀ :=
  (ch.inverse_holomorphic z₀ hz).mdifferentiableAt (ch.chart.open_target.mem_nhds hz)

theorem ociPar_param {z₀ : Fin ch.reference.dim → ℂ} (hz : z₀ ∈ ch.chart.target) :
    OciParam (X := C.Xbar_alg) (ociPar C ch) z₀ :=
  oci_param_of_holomorphic C (fun z => ch.chart.symm z) z₀
    (ch.chart.continuousAt_symm hz) (oci_chart_symm_mdifferentiableAt C ch hz)

/-- A holomorphic ambient map restricting to the SNC chart. -/
def ociRetr (u : Projectivization ℂ (Fin (C.N + 1) → ℂ)) : Fin ch.reference.dim → ℂ :=
  (ch.chart ∘ ch.reference.intrinsic.symm) (ociProj ch.reference u)

theorem oci_source_mem_U {y : C.analyticSpace} (hy : y ∈ ch.chart.source) :
    y.val ∈ ch.reference.U := by
  have h := ch.source_subset hy
  rwa [ch.reference.intrinsic_source] at h

theorem ociRetr_apply {y : C.analyticSpace} (hy : y ∈ ch.chart.source) :
    ociRetr C ch y.val = ch.chart y := by
  rw [ociRetr, ociProj_apply _ y (oci_source_mem_U C ch hy), Function.comp_apply,
    ch.reference.intrinsic.left_inv (ch.source_subset hy)]

theorem ociRetr_mdifferentiableAt {y : C.analyticSpace} (hy : y ∈ ch.chart.source) :
    MDifferentiableAt 𝓘(ℂ, Fin C.N → ℂ) 𝓘(ℂ, Fin ch.reference.dim → ℂ)
      (ociRetr C ch) y.val := by
  have hyU := oci_source_mem_U C ch hy
  have h1 := ociProj_mdifferentiableAt ch.reference hyU
  have hmem : ociProj ch.reference y.val ∈ ch.reference.intrinsic.target ∩
      ch.reference.intrinsic.symm ⁻¹' ch.chart.source := by
    rw [ociProj_apply _ y hyU]
    refine ⟨ch.reference.intrinsic.map_source (ch.source_subset hy), ?_⟩
    change ch.reference.intrinsic.symm (ch.reference.intrinsic y) ∈ ch.chart.source
    rwa [ch.reference.intrinsic.left_inv (ch.source_subset hy)]
  have h2 := (ch.forward_holomorphic _ hmem).mdifferentiableAt
    ((ch.reference.intrinsic.isOpen_inter_preimage_symm ch.chart.open_source).mem_nhds hmem)
  exact h2.comp y.val h1

theorem ociPar_dim (hs : C.IsSmooth) {z₀ : Fin ch.reference.dim → ℂ} (hz : z₀ ∈ ch.chart.target) :
    ringKrullDim (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme) =
      (ch.reference.dim : WithBot ℕ∞) := by
  obtain ⟨c, hcU, hcdim⟩ := qpSmoothProjective_submanifold C hs (ch.chart.symm z₀)
  have hcU' : (ch.chart.symm z₀).val ∈ c.U := hcU
  suffices h : ch.reference.dim = c.dim by
    rw [h]; exact hcdim.symm
  have hys : ch.chart.symm z₀ ∈ ch.chart.source := ch.chart.map_target hz
  have hyc : ch.chart.symm z₀ ∈ c.intrinsic.source := by
    rw [c.intrinsic_source]; exact hcU'
  let f : (Fin ch.reference.dim → ℂ) → (Fin c.dim → ℂ) := fun z => ociProj c (ch.chart.symm z).val
  let g : (Fin c.dim → ℂ) → (Fin ch.reference.dim → ℂ) :=
    fun a => ociRetr C ch (c.intrinsic.symm a).val
  have hfz : f z₀ = c.intrinsic (ch.chart.symm z₀) := ociProj_apply c _ hcU'
  have hsy : c.intrinsic.symm (f z₀) = ch.chart.symm z₀ := by
    rw [hfz]; exact c.intrinsic.left_inv hyc
  have hta : f z₀ ∈ c.intrinsic.target := by rw [hfz]; exact c.intrinsic.map_source hyc
  have hf : DifferentiableAt ℂ f z₀ := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact (ociProj_mdifferentiableAt c hcU').comp z₀ (oci_chart_symm_mdifferentiableAt C ch hz)
  have hg : DifferentiableAt ℂ g (f z₀) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    have h1 : MDifferentiableAt 𝓘(ℂ, Fin C.N → ℂ) 𝓘(ℂ, Fin ch.reference.dim → ℂ)
        (ociRetr C ch) (c.intrinsic.symm (f z₀)).val := by
      rw [hsy]; exact ociRetr_mdifferentiableAt C ch hys
    exact MDifferentiableAt.comp (g := ociRetr C ch)
      (f := fun a => (c.intrinsic.symm a).val) (f z₀) h1
      (oci_intrinsic_symm_mdifferentiableAt c hta)
  have hgf : ∀ᶠ z in 𝓝 z₀, g (f z) = z := by
    filter_upwards [ch.chart.open_target.mem_nhds hz,
      (ch.chart.continuousAt_symm hz).eventually_mem (c.intrinsic.open_source.mem_nhds hyc)]
      with z h1 h2
    have h3 : (ch.chart.symm z).val ∈ c.U := by rw [c.intrinsic_source] at h2; exact h2
    have h4 : f z = c.intrinsic (ch.chart.symm z) := ociProj_apply c _ h3
    simp only [g]
    rw [h4, c.intrinsic.left_inv h2, ociRetr_apply C ch (ch.chart.map_target h1),
      ch.chart.right_inv h1]
  have hfg : ∀ᶠ a in 𝓝 (f z₀), f (g a) = a := by
    filter_upwards [c.intrinsic.open_target.mem_nhds hta,
      (c.intrinsic.continuousAt_symm hta).eventually_mem
        (ch.chart.open_source.mem_nhds (by rw [hsy]; exact hys))] with a h1 h2
    have h3 : (c.intrinsic.symm a).val ∈ c.U := by
      have := c.intrinsic.map_target h1
      rw [c.intrinsic_source] at this; exact this
    simp only [g, f]
    rw [ociRetr_apply C ch h2, ch.chart.left_inv h2, ociProj_apply c _ h3,
      c.intrinsic.right_inv h1]
  have h := oci_finrank_eq_of_local_inverse hf hg hgf hfg
  simpa using h

open IsLocalRing in
/-- Every covector at a point of an SNC chart is the differential of a regular function. -/
theorem ociPar_surj {z₀ : Fin ch.reference.dim → ℂ} (hz : z₀ ∈ ch.chart.target)
    (ℓ : (Fin ch.reference.dim → ℂ) →L[ℂ] ℂ) :
    ∃ h ∈ maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme),
      ociD (ociPar C ch) z₀ h = ℓ := by
  classical
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen (K := ℂ) (ch.chart.symm z₀).val
  have hys : ch.chart.symm z₀ ∈ ch.chart.source := ch.chart.map_target hz
  let w : (Fin ch.reference.dim → ℂ) → (Fin C.N → ℂ) :=
    fun z => Projectivization.affineChart (K := ℂ) i (ch.chart.symm z).val
  have hw : DifferentiableAt ℂ w z₀ :=
    oci_affine_differentiableAt C (fun z => ch.chart.symm z) z₀
      (oci_chart_symm_mdifferentiableAt C ch hz) hi
  let H : (Fin C.N → ℂ) → (Fin ch.reference.dim → ℂ) :=
    fun a => ociRetr C ch ((Projectivization.affineChart (K := ℂ) i).symm a)
  have hinv : ∀ y : C.analyticSpace, y.val ∈ Projectivization.affineOpen (K := ℂ) i →
      (Projectivization.affineChart (K := ℂ) i).symm
        (Projectivization.affineChart (K := ℂ) i y.val) = y.val := fun y hy =>
    (Projectivization.affineChart (K := ℂ) i).left_inv (by simpa using hy)
  have hH : DifferentiableAt ℂ H (w z₀) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    have h1 : MDifferentiableAt 𝓘(ℂ, Fin C.N → ℂ) 𝓘(ℂ, Fin ch.reference.dim → ℂ)
        (ociRetr C ch) ((Projectivization.affineChart (K := ℂ) i).symm (w z₀)) := by
      rw [hinv _ hi]; exact ociRetr_mdifferentiableAt C ch hys
    have h2 : MDifferentiableAt 𝓘(ℂ, Fin C.N → ℂ) 𝓘(ℂ, Fin C.N → ℂ)
        (Projectivization.affineChart (K := ℂ) i).symm (w z₀) :=
      ((Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) i ω) _).mdifferentiableAt (by simp)
    exact h1.comp (w z₀) h2
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ ch.chart.target ∧
      (ch.chart.symm z).val ∈ Projectivization.affineOpen (K := ℂ) i :=
    (ch.chart.open_target.eventually_mem hz).and
      ((continuous_subtype_val.continuousAt.comp (ch.chart.continuousAt_symm hz)).eventually_mem
        ((Projectivization.isOpen_affineOpen i).mem_nhds hi))
  have hHw : ∀ᶠ z in 𝓝 z₀, H (w z) = z := by
    filter_upwards [hnear] with z hz1
    simp only [H, w]
    rw [hinv _ hz1.2, ociRetr_apply C ch (ch.chart.map_target hz1.1), ch.chart.right_inv hz1.1]
  have hcomp : (fderiv ℂ H (w z₀)).comp (fderiv ℂ w z₀) = ContinuousLinearMap.id ℂ _ :=
    (hH.hasFDerivAt.comp z₀ hw.hasFDerivAt).unique
      ((hasFDerivAt_id z₀).congr_of_eventuallyEq hHw)
  let ℓ' : (Fin C.N → ℂ) →L[ℂ] ℂ := ℓ.comp (fderiv ℂ H (w z₀))
  let P : MvPolynomial (Fin C.N) ℂ :=
    ∑ j, MvPolynomial.C (ℓ' (Pi.single j 1)) * (MvPolynomial.X j - MvPolynomial.C (w z₀ j))
  have hP : ∀ a : Fin C.N → ℂ, MvPolynomial.eval a P = ℓ' (a - w z₀) := by
    intro a
    have h1 : a - w z₀ = ∑ j, (a - w z₀) j • (Pi.single j (1:ℂ) : Fin C.N → ℂ) := by
      conv_lhs => rw [← Finset.univ_sum_single (a - w z₀)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_rhs => rw [h1]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  let U := projectiveSpaceBasicOpen ℂ C.N i
  let s : Γ(projectiveSpace ℂ C.N, U) := (projectiveSpaceChartCommRingIso ℂ C.N i).hom P
  let t : Γ(C.Xbar_alg, C.embedding ⁻¹ᵁ U) := C.embedding.app U s
  have hev : ∀ y : C.analyticSpace, y.val ∈ Projectivization.affineOpen (K := ℂ) i →
      ((ociEquiv C).symm y).toScheme ∈ C.embedding ⁻¹ᵁ U ∧
      ociEv (C.embedding ⁻¹ᵁ U) t ((ociEquiv C).symm y) =
        ℓ' (Projectivization.affineChart (K := ℂ) i y.val - w z₀) := by
    intro y hy
    have h1 := oci_embedding_eq_chart C y hy
    have h2 : (C.embedding.analytificationMap ((ociEquiv C).symm y)).toScheme ∈ U := by
      rw [h1]
      have h : projectiveSpaceChartEmbedding ℂ C.N i
          (Projectivization.affineChart (K := ℂ) i y.val) ∈
          Set.range (projectiveSpaceChartEmbedding ℂ C.N i) := ⟨_, rfl⟩
      rwa [range_projectiveSpaceChartEmbedding] at h
    refine ⟨by rw [Scheme.Analytification.toScheme_analytificationMap] at h2; exact h2, ?_⟩
    rw [← ociEv_analytificationMap C.embedding U s _ h2, h1, ociEv_chartCommRingIso, hP]
  have hpar := ociPar_param C ch hz
  have hmem : (ociPar C ch z₀).toScheme ∈ C.embedding ⁻¹ᵁ U := (hev _ hi).1
  refine ⟨C.Xbar_alg.presheaf.germ (C.embedding ⁻¹ᵁ U) _ hmem t, ?_, ?_⟩
  · rw [← ociEv_eq_zero_iff]
    refine (hev _ hi).2.trans ?_
    change ℓ' (w z₀ - w z₀) = 0
    rw [sub_self, map_zero]
  · rw [ociD_germ hpar]
    have h1 : (fun z => ociEv (C.embedding ⁻¹ᵁ U) t (ociPar C ch z)) =ᶠ[𝓝 z₀]
        fun z => ℓ' (w z - w z₀) := by
      filter_upwards [hnear] with z hz1
      exact (hev _ hz1.2).2
    rw [h1.fderiv_eq]
    have h2 : HasFDerivAt (fun z => ℓ' (w z - w z₀)) (ℓ'.comp (fderiv ℂ w z₀)) z₀ :=
      ℓ'.hasFDerivAt.comp z₀ (hw.hasFDerivAt.sub_const (w z₀))
    rw [h2.fderiv, ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]

open IsLocalRing in
/-- The cotangent comparison in an SNC chart. -/
theorem ociPar_eq_zero_iff (hs : C.IsSmooth) {z₀ : Fin ch.reference.dim → ℂ}
    (hz : z₀ ∈ ch.chart.target)
    {r : C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme}
    (hr : r ∈ maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme)) :
    ociD (ociPar C ch) z₀ r = 0 ↔
      r ∈ maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme) ^ 2 := by
  have hs' : Smooth (C.Xbar_alg ↘ Spec (.of ℂ)) := hs
  have hreg : IsRegularLocalRing (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (C.Xbar_alg ↘ Spec (.of ℂ)) _
  refine ociD_eq_zero_iff (ociPar_param C ch hz) ?_ (ociPar_surj C ch hz) hr
  rw [ociPar_dim C ch hs hz]
  simp

end OciSNC
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Topology Manifold ContDiff

section OciDim

/-- Mutually inverse differentiable maps identify dimensions, for a manifold source. -/
theorem oci_finrank_eq_of_local_inverse_mfd {E M W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup W]
    [NormedSpace ℂ W]
    {f : M → W} {g : W → M} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, W) f x)
    (hg : MDifferentiableAt 𝓘(ℂ, W) 𝓘(ℂ, E) g (f x)) (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (hfg : ∀ᶠ y in 𝓝 (f x), f (g y) = y) : Module.finrank ℂ E = Module.finrank ℂ W := by
  have hx : g (f x) = x := hgf.self_of_nhds
  let A : E →L[ℂ] W := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, W) f x
  let B : W →L[ℂ] E := mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) g (f x)
  have h1 : B.comp A = ContinuousLinearMap.id ℂ E :=
    hasMFDerivAt_unique (hg.hasMFDerivAt.comp x hf.hasMFDerivAt)
      ((hasMFDerivAt_id x).congr_of_eventuallyEq hgf)
  have hf' : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, W) f (g (f x)) A := by
    have := hf.hasMFDerivAt
    rw [← hx] at this
    convert this using 1
    simp only [A]
    rw [hx]
  have h2 : A.comp B = ContinuousLinearMap.id ℂ W :=
    hasMFDerivAt_unique (HasMFDerivAt.comp (f x) hf' hg.hasMFDerivAt)
      ((hasMFDerivAt_id (f x)).congr_of_eventuallyEq hfg)
  exact (LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
    (by ext v; exact congrArg (fun L : W →L[ℂ] W => L v) h2)
    (by ext v; exact congrArg (fun L : E →L[ℂ] E => L v) h1)).finrank_eq

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

theorem oci_isOpen_range_inclusion : IsOpen (Set.range C.inclusion) := C.interior_open

theorem oci_isEmbedding_inclusion : Topology.IsEmbedding C.inclusion := C.interior_embedding

/-- The local dimension at interior points is the dimension of the manifold. -/
theorem oci_dim_interior (hs : C.IsSmooth) (x : M) :
    ringKrullDim (C.Xbar_alg.presheaf.stalk ((ociEquiv C).symm (C.inclusion x)).toScheme) =
      (Module.finrank ℂ E : WithBot ℕ∞) := by
  classical
  obtain ⟨c, hcU, hcdim⟩ := qpSmoothProjective_submanifold C hs (C.inclusion x)
  have hcU' : (C.inclusion x).val ∈ c.U := hcU
  suffices h : Module.finrank ℂ E = c.dim by
    rw [h]; exact hcdim.symm
  have hyc : C.inclusion x ∈ c.intrinsic.source := by
    rw [c.intrinsic_source]; exact hcU'
  let Ω : Opens (Fin c.dim → ℂ) := ⟨c.intrinsic.target ∩ c.intrinsic.symm ⁻¹' Set.range C.inclusion,
    c.intrinsic.isOpen_inter_preimage_symm (oci_isOpen_range_inclusion C)⟩
  let b : Ω → M := fun a => a.2.2.choose
  have hb : ∀ a : Ω, C.inclusion (b a) = c.intrinsic.symm a.1 := fun a => a.2.2.choose_spec
  have hbd : MDifferentiable 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) b := by
    refine (C.interior_test_holomorphic b).mpr ?_
    intro a
    have h1 : MDifferentiableAt 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, Fin C.N → ℂ)
        ((fun a => (c.intrinsic.symm a).val) ∘ (Subtype.val : Ω → _)) a :=
      (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff).mpr
        (oci_intrinsic_symm_mdifferentiableAt c a.2.1)
    have h2 : (fun y => (C.kappa (qpCompactificationInteriorPoint C.denseCompactification
        (S.iota (b y)))).val) = (fun a => (c.intrinsic.symm a).val) ∘ (Subtype.val : Ω → _) := by
      funext y
      exact congrArg Subtype.val (hb y)
    rw [h2]
    exact h1
  let T : M → (Fin c.dim → ℂ) := fun x' => ociProj c (C.inclusion x').val
  have hTd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin c.dim → ℂ) T x :=
    MDifferentiableAt.comp (g := ociProj c) (f := fun x' => (C.inclusion x').val) x
      (ociProj_mdifferentiableAt c hcU') (C.interior_holomorphic x)
  have hTx : T x = c.intrinsic (C.inclusion x) := ociProj_apply c _ hcU'
  have hsym : c.intrinsic.symm (T x) = C.inclusion x := by
    rw [hTx]; exact c.intrinsic.left_inv hyc
  have haΩ : T x ∈ Ω := by
    refine ⟨by rw [hTx]; exact c.intrinsic.map_source hyc, ?_⟩
    change c.intrinsic.symm (T x) ∈ Set.range C.inclusion
    rw [hsym]; exact ⟨x, rfl⟩
  let b' : (Fin c.dim → ℂ) → M := fun a => if h : a ∈ Ω then b ⟨a, h⟩ else x
  have hb' : ∀ a (h : a ∈ Ω), b' a = b ⟨a, h⟩ := fun a h => dite_eq_left h
  have hb'd : MDifferentiableAt 𝓘(ℂ, Fin c.dim → ℂ) 𝓘(ℂ, E) b' (T x) := by
    have h := TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (I := 𝓘(ℂ, E))
      (J := 𝓘(ℂ, Fin c.dim → ℂ)) (f := b') (x := (⟨T x, haΩ⟩ : Ω))
    refine h.mp ?_
    have h1 : b' ∘ (Subtype.val : Ω → _) = b := by
      funext y; exact hb' y.1 y.2
    rw [h1]; exact hbd _
  have hcont : ContinuousAt T x := hTd.continuousAt
  have hgf : ∀ᶠ y in 𝓝 x, b' (T y) = y := by
    filter_upwards [hcont.eventually_mem (Ω.isOpen.mem_nhds haΩ),
      (oci_isEmbedding_inclusion C).continuous.continuousAt.eventually_mem
        (c.intrinsic.open_source.mem_nhds hyc)] with y h1 h2
    apply (oci_isEmbedding_inclusion C).injective
    rw [hb' _ h1, hb]
    have h3 : (C.inclusion y).val ∈ c.U := by rw [c.intrinsic_source] at h2; exact h2
    have h4 : T y = c.intrinsic (C.inclusion y) := ociProj_apply c _ h3
    change c.intrinsic.symm (T y) = _
    rw [h4, c.intrinsic.left_inv h2]
  have hfg : ∀ᶠ a in 𝓝 (T x), T (b' a) = a := by
    filter_upwards [Ω.isOpen.mem_nhds haΩ] with a ha
    rw [hb' a ha]
    have h2 := c.intrinsic.map_target ha.1
    have h3 : (c.intrinsic.symm a).val ∈ c.U := by rw [c.intrinsic_source] at h2; exact h2
    change ociProj c (C.inclusion (b ⟨a, ha⟩)).val = a
    rw [hb, ociProj_apply c _ h3, c.intrinsic.right_inv ha.1]
  have h := oci_finrank_eq_of_local_inverse_mfd hTd hb'd hgf hfg
  simpa using h

theorem oci_irreducibleSpace : IrreducibleSpace C.Xbar_alg := by
  have hd : DenseRange C.j := (inferInstance : IsDominant C.denseCompactification.obj.j).denseRange
  have hi : IsIrreducible (Set.range C.j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ S.X_alg).image _ C.j.continuous.continuousOn
  have h := hi.closure
  rw [hd.closure_range] at h
  exact { isPreirreducible_univ := h.isPreirreducible, toNonempty := ⟨h.nonempty.some⟩ }

theorem oci_isIntegral : IsIntegral C.Xbar_alg := by
  have := oci_irreducibleSpace C
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem oci_isClosed_toScheme {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (p : X.Analytification ℂ) :
    IsClosed ({p.toScheme} : Set X) :=
  Scheme.Analytification.toScheme_mem_closedPoints p

theorem oci_topologicalKrullDim (hs : C.IsSmooth) :
    topologicalKrullDim C.Xbar_alg = (Module.finrank ℂ E : WithBot ℕ∞) := by
  have := oci_irreducibleSpace C
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  rw [← oci_dim_interior C hs x]
  exact (TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (C.Xbar_alg ↘ Spec (.of ℂ)) (oci_isClosed_toScheme _)).symm

theorem oci_stalk_dim (hs : C.IsSmooth) (p : C.Xbar_alg.Analytification ℂ) :
    ringKrullDim (C.Xbar_alg.presheaf.stalk p.toScheme) = (Module.finrank ℂ E : WithBot ℕ∞) := by
  have := oci_irreducibleSpace C
  rw [← oci_topologicalKrullDim C hs]
  exact TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (C.Xbar_alg ↘ Spec (.of ℂ)) (oci_isClosed_toScheme _)

theorem oci_smoothOfRelativeDimension (hs : C.IsSmooth) :
    SmoothOfRelativeDimension (Module.finrank ℂ E) (C.Xbar_alg ↘ Spec (.of ℂ)) := by
  have := oci_irreducibleSpace C
  refine (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ _).mpr
    ⟨hs, fun x hx => ?_⟩
  rw [← oci_topologicalKrullDim C hs]
  exact TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (C.Xbar_alg ↘ Spec (.of ℂ)) hx

/-- Every SNC chart has the dimension of the manifold. -/
theorem oci_chart_dim (hs : C.IsSmooth) {m : ℕ} {D : Fin m → Set C.analyticSpace}
    {x : C.analyticSpace} (ch : C.SNCBoundaryChart D x) :
    ch.reference.dim = Module.finrank ℂ E := by
  have h1 := ociPar_dim C ch hs (ch.chart.map_source ch.center_mem)
  rw [oci_stalk_dim C hs] at h1
  exact_mod_cast h1.symm

end OciDim
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Topology Manifold ContDiff

section OciLoc
variable {X : Scheme.{0}}

/-- A section of a line bundle has a local equation near every point. -/
theorem oci_exists_local_equation (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (f : Γ(X, U)), ∀ (y : X) (hy : y ∈ U),
      (L.zeroLocusIdealSheaf s).stalkIdeal y = Ideal.span {X.presheaf.germ U y hy f} := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  refine ⟨U, hxU, Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
    (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s), fun y hy => ?_⟩
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ y hy,
    L.zeroLocusIdealSheaf_ideal_eq_span t ⟨U, hU⟩ hUV s, Ideal.map_span, Set.image_singleton]
  rfl

/-- Stalks of a closed subscheme are quotients by the stalk ideal. -/
theorem oci_stalk_equiv (I : X.IdealSheafData) (w : I.subscheme) :
    Nonempty ((X.presheaf.stalk (I.subschemeι w) ⧸ I.stalkIdeal (I.subschemeι w)) ≃+*
      I.subscheme.presheaf.stalk w) := by
  have h := ker_stalkMap_eq_stalkIdeal I.subschemeι w
  rw [Scheme.IdealSheafData.ker_subschemeι] at h
  exact ⟨(Ideal.quotEquivOfEq h.symm).trans
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective w))⟩

theorem oci_stalkIdeal_finset_sup {ι : Type*} (I : ι → X.IdealSheafData) (T : Finset ι) (x : X) :
    (T.sup I).stalkIdeal x = T.sup fun i => (I i).stalkIdeal x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.stalkIdeal_bot]
  | insert i T hi ih => rw [Finset.sup_insert, Finset.sup_insert,
      Scheme.IdealSheafData.stalkIdeal_sup, ih]

theorem oci_mem_support_finset_sup {ι : Type*} (I : ι → X.IdealSheafData) (T : Finset ι) (x : X) :
    x ∈ (T.sup I).support ↔ ∀ i ∈ T, x ∈ (I i).support := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Scheme.IdealSheafData.support_bot, Finset.notMem_empty,
      false_imp_iff, implies_true, iff_true]
    trivial
  | insert i T hi ih =>
    rw [Finset.sup_insert, Scheme.IdealSheafData.support_sup, Finset.forall_mem_insert, ← ih]
    rfl

variable [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

theorem oci_exists_point (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ p : X.Analytification ℂ, p.toScheme = x := by
  have h : x ∈ Set.range (Scheme.Analytification.toScheme (K := ℂ) (X := X)) := by
    rw [Scheme.Analytification.range_toScheme]; exact hx
  exact h

/-- Smoothness of a closed subscheme from its stalks at complex points. -/
theorem oci_smooth_subscheme_of_stalks (I : X.IdealSheafData) (n : ℕ)
    (h : ∀ p : X.Analytification ℂ, p.toScheme ∈ I.support →
      IsRegularLocalRing (X.presheaf.stalk p.toScheme ⧸ I.stalkIdeal p.toScheme) ∧
      ringKrullDim (X.presheaf.stalk p.toScheme ⧸ I.stalkIdeal p.toScheme) = n) :
    SmoothOfRelativeDimension n (I.subschemeι ≫ (X ↘ Spec (.of ℂ))) := by
  set π := I.subschemeι ≫ (X ↘ Spec (.of ℂ)) with hπ
  have hft : LocallyOfFiniteType π := inferInstance
  have hfp : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hft
  have hjac : JacobsonSpace I.subscheme := LocallyOfFiniteType.jacobsonSpace π
  have key : ∀ w : I.subscheme, IsClosed ({w} : Set I.subscheme) →
      IsRegularLocalRing (I.subscheme.presheaf.stalk w) ∧
      ringKrullDim (I.subscheme.presheaf.stalk w) = n := by
    intro w hw
    have hx : IsClosed ({I.subschemeι w} : Set X) := by
      simpa only [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap {w} hw
    obtain ⟨p, hp⟩ := oci_exists_point (I.subschemeι w) hx
    have hsupp : I.subschemeι w ∈ I.support := by
      have : I.subschemeι w ∈ Set.range I.subschemeι := ⟨w, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    have h1 := h p (by rw [hp]; exact hsupp)
    rw [hp] at h1
    obtain ⟨e⟩ := oci_stalk_equiv I w
    have := h1.1
    exact ⟨IsRegularLocalRing.of_ringEquiv e, by rw [← ringKrullDim_eq_of_ringEquiv e]; exact h1.2⟩
  refine (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ _).mpr
    ⟨?_, fun w hw => (key w hw).2⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  by_contra hne
  have hne' : (((π.smoothLocus : I.subscheme.Opens) : Set I.subscheme)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    exact fun h => hne (TopologicalSpace.Opens.ext h)
  obtain ⟨w, hw, hwc⟩ := nonempty_inter_closedPoints hne'
    π.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  apply hw
  rw [Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField, Scheme.mem_regularLocus]
  exact (key w hwc).1

theorem oci_regular_of_smooth_subscheme (I : X.IdealSheafData)
    (h : Smooth (I.subschemeι ≫ (X ↘ Spec (.of ℂ)))) {x : X} (hx : x ∈ I.support) :
    IsRegularLocalRing (X.presheaf.stalk x ⧸ I.stalkIdeal x) := by
  have hx' : x ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hx
  obtain ⟨w, rfl⟩ := hx'
  obtain ⟨e⟩ := oci_stalk_equiv I w
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
    (I.subschemeι ≫ (X ↘ Spec (.of ℂ))) w
  exact IsRegularLocalRing.of_ringEquiv e.symm

theorem oci_dim_of_smooth_subscheme (I : X.IdealSheafData) (n : ℕ)
    (h : SmoothOfRelativeDimension n (I.subschemeι ≫ (X ↘ Spec (.of ℂ))))
    (p : X.Analytification ℂ) (hx : p.toScheme ∈ I.support) :
    ringKrullDim (X.presheaf.stalk p.toScheme ⧸ I.stalkIdeal p.toScheme) = n := by
  have hx' : p.toScheme ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hx
  obtain ⟨w, hw⟩ := hx'
  have hwc : IsClosed ({w} : Set I.subscheme) := by
    have h1 : ({w} : Set I.subscheme) = I.subschemeι ⁻¹' {p.toScheme} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hw]
      exact I.subschemeι.isClosedEmbedding.injective.eq_iff.symm
    rw [h1]
    exact (oci_isClosed_toScheme p).preimage I.subschemeι.continuous
  have h2 := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    _ _).mp h).2 w hwc
  rw [← hw]
  obtain ⟨e⟩ := oci_stalk_equiv I w
  rw [ringKrullDim_eq_of_ringEquiv e, h2]

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

/-- Analytic points of a closed subscheme are the points whose scheme point is in the support. -/
theorem oci_mem_divisorAnalyticPoints (I : C.Xbar_alg.IdealSheafData) (z : C.analyticSpace) :
    z ∈ C.divisorAnalyticPoints I ↔ ((ociEquiv C).symm z).toScheme ∈ I.support := by
  let _ : I.subscheme.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))⟩
  let _ : Scheme.Hom.IsOver I.subschemeι (Spec (.of ℂ)) := ⟨rfl⟩
  constructor
  · rintro ⟨y, rfl⟩
    let y' : I.subscheme.Analytification ℂ := y
    have h1 : (ociEquiv C).symm (C.kappa (y.map I.subschemeι)) =
        I.subschemeι.analytificationMap y' := C.kappa.symm_apply_apply _
    beta_reduce
    rw [h1]
    have h3 := Scheme.Analytification.toScheme_analytificationMap I.subschemeι y'
    have h2 : I.subschemeι y'.toScheme ∈ Set.range I.subschemeι := ⟨_, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, ← h3] at h2
    exact h2
  · intro h
    have h' : ((ociEquiv C).symm z).toScheme ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact h
    obtain ⟨w, hw⟩ := h'
    have hft : LocallyOfFiniteType (I.subscheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
    have hwc : IsClosed ({w} : Set I.subscheme) := by
      have h1 : ({w} : Set I.subscheme) = I.subschemeι ⁻¹' {((ociEquiv C).symm z).toScheme} := by
        ext u
        simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hw]
        exact I.subschemeι.isClosedEmbedding.injective.eq_iff.symm
      rw [h1]
      exact (oci_isClosed_toScheme _).preimage I.subschemeι.continuous
    obtain ⟨q, hq⟩ := oci_exists_point (X := I.subscheme) w hwc
    have h2 : I.subschemeι.analytificationMap (K := ℂ) q = (ociEquiv C).symm z := by
      apply Scheme.Analytification.toScheme_injective
      rw [Scheme.Analytification.toScheme_analytificationMap, hq, hw]
    refine ⟨q, ?_⟩
    have h3 := congrArg (ociEquiv C) h2
    rw [Equiv.apply_symm_apply] at h3
    exact h3

end OciLoc
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Topology Manifold ContDiff

section OciHyp

/-- The differential of a function vanishing on a coordinate hyperplane. -/
theorem oci_fderiv_hyperplane {d : ℕ} (k : Fin d) (F : (Fin d → ℂ) → ℂ) {z : Fin d → ℂ}
    (hF : DifferentiableAt ℂ F z) (hzk : z k = 0) (hzero : ∀ᶠ y in 𝓝 z, y k = 0 → F y = 0)
    (v : Fin d → ℂ) : fderiv ℂ F z v = v k * fderiv ℂ F z (Pi.single k 1) := by
  classical
  set e : Fin d → ℂ := Pi.single k 1 with he
  have hek : e k = 1 := by simp [he]
  set w := v - v k • e with hw
  have h2 : w k = 0 := by simp [hw, hek]
  have h3 : fderiv ℂ F z w = 0 := by
    have hl : HasDerivAt (fun t : ℂ => z + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const w).const_add z
    have hd' : HasFDerivAt F (fderiv ℂ F z) (z + (0:ℂ) • w) := by simpa using hF.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℂ => F (z + t • w)) (fderiv ℂ F z w) 0 :=
      hd'.comp_hasDerivAt (0:ℂ) hl
    have hev : (fun t : ℂ => F (z + t • w)) =ᶠ[𝓝 0] fun _ => (0:ℂ) := by
      have hcont : Filter.Tendsto (fun t : ℂ => z + t • w) (𝓝 0) (𝓝 z) := by
        have := hl.continuousAt.tendsto
        simpa using this
      filter_upwards [hcont.eventually hzero] with t ht
      exact ht (by simp [hzk, h2])
    exact hcomp.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hev)
  have h1 : v = v k • e + w := by rw [hw]; abel
  conv_lhs => rw [h1]
  rw [map_add, map_smul, h3, add_zero, smul_eq_mul]

/-- The ideal is not contained in the square of the maximal ideal at a point. -/
def ociNS {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] (I : X.IdealSheafData)
    (p : X.Analytification ℂ) : Prop :=
  ¬ I.stalkIdeal p.toScheme ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk p.toScheme) ^ 2

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)
  {m : ℕ} {A : Fin m → Set C.analyticSpace} {x : C.analyticSpace} (ch : C.SNCBoundaryChart A x)

/-- Membership in a component inside the SNC chart. -/
theorem oci_component_iff (j : {j : Fin m // x ∈ A j}) {y : C.analyticSpace}
    (hy : y ∈ ch.chart.source) : y ∈ A j.1 ↔ ch.chart y (ch.coordinate j) = 0 := by
  have h := ch.component_eq j y
  exact ⟨fun h' => h.mp fun _ => h', fun h' => h.mpr h' hy⟩

/-- A local equation of a hypersurface belonging to an SNC family, read in the SNC chart. -/
theorem oci_local_equation_chart (L : InvertibleSheaf C.Xbar_alg) (s : Γ(L.obj, ⊤)) (j : Fin m)
    (hA : A j = C.divisorAnalyticPoints (L.zeroLocusIdealSheaf s)) (hxj : x ∈ A j) :
    ∃ (U : C.Xbar_alg.Opens) (f : Γ(C.Xbar_alg, U)) (r : ℝ), 0 < r ∧
      Metric.ball 0 r ⊆ ch.chart.target ∧
      (∀ (y : C.Xbar_alg) (hy : y ∈ U), (L.zeroLocusIdealSheaf s).stalkIdeal y =
        Ideal.span {C.Xbar_alg.presheaf.germ U y hy f}) ∧
      (∀ z ∈ Metric.ball (0 : Fin ch.reference.dim → ℂ) r, (ociPar C ch z).toScheme ∈ U) ∧
      DifferentiableOn ℂ (fun z => ociEv U f (ociPar C ch z)) (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball (0 : Fin ch.reference.dim → ℂ) r,
        (ociEv U f (ociPar C ch z) = 0 ↔ z (ch.coordinate ⟨j, hxj⟩) = 0) := by
  have h0 : (0 : Fin ch.reference.dim → ℂ) ∈ ch.chart.target := by
    rw [← ch.center_zero]; exact ch.chart.map_source ch.center_mem
  obtain ⟨U, hxU, f, hf⟩ := oci_exists_local_equation L s (ociPar C ch 0).toScheme
  have hev : ∀ᶠ z in 𝓝 (0 : Fin ch.reference.dim → ℂ),
      z ∈ ch.chart.target ∧ (ociPar C ch z).toScheme ∈ U :=
    (ch.chart.open_target.eventually_mem h0).and ((ociPar_param C ch h0).eventually_mem hxU)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  refine ⟨U, f, r, hr, fun z hz => (hball hz).1, hf, fun z hz => (hball hz).2, ?_, ?_⟩
  · intro z hz
    exact ((ociPar_param C ch (hball hz).1).diff U f (hball hz).2).differentiableWithinAt
  · intro z hz
    have hzU := (hball hz).2
    have hzs := ch.chart.map_target (hball hz).1
    rw [ociEv_eq_zero_iff _ hzU]
    have h1 := oci_component_iff C ch ⟨j, hxj⟩ hzs
    rw [ch.chart.right_inv (hball hz).1] at h1
    rw [← h1]
    change _ ↔ ch.chart.symm z ∈ A j
    rw [hA, oci_mem_divisorAnalyticPoints, Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top]
    change _ ↔ (L.zeroLocusIdealSheaf s).stalkIdeal (ociPar C ch z).toScheme ≠ ⊤
    rw [hf _ hzU, Ne, Ideal.span_singleton_eq_top]
    exact IsLocalRing.mem_maximalIdeal _

/-- At points of the hypersurface, reducedness of the equation is nonvanishing of the
differential. -/
theorem oci_ns_iff_fderiv (hs : C.IsSmooth) (I : C.Xbar_alg.IdealSheafData)
    {U : C.Xbar_alg.Opens} (f : Γ(C.Xbar_alg, U)) {z : Fin ch.reference.dim → ℂ}
    (hz : z ∈ ch.chart.target) (hzU : (ociPar C ch z).toScheme ∈ U)
    (hf : I.stalkIdeal (ociPar C ch z).toScheme =
      Ideal.span {C.Xbar_alg.presheaf.germ U _ hzU f})
    (h0 : ociEv U f (ociPar C ch z) = 0) :
    ociNS I (ociPar C ch z) ↔ fderiv ℂ (fun z => ociEv U f (ociPar C ch z)) z ≠ 0 := by
  rw [ociNS, hf, Ideal.span_singleton_le_iff_mem,
    ← ociPar_eq_zero_iff C ch hs hz ((ociEv_eq_zero_iff f hzU).mp h0),
    ociD_germ (ociPar_param C ch hz)]

theorem ociPar_center (ch : C.SNCBoundaryChart A x) : ociPar C ch 0 = (ociEquiv C).symm x := by
  rw [ociPar, ← ch.center_zero, ch.chart.left_inv ch.center_mem]

/-- The condition of being a reduced equation is locally constant along the hypersurface. -/
theorem oci_ns_eventually (ch : C.SNCBoundaryChart A x) (hs : C.IsSmooth) (L : InvertibleSheaf C.Xbar_alg) (s : Γ(L.obj, ⊤))
    (j : Fin m) (hA : A j = C.divisorAnalyticPoints (L.zeroLocusIdealSheaf s)) (hxj : x ∈ A j) :
    ∀ᶠ q in 𝓝 ((ociEquiv C).symm x), q.toScheme ∈ (L.zeroLocusIdealSheaf s).support →
      (ociNS (L.zeroLocusIdealSheaf s) q ↔
        ociNS (L.zeroLocusIdealSheaf s) ((ociEquiv C).symm x)) := by
  obtain ⟨U, f, r, hr, hball, hf, hU, hdiff, hzero⟩ := oci_local_equation_chart C ch L s j hA hxj
  set k := ch.coordinate ⟨j, hxj⟩
  have h0 : (0 : Fin ch.reference.dim → ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hx1 : (ociHomeo C) ((ociEquiv C).symm x) = x := (ociEquiv C).apply_symm_apply x
  have hcont : ContinuousAt (ociHomeo C) ((ociEquiv C).symm x) := (ociHomeo C).continuous.continuousAt
  have hc2 : ContinuousAt (fun q => ch.chart (ociHomeo C q)) ((ociEquiv C).symm x) := by
    refine ContinuousAt.comp ?_ hcont
    rw [hx1]; exact ch.chart.continuousAt ch.center_mem
  have h1 : ∀ᶠ q in 𝓝 ((ociEquiv C).symm x), ociHomeo C q ∈ ch.chart.source ∧
      ch.chart (ociHomeo C q) ∈ Metric.ball (0 : Fin ch.reference.dim → ℂ) r := by
    refine (hcont.eventually_mem (ch.chart.open_source.mem_nhds (by rw [hx1]; exact ch.center_mem))).and
      (hc2.eventually_mem (Metric.isOpen_ball.mem_nhds ?_))
    rw [hx1, ch.center_zero]; exact h0
  filter_upwards [h1] with q ⟨hq1, hq2⟩ hqs
  have hq3 : ociPar C ch (ch.chart (ociHomeo C q)) = q := by
    rw [ociPar, ch.chart.left_inv hq1]
    exact (ociEquiv C).symm_apply_apply q
  have key : ∀ z ∈ Metric.ball (0 : Fin ch.reference.dim → ℂ) r, z k = 0 →
      (ociNS (L.zeroLocusIdealSheaf s) (ociPar C ch z) ↔
        fderiv ℂ (fun z => ociEv U f (ociPar C ch z)) z ≠ 0) := fun z hz hzk =>
    oci_ns_iff_fderiv C ch hs _ f (hball hz) (hU z hz) (hf _ (hU z hz)) ((hzero z hz).mpr hzk)
  have hqk : (ch.chart (ociHomeo C q)) k = 0 := by
    rw [← hzero _ hq2, ociEv_eq_zero_iff _ (hU _ hq2)]
    have h3 := (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top _ _).mp hqs
    rw [← hq3, hf _ (hU _ hq2), Ne, Ideal.span_singleton_eq_top] at h3
    exact (IsLocalRing.mem_maximalIdeal _).mpr h3
  rw [← ociPar_center C ch]
  conv_lhs => rw [← hq3]
  rw [key _ hq2 hqk, key 0 h0 rfl]
  exact ⟨fun h h' => h (ociAux_fderiv_eq_zero_of_hyperplane k _ hdiff hzero hq2 h0 hqk rfl h'),
    fun h h' => h (ociAux_fderiv_eq_zero_of_hyperplane k _ hdiff hzero h0 hq2 rfl hqk h')⟩

/-- An SNC hypersurface is not everything. -/
theorem oci_exists_notMem_support (ch : C.SNCBoundaryChart A x) (L : InvertibleSheaf C.Xbar_alg) (s : Γ(L.obj, ⊤))
    (j : Fin m) (hA : A j = C.divisorAnalyticPoints (L.zeroLocusIdealSheaf s)) (hxj : x ∈ A j) :
    ∃ y : C.Xbar_alg, y ∉ (L.zeroLocusIdealSheaf s).support := by
  classical
  obtain ⟨U, f, r, hr, hball, hf, hU, hdiff, hzero⟩ := oci_local_equation_chart C ch L s j hA hxj
  set k := ch.coordinate ⟨j, hxj⟩
  let z : Fin ch.reference.dim → ℂ := Pi.single k ((r / 2 : ℝ) : ℂ)
  have hz : z ∈ Metric.ball (0 : Fin ch.reference.dim → ℂ) r := by
    rw [mem_ball_zero_iff, Pi.norm_single, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hzk : z k ≠ 0 := by
    simp only [z, Pi.single_eq_same]
    exact_mod_cast (by positivity : (r / 2 : ℝ) ≠ 0)
  refine ⟨(ociPar C ch z).toScheme, fun h => hzk ?_⟩
  rw [← hzero z hz, ociEv_eq_zero_iff _ (hU _ hz)]
  have h3 := (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top _ _).mp h
  rw [hf _ (hU _ hz), Ne, Ideal.span_singleton_eq_top] at h3
  exact (IsLocalRing.mem_maximalIdeal _).mpr h3

open IsLocalRing in
/-- Transverse reduced equations are independent in the cotangent space. -/
theorem oci_independent_at (hs : C.IsSmooth) {z₀ : Fin ch.reference.dim → ℂ}
    (hz : z₀ ∈ ch.chart.target) {ι : Type*} (T : Finset ι) (σ : ι → Fin ch.reference.dim)
    (hσ : Set.InjOn σ T) (g : ι → C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme)
    (hg : ∀ i ∈ T, g i ∈ maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme))
    (hns : ∀ i ∈ T,
      g i ∉ maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme) ^ 2)
    (hdiag : ∀ i ∈ T, ∀ v, ociD (ociPar C ch) z₀ (g i) v =
      v (σ i) * ociD (ociPar C ch) z₀ (g i) (Pi.single (σ i) 1))
    (a : ι → C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme)
    (ha : ∑ i ∈ T, a i * g i ∈
      maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme) ^ 2) :
    ∀ i ∈ T, a i ∈ maximalIdeal (C.Xbar_alg.presheaf.stalk (ociPar C ch z₀).toScheme) := by
  classical
  refine ociD_independent (ociPar_param C ch hz) g T hg (fun c hc i hi => ?_) a ha
  have h1 := congrArg (fun φ : (Fin ch.reference.dim → ℂ) →L[ℂ] ℂ => φ (Pi.single (σ i) 1)) hc
  simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single i] at h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      apply hns i hi
      rw [← ociPar_eq_zero_iff C ch hs hz (hg i hi)]
      ext v
      rw [hdiag i hi v, h2, mul_zero]; rfl
  · intro j hj hji
    rw [hdiag j hj, Pi.single_eq_of_ne (fun h => hji (hσ hj hi h)), zero_mul, mul_zero]
  · intro h; exact absurd hi h

end OciHyp
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Topology Manifold ContDiff

section OciRegq
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

theorem oci_exists_chart (B : C.SNCBoundary) {k : ℕ} (I : Fin k → C.Xbar_alg.IdealSheafData)
    (hSNC : C.IsSNCWithHypersurfaces B I) (i : Fin k) {x : C.analyticSpace}
    (hx : x ∈ C.divisorAnalyticPoints (I i)) :
    Nonempty (C.SNCBoundaryChart
      (Fin.append (fun i => C.divisorAnalyticPoints (I i)) B.component) x) :=
  hSNC x (Set.mem_iUnion.mpr ⟨Fin.castAdd _ i, by rw [Fin.append_left]; exact hx⟩)

theorem oci_mem_maximalIdeal_of_support (I : C.Xbar_alg.IdealSheafData)
    {p : C.Xbar_alg} {g : C.Xbar_alg.presheaf.stalk p} (hg : I.stalkIdeal p = Ideal.span {g})
    (hp : p ∈ I.support) : g ∈ IsLocalRing.maximalIdeal (C.Xbar_alg.presheaf.stalk p) := by
  have h := (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top _ _).mp hp
  rw [hg, Ne, Ideal.span_singleton_eq_top] at h
  exact (IsLocalRing.mem_maximalIdeal _).mpr h

/-- A local equation vanishes along the coordinate hyperplane of its SNC chart. -/
theorem oci_eventually_zero {m : ℕ} {A : Fin m → Set C.analyticSpace} {x : C.analyticSpace}
    (ch : C.SNCBoundaryChart A x) (I : C.Xbar_alg.IdealSheafData) (j : Fin m)
    (hA : A j = C.divisorAnalyticPoints I) (hxj : x ∈ A j) {U : C.Xbar_alg.Opens}
    (f : Γ(C.Xbar_alg, U)) (hf : ∀ (y : C.Xbar_alg) (hy : y ∈ U), I.stalkIdeal y =
      Ideal.span {C.Xbar_alg.presheaf.germ U y hy f})
    (hU : (ociPar C ch 0).toScheme ∈ U) :
    ∀ᶠ y in 𝓝 (0 : Fin ch.reference.dim → ℂ), y (ch.coordinate ⟨j, hxj⟩) = 0 →
      ociEv U f (ociPar C ch y) = 0 := by
  have h0 : (0 : Fin ch.reference.dim → ℂ) ∈ ch.chart.target := by
    rw [← ch.center_zero]; exact ch.chart.map_source ch.center_mem
  filter_upwards [ch.chart.open_target.eventually_mem h0,
    (ociPar_param C ch h0).eventually_mem hU] with y hy1 hy2 hy3
  rw [ociEv_eq_zero_iff _ hy2]
  refine oci_mem_maximalIdeal_of_support C I (hf _ hy2) ?_
  have h1 := (oci_component_iff C ch ⟨j, hxj⟩ (ch.chart.map_target hy1)).mpr (by
    rw [ch.chart.right_inv hy1]; exact hy3)
  change ch.chart.symm y ∈ A j at h1
  rw [hA, oci_mem_divisorAnalyticPoints] at h1
  exact h1

open IsLocalRing in
/-- Transverse reduced hypersurfaces cut out regular quotients of the expected dimension. -/
theorem oci_regular_quotient (hs : C.IsSmooth) (B : C.SNCBoundary) {k : ℕ}
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (s : ∀ i, Γ((L i).obj, ⊤))
    (hSNC : C.IsSNCWithHypersurfaces B fun i => (L i).zeroLocusIdealSheaf (s i))
    (T : Finset (Fin k)) (p : C.Xbar_alg.Analytification ℂ)
    (hp : ∀ i ∈ T, p.toScheme ∈ ((L i).zeroLocusIdealSheaf (s i)).support)
    (hns : ∀ i ∈ T, ociNS ((L i).zeroLocusIdealSheaf (s i)) p) :
    IsRegularLocalRing (C.Xbar_alg.presheaf.stalk p.toScheme ⧸
        (T.sup fun i => (L i).zeroLocusIdealSheaf (s i)).stalkIdeal p.toScheme) ∧
      ringKrullDim (C.Xbar_alg.presheaf.stalk p.toScheme ⧸
        (T.sup fun i => (L i).zeroLocusIdealSheaf (s i)).stalkIdeal p.toScheme) +
          (T.card : WithBot ℕ∞) = (Module.finrank ℂ E : WithBot ℕ∞) := by
  classical
  choose U hU f hf using fun i => oci_exists_local_equation (L i) (s i) p.toScheme
  have hs' : Smooth (C.Xbar_alg ↘ Spec (.of ℂ)) := hs
  have hreg : IsRegularLocalRing (C.Xbar_alg.presheaf.stalk p.toScheme) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (C.Xbar_alg ↘ Spec (.of ℂ)) _
  have hsup : (T.sup fun i => (L i).zeroLocusIdealSheaf (s i)).stalkIdeal p.toScheme =
      T.sup fun i => Ideal.span {C.Xbar_alg.presheaf.germ (U i) p.toScheme (hU i) (f i)} := by
    rw [oci_stalkIdeal_finset_sup]
    exact Finset.sup_congr rfl fun i _ => hf i _ (hU i)
  rw [hsup, ← oci_stalk_dim C hs p]
  refine ociAux_regular_quotient _ T (fun i hi =>
    oci_mem_maximalIdeal_of_support C _ (hf i _ (hU i)) (hp i hi)) ?_
  intro a ha i₀ hi₀
  -- pass to an SNC chart
  set x := ociEquiv C p with hx
  have hxI : ∀ i ∈ T, x ∈ C.divisorAnalyticPoints ((L i).zeroLocusIdealSheaf (s i)) := by
    intro i hi
    rw [oci_mem_divisorAnalyticPoints, hx, Equiv.symm_apply_apply]; exact hp i hi
  obtain ⟨ch⟩ := oci_exists_chart C B _ hSNC i₀ (hxI i₀ hi₀)
  have hA : ∀ i : Fin k, Fin.append (fun i => C.divisorAnalyticPoints
      ((L i).zeroLocusIdealSheaf (s i))) B.component (Fin.castAdd _ i) =
        C.divisorAnalyticPoints ((L i).zeroLocusIdealSheaf (s i)) := fun i => Fin.append_left _ _ i
  have hxA : ∀ i ∈ T, x ∈ Fin.append (fun i => C.divisorAnalyticPoints
      ((L i).zeroLocusIdealSheaf (s i))) B.component (Fin.castAdd _ i) := fun i hi => by
    rw [hA]; exact hxI i hi
  have hpp : ociPar C ch 0 = p := by
    rw [ociPar_center, hx, Equiv.symm_apply_apply]
  have h0 : (0 : Fin ch.reference.dim → ℂ) ∈ ch.chart.target := by
    rw [← ch.center_zero]; exact ch.chart.map_source ch.center_mem
  have key : ∀ p' : C.Xbar_alg.Analytification ℂ, ociPar C ch 0 = p' → p = p' →
      ∀ (hU' : ∀ i, p'.toScheme ∈ U i) (a : Fin k → C.Xbar_alg.presheaf.stalk p'.toScheme),
      ∑ i ∈ T, a i * C.Xbar_alg.presheaf.germ (U i) p'.toScheme (hU' i) (f i) ∈
        maximalIdeal (C.Xbar_alg.presheaf.stalk p'.toScheme) ^ 2 →
      ∀ i ∈ T, a i ∈ maximalIdeal (C.Xbar_alg.presheaf.stalk p'.toScheme) := by
    rintro p' rfl hp' hU' a ha
    have hp1 : ∀ i ∈ T, (ociPar C ch 0).toScheme ∈
        ((L i).zeroLocusIdealSheaf (s i)).support := fun i hi => hp' ▸ hp i hi
    have hns1 : ∀ i ∈ T, ociNS ((L i).zeroLocusIdealSheaf (s i)) (ociPar C ch 0) :=
      fun i hi => hp' ▸ hns i hi
    let σ : Fin k → Fin ch.reference.dim := fun i =>
      if h : x ∈ Fin.append (fun i => C.divisorAnalyticPoints
        ((L i).zeroLocusIdealSheaf (s i))) B.component (Fin.castAdd _ i) then
        ch.coordinate ⟨Fin.castAdd _ i, h⟩ else ch.coordinate ⟨Fin.castAdd _ i₀, hxA i₀ hi₀⟩
    have hσ : ∀ i (hi : i ∈ T), σ i = ch.coordinate ⟨Fin.castAdd _ i, hxA i hi⟩ :=
      fun i hi => dite_eq_left (hxA i hi)
    refine oci_independent_at C ch hs h0 T σ ?_ _ (fun i hi =>
      oci_mem_maximalIdeal_of_support C _ (hf i _ (hU' i)) (hp1 i hi)) ?_ ?_ a ha
    · intro i hi j hj hij
      rw [hσ i hi, hσ j hj] at hij
      have h1 := congrArg (fun w => w.1) (ch.coordinate.injective hij)
      exact Fin.castAdd_injective _ _ h1
    · intro i hi h
      apply hns1 i hi
      rw [hf i _ (hU' i), Ideal.span_singleton_le_iff_mem]
      exact h
    · intro i hi v
      rw [ociD_germ (ociPar_param C ch h0), hσ i hi]
      exact oci_fderiv_hyperplane _ _ ((ociPar_param C ch h0).diff (U i) (f i) (hU' i)) rfl
        (oci_eventually_zero C ch _ _ (hA i) (hxA i hi) (f i) (hf i) (hU' i)) v
  exact key p hpp rfl hU a ha i₀ hi₀

/-- A section cutting out an SNC hypersurface is nonzero. -/
theorem oci_section_ne_zero (B : C.SNCBoundary) {k : ℕ}
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (s : ∀ i, Γ((L i).obj, ⊤))
    (hSNC : C.IsSNCWithHypersurfaces B fun i => (L i).zeroLocusIdealSheaf (s i)) (i : Fin k) :
    s i ≠ 0 := by
  intro h
  have hsupp : ∀ y : C.Xbar_alg, y ∈ ((L i).zeroLocusIdealSheaf (s i)).support := by
    intro y
    rw [h, InvertibleSheaf.zeroLocusIdealSheaf_zero, Scheme.IdealSheafData.support_bot]
    trivial
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hx : C.inclusion x₀ ∈ C.divisorAnalyticPoints ((L i).zeroLocusIdealSheaf (s i)) := by
    rw [oci_mem_divisorAnalyticPoints]; exact hsupp _
  obtain ⟨ch⟩ := oci_exists_chart C B _ hSNC i hx
  obtain ⟨y, hy⟩ := oci_exists_notMem_support C ch (L i) (s i) (Fin.castAdd _ i)
    (Fin.append_left _ _ i) (by rw [Fin.append_left]; exact hx)
  exact hy (hsupp y)

/-- Smooth SNC hypersurfaces have reduced local equations. -/
theorem oci_ns_of_smooth (hs : C.IsSmooth) (B : C.SNCBoundary) {k : ℕ}
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (s : ∀ i, Γ((L i).obj, ⊤))
    (hSNC : C.IsSNCWithHypersurfaces B fun i => (L i).zeroLocusIdealSheaf (s i)) (i : Fin k)
    (hsm : Smooth (((L i).zeroLocusIdealSheaf (s i)).subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
    (p : C.Xbar_alg.Analytification ℂ)
    (hp : p.toScheme ∈ ((L i).zeroLocusIdealSheaf (s i)).support) :
    ociNS ((L i).zeroLocusIdealSheaf (s i)) p := by
  have hs' : Smooth (C.Xbar_alg ↘ Spec (.of ℂ)) := hs
  have hreg : IsRegularLocalRing (C.Xbar_alg.presheaf.stalk p.toScheme) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (C.Xbar_alg ↘ Spec (.of ℂ)) _
  have hx : ociEquiv C p ∈ C.divisorAnalyticPoints ((L i).zeroLocusIdealSheaf (s i)) := by
    rw [oci_mem_divisorAnalyticPoints, Equiv.symm_apply_apply]; exact hp
  obtain ⟨ch⟩ := oci_exists_chart C B _ hSNC i hx
  obtain ⟨y, hy⟩ := oci_exists_notMem_support C ch (L i) (s i) (Fin.castAdd _ i)
    (Fin.append_left _ _ i) (by rw [Fin.append_left]; exact hx)
  have := oci_irreducibleSpace C
  have hln : IsLocallyNoetherian C.Xbar_alg :=
    LocallyOfFiniteType.isLocallyNoetherian (C.Xbar_alg ↘ Spec (.of ℂ))
  have hdense : Dense (((L i).zeroLocusIdealSheaf (s i)).support.compl : Set C.Xbar_alg) :=
    ((L i).zeroLocusIdealSheaf (s i)).support.compl.isOpen.dense ⟨y, hy⟩
  have hbot := stalkIdeal_ne_bot_of_dense_support_compl hdense p.toScheme
  obtain ⟨U, hU, f, hf⟩ := oci_exists_local_equation (L i) (s i) p.toScheme
  have h1 := oci_regular_of_smooth_subscheme _ hsm hp
  rw [hf _ hU] at h1 hbot
  rw [ociNS, hf _ hU, Ideal.span_singleton_le_iff_mem]
  refine (TauCeti.IsRegularLocalRing.quotient_span_singleton_iff
    (oci_mem_maximalIdeal_of_support C _ (hf _ hU) hp) ?_).mp h1
  rintro h2
  rw [h2] at hbot
  simp at hbot

open IsLocalRing in
/-- If a complete intersection is a smooth curve then the equations are reduced along it. -/
theorem oci_ns_of_smooth_ci (hs : C.IsSmooth) {k : ℕ}
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (s : ∀ i, Γ((L i).obj, ⊤))
    (hk : k + 1 = Module.finrank ℂ E)
    (hsm : SmoothOfRelativeDimension 1 ((⨆ i, (L i).zeroLocusIdealSheaf (s i)).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ))))
    (p : C.Xbar_alg.Analytification ℂ)
    (hp : p.toScheme ∈ (⨆ i, (L i).zeroLocusIdealSheaf (s i)).support) (i : Fin k) :
    ociNS ((L i).zeroLocusIdealSheaf (s i)) p := by
  classical
  have hs' : Smooth (C.Xbar_alg ↘ Spec (.of ℂ)) := hs
  have hreg : IsRegularLocalRing (C.Xbar_alg.presheaf.stalk p.toScheme) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (C.Xbar_alg ↘ Spec (.of ℂ)) _
  choose U hU f hf using fun i => oci_exists_local_equation (L i) (s i) p.toScheme
  have h1 := oci_regular_of_smooth_subscheme _
    (SmoothOfRelativeDimension.smooth 1 ((⨆ i, (L i).zeroLocusIdealSheaf (s i)).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ)))) hp
  have h2 := oci_dim_of_smooth_subscheme _ 1 hsm p hp
  have hpi : ∀ i, p.toScheme ∈ ((L i).zeroLocusIdealSheaf (s i)).support := by
    intro i
    have h3 := (oci_mem_support_finset_sup (fun i => (L i).zeroLocusIdealSheaf (s i))
      Finset.univ p.toScheme).mp (by rw [Finset.sup_univ_eq_iSup]; exact hp)
    exact h3 i (Finset.mem_univ i)
  have hI : (⨆ i, (L i).zeroLocusIdealSheaf (s i)).stalkIdeal p.toScheme =
      Ideal.span (Set.range fun i =>
        C.Xbar_alg.presheaf.germ (U i) p.toScheme (hU i) (f i)) := by
    rw [← Finset.sup_univ_eq_iSup, oci_stalkIdeal_finset_sup, Finset.sup_univ_eq_iSup,
      ← Set.iUnion_singleton_eq_range, Ideal.span_iUnion]
    exact iSup_congr fun i => hf i _ (hU i)
  have e1 := h1.spanFinrank_maximalIdeal
  have e2 := hreg.spanFinrank_maximalIdeal
  rw [h2] at e1
  rw [oci_stalk_dim C hs p, ← hk] at e2
  have e1' : (maximalIdeal (C.Xbar_alg.presheaf.stalk p.toScheme ⧸
      (⨆ i, (L i).zeroLocusIdealSheaf (s i)).stalkIdeal p.toScheme)).spanFinrank = 1 := by
    exact_mod_cast e1
  have e2' : (maximalIdeal (C.Xbar_alg.presheaf.stalk p.toScheme)).spanFinrank = k + 1 := by
    exact_mod_cast e2
  have h3 := ociAux_notMem_sq (fun i => C.Xbar_alg.presheaf.germ (U i) p.toScheme (hU i) (f i))
    (fun i => oci_mem_maximalIdeal_of_support C _ (hf i _ (hU i)) (hpi i)) hI
    (by rw [e1', e2', Fintype.card_fin]; omega) i
  rw [ociNS, hf i _ (hU i), Ideal.span_singleton_le_iff_mem]
  exact h3

end OciRegq
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped Topology Manifold ContDiff

section OciNE

theorem oci_isConnected_support_iff {X : Scheme.{0}} (I : X.IdealSheafData) :
    ConnectedSpace I.subscheme ↔ _root_.IsConnected (I.support : Set X) := by
  have hr : Set.range I.subschemeι = (I.support : Set X) := I.range_subschemeι
  rw [← hr, ← Set.image_univ, connectedSpace_iff_univ]
  constructor
  · intro h; exact h.image _ I.subschemeι.continuous.continuousOn
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨_, y, _, _⟩ := h.nonempty
      exact ⟨y, trivial⟩
    · exact (I.subschemeι.isClosedEmbedding.isInducing.isPreconnected_image).mp h.isPreconnected

/-- An ample line bundle on a proper integral scheme of positive dimension has no nowhere
vanishing section. -/
theorem oci_exists_zero_of_ample {T : Scheme.{0}} [T.Over (Spec (.of ℂ))]
    [IsProper (T ↘ Spec (.of ℂ))] [IsIntegral T] (hdim : 1 ≤ topologicalKrullDim T)
    (L : InvertibleSheaf T) (hL : L.IsAmple) (s : Γ(L.obj, ⊤)) :
    ∃ t : T, t ∉ L.obj.nonvanishingLocus s := by
  by_contra hcon
  push Not at hcon
  have h1 : LineBundleClass.mk L = 1 :=
    LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mpr
      ⟨s, eq_top_iff.mpr fun t _ => hcon t⟩
  have h2 : (1 : LineBundleClass T).IsAmple := h1 ▸ InvertibleSheaf.isAmple_iff.mp hL
  have hqa : T.IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp h2
  let _ : Field Γ(T, ⊤) := (T.isField_globalSections_of_isReduced_of_connectedSpace ℂ).toField
  have _ : Subsingleton (Spec Γ(T, ⊤)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Γ(T, ⊤)))
  have hsub : Subsingleton T :=
    Function.Injective.subsingleton T.toSpecΓ.isOpenEmbedding.injective
  have h3 : topologicalKrullDim T ≤ 0 := by
    have hs : Subsingleton (IrreducibleCloseds T) := ⟨fun a b => by
      apply IrreducibleCloseds.ext
      obtain ⟨x, hx⟩ := a.isIrreducible.nonempty
      obtain ⟨y, hy⟩ := b.isIrreducible.nonempty
      ext z
      exact ⟨fun _ => Subsingleton.elim y z ▸ hy, fun _ => Subsingleton.elim x z ▸ hx⟩⟩
    exact Order.krullDim_nonpos_of_subsingleton
  have h4 := hdim.trans h3
  exact absurd h4 (by decide)

/-- Sections of an ample line bundle, at most as many as the dimension, have a common zero. -/
theorem oci_exists_common_zero {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] (r : ℕ) :
    ∀ (L : Fin r → InvertibleSheaf X) (_ : ∀ i, (L i).IsAmple) {T : Scheme.{0}} (g : T ⟶ X)
      [IsClosedImmersion g], (r : WithBot ℕ∞) ≤ topologicalKrullDim T →
      ∀ s : ∀ i, Γ((L i).obj, ⊤), ∃ z : T, ∀ i, g z ∈ ((L i).zeroLocusIdealSheaf (s i)).support := by
  induction r with
  | zero =>
    intro L hL T g _ hT s
    have hne : Nonempty T := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : topologicalKrullDim T = ⊥ := by
        have : IsEmpty (IrreducibleCloseds T) :=
          ⟨fun a => h.elim a.isIrreducible.nonempty.some⟩
        exact Order.krullDim_eq_bot
      rw [h1] at hT
      exact absurd hT (by decide)
    exact ⟨hne.some, fun i => i.elim0⟩
  | succ r ih =>
    intro L hL T g _ hT s
    -- an irreducible component of large dimension
    have hlt : ((r : ℕ) : WithBot ℕ∞) < topologicalKrullDim T :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self r) hT
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents, lt_iSup_iff] at hlt
    obtain ⟨Z, hZ⟩ := hlt
    have hZirr : IsIrreducible (Z.1 : Set T) := Z.2.1
    have hZc : IsClosed (Z.1 : Set T) := isClosed_of_mem_irreducibleComponents _ Z.2
    let J := Scheme.IdealSheafData.vanishingIdeal (⟨Z.1, hZc⟩ : Closeds T)
    have hJint : IsIntegral J.subscheme :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZirr
    have hJdim : topologicalKrullDim J.subscheme = topologicalKrullDim Z.1 := by
      have h1 : Set.range J.subschemeι = Z.1 := by
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
        rfl
      rw [← h1]
      exact (J.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).isHomeomorph.topologicalKrullDim_eq
    let g' : J.subscheme ⟶ X := J.subschemeι ≫ g
    let _ : J.subscheme.Over (Spec (.of ℂ)) := ⟨g' ≫ (X ↘ Spec (.of ℂ))⟩
    have hprop : IsProper (J.subscheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (IsProper (g' ≫ (X ↘ Spec (.of ℂ))))
    have hft : LocallyOfFiniteType (J.subscheme ↘ Spec (.of ℂ)) := inferInstance
    have hdim1 : ((r + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim J.subscheme := by
      rw [hJdim]
      by_contra h
      rw [not_le] at h
      have h' := ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast h :
        topologicalKrullDim Z.1 < ((r : ℕ) : WithBot ℕ∞) + 1)
      exact absurd hZ (not_lt.mpr h')
    -- the first section vanishes somewhere
    have hamp : ((InvertibleSheaf.pullback g').obj (L 0)).IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
      exact (InvertibleSheaf.isAmple_iff.mp (hL 0)).pullback_of_isClosedImmersion g'
    obtain ⟨t, ht⟩ := oci_exists_zero_of_ample
      (le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)) hdim1) _ hamp
      (g'.pullbackSectionsLE (L 0).obj ⊤ ⊤ g'.preimage_top.ge (s 0))
    have ht' : g' t ∈ ((L 0).zeroLocusIdealSheaf (s 0)).support := by
      have h1 := Scheme.Modules.nonvanishingLocus_pullbackSectionsLE g' (L 0).obj ⊤ ⊤
        g'.preimage_top.ge (s 0)
      have h2 : t ∉ (⊤ : J.subscheme.Opens) ⊓ g' ⁻¹ᵁ (L 0).obj.nonvanishingLocus (s 0) := by
        rw [← h1]; exact ht
      rw [InvertibleSheaf.support_zeroLocusIdealSheaf]
      intro h3
      exact h2 ⟨trivial, h3⟩
    let I := ((L 0).zeroLocusIdealSheaf (s 0)).comap g'
    have hI : ∀ y, y ∈ I.support ↔ g' y ∈ ((L 0).zeroLocusIdealSheaf (s 0)).support := by
      intro y
      rw [Scheme.IdealSheafData.support_comap]; rfl
    -- a closed point of the zero locus
    have hjac : JacobsonSpace J.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (J.subscheme ↘ Spec (.of ℂ))
    obtain ⟨y, hyI, hyc⟩ := nonempty_inter_closedPoints (Z := (I.support : Set J.subscheme))
      ⟨t, (hI t).mpr ht'⟩ I.support.isClosed.isLocallyClosed
    have hyr : y ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hyI
    obtain ⟨w, hw⟩ := hyr
    have hDdim : ((r : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim I.subscheme := by
      have h1 : ringKrullDim (I.subscheme.presheaf.stalk w) ≤ topologicalKrullDim I.subscheme := by
        rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, ringKrullDim_stalk_eq_coheight]
        exact le_iSup (fun x : I.subscheme => ((Order.coheight x : ℕ∞) : WithBot ℕ∞)) w
      refine le_trans ?_ h1
      obtain ⟨e⟩ := oci_stalk_equiv I w
      rw [← ringKrullDim_eq_of_ringEquiv e, hw]
      obtain ⟨U, hU, f, hf⟩ := oci_exists_local_equation (L 0) (s 0) (g' y)
      have h2 : I.stalkIdeal y = Ideal.span {(g'.stalkMap y).hom (X.presheaf.germ U (g' y) hU f)} := by
        rw [Scheme.IdealSheafData.stalkIdeal_comap, hf _ hU, Ideal.map_span, Set.image_singleton]
      have hnoe : IsLocallyNoetherian J.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (J.subscheme ↘ Spec (.of ℂ))
      have h3 : (g'.stalkMap y).hom (X.presheaf.germ U (g' y) hU f) ∈
          IsLocalRing.maximalIdeal (J.subscheme.presheaf.stalk y) := by
        have h4 := (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top _ _).mp hyI
        rw [h2, Ne, Ideal.span_singleton_eq_top] at h4
        exact (IsLocalRing.mem_maximalIdeal _).mpr h4
      have h5 := ringKrullDim_le_ringKrullDim_quotient_add_card
        ({(g'.stalkMap y).hom (X.presheaf.germ U (g' y) hU f)} :
          Finset (J.subscheme.presheaf.stalk y)) (by
          rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
          simpa using h3)
      rw [TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (J.subscheme ↘ Spec (.of ℂ)) hyc] at h5
      rw [h2]
      have h7 := Finset.coe_singleton ((g'.stalkMap y).hom (X.presheaf.germ U (g' y) hU f))
      rw [h7] at h5
      have h6 := hdim1.trans h5
      simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_add] at h6
      exact ENat.WithBot.add_le_add_one_right_iff.mp h6
    obtain ⟨z, hz⟩ := ih (fun i => L i.succ) (fun i => hL i.succ) (I.subschemeι ≫ g') hDdim
      (fun i => s i.succ)
    refine ⟨J.subschemeι (I.subschemeι z), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : I.subschemeι z ∈ I.support := by
        have : I.subschemeι z ∈ Set.range I.subschemeι := ⟨z, rfl⟩
        rwa [Scheme.IdealSheafData.range_subschemeι] at this
      have h2 := (hI _).mp h1
      rwa [Scheme.Hom.comp_apply] at h2
    · have h2 := hz i
      rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2

end OciNE
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped Topology Manifold ContDiff

section OciConn

theorem oci_withBot_sub {x : WithBot ℕ∞} {c n : ℕ} (h : x + (c : WithBot ℕ∞) = n) :
    x = ((n - c : ℕ) : WithBot ℕ∞) := by
  cases x with
  | bot => simp at h
  | coe v =>
    cases v with
    | top =>
      exfalso
      have h1 : ((⊤ + (c : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_inj, top_add] at h1
      exact ENat.top_ne_natCast n h1
    | coe m =>
      have h1 : ((m + c : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by push_cast; exact h
      have h2 : m + c = n := by exact_mod_cast h1
      have h3 : m = n - c := by omega
      rw [h3]; rfl

/-- Ample hypersurface sections of smooth projective connected subvarieties are connected. -/
theorem oci_connected_section {X Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))] [IsIntegral X]
    [Y.IsProjectiveOver ℂ] [ConnectedSpace Y] (d : ℕ) (hd : 2 ≤ d)
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of ℂ))] (f : Y ⟶ X) [IsClosedImmersion f]
    (L : InvertibleSheaf X) (hL : L.IsAmple) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0)
    (hy : ∃ y : Y, f y ∉ (L.zeroLocusIdealSheaf s).support) :
    ConnectedSpace ((L.zeroLocusIdealSheaf s).comap f).subscheme := by
  have hsm : Smooth (Y ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth d _
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  have hreg := fun y : Y =>
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of ℂ)) y
  have hint : IsIntegral Y := 
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk Y
  have hsr : L.IsRegularSection s := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hs
  have hEC := hsr.isEffectiveCartier_zeroLocusIdealSheaf
  have hgen : f (genericPoint Y) ∉ (L.zeroLocusIdealSheaf s).support := by
    intro h
    obtain ⟨y, hy⟩ := hy
    exact hy (((genericPoint_specializes y).map f.continuous).mem_closed
      (L.zeroLocusIdealSheaf s).support.isClosed h)
  have hEC' := hEC.comap_of_isIntegral f hgen
  refine PaperLib.AlgebraicGeometry.Cohomology.Etale.connectedSpace_subscheme_of_isEffectiveCartier_isAmple
    (k := ℂ) d hd _ hEC' ?_
  rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.inv_mk,
    ← hEC.pullback_mk_toInvertibleSheaf hEC', hsr.mk_toInvertibleSheaf_zeroLocusIdealSheaf,
    ← LineBundleClass.pullbackHom_apply, map_inv, inv_inv, LineBundleClass.pullbackHom_apply]
  exact (InvertibleSheaf.isAmple_iff.mp hL).pullback_of_isClosedImmersion f

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

theorem oci_isProjectiveOver : C.Xbar_alg.IsProjectiveOver ℂ :=
  Scheme.IsProjectiveOver.of_isClosedImmersion ℂ C.embedding

/-- Transversality produces points on the other hypersurfaces but not on a given one. -/
theorem oci_exists_transverse_point (B : C.SNCBoundary) {k : ℕ}
    (I : Fin k → C.Xbar_alg.IdealSheafData) (hSNC : C.IsSNCWithHypersurfaces B I)
    (T : Finset (Fin k)) (a : Fin k) (ha : a ∉ T) (p : C.Xbar_alg.Analytification ℂ)
    (hp : ∀ i ∈ T, p.toScheme ∈ (I i).support) (hpa : p.toScheme ∈ (I a).support) :
    ∃ q : C.Xbar_alg, (∀ i ∈ T, q ∈ (I i).support) ∧ q ∉ (I a).support := by
  classical
  set x := ociEquiv C p with hx
  have hmem : ∀ i, p.toScheme ∈ (I i).support → x ∈ C.divisorAnalyticPoints (I i) := by
    intro i hi
    rw [oci_mem_divisorAnalyticPoints, hx, Equiv.symm_apply_apply]; exact hi
  obtain ⟨ch⟩ := oci_exists_chart C B I hSNC a (hmem a hpa)
  have hA : ∀ i : Fin k, Fin.append (fun i => C.divisorAnalyticPoints (I i)) B.component
      (Fin.castAdd _ i) = C.divisorAnalyticPoints (I i) := fun i => Fin.append_left _ _ i
  have hxA : ∀ i, p.toScheme ∈ (I i).support → x ∈ Fin.append
      (fun i => C.divisorAnalyticPoints (I i)) B.component (Fin.castAdd _ i) := fun i hi => by
    rw [hA]; exact hmem i hi
  have h0 : (0 : Fin ch.reference.dim → ℂ) ∈ ch.chart.target := by
    rw [← ch.center_zero]; exact ch.chart.map_source ch.center_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ch.chart.open_target 0 h0
  let κ := ch.coordinate ⟨Fin.castAdd _ a, hxA a hpa⟩
  let z : Fin ch.reference.dim → ℂ := Pi.single κ ((r / 2 : ℝ) : ℂ)
  have hz : z ∈ ch.chart.target := by
    apply hball
    rw [mem_ball_zero_iff, Pi.norm_single, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hys := ch.chart.map_target hz
  have hiff : ∀ i (hi : p.toScheme ∈ (I i).support),
      ((ociEquiv C).symm (ch.chart.symm z)).toScheme ∈ (I i).support ↔
        z (ch.coordinate ⟨Fin.castAdd _ i, hxA i hi⟩) = 0 := by
    intro i hi
    have h1 := oci_component_iff C ch ⟨Fin.castAdd _ i, hxA i hi⟩ hys
    rw [ch.chart.right_inv hz] at h1
    rw [← h1, ← oci_mem_divisorAnalyticPoints, ← hA i]
  refine ⟨((ociEquiv C).symm (ch.chart.symm z)).toScheme, fun i hi => ?_, ?_⟩
  · rw [hiff i (hp i hi)]
    refine Pi.single_eq_of_ne (fun h => ?_) _
    have h1 := congrArg (fun w => w.1) (ch.coordinate.injective h)
    have h2 := Fin.castAdd_injective _ _ h1
    exact ha (h2 ▸ hi)
  · rw [hiff a hpa]
    simp only [z, κ, Pi.single_eq_same]
    exact_mod_cast (by positivity : (r / 2 : ℝ) ≠ 0)

theorem oci_exists_lift {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (I : X.IdealSheafData)
    [I.subscheme.Over (Spec (.of ℂ))] [I.subschemeι.IsOver (Spec (.of ℂ))]
    (p : X.Analytification ℂ) (hp : p.toScheme ∈ I.support) :
    ∃ w : I.subscheme.Analytification ℂ, I.subschemeι.analytificationMap w = p := by
  have h' : p.toScheme ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hp
  obtain ⟨w, hw⟩ := h'
  have hft : LocallyOfFiniteType (I.subscheme ↘ Spec (.of ℂ)) := by
    rw [← comp_over I.subschemeι (Spec (.of ℂ))]; infer_instance
  have hwc : IsClosed ({w} : Set I.subscheme) := by
    have h1 : ({w} : Set I.subscheme) = I.subschemeι ⁻¹' {p.toScheme} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hw]
      exact I.subschemeι.isClosedEmbedding.injective.eq_iff.symm
    rw [h1]
    exact (oci_isClosed_toScheme _).preimage I.subschemeι.continuous
  obtain ⟨q, hq⟩ := oci_exists_point (X := I.subscheme) w hwc
  refine ⟨q, ?_⟩
  apply Scheme.Analytification.toScheme_injective
  rw [Scheme.Analytification.toScheme_analytificationMap, hq, hw]

/-- If the complete intersection is a smooth curve then all hypersurfaces have reduced local
equations everywhere. -/
theorem oci_ns_all (hs : C.IsSmooth) (B : C.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E) {k : ℕ}
    (hk : k + 1 = Module.finrank ℂ E)
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (hL : ∀ i, (L i).IsAmple)
    (s : ∀ i, Γ((L i).obj, ⊤))
    (hSNC : C.IsSNCWithHypersurfaces B fun i => (L i).zeroLocusIdealSheaf (s i))
    (hsm : SmoothOfRelativeDimension 1 ((⨆ i, (L i).zeroLocusIdealSheaf (s i)).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ)))) (i : Fin k)
    (p : C.Xbar_alg.Analytification ℂ)
    (hp : p.toScheme ∈ ((L i).zeroLocusIdealSheaf (s i)).support) :
    ociNS ((L i).zeroLocusIdealSheaf (s i)) p := by
  have hint := oci_isIntegral C
  have hproj := oci_isProjectiveOver C
  have hsmX := oci_smoothOfRelativeDimension C hs
  have hjac : JacobsonSpace C.Xbar_alg :=
    LocallyOfFiniteType.jacobsonSpace (C.Xbar_alg ↘ Spec (.of ℂ))
  set I := (L i).zeroLocusIdealSheaf (s i) with hI
  -- a point of the complete intersection
  obtain ⟨z, hz⟩ := oci_exists_common_zero k L hL (𝟙 C.Xbar_alg) (by
    rw [oci_topologicalKrullDim C hs, ← hk]; exact_mod_cast Nat.le_succ k) s
  have hzs : z ∈ (⨆ i, (L i).zeroLocusIdealSheaf (s i)).support := by
    rw [← Finset.sup_univ_eq_iSup, oci_mem_support_finset_sup]
    intro j _
    simpa using hz j
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints ⟨z, hzs⟩
    (⨆ i, (L i).zeroLocusIdealSheaf (s i)).support.isClosed.isLocallyClosed
  obtain ⟨p₀, rfl⟩ := oci_exists_point y hyc
  have hp₀ : p₀.toScheme ∈ I.support := by
    have h3 := (oci_mem_support_finset_sup (fun i => (L i).zeroLocusIdealSheaf (s i))
      Finset.univ p₀.toScheme).mp (by rw [Finset.sup_univ_eq_iSup]; exact hy)
    exact h3 i (Finset.mem_univ i)
  have hns₀ : ociNS I p₀ := oci_ns_of_smooth_ci C hs L s hk hsm p₀ hy i
  -- the hypersurface is connected
  have hchart : ∀ q : C.Xbar_alg.Analytification ℂ, q.toScheme ∈ I.support →
      Nonempty (C.SNCBoundaryChart (Fin.append (fun i => C.divisorAnalyticPoints
        ((L i).zeroLocusIdealSheaf (s i))) B.component) (ociEquiv C q)) := by
    intro q hq
    refine oci_exists_chart C B _ hSNC i ?_
    rw [oci_mem_divisorAnalyticPoints, Equiv.symm_apply_apply]; exact hq
  have hAq : ∀ q : C.Xbar_alg.Analytification ℂ, q.toScheme ∈ I.support →
      ociEquiv C q ∈ Fin.append (fun i => C.divisorAnalyticPoints
        ((L i).zeroLocusIdealSheaf (s i))) B.component (Fin.castAdd _ i) := by
    intro q hq
    rw [Fin.append_left, oci_mem_divisorAnalyticPoints, Equiv.symm_apply_apply]; exact hq
  have hconn : ConnectedSpace I.subscheme := by
    obtain ⟨ch⟩ := hchart p₀ hp₀
    obtain ⟨y, hy⟩ := oci_exists_notMem_support C ch (L i) (s i) (Fin.castAdd _ i)
      (Fin.append_left _ _ i) (hAq p₀ hp₀)
    have h1 := oci_connected_section (Module.finrank ℂ E) hn (𝟙 C.Xbar_alg) (L i) (hL i) (s i)
      (oci_section_ne_zero C B L s hSNC i) ⟨y, by simpa using hy⟩
    rwa [Scheme.IdealSheafData.comap_id] at h1
  let _ : I.subscheme.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))⟩
  have hov : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hprop : IsProper (I.subscheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
  have hanconn : ConnectedSpace (I.subscheme.Analytification ℂ) :=
    connectedSpace_analytification_of_proper I.subscheme
  let φ : I.subscheme.Analytification ℂ → C.Xbar_alg.Analytification ℂ :=
    I.subschemeι.analytificationMap
  have hφ : Continuous φ := I.subschemeι.continuous_analytificationMap
  have hφs : ∀ w, (φ w).toScheme ∈ I.support := by
    intro w
    have h1 : I.subschemeι w.toScheme ∈ Set.range I.subschemeι := ⟨_, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at h1
    have h2 := Scheme.Analytification.toScheme_analytificationMap I.subschemeι w
    change (I.subschemeι.analytificationMap w).toScheme ∈ _
    rw [h2]; exact h1
  have hloc : ∀ w, ∀ᶠ w' in 𝓝 w, (ociNS I (φ w') ↔ ociNS I (φ w)) := by
    intro w
    obtain ⟨ch⟩ := hchart (φ w) (hφs w)
    have h1 := oci_ns_eventually C ch hs (L i) (s i) (Fin.castAdd _ i)
      (Fin.append_left _ _ i) (hAq (φ w) (hφs w))
    rw [Equiv.symm_apply_apply] at h1
    exact (hφ.continuousAt.eventually h1).mono fun w' hw' => hw' (hφs w')
  have hclopen : IsClopen {w | ociNS I (φ w)} := by
    refine ⟨⟨?_⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [hloc w] with w' hw' h
      exact hw (hw'.mp h)
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      filter_upwards [hloc w] with w' hw'
      exact hw'.mpr hw
  obtain ⟨w₀, hw₀⟩ := oci_exists_lift I p₀ hp₀
  obtain ⟨w, hw⟩ := oci_exists_lift I p hp
  rcases isClopen_iff.mp hclopen with h | h
  · exfalso
    have : w₀ ∈ {w | ociNS I (φ w)} := by
      change ociNS I (I.subschemeι.analytificationMap w₀)
      rw [hw₀]; exact hns₀
    rw [h] at this; exact this
  · have : w ∈ {w | ociNS I (φ w)} := by rw [h]; trivial
    have h2 : ociNS I (I.subschemeι.analytificationMap w) := this
    rwa [hw] at h2

/-- Partial intersections are smooth of the expected dimension. -/
theorem oci_smooth_partial (hs : C.IsSmooth) (B : C.SNCBoundary) {k : ℕ}
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (s : ∀ i, Γ((L i).obj, ⊤))
    (hSNC : C.IsSNCWithHypersurfaces B fun i => (L i).zeroLocusIdealSheaf (s i))
    (hns : ∀ (i : Fin k) (p : C.Xbar_alg.Analytification ℂ),
      p.toScheme ∈ ((L i).zeroLocusIdealSheaf (s i)).support →
        ociNS ((L i).zeroLocusIdealSheaf (s i)) p) (T : Finset (Fin k)) :
    SmoothOfRelativeDimension (Module.finrank ℂ E - T.card)
      ((T.sup fun i => (L i).zeroLocusIdealSheaf (s i)).subschemeι ≫
        (C.Xbar_alg ↘ Spec (.of ℂ))) := by
  refine oci_smooth_subscheme_of_stalks _ _ fun p hp => ?_
  rw [oci_mem_support_finset_sup] at hp
  have h := oci_regular_quotient C hs B L s hSNC T p hp fun i hi => hns i p (hp i hi)
  exact ⟨h.1, oci_withBot_sub h.2⟩

/-- Partial intersections are connected. -/
theorem oci_connected_partial (hs : C.IsSmooth) (B : C.SNCBoundary) {k : ℕ}
    (hk : k + 1 = Module.finrank ℂ E)
    (L : Fin k → InvertibleSheaf C.Xbar_alg) (hL : ∀ i, (L i).IsAmple)
    (s : ∀ i, Γ((L i).obj, ⊤))
    (hSNC : C.IsSNCWithHypersurfaces B fun i => (L i).zeroLocusIdealSheaf (s i))
    (hns : ∀ (i : Fin k) (p : C.Xbar_alg.Analytification ℂ),
      p.toScheme ∈ ((L i).zeroLocusIdealSheaf (s i)).support →
        ociNS ((L i).zeroLocusIdealSheaf (s i)) p) (T : Finset (Fin k)) :
    ConnectedSpace (T.sup fun i => (L i).zeroLocusIdealSheaf (s i)).subscheme := by
  classical
  have hint := oci_isIntegral C
  have hproj := oci_isProjectiveOver C
  have hjac : JacobsonSpace C.Xbar_alg :=
    LocallyOfFiniteType.jacobsonSpace (C.Xbar_alg ↘ Spec (.of ℂ))
  induction T using Finset.induction_on with
  | empty =>
    rw [oci_isConnected_support_iff, Finset.sup_empty, Scheme.IdealSheafData.support_bot]
    exact isConnected_univ
  | insert a T ha ih =>
    set J := T.sup fun i => (L i).zeroLocusIdealSheaf (s i) with hJ
    set I := (L a).zeroLocusIdealSheaf (s a) with hI
    let _ : J.subscheme.Over (Spec (.of ℂ)) := ⟨J.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))⟩
    have hov : J.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    have hprojJ : J.subscheme.IsProjectiveOver ℂ :=
      Scheme.IsProjectiveOver.of_isClosedImmersion ℂ J.subschemeι
    have hsmJ : SmoothOfRelativeDimension (Module.finrank ℂ E - T.card)
        (J.subscheme ↘ Spec (.of ℂ)) := oci_smooth_partial C hs B L s hSNC hns T
    have hcard : T.card + 1 ≤ k := by
      have h1 := Finset.card_le_univ (insert a T)
      rwa [Finset.card_insert_of_notMem ha, Fintype.card_fin] at h1
    have hJs : ∀ y : J.subscheme, J.subschemeι y ∈ J.support := by
      intro y
      have h1 : J.subschemeι y ∈ Set.range J.subschemeι := ⟨_, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at h1
    have hy : ∃ y : J.subscheme, J.subschemeι y ∉ I.support := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y₀⟩ := ih.toNonempty
      obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
        (Z := (J.support : Set C.Xbar_alg)) ⟨_, hJs y₀⟩ J.support.isClosed.isLocallyClosed
      obtain ⟨p, rfl⟩ := oci_exists_point y hyc
      have hrange : ∀ q ∈ J.support, q ∈ I.support := by
        intro q hq
        have h1 : q ∈ Set.range J.subschemeι := by
          rw [Scheme.IdealSheafData.range_subschemeι]; exact hq
        obtain ⟨w, rfl⟩ := h1
        exact hcon w
      obtain ⟨q, hq1, hq2⟩ := oci_exists_transverse_point C B _ hSNC T a ha p
        ((oci_mem_support_finset_sup _ T _).mp hy) (hrange _ hy)
      exact hq2 (hrange q ((oci_mem_support_finset_sup _ T _).mpr hq1))
    have h1 := oci_connected_section (Module.finrank ℂ E - T.card) (by omega) J.subschemeι
      (L a) (hL a) (s a) (oci_section_ne_zero C B L s hSNC a) hy
    rw [oci_isConnected_support_iff] at h1
    rw [oci_isConnected_support_iff, Finset.sup_insert]
    have h2 : ((I ⊔ J).support : Set C.Xbar_alg) =
        J.subschemeι '' ((I.comap J.subschemeι).support : Set J.subscheme) := by
      rw [Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_comap]
      ext q
      constructor
      · rintro ⟨hq1, hq2⟩
        have h3 : q ∈ Set.range J.subschemeι := by
          rw [Scheme.IdealSheafData.range_subschemeι]; exact hq2
        obtain ⟨w, rfl⟩ := h3
        exact ⟨w, hq1, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, hJs w⟩
    change _root_.IsConnected ((I ⊔ J).support : Set C.Xbar_alg)
    rw [h2]
    exact h1.image _ J.subschemeι.continuous.continuousOn

end OciConn
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped Topology Manifold ContDiff

section OciVA

theorem oci_ambientTwist_one (N : ℕ) :
    LineBundleClass.mk (bertiniAmbientTwist N 1) =
      LineBundleClass.mk (TauCeti.AlgebraicGeometry.projectiveSpaceTwistingOne ℂ N) := by
  symm
  rw [LineBundleClass.mk_eq_mk_iff]
  refine ⟨?_⟩
  unfold TauCeti.AlgebraicGeometry.projectiveSpaceTwistingOne
    projSymmetricAlgebraIsoProjectiveSpace
  exact @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap _ _ 1)
    (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ _ 1)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

theorem oci_bertiniTwist_isVeryAmple : (C.bertiniTwist 1).IsVeryAmple ℂ := by
  rw [← LineBundleClass.isVeryAmple_mk_iff]
  have h : LineBundleClass.mk (C.bertiniTwist 1) = LineBundleClass.pullback C.embedding
      (LineBundleClass.mk (TauCeti.AlgebraicGeometry.projectiveSpaceTwistingOne ℂ C.N)) := by
    rw [← oci_ambientTwist_one, LineBundleClass.pullback_mk]
    rfl
  rw [h]
  exact LineBundleClass.IsVeryAmple.of_isImmersion C.embedding

theorem oci_tensorPow_isVeryAmple {L : InvertibleSheaf C.Xbar_alg} (hL : L.IsVeryAmple ℂ)
    {k : ℕ} (hk : 0 < k) : (L.tensorPow k).IsVeryAmple ℂ := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, LineBundleClass.mk_tensorPow]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hL).pow hk

end OciVA
end

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped Topology Manifold ContDiff

section OciOpen
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M} (C : QPCompactification S)

theorem oci_isConnected_divisorAnalyticPoints (I : C.Xbar_alg.IdealSheafData)
    (h : ConnectedSpace I.subscheme) : _root_.IsConnected (C.divisorAnalyticPoints I) := by
  let _ : I.subscheme.Over (Spec (.of ℂ)) := ⟨I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))⟩
  have hov : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hproj := oci_isProjectiveOver C
  have hprop : IsProper (I.subscheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
  have hanconn : ConnectedSpace (I.subscheme.Analytification ℂ) :=
    connectedSpace_analytification_of_proper I.subscheme
  have h1 : C.divisorAnalyticPoints I = Set.range
      (fun w : I.subscheme.Analytification ℂ => ociHomeo C (I.subschemeι.analytificationMap w)) := rfl
  rw [h1]
  exact isConnected_range ((ociHomeo C).continuous.comp I.subschemeι.continuous_analytificationMap)

theorem oci_isClosed_divisorAnalyticPoints (I : C.Xbar_alg.IdealSheafData) :
    IsClosed (C.divisorAnalyticPoints I) := by
  have h1 : C.divisorAnalyticPoints I =
      (fun z => ((ociHomeo C).symm z).toScheme) ⁻¹' (I.support : Set C.Xbar_alg) := by
    ext z; exact oci_mem_divisorAnalyticPoints C I z
  rw [h1]
  exact I.support.isClosed.preimage
    (Scheme.Analytification.continuous_toScheme.comp (ociHomeo C).symm.continuous)

theorem oci_isPreconnected_punctured (r : ℝ) :
    IsPreconnected {t : ℂ | t ≠ 0 ∧ ‖t‖ < r} := by
  have h : {t : ℂ | t ≠ 0 ∧ ‖t‖ < r} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioo 0 r ×ˢ Set.univ) := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖t‖, Complex.arg t), ⟨⟨norm_pos_iff.mpr h1, h2⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I t⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      refine ⟨mul_ne_zero (by exact_mod_cast h1.ne') (Complex.exp_ne_zero _), ?_⟩
      simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      rwa [Real.norm_of_nonneg h1.le]
  rw [h]
  refine IsPreconnected.image ?_ _ (by fun_prop)
  exact isPreconnected_Ioo.prod isPreconnected_univ

/-- Removing the boundary from a transverse connected curve leaves a connected curve. -/
theorem oci_isConnected_diff_boundary (hs : C.IsSmooth) (B : C.SNCBoundary) {k : ℕ}
    (hk : k + 1 = Module.finrank ℂ E) (I : Fin k → C.Xbar_alg.IdealSheafData)
    (hSNC : C.IsSNCWithHypersurfaces B I) {Z : Set C.analyticSpace}
    (hZ : ∀ z, z ∈ Z ↔ ∀ i, z ∈ C.divisorAnalyticPoints (I i))
    (hconn : _root_.IsConnected Z) : _root_.IsConnected (Z \ C.boundary) := by
  classical
  refine ociAux_isConnected_diff hconn (oci_isOpen_range_inclusion C).isClosed_compl ?_
  rintro x ⟨hxZ, hxB⟩
  rw [hZ] at hxZ
  rw [B.boundary_eq] at hxB
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hxB
  set A := Fin.append (fun i => C.divisorAnalyticPoints (I i)) B.component with hAdef
  have hAl : ∀ i : Fin k, A (Fin.castAdd _ i) = C.divisorAnalyticPoints (I i) :=
    fun i => Fin.append_left _ _ i
  have hAr : ∀ j, A (Fin.natAdd k j) = B.component j := fun j => Fin.append_right _ _ j
  have hxj : x ∈ A (Fin.natAdd k j₀) := by rw [hAr]; exact hj₀
  have hxi : ∀ i, x ∈ A (Fin.castAdd _ i) := fun i => by rw [hAl]; exact hxZ i
  obtain ⟨ch⟩ : Nonempty (C.SNCBoundaryChart A x) := hSNC x (Set.mem_iUnion.mpr ⟨_, hxj⟩)
  have hdim := oci_chart_dim C hs ch
  let σ : Fin k → Fin ch.reference.dim := fun i => ch.coordinate ⟨_, hxi i⟩
  let τ : Fin ch.reference.dim := ch.coordinate ⟨_, hxj⟩
  have hσinj : Function.Injective σ := by
    intro i j hij
    have h1 := congrArg (fun w => w.1) (ch.coordinate.injective hij)
    exact Fin.castAdd_injective _ _ h1
  have hτσ : ∀ i, σ i ≠ τ := by
    intro i hi
    have h1 := congrArg (fun w => w.1.val) (ch.coordinate.injective hi)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    have := i.2; omega
  -- every other coordinate belongs to a hypersurface
  have hall : ∀ l : Fin ch.reference.dim, l ≠ τ → ∃ i, σ i = l := by
    intro l hl
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ.image σ) ⊆ (Finset.univ.erase τ).erase l := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_erase.mpr ⟨hcon i, Finset.mem_erase.mpr ⟨hτσ i, Finset.mem_univ _⟩⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ hσinj, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h2
    omega
  have h0 : (0 : Fin ch.reference.dim → ℂ) ∈ ch.chart.target := by
    rw [← ch.center_zero]; exact ch.chart.map_source ch.center_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ch.chart.open_target 0 h0
  let O : Set C.analyticSpace := ch.chart.source ∩ ch.chart ⁻¹' Metric.ball 0 r
  have hOo : IsOpen O := ch.chart.isOpen_inter_preimage Metric.isOpen_ball
  have hxO : x ∈ O := ⟨ch.center_mem, by
    change ch.chart x ∈ Metric.ball 0 r
    rw [ch.center_zero]; exact Metric.mem_ball_self hr⟩
  let γ : ℂ → C.analyticSpace := fun t => ch.chart.symm (Pi.single τ t)
  have hsb : ∀ t : ℂ, ‖t‖ < r →
      (Pi.single τ t : Fin ch.reference.dim → ℂ) ∈ Metric.ball (0 : Fin ch.reference.dim → ℂ) r := by
    intro t ht
    rwa [mem_ball_zero_iff, Pi.norm_single]
  have hchγ : ∀ t : ℂ, ‖t‖ < r → γ t ∈ ch.chart.source ∧ ch.chart (γ t) = Pi.single τ t :=
    fun t ht => ⟨ch.chart.map_target (hball (hsb t ht)), ch.chart.right_inv (hball (hsb t ht))⟩
  have himg : (Z ∩ O) \ {x} = γ '' {t : ℂ | t ≠ 0 ∧ ‖t‖ < r} := by
    ext y
    constructor
    · rintro ⟨⟨hyZ, hys, hyb⟩, hyx⟩
      rw [hZ] at hyZ
      have hyσ : ∀ i, ch.chart y (σ i) = 0 := fun i =>
        (oci_component_iff C ch ⟨_, hxi i⟩ hys).mp (by
          rw [hAl]; exact hyZ i)
      have hysingle : ch.chart y = Pi.single τ (ch.chart y τ) := by
        funext l
        by_cases hl : l = τ
        · subst hl; simp
        · obtain ⟨i, rfl⟩ := hall l hl
          rw [hyσ i, Pi.single_eq_of_ne hl]
      refine ⟨ch.chart y τ, ⟨fun h => hyx ?_, ?_⟩, ?_⟩
      · rw [h, Pi.single_zero, ← ch.center_zero] at hysingle
        exact ch.chart.injOn hys ch.center_mem hysingle
      · have h1 : ‖ch.chart y‖ < r := by
          have := hyb
          rwa [Set.mem_preimage, mem_ball_zero_iff] at this
        exact lt_of_le_of_lt (norm_le_pi_norm _ τ) h1
      · change ch.chart.symm (Pi.single τ (ch.chart y τ)) = y
        rw [← hysingle, ch.chart.left_inv hys]
    · rintro ⟨t, ⟨ht0, htr⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hchγ t htr
      refine ⟨⟨?_, h1, ?_⟩, ?_⟩
      · rw [hZ]
        intro i
        rw [← hAl i]
        refine (oci_component_iff C ch ⟨_, hxi i⟩ h1).mpr ?_
        rw [h2]; exact Pi.single_eq_of_ne (hτσ i) _
      · change ch.chart (γ t) ∈ Metric.ball 0 r
        rw [h2]; exact hsb t htr
      · intro h
        have h3 : γ t = x := h
        rw [h3, ch.center_zero] at h2
        have h4 := congrFun h2 τ
        rw [Pi.single_eq_same] at h4
        exact ht0 h4.symm
  refine ⟨O, hOo, hxO, ?_, ?_, ?_⟩
  · rw [himg]
    refine ⟨γ ((r / 2 : ℝ) : ℂ), _, ⟨?_, ?_⟩, rfl⟩
    · exact_mod_cast (by positivity : (r / 2 : ℝ) ≠ 0)
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · rw [himg]
    refine (oci_isPreconnected_punctured r).image _ ?_
    refine ch.chart.continuousOn_symm.comp (Continuous.continuousOn ?_) fun t ht =>
      hball (hsb t ht.2)
    exact (ContinuousLinearMap.single ℂ (fun _ : Fin ch.reference.dim => ℂ) τ).continuous
  · rw [himg, Set.disjoint_left]
    rintro _ ⟨t, ⟨ht0, htr⟩, rfl⟩ hb
    obtain ⟨h1, h2⟩ := hchγ t htr
    have hb' : γ t ∈ C.boundary := hb
    rw [B.boundary_eq] at hb'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb'
    by_cases hxj' : x ∈ A (Fin.natAdd k j)
    · have h3 := (oci_component_iff C ch ⟨_, hxj'⟩ h1).mp (by
        rw [hAr]; exact hj)
      rw [h2] at h3
      by_cases hl : ch.coordinate ⟨_, hxj'⟩ = τ
      · rw [hl, Pi.single_eq_same] at h3; exact ht0 h3
      · obtain ⟨i, hi⟩ := hall _ hl
        have h4 := congrArg (fun w => w.1.val) (ch.coordinate.injective hi)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h4
        have := i.2; omega
    · exact Set.disjoint_left.mp (ch.absent _ hxj') (by rw [hAr]; exact hj) h1

theorem oci_isConnected_preimage {Z : Set C.analyticSpace}
    (h : _root_.IsConnected (Z \ C.boundary)) : _root_.IsConnected (C.inclusion ⁻¹' Z) := by
  have himg : C.inclusion '' (C.inclusion ⁻¹' Z) = Z \ C.boundary := by
    rw [Set.image_preimage_eq_inter_range, QPCompactification.boundary, Set.sdiff_compl]
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := h.nonempty
    rw [← himg] at hz
    obtain ⟨x, hx, -⟩ := hz
    exact ⟨x, hx⟩
  · rw [← (oci_isEmbedding_inclusion C).isInducing.isPreconnected_image, himg]
    exact h.isPreconnected

end OciOpen
end

section OciFinal

theorem oci_mem_support_iSup {X : Scheme.{0}} {k : ℕ} (I : Fin k → X.IdealSheafData) (x : X) :
    x ∈ (⨆ i, I i).support ↔ ∀ i, x ∈ (I i).support := by
  rw [← Finset.sup_univ_eq_iSup, oci_mem_support_finset_sup]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

/-- The open part of a smooth curve is an algebraic curve in the open variety. -/
theorem oci_exists_open_curve (C : QPCompactification S) (I : C.Xbar_alg.IdealSheafData)
    (hI : SmoothOfRelativeDimension 1 (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))))
    (hne : (C.openDivisor I).Nonempty) :
    ∃ A : ClosedSubvariety S.X_alg,
      S.iota ⁻¹' A.complexPoints = C.openDivisor I ∧ A.IsSmooth ∧ A.HasDimension 1 := by
  let J := I.comap C.j
  have hpts : ∀ x : M, (∃ w : QPComplexPoint S.X_alg, w = S.iota x ∧
      QPComplexPoint.point w ∈ J.support) ↔ x ∈ C.openDivisor I := by
    intro x
    rw [QPCompactification.openDivisor, Set.mem_preimage, oci_mem_divisorAnalyticPoints]
    have h1 : (ociEquiv C).symm (C.inclusion x) = (S.iota x).map C.j :=
      C.kappa.symm_apply_apply _
    have h2 : ((ociEquiv C).symm (C.inclusion x)).toScheme = C.j (QPComplexPoint.point (S.iota x)) := by
      rw [h1]
      exact Scheme.Hom.comp_apply (S.iota x).val C.j _
    rw [h2]
    constructor
    · rintro ⟨w, rfl, hw⟩
      rw [Scheme.IdealSheafData.support_comap] at hw
      exact hw
    · intro hw
      refine ⟨S.iota x, rfl, ?_⟩
      rw [Scheme.IdealSheafData.support_comap]
      exact hw
  -- smoothness
  let _ : J.subscheme.Over (Spec (.of ℂ)) := ⟨J.subschemeι ≫ (S.X_alg ↘ Spec (.of ℂ))⟩
  have hov : J.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hfac : J.subschemeι ≫ (S.X_alg ↘ Spec (.of ℂ)) =
      ((I.comapIso C.j).hom ≫ Limits.pullback.snd C.j I.subschemeι) ≫
        (I.subschemeι ≫ (C.Xbar_alg ↘ Spec (.of ℂ))) := by
    rw [Category.assoc, ← Limits.pullback.condition_assoc,
      Scheme.IdealSheafData.comapIso_hom_fst_assoc, comp_over C.j (Spec (.of ℂ))]
  have hsm : SmoothOfRelativeDimension 1 (J.subschemeι ≫ (S.X_alg ↘ Spec (.of ℂ))) := by
    rw [hfac]
    exact smoothOfRelativeDimension_comp 0 1 _ _
  have hsm' : Smooth (J.subschemeι ≫ (S.X_alg ↘ Spec (.of ℂ))) :=
    SmoothOfRelativeDimension.smooth 1 _
  have hred : IsReduced J.subscheme :=
    (J.subschemeι ≫ (S.X_alg ↘ Spec (.of ℂ))).isReduced_of_smooth
  let A : ClosedSubvariety S.X_alg := ⟨Over.mk J.subschemeι, hred,
    inferInstanceAs (IsClosedImmersion J.subschemeι)⟩
  have hA : S.iota ⁻¹' A.complexPoints = C.openDivisor I := by
    ext x
    rw [← hpts x, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨S.iota x, rfl, ?_⟩
      have h1 : QPComplexPoint.point (S.iota x) =
          J.subschemeι (w.val (IsLocalRing.closedPoint ℂ)) := by
        rw [← hw]
        exact Scheme.Hom.comp_apply w.val J.subschemeι _
      rw [h1]
      have h2 : J.subschemeι (w.val (IsLocalRing.closedPoint ℂ)) ∈
          Set.range J.subschemeι := ⟨_, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at h2
    · rintro ⟨w, rfl, hw⟩
      let p : S.X_alg.Analytification ℂ := S.iota x
      obtain ⟨q, hq⟩ := oci_exists_lift J p hw
      exact ⟨q, hq⟩
  have hnonempty : Nonempty J.subscheme := by
    obtain ⟨x, hx⟩ := hne
    rw [← hA] at hx
    obtain ⟨w, -⟩ := hx
    exact ⟨w.val (IsLocalRing.closedPoint ℂ)⟩
  exact ⟨A, hA, hsm', TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (J.subschemeι ≫ (S.X_alg ↘ Spec (.of ℂ))) (n := 1)⟩

theorem oci_completeIntersectionCurve_points (C : QPCompactification S) {k : ℕ}
    (I : Fin k → C.Xbar_alg.IdealSheafData) :
    C.kappa '' (C.completeIntersectionCurve I).complexPoints =
      C.divisorAnalyticPoints (⨆ i, I i) := by
  have h1 : C.kappa '' (C.completeIntersectionCurve I).complexPoints =
      C.divisorAnalyticPoints (Scheme.IdealSheafData.vanishingIdeal (⨆ i, I i).support) := by
    rw [ClosedSubvariety.complexPoints, ← Set.range_comp]
    rfl
  rw [h1]
  ext z
  rw [oci_mem_divisorAnalyticPoints, oci_mem_divisorAnalyticPoints, ← SetLike.mem_coe,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

end OciFinal

/-- The open part of a smooth transverse complete intersection of members of a single
very ample linear system belongs to the family of fundamental-group-surjective curves.
Lefschetz surjectivity is `QPCompactification.completeIntersectionCurve_lefschetz`.
For connectedness, iterate
`PaperLib.AlgebraicGeometry.Cohomology.Etale.connectedSpace_hyperplaneSection`
on the smooth projective partial intersections and remove the finite boundary intersection
from the resulting smooth connected analytic curve. The open curve is the reduced closed
subvariety obtained by restricting the projective intersection to the open scheme. -/
theorem QPCompactification.open_completeIntersection_mem_piOneSurjectiveCurves
    (C : QPCompactification S) (B : C.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E)
    {L : InvertibleSheaf C.Xbar_alg}
    (hL : L.IsVeryAmple ℂ) (s : Fin (Module.finrank ℂ E - 1) → BertiniSections L)
    (hs : C.IsSmoothTransverseCompleteIntersectionCurve B (L := fun _ => L) s) :
    C.openDivisor (C.completeIntersectionIdeal (L := fun _ => L) s) ∈
      piOneSurjectiveCurves S := by
  have hk : Module.finrank ℂ E - 1 + 1 = Module.finrank ℂ E := by omega
  obtain ⟨hs1, hs2, -⟩ := hs
  have hsm := B.smooth
  have hproj := oci_isProjectiveOver C
  have hcomp : CompactSpace C.Xbar_alg :=
    compactSpace_of_universallyClosed (C.Xbar_alg ↘ Spec (.of ℂ))
  have hLa : ∀ i : Fin (Module.finrank ℂ E - 1), ((fun _ => L) i : InvertibleSheaf C.Xbar_alg).IsAmple :=
    fun _ => hL.isAmple
  have hns := oci_ns_all C hsm B hn hk (fun _ => L) hLa s hs2 hs1
  have hconn := oci_connected_partial C hsm B hk (fun _ => L) hLa s hs2 hns Finset.univ
  rw [Finset.sup_univ_eq_iSup] at hconn
  set I := C.completeIntersectionIdeal (L := fun _ => L) s with hI
  have hZ : ∀ z, z ∈ C.divisorAnalyticPoints I ↔
      ∀ i, z ∈ C.divisorAnalyticPoints (L.zeroLocusIdealSheaf (s i)) := by
    intro z
    simp only [oci_mem_divisorAnalyticPoints]
    exact oci_mem_support_iSup _ _
  have hopen : _root_.IsConnected (C.openDivisor I) :=
    oci_isConnected_preimage C (oci_isConnected_diff_boundary C hsm B hk _ hs2 hZ
      (oci_isConnected_divisorAnalyticPoints C I hconn))
  refine ⟨?_, hopen, oci_exists_open_curve C I hs1 hopen.nonempty, ?_⟩
  · exact (oci_isClosed_divisorAnalyticPoints C I).preimage (oci_isEmbedding_inclusion C).continuous
  · have hsmooth : ∀ i, Smooth ((L.zeroLocusIdealSheaf (s i)).subschemeι ≫
        (C.Xbar_alg ↘ Spec (.of ℂ))) := by
      intro i
      have h1 := oci_smooth_partial C hsm B (fun _ => L) s hs2 hns {i}
      rw [Finset.sup_singleton] at h1
      exact SmoothOfRelativeDimension.smooth
        (Module.finrank ℂ E - ({i} : Finset (Fin (Module.finrank ℂ E - 1))).card) _
    have hlef := C.completeIntersectionCurve_lefschetz B (Module.finrank ℂ E) hn
      (oci_topologicalKrullDim C hsm) L hL s (oci_section_ne_zero C B (fun _ => L) s hs2)
      hsmooth hs2
    have hR : C.completeIntersectionCurveOpen (fun i => L.zeroLocusIdealSheaf (s i)) =
        C.openDivisor I := by
      rw [QPCompactification.completeIntersectionCurveOpen, oci_completeIntersectionCurve_points]
      rfl
    dsimp only at hlef
    rw [hR] at hlef
    exact hlef

/-- Such a complete-intersection curve can be chosen through any point of the open manifold.
Apply `QPCompactification.bertini_family_tangent` with zero tangent vector and the very
ample `O(1)` of the compactification embedding, using its `k`th tensor power for `k ≥ 3`.
The local Jacobian proof of the `SmoothOfRelativeDimension` clause uses
`TauCeti.formallySmooth_of_ker_eq_span_of_sum_mul_mem_sq` and
`AlgebraicGeometry.exists_smooth_of_formallySmooth_stalk` for smoothness near the point,
then `IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem`,
`AlgebraicGeometry.Smooth.iff_forall_exists_isStandardSmooth` and
`TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq`
to identify the relative dimension. These lemmas are proof inputs, not additional
assumptions in the statement. -/
theorem QPCompactification.exists_open_completeIntersection_through
    (C : QPCompactification S) (B : C.SNCBoundary) (hn : 2 ≤ Module.finrank ℂ E)
    (x : M) :
    ∃ (k : ℕ) (t : C.BertiniTuples (C.bertiniTwist 1) k),
      3 ≤ k ∧ t ∈ C.bertiniGoodTuples B (C.bertiniTwist 1) k ∧
      ((C.bertiniTwist 1).tensorPow k).IsVeryAmple ℂ ∧
      (let L := (C.bertiniTwist 1).tensorPow k
       let s : Fin (Module.finrank ℂ E - 1) → BertiniSections L := fun i => (t i).rep
       C.IsSmoothTransverseCompleteIntersectionCurve B (L := fun _ => L) s ∧
       x ∈ C.openDivisor (C.completeIntersectionIdeal (L := fun _ => L) s) ∧
       C.openDivisor (C.completeIntersectionIdeal (L := fun _ => L) s) ∈
         piOneSurjectiveCurves S) := by
  have hL1 := oci_bertiniTwist_isVeryAmple C
  obtain ⟨t, ht, f, ε, hε, hf0, -, hmaps, -⟩ :=
    C.bertini_family_tangent B (C.bertiniTwist 1) hL1 hn 3 le_rfl x 0
  have hLk : ((C.bertiniTwist 1).tensorPow 3).IsVeryAmple ℂ :=
    oci_tensorPow_isVeryAmple C hL1 (by norm_num)
  refine ⟨3, t, le_rfl, ht, hLk, ?_⟩
  intro L s
  have hsm := B.smooth
  have hk : Module.finrank ℂ E - 1 + 1 = Module.finrank ℂ E := by omega
  have hSNC : C.IsSNCWithHypersurfaces B (fun i => L.zeroLocusIdealSheaf (s i)) := ht.2
  have hsmooth : ∀ i, Smooth ((L.zeroLocusIdealSheaf (s i)).subschemeι ≫
      (C.Xbar_alg ↘ Spec (.of ℂ))) := ht.1
  have hns := fun i => oci_ns_of_smooth C hsm B (fun _ => L) s hSNC i (hsmooth i)
  have hsm1 := oci_smooth_partial C hsm B (fun _ => L) s hSNC hns Finset.univ
  rw [Finset.sup_univ_eq_iSup, Finset.card_univ, Fintype.card_fin,
    show Module.finrank ℂ E - (Module.finrank ℂ E - 1) = 1 by omega] at hsm1
  have hgeom := C.completeIntersectionCurve_geometry B (Module.finrank ℂ E) hn
    (oci_topologicalKrullDim C hsm) L hLk s (oci_section_ne_zero C B (fun _ => L) s hSNC)
    hsmooth hSNC
  have hdisj := hgeom.2.2.2
  rw [oci_completeIntersectionCurve_points] at hdisj
  have hCI : C.IsSmoothTransverseCompleteIntersectionCurve B (L := fun _ => L) s :=
    ⟨hsm1, hSNC, hdisj⟩
  refine ⟨hCI, ?_, C.open_completeIntersection_mem_piOneSurjectiveCurves B hn hLk s hCI⟩
  have h0 := hmaps (Metric.mem_ball_self hε)
  rw [hf0] at h0
  have h1 : ∀ i, C.inclusion x ∈ C.divisorAnalyticPoints (L.zeroLocusIdealSheaf (s i)) :=
    fun i => Set.mem_iInter.mp h0 i
  change C.inclusion x ∈ C.divisorAnalyticPoints _
  rw [oci_mem_divisorAnalyticPoints]
  refine (oci_mem_support_iSup _ _).mpr fun i => ?_
  rw [← oci_mem_divisorAnalyticPoints]
  exact h1 i
end
-- awm_module_facts
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let parse : String → Name := fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let modName := parse "AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_prose_a1d7756e32_1e88c5f6"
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
