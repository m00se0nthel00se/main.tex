-- lemma_shell_annulus: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_shell_annulus_85516126) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal

attribute [local instance] IsometryEquiv.instMulAction

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

/-- Uniqueness of the `L¹_loc` limit of squared difference quotients, for a map which is only
a.e. strongly measurable. -/
theorem shellAux_h_diagUnique {Z : Type*} [MetricSpace Z] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → Z}
    (hf : AEStronglyMeasurable f ((volume : Measure ℂ).restrict U)) (d : ℂ) {a b : ℂ → ℝ}
    (ha : ∀ S : Set ℂ, IsCompact S → S ⊆ U → AEMeasurable a ((volume : Measure ℂ).restrict S))
    (hb : ∀ S : Set ℂ, IsCompact S → S ⊆ U → AEMeasurable b ((volume : Measure ℂ).restrict S))
    (hla : ∀ S : Set ℂ, IsCompact S → S ⊆ U → Filter.Tendsto (fun t : ℝ => ∫⁻ p in S,
      ENNReal.ofReal |dist (f (p + t • d)) (f p) ^ 2 / t ^ 2 - a p|) (𝓝[>] 0) (𝓝 0))
    (hlb : ∀ S : Set ℂ, IsCompact S → S ⊆ U → Filter.Tendsto (fun t : ℝ => ∫⁻ p in S,
      ENNReal.ofReal |dist (f (p + t • d)) (f p) ^ 2 / t ^ 2 - b p|) (𝓝[>] 0) (𝓝 0)) :
    a =ᵐ[(volume : Measure ℂ).restrict U] b := by
  have key := diskProto_ae_compacts hU (fun p => a p = b p)
  rw [diskProto_volume] at key
  refine key fun S hS hSU => ?_
  have hzero : ∫⁻ p in S, ENNReal.ofReal |a p - b p| = 0 := by
    have hsum := (hla S hS hSU).add (hlb S hS hSU)
    rw [add_zero] at hsum
    refine le_antisymm (ge_of_tendsto hsum ?_) bot_le
    filter_upwards [diskProto_smallTranslation hU hS hSU d] with t ht
    have hfS := hf.mono_measure (Measure.restrict_mono hSU le_rfl)
    have hft : AEStronglyMeasurable (fun p => f (p + t • d)) ((volume : Measure ℂ).restrict S) :=
      hf.comp_quasiMeasurePreserving
        ((measurePreserving_add_right volume (t • d)).quasiMeasurePreserving.restrict ht)
    have hq : AEMeasurable (fun p => ENNReal.ofReal
        |dist (f (p + t • d)) (f p) ^ 2 / t ^ 2 - a p|) ((volume : Measure ℂ).restrict S) := by
      have h1 := (((hft.dist hfS).aemeasurable.pow_const 2).div_const (t ^ 2)).sub (ha S hS hSU)
      exact (continuous_abs.measurable.comp_aemeasurable h1).ennreal_ofReal
    rw [← lintegral_add_left' hq]
    refine lintegral_mono fun p => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm (dist (f (p + t • d)) (f p) ^ 2 / t ^ 2) (a p)]
    exact abs_sub_le _ _ _
  have hm : AEMeasurable (fun p => ENNReal.ofReal |a p - b p|) ((volume : Measure ℂ).restrict S) :=
    (continuous_abs.measurable.comp_aemeasurable ((ha S hS hSU).sub (hb S hS hSU))).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' hm).1 hzero] with p hp
  have h2 : |a p - b p| ≤ 0 := ENNReal.ofReal_eq_zero.1 hp
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-- Extended distances under a similarity. -/
theorem shellAux_h_edist {Z Z' : Type*} [MetricSpace Z] [MetricSpace Z'] {j : Z → Z'} {c : ℝ}
    (hc : 0 < c) (hj : ∀ a b, dist (j a) (j b) = c * dist a b) (a b : Z) :
    edist (j a) (j b) ^ 2 = ENNReal.ofReal (c ^ 2) * edist a b ^ 2 := by
  rw [edist_dist, edist_dist, hj, ENNReal.ofReal_mul hc.le, mul_pow, ENNReal.ofReal_pow hc.le]

theorem shellAux_h_continuous {Z Z' : Type*} [MetricSpace Z] [MetricSpace Z'] {j : Z → Z'} {c : ℝ}
    (hc : 0 < c) (hj : ∀ a b, dist (j a) (j b) = c * dist a b) : Continuous j :=
  (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun a b => by
    rw [hj, Real.coe_toNNReal c hc.le]).continuous

/-- Locally finite energy is preserved by a similarity of the target. -/
theorem shellAux_h_similar_locallyFinite {Z Z' : Type*} [MetricSpace Z] [CompleteSpace Z]
    [MetricSpace Z'] [CompleteSpace Z'] {U : Set ℂ} {f : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (j : Z ≃ Z') {c : ℝ} (hc : 0 < c)
    (hj : ∀ a b, dist (j a) (j b) = c * dist a b) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (j ∘ f) := by
  rw [diskExhaustion_energy_iff_ballAverage] at hf ⊢
  obtain ⟨hU, hm, hK⟩ := hf
  refine ⟨hU, (shellAux_h_continuous hc hj).comp_aestronglyMeasurable hm, fun K hKc hKU => ?_⟩
  obtain ⟨h1, C, hC, δ, hδ, h2⟩ := hK K hKc hKU
  refine ⟨fun q => ?_, ENNReal.ofReal (c ^ 2) * C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC,
    δ, hδ, fun r hr hrδ => ?_⟩
  · have h3 : ∀ p, edist ((j ∘ f) p) q ^ 2 = ENNReal.ofReal (c ^ 2) * edist (f p) (j.symm q) ^ 2 := by
      intro p
      rw [← shellAux_h_edist hc hj, Equiv.apply_symm_apply, Function.comp_apply]
    simp_rw [h3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h1 _)
  · have h3 : ∀ p, diskExhaustion_ballAverage U (j ∘ f) r p =
        ENNReal.ofReal (c ^ 2) * diskExhaustion_ballAverage U f r p := by
      intro p
      simp only [diskExhaustion_ballAverage, Function.comp_apply, shellAux_h_edist hc hj]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc]
    simp_rw [h3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (h2 r hr hrδ) _

/-- The diagonal of the pullback form is multiplied by the square of the similarity ratio. -/
theorem shellAux_h_similar_form {Z Z' : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z'] {U : Set ℂ} {f : ℂ → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (j : Z → Z') {c : ℝ}
    (hj : ∀ a b, dist (j a) (j b) = c * dist a b)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (j ∘ f)) (d : ℂ) :
    (fun p => (ksPullbackTensor 𝓘(ℝ, ℂ) hg).form p d d) =ᵐ[(volume : Measure ℂ).restrict U]
      fun p => c ^ 2 * (ksPullbackTensor 𝓘(ℝ, ℂ) hf).form p d d := by
  have hg' := diskExhaustion_energy_iff_ballAverage.1 hg
  refine shellAux_h_diagUnique (f := j ∘ f) hg'.1 hg'.2.1 d (fun S hS hSU => ?_)
    (fun S hS hSU => ?_) (fun S hS hSU => ?_) (fun S hS hSU => ?_)
  · have h := diskProto_diagMeasurable hg d hS hSU
    rwa [diskProto_volume] at h
  · have h := diskProto_diagMeasurable hf d hS hSU
    rw [diskProto_volume] at h
    exact h.const_mul _
  · have h := diskProto_directionalLimit hg d hS hSU
    rwa [diskProto_volume] at h
  · have h := diskProto_directionalLimit hf d hS hSU
    rw [diskProto_volume] at h
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (c ^ 2)) h
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    rw [Function.comp_apply, Function.comp_apply, hj, ← abs_of_nonneg (sq_nonneg c), ← abs_mul,
      abs_of_nonneg (sq_nonneg c)]
    congr 1
    ring

/-- The energy is multiplied by the square of the similarity ratio. -/
theorem shellAux_h_similar_ksEnergy {Z Z' : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z'] {U : Set ℂ}
    {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (j : Z → Z') {c : ℝ}
    (hj : ∀ a b, dist (j a) (j b) = c * dist a b)
    (hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (j ∘ f)) {B : Set ℂ} (hB : B ⊆ U) :
    ksEnergy 𝓘(ℝ, ℂ) hg B = ENNReal.ofReal (c ^ 2) * ksEnergy 𝓘(ℝ, ℂ) hf B := by
  unfold ksEnergy
  rw [diskProto_volume, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hB ?_)
  filter_upwards [shellAux_h_similar_form hf j hj hg 1,
    shellAux_h_similar_form hf j hj hg Complex.I] with p h1 h2
  rw [diskProto_density, diskProto_density, h1, h2, ← mul_add, ENNReal.ofReal_mul (sq_nonneg c)]

/-- Translation of the plane as a diffeomorphism. -/
def shellAux_h_translation (a : ℂ) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ⊤ where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- Locally finite energy and energies are preserved by translations of the domain. -/
theorem shellAux_h_translate {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set ℂ} {f : ℂ → Z} (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U f) (a : ℂ) :
    ∃ hg : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (Homeomorph.addRight a ⁻¹' U)
        (f ∘ Homeomorph.addRight a),
      ∀ B ⊆ U, ksEnergy 𝓘(ℝ, ℂ) hg (Homeomorph.addRight a ⁻¹' B) = ksEnergy 𝓘(ℝ, ℂ) hf B := by
  obtain ⟨hg, hform⟩ := ksPullbackTensor_comp_diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) hf
    (shellAux_h_translation a)
  refine ⟨hg, fun B hB => ?_⟩
  have hd : ∀ x : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shellAux_h_translation a) x =
      ContinuousLinearMap.id ℝ ℂ := by
    intro x
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).add_const a).fderiv
  unfold ksEnergy
  rw [diskProto_volume] at hform ⊢
  have hmp : MeasurePreserving (Homeomorph.addRight a) (volume : Measure ℂ) volume :=
    measurePreserving_add_right volume a
  rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight a).measurableEmbedding
    (fun y => ENNReal.ofReal (ksEnergyDensity 𝓘(ℝ, ℂ) hf y)) B]
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Set.preimage_mono hB) ?_)
  filter_upwards [hform] with p hp
  have h1 := hp (1 : ℂ) (1 : ℂ)
  have h2 := hp Complex.I Complex.I
  rw [hd] at h1 h2
  exact congrArg ENNReal.ofReal ((diskProto_density hg p).trans
    ((congrArg₂ (· + ·) h1 h2).trans (diskProto_density hf (p + a)).symm))

/-- Transfer of harmonicity along a bijective correspondence of maps (reparametrization of the
domain by `τ` and of the target by `j`) which multiplies the energies by a constant. -/
theorem shellAux_h_transfer {Z Z' : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z'] {U : Set ℂ} {f : ℂ → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (τ : ℂ ≃ₜ ℂ) (j : Z ≃ Z') (hj : Continuous j) (c : ℝ≥0∞)
    (hfwd : ∀ (w : ℂ → Z) (hw : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U w),
      ∃ hw' : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (τ ⁻¹' U) (j ∘ w ∘ τ),
        ∀ B ⊆ U, ksEnergy 𝓘(ℝ, ℂ) hw' (τ ⁻¹' B) = c * ksEnergy 𝓘(ℝ, ℂ) hw B)
    (hbwd : ∀ w : ℂ → Z', HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (τ ⁻¹' U) w →
      HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) U (j.symm ∘ w ∘ τ.symm)) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) (τ ⁻¹' U) (j ∘ f ∘ τ) := by
  obtain ⟨hcont, hfU, hmin⟩ := hf
  obtain ⟨hg, hgE⟩ := hfwd f hfU
  refine ⟨hj.comp (hcont.comp τ.continuous), hg, fun x hx => ?_⟩
  obtain ⟨B, hBo, hxB, hBc, hBU, hB⟩ := hmin (τ x) hx
  refine ⟨τ ⁻¹' B, hBo.preimage τ.continuous, hxB, ?_, ?_, fun w hw hK => ?_⟩
  · rw [← τ.preimage_closure]
    exact τ.isCompact_preimage.2 hBc
  · rw [← τ.preimage_closure]
    exact Set.preimage_mono hBU
  obtain ⟨K, hKc, hKB, hKw⟩ := hK
  obtain ⟨hw', hwE⟩ := hfwd _ (hbwd w hw)
  have hww : (j ∘ (j.symm ∘ w ∘ τ.symm) ∘ τ) = w := by
    funext p
    simp
  have hE : ksEnergy 𝓘(ℝ, ℂ) hw (τ ⁻¹' B) = c * ksEnergy 𝓘(ℝ, ℂ) (hbwd w hw) B := by
    rw [← hwE B (subset_closure.trans hBU)]
    congr 1
    exact hww.symm
  rw [hgE B (subset_closure.trans hBU), hE]
  refine mul_le_mul_right (hB _ (hbwd w hw) ⟨τ '' K, hKc.image τ.continuous, ?_, ?_⟩) c
  · rintro _ ⟨p, hp, rfl⟩
    exact hKB hp
  · intro p hp
    have hp' : τ.symm p ∈ Kᶜ := fun h => hp ⟨τ.symm p, h, τ.apply_symm_apply p⟩
    simp only [Function.comp_apply, hKw hp', τ.apply_symm_apply, Equiv.symm_apply_apply]

/-- Harmonicity is preserved by a similarity of the target. -/
theorem shellAux_h_similar_harmonic {Z Z' : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] [MetricSpace Z'] [CompleteSpace Z'] [IsCATZeroSpace Z'] {U : Set ℂ}
    {f : ℂ → Z} (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (j : Z ≃ Z') {c : ℝ} (hc : 0 < c)
    (hj : ∀ a b, dist (j a) (j b) = c * dist a b) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) U (j ∘ f) := by
  have hj' : ∀ a b, dist (j.symm a) (j.symm b) = c⁻¹ * dist a b := by
    intro a b
    have h := hj (j.symm a) (j.symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left₀ hc.ne']
  exact shellAux_h_transfer hf (Homeomorph.refl ℂ) j (shellAux_h_continuous hc hj)
    (ENNReal.ofReal (c ^ 2))
    (fun w hw => ⟨shellAux_h_similar_locallyFinite hw j hc hj, fun B hB =>
      shellAux_h_similar_ksEnergy hw j hj _ hB⟩)
    (fun w hw => shellAux_h_similar_locallyFinite hw j.symm (inv_pos.2 hc) hj')

theorem shellAux_harmonic_translate {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set ℂ} {f : ℂ → Z} (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (a : ℂ) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) {p | p + a ∈ U} (fun p => f (p + a)) := by
  refine shellAux_h_transfer hf (Homeomorph.addRight a) (Equiv.refl Z) continuous_id 1
    (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨hg, hE⟩ := shellAux_h_translate hw a
    exact ⟨hg, fun B hB => by rw [one_mul]; exact hE B hB⟩
  · obtain ⟨hg, -⟩ := shellAux_h_translate hw (-a)
    have h1 : Homeomorph.addRight (-a) ⁻¹' (Homeomorph.addRight a ⁻¹' U) = U := by
      ext p
      simp
    rw [h1] at hg
    exact hg

theorem shellAux_harmonic_isometry {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {U : Set ℂ} {f : ℂ → Z} (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f) (i : Z ≃ᵢ Z) :
    IsKSHarmonicOn 𝓘(ℝ, ℂ) U (fun p => i (f p)) :=
  shellAux_h_similar_harmonic hf i.toEquiv one_pos
    (fun a b => by rw [one_mul]; exact i.dist_eq a b)

/-- A copy of a type, used to carry a rescaled metric. -/
structure ShellAuxScaledSpace (Z : Type*) where
  /-- The underlying point. -/
  val : Z

/-- Every complete `CAT(0)` space has a rescaled copy, again complete and `CAT(0)`. -/
theorem shellAux_h_exists_scaled.{u} (Z : Type u) [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {c : ℝ} (hc : 0 < c) :
    ∃ (Z' : Type u) (_ : MetricSpace Z') (_ : CompleteSpace Z') (_ : IsCATZeroSpace Z')
      (j : Z ≃ Z'), ∀ a b, dist (j a) (j b) = c * dist a b := by
  let m : MetricSpace (ShellAuxScaledSpace Z) :=
    { dist := fun a b => c * dist a.val b.val
      dist_self := fun a => by simp
      dist_comm := fun a b => by rw [dist_comm]
      dist_triangle := fun a b d => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc.le
      eq_of_dist_eq_zero := fun {a b} h => by
        cases a
        cases b
        exact congrArg _ (dist_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc.ne')) }
  let j : Z ≃ ShellAuxScaledSpace Z := ⟨fun z => ⟨z⟩, fun z => z.val, fun _ => rfl, fun _ => rfl⟩
  have hj : ∀ a b, dist (j a) (j b) = c * dist a b := fun _ _ => rfl
  have hd : ∀ a b : ShellAuxScaledSpace Z, dist a b = c * dist a.val b.val := fun _ _ => rfl
  have hcs : CompleteSpace (ShellAuxScaledSpace Z) := by
    have hu : IsUniformInducing j := by
      refine (AntilipschitzWith.isUniformInducing (K := c⁻¹.toNNReal) ?_ ?_)
      · refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
        rw [hj, Real.coe_toNNReal _ (inv_pos.2 hc).le, inv_mul_cancel_left₀ hc.ne']
      · exact (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun a b => by
          rw [hj, Real.coe_toNNReal c hc.le]).uniformContinuous
    exact (completeSpace_congr (e := j) ⟨hu, j.injective⟩).1 inferInstance
  have hgeo : IsGeodesicSpace (ShellAuxScaledSpace Z) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x.val y.val
    refine ⟨fun t => ⟨γ t⟩, congrArg _ hγ.source, congrArg _ hγ.target, fun s hs t ht => ?_⟩
    rw [hd, hd, hγ.dist_eq s hs t ht]
    ring
  have hcat : IsCATZeroSpace (ShellAuxScaledSpace Z) := by
    refine ⟨fun {x y m} hx hy z => ?_⟩
    rw [hd, hd, mul_div_assoc] at hx hy
    have h := IsCATZeroSpace.dist_sq_le_of_dist_eq_half (mul_left_cancel₀ hc.ne' hx)
      (mul_left_cancel₀ hc.ne' hy) z.val
    have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg c)
    rw [hd, hd, hd, hd]
    linarith
  exact ⟨ShellAuxScaledSpace Z, m, hcs, hcat, j, hj⟩

/-- The interior Lipschitz estimate with a constant depending only on an upper bound for the
energy (in place of its exact value): the target is rescaled to normalize the energy. -/
theorem shellAux_h_lipschitz_of_energy_le.{u} (x : ℂ) (r : ℝ≥0) (hr : 0 < r) {A : ℝ≥0∞}
    (hA : A ≠ ⊤) :
    ∃ L : ℝ≥0, ∀ {Z : Type u} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {U : Set ℂ}
      {f : ℂ → Z} (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) U f),
      closure (Metric.eball x (r : ℝ≥0∞)) ⊆ U →
      ksEnergy 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy (Metric.eball x (r : ℝ≥0∞)) ≤ A →
      LipschitzOnWith L f (Metric.eball x ((r : ℝ≥0∞) / 2)) := by
  have hcomp : IsCompact (closure (Metric.eball x (r : ℝ≥0∞))) := by
    rw [Metric.eball_coe]
    exact Metric.isBounded_ball.isCompact_closure
  obtain ⟨L₀, hL₀⟩ := ksHarmonic_lipschitzOnWith_halfBall.{0, 0, 0, u} 𝓘(ℝ, ℂ) x r hr hcomp 0
  obtain ⟨L₁, hL₁⟩ := ksHarmonic_lipschitzOnWith_halfBall.{0, 0, 0, u} 𝓘(ℝ, ℂ) x r hr hcomp (A + 1)
  refine ⟨max L₀ L₁, fun {Z} _ _ _ {U f} hf hU hE => ?_⟩
  by_cases h0 : ksEnergy 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy (Metric.eball x (r : ℝ≥0∞)) = 0
  · exact (hL₀ hf hU h0).weaken (le_max_left _ _)
  set E := ksEnergy 𝓘(ℝ, ℂ) hf.hasLocallyFiniteKSEnergy (Metric.eball x (r : ℝ≥0∞)) with hEdef
  have hEt : E ≠ ⊤ := ne_top_of_le_ne_top hA hE
  have hqt : (A + 1) / E ≠ ⊤ := ENNReal.div_ne_top (by simp [hA]) h0
  have hq1 : 1 ≤ ((A + 1) / E).toReal := by
    rw [← ENNReal.toReal_one]
    refine ENNReal.toReal_mono hqt ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hEt), one_mul]
    exact hE.trans le_self_add
  have hc1 : 1 ≤ Real.sqrt ((A + 1) / E).toReal := Real.one_le_sqrt.2 hq1
  have hc : 0 < Real.sqrt ((A + 1) / E).toReal := one_pos.trans_le hc1
  obtain ⟨Z', _, _, _, j, hj⟩ := shellAux_h_exists_scaled Z hc
  have hg := shellAux_h_similar_harmonic hf j hc hj
  have hgE : ksEnergy 𝓘(ℝ, ℂ) hg.hasLocallyFiniteKSEnergy (Metric.eball x (r : ℝ≥0∞)) = A + 1 := by
    rw [shellAux_h_similar_ksEnergy hf.hasLocallyFiniteKSEnergy j hj _ (subset_closure.trans hU),
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqt, ← hEdef,
      ENNReal.div_mul_cancel h0 hEt]
  have hL := hL₁ hg hU hgE
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  have h1 := hL.dist_le_mul p hp q hq
  rw [Function.comp_apply, Function.comp_apply, hj] at h1
  calc dist (f p) (f q) ≤ Real.sqrt ((A + 1) / E).toReal * dist (f p) (f q) :=
        le_mul_of_one_le_left dist_nonneg hc1
    _ ≤ L₁ * dist p q := h1
    _ ≤ (max L₀ L₁ : ℝ≥0) * dist p q :=
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right _ _)) dist_nonneg

theorem shellAux_uniform_lipschitz {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f₀ : ℂ → Z} (hf₀ : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f₀) {w₀ : ℂ} (hw₀ : 0 < w₀.re)
    (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, ∀ f : ℂ → Z, IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f →
      (∀ p : ℂ, 0 < p.re → dist (f p) (f₀ p) ≤ M) → LipschitzOnWith L f (Metric.ball w₀ r) := by
  have hU : diskHalfCylinder 1 = {p : ℂ | 0 < p.re} := by
    unfold diskHalfCylinder
    rw [diskProto_log_one]
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ) = w₀.re / 5 :=
    ⟨(w₀.re / 5).toNNReal, Real.toNNReal_pos.2 (div_pos hw₀ (by norm_num)),
      Real.coe_toNNReal _ (div_pos hw₀ (by norm_num)).le⟩
  have hs0' : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
  have hball : Metric.closedBall w₀ ((s : ℝ) + 3 * s) ⊆ diskHalfCylinder 1 := by
    intro p hp
    rw [hU]
    have h1 := (diskExhaustion_realDist p w₀).trans (Metric.mem_closedBall.1 hp)
    have h2 := (abs_le.1 h1).1
    show 0 < p.re
    linarith
  have hsub : Metric.ball w₀ (s : ℝ) ⊆ diskHalfCylinder 1 := fun p hp =>
    hball (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp))
  have hcl : closure (Metric.eball w₀ (s : ℝ≥0∞)) ⊆ diskHalfCylinder 1 := by
    rw [Metric.eball_coe]
    exact Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have hfin : ksEnergy 𝓘(ℝ, ℂ) hf₀.hasLocallyFiniteKSEnergy (Metric.ball w₀ ((s : ℝ) + 3 * s)) < ⊤ :=
    ksEnergy_lt_top_of_locallyFinite 𝓘(ℝ, ℂ) _ Metric.isOpen_ball
      Metric.isBounded_ball.isCompact_closure (Metric.closure_ball_subset_closedBall.trans hball)
  have hA := ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.ofReal_ne_top (r := 16 * (1 / (s : ℝ)) ^ 2 *
    ((max M 0) ^ 2 * volume.real (Metric.ball w₀ ((s : ℝ) + 3 * s))))⟩
  obtain ⟨L, hL⟩ := shellAux_h_lipschitz_of_energy_le w₀ s hs0 hA
  refine ⟨s / 2, by positivity, L, fun f hf hfM => ?_⟩
  have hE := diskExhaustion_ballComparison hf hf₀.hasLocallyFiniteKSEnergy
    (hU ▸ diskExhaustion_convexHalf) hf₀.continuous w₀ hs0' hball (fun p _ => rfl)
    (le_max_right M 0) (fun p hp => (hfM p (by
      have h := hball (Metric.ball_subset_closedBall hp)
      rwa [hU] at h)).trans (le_max_left _ _))
  rw [← Metric.eball_coe] at hE
  refine (hL hf hcl hE).mono fun p hp => ?_
  have h2 : ((s : ℝ≥0∞) / 2) = ((s / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero]
    rfl
  rw [h2, Metric.eball_coe]
  simpa using hp
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

/-! ### Elementary helpers -/

theorem shellAux_m_mem_halfCylinder {p : ℂ} : p ∈ diskHalfCylinder 1 ↔ 0 < p.re := by
  change diskLogRadius 1 < p.re ↔ _
  rw [diskProto_log_one]

theorem shellAux_m_isOpen_halfCylinder : IsOpen (diskHalfCylinder 1) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The distance of two equivariant maps is periodic in the angle. -/
theorem shellAux_m_periodic {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} {f g : ℂ → Z}
    (hfI : ∀ p : ℂ, 0 ≤ p.re → f (p + ⟨0, 2 * Real.pi⟩) = I (f p))
    (hgI : ∀ p : ℂ, 0 ≤ p.re → g (p + ⟨0, 2 * Real.pi⟩) = I (g p)) {t : ℝ} (ht : 0 ≤ t) :
    Function.Periodic (fun θ : ℝ => dist (f ⟨t, θ⟩) (g ⟨t, θ⟩)) (2 * Real.pi) := by
  intro θ
  have h : (⟨t, θ + 2 * Real.pi⟩ : ℂ) = ⟨t, θ⟩ + ⟨0, 2 * Real.pi⟩ := by
    apply Complex.ext <;> simp
  simp only [h, hfI ⟨t, θ⟩ ht, hgI ⟨t, θ⟩ ht, I.dist_eq]

/-! ### The maximum principle on the half plane -/

theorem shellAux_halfPlane_dist_le {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} {f g : ℂ → Z}
    (hf : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) f)
    (hg : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) g)
    (hfI : ∀ p : ℂ, 0 ≤ p.re → f (p + ⟨0, 2 * Real.pi⟩) = I (f p))
    (hgI : ∀ p : ℂ, 0 ≤ p.re → g (p + ⟨0, 2 * Real.pi⟩) = I (g p))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ p : ℂ, T ≤ p.re → p.im ∈ Set.Ico 0 (2 * Real.pi) →
      dist (f p) (g p) ≤ ε * p.re)
    {M : ℝ} (hb : ∀ θ : ℝ, dist (f ⟨0, θ⟩) (g ⟨0, θ⟩) ≤ M) {p : ℂ} (hp : 0 ≤ p.re) :
    dist (f p) (g p) ≤ M := by
  have hfc : Continuous f := IsKSHarmonicOn.continuous 𝓘(ℝ, ℂ) hf
  have hgc : Continuous g := IsKSHarmonicOn.continuous 𝓘(ℝ, ℂ) hg
  have hM : 0 ≤ M := dist_nonneg.trans (hb 0)
  have hsub : SubharmonicOn (fun x => dist (f x) (g x)) (diskHalfCylinder 1) :=
    (IsKSHarmonicOn.subharmonic_dist_euclidean
      (Ω := ⟨diskHalfCylinder 1, shellAux_m_isOpen_halfCylinder⟩) hf hg).1
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hp1 : 0 < p.re + 1 := by linarith
  obtain ⟨T₀, hT₀⟩ := hgrow (η / (p.re + 1)) (div_pos hη hp1)
  have hε : 0 < η / (p.re + 1) := div_pos hη hp1
  set ε := η / (p.re + 1) with hεdef
  set T := max T₀ (p.re + 1) with hT
  have hTpos : 0 < T := hp1.trans_le (le_max_right _ _)
  have hstrip : IsOpen {q : ℂ | q.re ∈ Set.Ioo 0 T} := isOpen_Ioo.preimage Complex.continuous_re
  have hstripSub : {q : ℂ | q.re ∈ Set.Ioo 0 T} ⊆ diskHalfCylinder 1 := fun q hq =>
    shellAux_m_mem_halfCylinder.2 hq.1
  have key := diskExhaustion_stripComparison (f := fun q => dist (f q) (g q) - M)
    (T := T) (period := 2 * Real.pi) (bound := ε * T) hTpos Real.two_pi_pos
    ((hsub.mono hstripSub).sub_harmonicOnNhd
      (InnerProductSpace.harmonicOnNhd_const M) hstrip)
    ((hfc.dist hgc).sub continuous_const).continuousOn
    (fun t ht θ => by
      have h : dist (f ⟨t, θ + 2 * Real.pi⟩) (g ⟨t, θ + 2 * Real.pi⟩) =
          dist (f ⟨t, θ⟩) (g ⟨t, θ⟩) := shellAux_m_periodic hfI hgI ht.1 θ
      change dist (f ⟨t, θ + 2 * Real.pi⟩) (g ⟨t, θ + 2 * Real.pi⟩) - M =
        dist (f ⟨t, θ⟩) (g ⟨t, θ⟩) - M
      rw [h])
    (fun q hq => by
      have : q = ⟨0, q.im⟩ := Complex.ext hq rfl
      rw [this]
      exact sub_nonpos.2 (hb q.im))
    (fun q hq => by
      obtain ⟨θ, hθ, hqθ⟩ := (shellAux_m_periodic hfI hgI hTpos.le).exists_mem_Ico₀
        Real.two_pi_pos q.im
      have hq' : q = ⟨T, q.im⟩ := Complex.ext hq rfl
      have h1 : dist (f q) (g q) ≤ ε * T := by
        rw [hq']
        refine hqθ.le.trans ?_
        exact hT₀ ⟨T, θ⟩ (le_max_left _ _) hθ
      change dist (f q) (g q) - M ≤ ε * T
      linarith)
    (point := p) ⟨hp, le_trans (by linarith) (le_max_right T₀ (p.re + 1))⟩
  have h2 : ε * T / T * p.re ≤ η := by
    rw [mul_div_assoc, div_self hTpos.ne', mul_one, hεdef, div_mul_eq_mul_div, div_le_iff₀ hp1]
    nlinarith
  linarith

/-! ### Sublogarithmic growth of the distance -/

theorem shellAux_m_threshold {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} {u : DiskSection 1 I}
    {P : Z} (hu : u.IsSublogarithmicAt P) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ p : diskHalfCylinder 1, T ≤ p.1.re → p.1.im ∈ Set.Ico 0 (2 * Real.pi) →
      dist (u.toFun p) P ≤ ε * p.1.re := by
  have h := Asymptotics.IsLittleO.def hu hε
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop] at h
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun p hp him => ?_⟩
  have h1 := hT p.1.re hp p rfl him
  have h2 : 0 < p.1.re := shellAux_m_mem_halfCylinder.1 p.2
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg h2.le] at h1

theorem shellAux_growth {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} {u v : DiskSection 1 I}
    {U V : ℂ → Z} (hU : u.IsClosedLift U) (hV : v.IsClosedLift V)
    (hu : u.HasSublogarithmicGrowth) (hv : v.HasSublogarithmicGrowth) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ p : ℂ, T ≤ p.re → p.im ∈ Set.Ico 0 (2 * Real.pi) →
      dist (U p) (V p) ≤ ε * p.re := by
  obtain ⟨P, hP⟩ := hu
  obtain ⟨Q, hQ⟩ := hv
  have hQ' := (v.isSublogarithmicAt_iff Q P).1 hQ
  obtain ⟨T₁, hT₁⟩ := shellAux_m_threshold hP (half_pos hε)
  obtain ⟨T₂, hT₂⟩ := shellAux_m_threshold hQ' (half_pos hε)
  refine ⟨max (max T₁ T₂) 1, fun p hp him => ?_⟩
  have hp0 : 0 < p.re := one_pos.trans_le ((le_max_right _ _).trans hp)
  have hmem : p ∈ diskHalfCylinder 1 := shellAux_m_mem_halfCylinder.2 hp0
  have h1 := hT₁ ⟨p, hmem⟩ (((le_max_left _ _).trans (le_max_left _ _)).trans hp) him
  have h2 := hT₂ ⟨p, hmem⟩ (((le_max_right _ _).trans (le_max_left _ _)).trans hp) him
  rw [hU.1 ⟨p, hmem⟩, hV.1 ⟨p, hmem⟩]
  refine (dist_triangle_right _ _ P).trans ?_
  simp only at h1 h2
  linarith

/-! ### The Dirichlet family -/

/-- Slices of a locally Lipschitz family are locally Lipschitz. -/
theorem shellAux_m_slice {Z : Type*} [MetricSpace Z] {κ : ℂ × ℂ → Z} {p w : ℂ} {U : Set (ℂ × ℂ)}
    (hU : U ∈ 𝓝 (p, w)) {L : ℝ≥0} (hL : LipschitzOnWith L κ U) :
    ∃ V ∈ 𝓝 w, LipschitzOnWith L (fun w' => κ (p, w')) V := by
  refine ⟨(fun w' => (p, w')) ⁻¹' U, (Continuous.prodMk_right p).continuousAt.preimage_mem_nhds hU,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  refine (hL.dist_le_mul _ hx _ hy).trans_eq ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

/-- Uniform Lipschitz dependence of the boundary values on the parameter, over one period. -/
theorem shellAux_m_boundary_compact {Z : Type*} [MetricSpace Z] {N : Set ℂ} (hN : IsOpen N)
    {δ : ℝ} (hδ : 0 < δ) {κ : ℂ × ℂ → Z}
    (hκL : ∀ q ∈ N ×ˢ {w : ℂ | -δ < w.re}, ∃ U ∈ 𝓝 q, ∃ L : ℝ≥0, LipschitzOnWith L κ U)
    {p₀ : ℂ} (hp₀ : p₀ ∈ N) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball p₀ ε ⊆ N ∧ ∃ L : ℝ≥0, ∀ p ∈ Metric.ball p₀ ε,
      ∀ p' ∈ Metric.ball p₀ ε, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        dist (κ (p, ⟨0, θ⟩)) (κ (p', ⟨0, θ⟩)) ≤ L * dist p p' := by
  have main : ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℝ≥0, ∀ p ∈ Metric.ball p₀ ε,
      ∀ p' ∈ Metric.ball p₀ ε, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        dist (κ (p, ⟨0, θ⟩)) (κ (p', ⟨0, θ⟩)) ≤ L * dist p p' := by
    refine IsCompact.induction_on (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
      (p := fun s => ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℝ≥0, ∀ p ∈ Metric.ball p₀ ε,
        ∀ p' ∈ Metric.ball p₀ ε, ∀ θ ∈ s,
          dist (κ (p, ⟨0, θ⟩)) (κ (p', ⟨0, θ⟩)) ≤ L * dist p p') ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 0, fun _ _ _ _ θ hθ => absurd hθ (Set.notMem_empty θ)⟩
    · rintro s t hst ⟨ε, hε, L, h⟩
      exact ⟨ε, hε, L, fun p hp p' hp' θ hθ => h p hp p' hp' θ (hst hθ)⟩
    · rintro s t ⟨ε₁, hε₁, L₁, h₁⟩ ⟨ε₂, hε₂, L₂, h₂⟩
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max L₁ L₂, fun p hp p' hp' θ hθ => ?_⟩
      rcases hθ with hθ | hθ
      · refine (h₁ p (Metric.ball_subset_ball (min_le_left _ _) hp) p'
          (Metric.ball_subset_ball (min_le_left _ _) hp') θ hθ).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left L₁ L₂) dist_nonneg
      · refine (h₂ p (Metric.ball_subset_ball (min_le_right _ _) hp) p'
          (Metric.ball_subset_ball (min_le_right _ _) hp') θ hθ).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right L₁ L₂) dist_nonneg
    · intro θ _
      obtain ⟨U, hU, L, hL⟩ := hκL (p₀, ⟨0, θ⟩) ⟨hp₀, by simpa using hδ⟩
      obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
      refine ⟨Metric.ball θ ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ hρ), ρ, hρ, L,
        fun p hp p' hp' θ' hθ' => ?_⟩
      have hmem : ∀ q ∈ Metric.ball p₀ ρ, (q, (⟨0, θ'⟩ : ℂ)) ∈ U := by
        intro q hq
        refine hρU ?_
        rw [← ball_prod_same]
        refine ⟨hq, ?_⟩
        have hd : dist (⟨0, θ'⟩ : ℂ) ⟨0, θ⟩ = dist θ' θ := Complex.dist_of_re_eq rfl
        exact Metric.mem_ball.2 (hd.trans_lt hθ')
      refine (hL.dist_le_mul _ (hmem p hp) _ (hmem p' hp')).trans_eq ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  obtain ⟨ε, hε, L, h⟩ := main
  obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 hN p₀ hp₀
  exact ⟨min ε ρ, lt_min hε hρ, (Metric.ball_subset_ball (min_le_right _ _)).trans hρN, L,
    fun p hp p' hp' => h p (Metric.ball_subset_ball (min_le_left _ _) hp) p'
      (Metric.ball_subset_ball (min_le_left _ _) hp')⟩

/-- The slice of the family at `p`, as a section on the punctured disk. -/
def shellAux_m_section {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} {δ : ℝ} (hδ : 0 < δ)
    {K : ℂ → Z} (hK : ∀ w : ℂ, -δ < w.re → K (w + ⟨0, 2 * Real.pi⟩) = I (K w)) :
    DiskSection 1 I where
  toFun w := K w.1
  equivariant w := hK w.1 (by
    have := shellAux_m_mem_halfCylinder.1 w.2
    linarith)

theorem shellAux_m_section_extension {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} {δ : ℝ} (hδ : 0 < δ)
    {K : ℂ → Z} (hK : ∀ w : ℂ, -δ < w.re → K (w + ⟨0, 2 * Real.pi⟩) = I (K w))
    (hL : ∀ w : ℂ, 0 ≤ w.re → ∃ V ∈ 𝓝 w, ∃ L : ℝ≥0, LipschitzOnWith L K V) :
    (shellAux_m_section hδ hK).IsLocallyLipschitzExtension K := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [diskProto_ambient_eq _ hw]
    rfl
  · have hw' : 0 ≤ w.re := by
      have : diskLogRadius 1 ≤ w.re := hw
      rwa [diskProto_log_one] at this
    exact hK w (by linarith)
  · have hw' : 0 ≤ w.re := by
      have : diskLogRadius 1 ≤ w.re := hw
      rwa [diskProto_log_one] at this
    obtain ⟨V, hV, L, hVL⟩ := hL w hw'
    exact ⟨V, hV, L, hVL.mono Set.inter_subset_right⟩

theorem shellAux_dirichlet_family {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (hI : Metric.IsSemisimple I) {N : Set ℂ} (hN : IsOpen N) {δ : ℝ} (hδ : 0 < δ)
    {κ : ℂ × ℂ → Z}
    (hκI : ∀ p ∈ N, ∀ w : ℂ, -δ < w.re → κ (p, w + ⟨0, 2 * Real.pi⟩) = I (κ (p, w)))
    (hκL : ∀ q ∈ N ×ˢ {w : ℂ | -δ < w.re}, ∃ U ∈ 𝓝 q, ∃ L : ℝ≥0, LipschitzOnWith L κ U) :
    ∃ H : ℂ × ℂ → Z,
      (∀ p ∈ N, ∀ (u : DiskSection 1 I) (U : ℂ → Z),
        IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U → u.IsClosedLift U →
        (∀ θ : ℝ, U ⟨0, θ⟩ = κ (p, ⟨0, θ⟩)) → u.HasSublogarithmicGrowth →
        ∀ w : ℂ, 0 < w.re → U w = H (p, w)) ∧
      ∀ p ∈ N, ∀ w : ℂ, 0 < w.re → ∃ U ∈ 𝓝 (p, w), ∃ L : ℝ≥0, LipschitzOnWith L H U := by
  classical
  -- the closed-lift equivariance in the form used by the comparison principle
  have hlift : ∀ {u : DiskSection 1 I} {U : ℂ → Z}, u.IsClosedLift U →
      ∀ p : ℂ, 0 ≤ p.re → U (p + ⟨0, 2 * Real.pi⟩) = I (U p) := fun hU p hp =>
    hU.2 p (by rwa [diskProto_log_one])
  -- the solutions with boundary values the slices
  have hsol : ∀ p ∈ N, ∃ (u : DiskSection 1 I) (U : ℂ → Z),
      IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U ∧ u.IsClosedLift U ∧
      (∀ θ : ℝ, U ⟨0, θ⟩ = κ (p, ⟨0, θ⟩)) ∧ u.HasSublogarithmicGrowth := by
    intro p hp
    have hext := shellAux_m_section_extension hδ (K := fun w => κ (p, w)) (hκI p hp)
      (fun w hw => by
        obtain ⟨U, hU, L, hL⟩ := hκL (p, w) ⟨hp, by
          change -δ < w.re
          linarith⟩
        obtain ⟨V, hV, hVL⟩ := shellAux_m_slice hU hL
        exact ⟨V, hV, L, hVL⟩)
    obtain ⟨u, U, hu, hUc, hUK, hug, -⟩ := diskSection_dirichlet hI _ _ hext
    exact ⟨u, U, hu, hUc, fun θ => hUK (diskProto_log_one.symm), hug⟩
  choose u U hUh hUc hUb hUg using hsol
  obtain ⟨H, hH⟩ : ∃ H : ℂ × ℂ → Z, ∀ (p : ℂ) (hp : p ∈ N) (w : ℂ), H (p, w) = U p hp w :=
    ⟨fun q => if h : q.1 ∈ N then U q.1 h q.2 else κ q, fun p hp w => by simp [hp]⟩
  refine ⟨H, ?_, ?_⟩
  · intro p hp v V hV hVc hVb hVg w hw
    rw [hH p hp]
    -- uniqueness, through the comparison principle with boundary distance `0`
    refine dist_le_zero.1 ?_
    exact shellAux_halfPlane_dist_le hV (hUh p hp) (hlift hVc) (hlift (hUc p hp))
      (shellAux_growth hVc (hUc p hp) hVg (hUg p hp))
      (fun θ => by rw [hVb θ, hUb p hp θ, dist_self]) hw.le
  · intro p₀ hp₀ w₀ hw₀
    obtain ⟨ε, hε, hεN, L₁, hL₁⟩ := shellAux_m_boundary_compact hN hδ hκL hp₀
    -- the boundary estimate for all angles
    have hbd : ∀ p ∈ Metric.ball p₀ ε, ∀ p' ∈ Metric.ball p₀ ε, ∀ θ : ℝ,
        dist (κ (p, ⟨0, θ⟩)) (κ (p', ⟨0, θ⟩)) ≤ L₁ * dist p p' := by
      intro p hp p' hp' θ
      obtain ⟨θ', hθ', hθθ'⟩ := (shellAux_m_periodic
        (f := fun w => κ (p, w)) (g := fun w => κ (p', w))
        (fun w hw => hκI p (hεN hp) w (by linarith))
        (fun w hw => hκI p' (hεN hp') w (by linarith)) le_rfl).exists_mem_Ico₀ Real.two_pi_pos θ
      exact hθθ'.le.trans (hL₁ p hp p' hp' θ' (Set.Ico_subset_Icc_self hθ'))
    -- the solutions depend in a Lipschitz way on the parameter
    have hpar : ∀ (p : ℂ) (hp : p ∈ Metric.ball p₀ ε) (p' : ℂ) (hp' : p' ∈ Metric.ball p₀ ε)
        (w : ℂ), 0 ≤ w.re →
        dist (U p (hεN hp) w) (U p' (hεN hp') w) ≤ L₁ * dist p p' := by
      intro p hp p' hp' w hw
      exact shellAux_halfPlane_dist_le (hUh p (hεN hp)) (hUh p' (hεN hp'))
        (hlift (hUc p (hεN hp))) (hlift (hUc p' (hεN hp')))
        (shellAux_growth (hUc p (hεN hp)) (hUc p' (hεN hp')) (hUg p (hεN hp)) (hUg p' (hεN hp')))
        (fun θ => by
          rw [hUb p (hεN hp) θ, hUb p' (hεN hp') θ]
          exact hbd p hp p' hp' θ) hw
    obtain ⟨r, hr, L₂, hL₂⟩ := shellAux_uniform_lipschitz (hUh p₀ hp₀) hw₀ (L₁ * ε)
    have hspace : ∀ (p : ℂ) (hp : p ∈ Metric.ball p₀ ε),
        LipschitzOnWith L₂ (U p (hεN hp)) (Metric.ball w₀ r) := by
      intro p hp
      refine hL₂ _ (hUh p (hεN hp)) fun w hw => ?_
      refine (hpar p hp p₀ (Metric.mem_ball_self hε) w hw.le).trans ?_
      exact mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hp).le L₁.2
    refine ⟨Metric.ball p₀ ε ×ˢ Metric.ball w₀ (min r w₀.re),
      prod_mem_nhds (Metric.ball_mem_nhds _ hε) (Metric.ball_mem_nhds _ (lt_min hr hw₀)),
      L₂ + L₁, LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro ⟨p, w⟩ ⟨hp, hw⟩ ⟨p', w'⟩ ⟨hp', hw'⟩
    replace hp : p ∈ Metric.ball p₀ ε := hp
    replace hp' : p' ∈ Metric.ball p₀ ε := hp'
    replace hw : w ∈ Metric.ball w₀ (min r w₀.re) := hw
    replace hw' : w' ∈ Metric.ball w₀ (min r w₀.re) := hw'
    rw [hH p (hεN hp), hH p' (hεN hp')]
    have hw're : 0 ≤ w'.re := by
      have h1 : |(w' - w₀).re| ≤ ‖w' - w₀‖ := Complex.abs_re_le_norm _
      have h2 : ‖w' - w₀‖ < w₀.re := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.1 hw').trans_le (min_le_right _ _)
      rw [Complex.sub_re] at h1
      have h3 := (abs_le.1 (h1.trans h2.le)).1
      linarith
    have h1 := (hspace p hp).dist_le_mul w (Metric.ball_subset_ball (min_le_left _ _) hw)
      w' (Metric.ball_subset_ball (min_le_left _ _) hw')
    have h2 := hpar p hp p' hp' w' hw're
    have h3 : dist w w' ≤ dist (p, w) (p', w') := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have h4 : dist p p' ≤ dist (p, w) (p', w') := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    calc dist (U p (hεN hp) w) (U p' (hεN hp') w')
        ≤ dist (U p (hεN hp) w) (U p (hεN hp) w') + dist (U p (hεN hp) w') (U p' (hεN hp') w') :=
          dist_triangle _ _ _
      _ ≤ L₂ * dist (p, w) (p', w') + L₁ * dist (p, w) (p', w') :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 L₂.2))
            (h2.trans (mul_le_mul_of_nonneg_left h4 L₁.2))
      _ = ((L₂ + L₁ : ℝ≥0) : ℝ) * dist (p, w) (p', w') := by
          rw [NNReal.coe_add, add_mul]
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section GeometryTube
variable {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]

theorem shellAux_g_ext_source (T : UnitaryNormalTube D) {a b : D} {z : ℂ} (hb : b ∈ T.base a)
    (hz : ‖z‖ < T.extensionRadius) : (b, z) ∈ (T.extendedChart a).source := by
  rw [T.extended_source_eq]
  exact ⟨hb, by simpa using hz⟩

theorem shellAux_g_prod_source (T : UnitaryNormalTube D) {a b : D} {z : ℂ} (hb : b ∈ T.base a)
    (hz : ‖z‖ < 1) : (b, z) ∈ (T.productChart a).source := by
  rw [T.source_eq]
  exact ⟨hb, by simpa using hz⟩

theorem shellAux_g_ext_eq_prod (T : UnitaryNormalTube D) {a b : D} {z : ℂ} (hb : b ∈ T.base a)
    (hz : ‖z‖ < 1) : T.extendedChart a (b, z) = T.productChart a (b, z) :=
  T.extended_agrees a (shellAux_g_prod_source T hb hz)

theorem shellAux_g_ext_zero (T : UnitaryNormalTube D) {a b : D} (hb : b ∈ T.base a) :
    T.extendedChart a (b, 0) = (b : A) := by
  rw [shellAux_g_ext_eq_prod T hb (by simp), T.zero_section a b hb]

theorem shellAux_g_ext_proj (T : UnitaryNormalTube D) {a b : D} {z : ℂ} (hb : b ∈ T.base a)
    (hz : ‖z‖ < T.extensionRadius) :
    ∃ h : T.extendedChart a (b, z) ∈ T.extendedRegion, T.extendedProjection ⟨_, h⟩ = b := by
  have hs := shellAux_g_ext_source T hb hz
  have ht := (T.extendedChart a).map_source hs
  have ht' := ht
  rw [T.extended_target_eq] at ht'
  obtain ⟨t, ht1, -⟩ := ht'
  have hm : T.extendedChart a (b, z) ∈ T.extendedRegion := ht1 ▸ t.2
  refine ⟨hm, ?_⟩
  have := T.extended_projection_eq a ⟨_, hm⟩ ht
  rw [← this, (T.extendedChart a).left_inv hs]

theorem shellAux_g_prod_proj (T : UnitaryNormalTube D) {a b : D} {z : ℂ} (hb : b ∈ T.base a)
    (hz : ‖z‖ < 1) :
    ∃ h : T.productChart a (b, z) ∈ T.region, T.projection ⟨_, h⟩ = b := by
  have hs := shellAux_g_prod_source T hb hz
  have ht := (T.productChart a).map_source hs
  have ht' := ht
  rw [T.target_eq] at ht'
  obtain ⟨t, ht1, -⟩ := ht'
  have hm : T.productChart a (b, z) ∈ T.region := ht1 ▸ t.2
  refine ⟨hm, ?_⟩
  have := T.projection_eq a ⟨_, hm⟩ ht
  rw [← this, (T.productChart a).left_inv hs]

theorem shellAux_g_ext_on_component (T : UnitaryNormalTube D) {a b b' : D} {z : ℂ}
    (hb : b ∈ T.base a) (hz : ‖z‖ < T.extensionRadius)
    (h : T.extendedChart a (b, z) = (b' : A)) : z = 0 ∧ b = b' := by
  have h0 : ‖(0 : ℂ)‖ < T.extensionRadius := by
    simpa using one_pos.trans T.one_lt_extensionRadius
  obtain ⟨h1, h1'⟩ := shellAux_g_ext_proj T hb hz
  obtain ⟨h2, h2'⟩ := shellAux_g_ext_proj T (T.base_mem b') h0
  have hbb : b = b' := by
    rw [← h1', ← h2']
    congr 1
    exact Subtype.ext (h.trans (shellAux_g_ext_zero T (T.base_mem b')).symm)
  refine ⟨?_, hbb⟩
  have h3 : T.extendedChart a (b, z) = T.extendedChart a (b, 0) := by
    rw [h, shellAux_g_ext_zero T hb, hbb]
  have := (T.extendedChart a).injOn (shellAux_g_ext_source T hb hz)
    (shellAux_g_ext_source T hb h0) h3
  exact (Prod.ext_iff.mp this).2

theorem shellAux_g_radius_open (T : UnitaryNormalTube D) (s : ℝ) : IsOpen (T.radiusRegion s) := by
  refine isOpen_iUnion fun x => ?_
  refine (T.productChart x).isOpen_image_of_subset_source
    ((T.base x).isOpen.prod (Metric.isOpen_ball.inter Metric.isOpen_ball)) ?_
  rw [T.source_eq]
  exact Set.prod_mono le_rfl Set.inter_subset_left

theorem shellAux_g_mem_radiusRegion (T : UnitaryNormalTube D) (b : D) {s : ℝ} (hs : 0 < s) :
    (b : A) ∈ T.radiusRegion s := by
  refine Set.mem_iUnion.mpr ⟨b, (b, 0), ⟨T.base_mem b, ?_, ?_⟩, T.zero_section b b (T.base_mem b)⟩
  · simp
  · simpa using hs

theorem shellAux_g_radiusRegion_subset (T : UnitaryNormalTube D) (s : ℝ) :
    T.radiusRegion s ⊆ (T.region : Set A) := by
  intro y hy
  obtain ⟨x, ⟨b, z⟩, ⟨hb, hz, -⟩, rfl⟩ := Set.mem_iUnion.mp hy
  exact (shellAux_g_prod_proj T hb (by simpa using hz)).1

theorem shellAux_g_change_frame (T : UnitaryNormalTube D) {x x' b : D} (hb : b ∈ T.base x)
    (hb' : b ∈ T.base x') {z : ℂ} (hz : ‖z‖ < T.extensionRadius) :
    ∃ w : ℂ, ‖w‖ = ‖z‖ ∧ T.extendedChart x (b, z) = T.extendedChart x' (b, w) := by
  refine ⟨_, ?_, T.extended_transition x x' b hb hb' z hz⟩
  have h1 := T.normSq_frame x' ⟨b, hb'⟩
    ((T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ z))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 := T.normSq_frame x ⟨b, hb⟩ z
  have h3 := h1.symm.trans h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

theorem shellAux_g_openRegion (T : UnitaryNormalTube D) {s : ℝ} {y : A}
    (hy : y ∈ T.openRegionAtRadius s) :
    ∃ x b : D, b ∈ T.base x ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z‖ < s ∧ y = T.extendedChart x (b, z) := by
  obtain ⟨x, hy, hz⟩ := Set.mem_iUnion.mp hy
  have hs := (T.productChart x).map_target hy
  have hs' := hs
  rw [T.source_eq] at hs'
  obtain ⟨hb, hz1⟩ := hs'
  refine ⟨x, ((T.productChart x).symm y).1, hb, ((T.productChart x).symm y).2, by simpa using hz1,
    hz, ?_⟩
  exact ((T.extended_agrees x hs).trans ((T.productChart x).right_inv hy)).symm

theorem shellAux_g_closure_openRegion [T2Space A] [CompactSpace D] (T : UnitaryNormalTube D)
    {s : ℝ} (hs : s < T.extensionRadius) {y : A} (hy : y ∈ closure (T.openRegionAtRadius s)) :
    ∃ (β : D) (z : ℂ), ‖z‖ ≤ s ∧ y = T.extendedChart β (β, z) := by
  classical
  obtain ⟨u, hu, huy⟩ := mem_closure_iff_ultrafilter.mp hy
  have hne : (T.openRegionAtRadius s).Nonempty := u.nonempty_of_mem hu
  have hD : Nonempty D := by
    obtain ⟨y', hy'⟩ := hne
    obtain ⟨x, -⟩ := shellAux_g_openRegion T hy'
    exact ⟨x⟩
  have hex : ∀ y' : A, ∃ b : D, y' ∈ T.openRegionAtRadius s → ∀ x, b ∈ T.base x →
      ∃ w : ℂ, ‖w‖ < s ∧ y' = T.extendedChart x (b, w) := by
    intro y'
    by_cases hy' : y' ∈ T.openRegionAtRadius s
    · obtain ⟨x, b, hb, z, hz1, hz, rfl⟩ := shellAux_g_openRegion T hy'
      refine ⟨b, fun _ x' hb' => ?_⟩
      obtain ⟨w, hw, hw'⟩ := shellAux_g_change_frame T hb hb' (z := z) (hz.trans hs)
      exact ⟨w, hw ▸ hz, hw'⟩
    · exact ⟨hD.some, fun h => absurd h hy'⟩
  choose p hp using hex
  obtain ⟨β, -, hβ⟩ := isCompact_univ.ultrafilter_le_nhds (u.map p) (by simp)
  have hbase : ∀ᶠ y' in (u : Filter A), p y' ∈ T.base β :=
    hβ ((T.base β).isOpen.mem_nhds (T.base_mem β))
  have hu' : ∀ᶠ y' in (u : Filter A), y' ∈ T.openRegionAtRadius s := hu
  have hex2 : ∀ y' : A, ∃ w : ℂ, y' ∈ T.openRegionAtRadius s → p y' ∈ T.base β →
      ‖w‖ < s ∧ y' = T.extendedChart β (p y', w) := by
    intro y'
    by_cases h : y' ∈ T.openRegionAtRadius s ∧ p y' ∈ T.base β
    · obtain ⟨w, hw⟩ := hp y' h.1 β h.2
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose q hq using hex2
  have hqs : ∀ᶠ y' in (u : Filter A), q y' ∈ Metric.closedBall (0 : ℂ) s := by
    filter_upwards [hbase, hu'] with y' h1 h2
    simpa using (hq y' h2 h1).1.le
  obtain ⟨z, hz, hz'⟩ := (isCompact_closedBall (0 : ℂ) s).ultrafilter_le_nhds (u.map q)
    (Filter.le_principal_iff.mpr hqs)
  have hz1 : ‖z‖ ≤ s := by simpa using hz
  refine ⟨β, z, hz1, ?_⟩
  have hlim : Filter.Tendsto (fun y' => (p y', q y')) (u : Filter A) (𝓝 (β, z)) :=
    Filter.Tendsto.prodMk_nhds hβ hz'
  have hcont := ((T.extendedChart β).continuousAt
    (shellAux_g_ext_source T (T.base_mem β) (hz1.trans_lt hs))).tendsto.comp hlim
  have hlim2 : Filter.Tendsto (fun y' : A => y') (u : Filter A)
      (𝓝 (T.extendedChart β (β, z))) := by
    refine hcont.congr' ?_
    filter_upwards [hbase, hu'] with y' h1 h2
    exact (hq y' h2 h1).2.symm
  exact tendsto_nhds_unique (f := fun y' : A => y') (l := (u : Filter A)) huy hlim2

end GeometryTube

section Geometry
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary}

/-- Two distinct components through a crossing use the two different axes. -/
theorem shellAux_g_axis_not [ChartedSpace (ℂ × ℂ) C.analyticSpace] {p : B.crossings}
    (c : QPCompactification.CrossingBidisk B p) {i j : Fin B.numComponents} (hij : i ≠ j)
    (hi : p.1 ∈ B.component i) (hj : p.1 ∈ B.component j) :
    c.axis ⟨i, hi⟩ = !(c.axis ⟨j, hj⟩) := by
  have h : c.axis ⟨i, hi⟩ ≠ c.axis ⟨j, hj⟩ := fun h =>
    hij (congrArg Subtype.val (c.axis.injective h))
  revert h
  cases c.axis ⟨i, hi⟩ <;> cases c.axis ⟨j, hj⟩ <;> simp

/-- A point of the open tube of `j` lying in the tube of another component `i` lies in a crossing
chart, which also contains its projection. -/
theorem shellAux_g_crossing_point (T : C.NormalTubes B) {i j : Fin B.numComponents} (hij : i ≠ j) :
    letI := T.ambientCharts; letI := T.componentCharts
    ∀ (a β : B.component j) (z : ℂ), β ∈ (T.tube j).base a → ‖z‖ < 1 →
      (T.tube j).extendedChart a (β, z) ∈ (T.tube i).region →
      ∃ (b : B.crossings) (_ : b.1 ∈ B.component i) (hj : b.1 ∈ B.component j),
        (T.tube j).extendedChart a (β, z) ∈ (T.crossingChart b).chart.source ∧
        (β : C.analyticSpace) ∈ (T.crossingChart b).chart.source ∧
        (T.crossingChart b).chart β =
          if (T.crossingChart b).axis ⟨j, hj⟩ then
            (((T.crossingChart b).chart ((T.tube j).extendedChart a (β, z))).1, 0)
          else (0, ((T.crossingChart b).chart ((T.tube j).extendedChart a (β, z))).2) := by
  let := T.ambientCharts
  let := T.componentCharts
  intro a β z hβ hz hreg
  obtain ⟨hy, hproj⟩ := shellAux_g_prod_proj (T.tube j) hβ hz
  rw [shellAux_g_ext_eq_prod (T.tube j) hβ hz] at hreg ⊢
  generalize (T.tube j).productChart a (β, z) = y at hy hproj hreg ⊢
  obtain ⟨⟨b, hbi, hbj⟩, hsrc⟩ := Set.mem_iUnion.mp (T.tube_overlap i j hij ⟨hreg, hy⟩)
  have hsrc' : y ∈ (T.crossingChart b).chart.source := hsrc
  have hcp := (T.crossing_product b ⟨j, hbj⟩ ⟨y, hsrc'⟩ hy).2
  have hmem := T.crossing_product_mem b ⟨j, hbj⟩ ⟨y, hsrc'⟩ hy
  have hpe := (T.tube j).projection_eq (T.crossingProductBase b ⟨j, hbj⟩) ⟨y, hy⟩ hmem
  have hβ' : (β : C.analyticSpace) = (T.crossingChart b).chart.symm
      (if (T.crossingChart b).axis ⟨j, hbj⟩ then (((T.crossingChart b).chart y).1, 0)
        else (0, ((T.crossingChart b).chart y).2)) := by
    rw [← hproj, ← hpe]
    exact hcp
  have htgt : (if (T.crossingChart b).axis ⟨j, hbj⟩ then (((T.crossingChart b).chart y).1, 0)
        else (0, ((T.crossingChart b).chart y).2)) ∈ (T.crossingChart b).chart.target := by
    have := (T.crossingChart b).chart.map_source hsrc'
    rw [(T.crossingChart b).target_eq] at this ⊢
    split_ifs
    · exact ⟨this.1, by simpa using (T.crossingChart b).secondRadius_pos⟩
    · exact ⟨by simpa using (T.crossingChart b).firstRadius_pos, this.2⟩
  refine ⟨b, hbi, hbj, hsrc', ?_, ?_⟩
  · rw [hβ']
    exact (T.crossingChart b).chart.map_target htgt
  · conv_lhs => rw [hβ']
    exact (T.crossingChart b).chart.right_inv htgt

/-- The normal disc over a crossing, in the crossing chart. -/
theorem shellAux_g_crossing_fibre (T : C.NormalTubes B) (b : B.crossings) {j : Fin B.numComponents}
    (hj : b.1 ∈ B.component j) (ζ : ℂ) (hζ : ‖ζ‖ < 1) :
    letI := T.ambientCharts; letI := T.componentCharts
    ‖ζ‖ < (T.crossingChart b).firstRadius → ‖ζ‖ < (T.crossingChart b).secondRadius →
      (⟨b.1, hj⟩ : B.component j) ∈ (T.tube j).base (T.crossingProductBase b ⟨j, hj⟩) ∧
        (T.tube j).extendedChart (T.crossingProductBase b ⟨j, hj⟩) (⟨b.1, hj⟩, ζ) ∈
          (T.crossingChart b).chart.source ∧
        (T.crossingChart b).chart
          ((T.tube j).extendedChart (T.crossingProductBase b ⟨j, hj⟩) (⟨b.1, hj⟩, ζ)) =
          if (T.crossingChart b).axis ⟨j, hj⟩ then (0, ζ) else (ζ, 0) := by
  let := T.ambientCharts
  let := T.componentCharts
  intro h1 h2
  have htgt : (if (T.crossingChart b).axis ⟨j, hj⟩ then ((0, ζ) : ℂ × ℂ) else (ζ, 0)) ∈
      (T.crossingChart b).chart.target := by
    rw [(T.crossingChart b).target_eq]
    split_ifs
    · exact ⟨by simpa using (T.crossingChart b).firstRadius_pos, by simpa using h2⟩
    · exact ⟨by simpa using h1, by simpa using (T.crossingChart b).secondRadius_pos⟩
  obtain ⟨q, hq, hcq⟩ : ∃ q ∈ (T.crossingChart b).chart.source, (T.crossingChart b).chart q =
      if (T.crossingChart b).axis ⟨j, hj⟩ then ((0, ζ) : ℂ × ℂ) else (ζ, 0) :=
    ⟨_, (T.crossingChart b).chart.map_target htgt, (T.crossingChart b).chart.right_inv htgt⟩
  have hreg : q ∈ (T.tube j).region := by
    refine shellAux_g_radiusRegion_subset (T.tube j) 1 ?_
    refine (T.crossing_radius b ⟨j, hj⟩ 1 one_pos le_rfl q hq).mpr ?_
    rw [hcq]
    split_ifs <;> simpa using hζ
  have hmem := T.crossing_product_mem b ⟨j, hj⟩ ⟨q, hq⟩ hreg
  obtain ⟨hn, hp⟩ := T.crossing_product b ⟨j, hj⟩ ⟨q, hq⟩ hreg
  dsimp only at hn hp hmem
  rw [hcq] at hn hp
  have hn' : (((T.tube j).productChart (T.crossingProductBase b ⟨j, hj⟩)).symm q).2 = ζ := by
    refine hn.trans ?_
    split_ifs <;> rfl
  have hp' : (((T.tube j).productChart (T.crossingProductBase b ⟨j, hj⟩)).symm q).1 =
      (⟨b.1, hj⟩ : B.component j) := by
    refine Subtype.ext (hp.trans ?_)
    have hc : (T.crossingChart b).chart.symm (0, 0) = b.1 := by
      have := (T.crossingChart b).chart.left_inv (T.crossingChart b).center_mem
      rwa [(T.crossingChart b).center_eq] at this
    refine Eq.trans ?_ hc
    split_ifs <;> rfl
  have hpq : ((T.tube j).productChart (T.crossingProductBase b ⟨j, hj⟩)).symm q =
      (⟨b.1, hj⟩, ζ) := Prod.ext hp' hn'
  have hsrc := ((T.tube j).productChart (T.crossingProductBase b ⟨j, hj⟩)).map_target hmem
  rw [hpq, (T.tube j).source_eq] at hsrc
  have hinv := ((T.tube j).productChart (T.crossingProductBase b ⟨j, hj⟩)).right_inv hmem
  rw [hpq, ← shellAux_g_ext_eq_prod (T.tube j) hsrc.1 hζ] at hinv
  refine ⟨hsrc.1, ?_, ?_⟩
  · rw [hinv]
    exact hq
  · rw [hinv]
    exact hcq

theorem shellAux_fibre_mem_range (T : C.NormalTubes B) {j : Fin B.numComponents}
    (β : B.component j) (hβ : ∀ i, i ≠ j → (β : C.analyticSpace) ∉ B.component i) (z : ℂ)
    (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) :
    letI := T.ambientCharts; letI := T.componentCharts j
    ∀ a : B.component j, β ∈ (T.tube j).base a →
      (T.tube j).extendedChart a (β, z) ∈ Set.range C.inclusion := by
  let := T.ambientCharts
  let := T.componentCharts
  intro a ha
  by_contra hcon
  have hbd : (T.tube j).extendedChart a (β, z) ∈ ⋃ i, B.component i := by
    rw [← B.boundary_eq]
    exact hcon
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbd
  have hzR : ‖z‖ < (T.tube j).extensionRadius := hz1.trans_lt (T.tube j).one_lt_extensionRadius
  by_cases hij : i = j
  · subst hij
    exact hz (shellAux_g_ext_on_component (T.tube i) ha hzR (b' := ⟨_, hi⟩) rfl).1
  · have hpath : Filter.Tendsto (fun t : ℝ => (T.tube j).extendedChart a (β, (t : ℂ) * z))
        (𝓝[<] 1) (𝓝 ((T.tube j).extendedChart a (β, z))) := by
      have hc := ((T.tube j).extendedChart a).continuousAt
        (shellAux_g_ext_source (T.tube j) ha hzR)
      have h1 : Filter.Tendsto (fun t : ℝ => (β, (t : ℂ) * z)) (𝓝[<] 1) (𝓝 (β, z)) := by
        have h2 : Continuous (fun t : ℝ => (β, (t : ℂ) * z)) := by fun_prop
        have h3 := h2.tendsto 1
        simp only [Complex.ofReal_one, one_mul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp h1
    have hpick : ∀ σ : ℝ, 0 < σ → ∃ t : ℝ, ‖(t : ℂ) * z‖ < 1 ∧
        (T.tube j).extendedChart a (β, (t : ℂ) * z) ∈ (T.tube i).radiusRegion σ := by
      intro σ hσ
      have h1 : ∀ᶠ t : ℝ in 𝓝[<] 1,
          (T.tube j).extendedChart a (β, (t : ℂ) * z) ∈ (T.tube i).radiusRegion σ :=
        hpath ((shellAux_g_radius_open (T.tube i) σ).mem_nhds
          (shellAux_g_mem_radiusRegion (T.tube i) ⟨_, hi⟩ hσ))
      have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
      obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
      refine ⟨t, ?_, ht1⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht2.1]
      have h3 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      nlinarith [ht2.2]
    obtain ⟨t₀, ht₀, hr₀⟩ := hpick 1 one_pos
    obtain ⟨b, hbi, hbj, hs₀, hβs, -⟩ := shellAux_g_crossing_point T hij a β _ ha ht₀
      (shellAux_g_radiusRegion_subset _ _ hr₀)
    have hax := shellAux_g_axis_not (T.crossingChart b) hij hbi hbj
    obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = if (T.crossingChart b).axis ⟨j, hbj⟩ then
      ((T.crossingChart b).chart β).1 else ((T.crossingChart b).chart β).2 := ⟨_, rfl⟩
    have hw : w ≠ 0 := by
      intro hw0
      apply hβ i hij
      rw [(T.crossingChart b).component_eq ⟨i, hbi⟩ ⟨β, hβs⟩, hax, ← hw0, hwdef]
      cases (T.crossingChart b).axis ⟨j, hbj⟩ <;> simp
    have hσ : 0 < min ‖w‖ 1 := lt_min (norm_pos_iff.mpr hw) one_pos
    obtain ⟨t₁, ht₁, hr₁⟩ := hpick _ hσ
    obtain ⟨b', hbi', hbj', hs₁, hβs', hcoord⟩ := shellAux_g_crossing_point T hij a β _ ha ht₁
      (shellAux_g_radiusRegion_subset _ _ hr₁)
    have hbb : b' = b := by
      by_contra hne
      exact Set.disjoint_left.mp (T.crossing_disjoint b' b hne) hβs' hβs
    subst hbb
    have hlt := (T.crossing_radius b' ⟨i, hbi'⟩ _ hσ (min_le_right _ _) _ hs₁).mp hr₁
    rw [hcoord] at hwdef
    rw [hax] at hlt
    refine absurd (hlt.trans_le (min_le_left _ _)) ?_
    rw [hwdef]
    cases (T.crossingChart b').axis ⟨j, hbj⟩ <;> simp

theorem shellAux_closure_tube (T : C.NormalTubes B) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hsmall : letI := T.ambientCharts
      ∀ b : B.crossings, s < (T.crossingChart b).firstRadius ∧ s < (T.crossingChart b).secondRadius)
    {y : M} (hy : y ∈ closure (T.openTubeUnion s)) :
    letI := T.ambientCharts; letI := T.componentCharts
    ∃ (j : Fin B.numComponents) (β : B.component j) (z : ℂ), z ≠ 0 ∧ ‖z‖ ≤ s ∧
      C.inclusion y = (T.tube j).extendedChart β (β, z) ∧
      ∀ i, i ≠ j → (β : C.analyticSpace) ∉ B.component i := by
  let := T.ambientCharts
  let := T.componentCharts
  have hcont : Continuous C.inclusion := (poincareInclusionHolomorphic T).continuous
  have h1 : C.inclusion y ∈ closure (⋃ j, (T.tube j).openRegionAtRadius s) :=
    hcont.closure_preimage_subset _ hy
  rw [closure_iUnion_of_finite] at h1
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h1
  have : CompactSpace (B.component j) :=
    isCompact_iff_compactSpace.mp (B.component_closed j).isCompact
  obtain ⟨β, z, hz, hyz⟩ := shellAux_g_closure_openRegion (T.tube j)
    (hs1.trans (T.tube j).one_lt_extensionRadius) hj
  refine ⟨j, β, z, ?_, hz, hyz, ?_⟩
  · rintro rfl
    rw [shellAux_g_ext_zero _ ((T.tube j).base_mem β)] at hyz
    exact poincareInclusionOff y j (hyz ▸ β.2)
  · intro i hij hi
    obtain ⟨b, hb⟩ : ∃ b : B.crossings, b.1 = (β : C.analyticSpace) :=
      ⟨⟨β, i, j, hij, hi, β.2⟩, rfl⟩
    have hbj : b.1 ∈ B.component j := hb ▸ β.2
    have hbi : b.1 ∈ B.component i := hb ▸ hi
    have hβb : β = ⟨b.1, hbj⟩ := Subtype.ext hb.symm
    -- frames containing the crossing
    have hpos : ‖(0 : ℂ)‖ < s := by simpa using hs
    have hx := (shellAux_g_crossing_fibre T b hbj 0 (hpos.trans hs1)
      (hpos.trans (hsmall b).1) (hpos.trans (hsmall b).2)).1
    obtain ⟨w, hw, hw'⟩ := shellAux_g_change_frame (T.tube j) ((T.tube j).base_mem β)
      (hβb ▸ hx) (z := z) (hz.trans_lt (hs1.trans (T.tube j).one_lt_extensionRadius))
    have hws : ‖w‖ ≤ s := hw ▸ hz
    obtain ⟨-, hsrc, hc⟩ := shellAux_g_crossing_fibre T b hbj w (hws.trans_lt hs1)
      (hws.trans_lt (hsmall b).1) (hws.trans_lt (hsmall b).2)
    rw [← hβb, ← hw', ← hyz] at hsrc hc
    refine poincareInclusionOff y i
      (((T.crossingChart b).component_eq ⟨i, hbi⟩ ⟨_, hsrc⟩).mpr ?_)
    dsimp only
    rw [hc, shellAux_g_axis_not (T.crossingChart b) hij hbi hbj]
    cases (T.crossingChart b).axis ⟨j, hbj⟩ <;> simp

/-- There are only finitely many crossings. -/
theorem shellAux_g_finite_crossings (T : C.NormalTubes B) : Finite B.crossings := by
  let := T.ambientCharts
  have hcl : IsClosed B.crossings := by
    have : B.crossings = ⋃ i, ⋃ j, {x | i ≠ j ∧ x ∈ B.component i ∧ x ∈ B.component j} := by
      ext x
      simp [QPCompactification.SNCBoundary.crossings]
    rw [this]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using (B.component_closed i).inter (B.component_closed j)
  obtain ⟨t, ht⟩ := hcl.isCompact.elim_finite_subcover
    (fun b : B.crossings => (T.crossingChart b).chart.source)
    (fun b => (T.crossingChart b).chart.open_source)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (T.crossingChart ⟨x, hx⟩).center_mem⟩)
  have hall : ∀ p : B.crossings, p ∈ t := by
    intro p
    obtain ⟨b, hbt, hpb⟩ := Set.mem_iUnion₂.mp (ht p.2)
    have hpb' : p = b := by
      by_contra hne
      exact Set.disjoint_left.mp (T.crossing_disjoint p b hne) (T.crossingChart p).center_mem hpb
    exact hpb' ▸ hbt
  exact Finite.intro (n := t.card) ((Equiv.subtypeUnivEquiv hall).symm.trans t.equivFin)

theorem shellAux_crossing_avoid (T : C.NormalTubes B) {j : Fin B.numComponents} {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hsmall : letI := T.ambientCharts
      ∀ b : B.crossings, s < (T.crossingChart b).firstRadius ∧ s < (T.crossingChart b).secondRadius)
    {y₀ : C.analyticSpace}
    (hy₀ : letI := T.ambientCharts; ∀ b : B.crossings, y₀ ∉ (T.crossingChart b).chart.source) :
    letI := T.ambientCharts; letI := T.componentCharts j
    ∀ᶠ y in 𝓝 y₀, ∀ (b : B.crossings) (hb : b.1 ∈ B.component j),
      y ∈ (T.crossingChart b).chart.source → y ∈ (T.tube j).openRegionAtRadius s →
      3 / 4 < if (T.crossingChart b).axis ⟨j, hb⟩ then
          ‖((T.crossingChart b).chart y).1‖ / (T.crossingChart b).firstRadius
        else ‖((T.crossingChart b).chart y).2‖ / (T.crossingChart b).secondRadius := by
  let := T.ambientCharts
  let := T.componentCharts
  have := shellAux_g_finite_crossings T
  refine Filter.eventually_all.mpr fun b => ?_
  by_cases hb : b.1 ∈ B.component j
  swap
  · exact Filter.Eventually.of_forall fun y hb' => absurd hb' hb
  have hr1 := (T.crossingChart b).firstRadius_pos
  have hr2 := (T.crossingChart b).secondRadius_pos
  -- the compact piece of the crossing chart to be avoided
  obtain ⟨P, hPc, hPt, hP⟩ : ∃ P : Set (ℂ × ℂ), IsCompact P ∧ P ⊆ (T.crossingChart b).chart.target ∧
      ∀ p : ℂ × ℂ, ‖if (T.crossingChart b).axis ⟨j, hb⟩ then p.2 else p.1‖ < s →
        ¬ (3 / 4 < if (T.crossingChart b).axis ⟨j, hb⟩ then ‖p.1‖ / (T.crossingChart b).firstRadius
          else ‖p.2‖ / (T.crossingChart b).secondRadius) → p ∈ P := by
    rw [(T.crossingChart b).target_eq]
    cases (T.crossingChart b).axis ⟨j, hb⟩
    · refine ⟨Metric.closedBall 0 s ×ˢ Metric.closedBall 0 (3 / 4 * (T.crossingChart b).secondRadius),
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),
        Set.prod_mono (Metric.closedBall_subset_ball (hsmall b).1)
          (Metric.closedBall_subset_ball (by linarith)), fun p hp hp' => ?_⟩
      simp only [Bool.false_eq_true, ite_false, not_lt] at hp hp'
      rw [div_le_iff₀ hr2] at hp'
      exact ⟨by simpa using hp.le, by simpa using hp'⟩
    · refine ⟨Metric.closedBall 0 (3 / 4 * (T.crossingChart b).firstRadius) ×ˢ Metric.closedBall 0 s,
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),
        Set.prod_mono (Metric.closedBall_subset_ball (by linarith))
          (Metric.closedBall_subset_ball (hsmall b).2), fun p hp hp' => ?_⟩
      simp only [ite_true, not_lt] at hp hp'
      rw [div_le_iff₀ hr1] at hp'
      exact ⟨by simpa using hp', by simpa using hp.le⟩
  have hK : IsCompact ((T.crossingChart b).chart.symm '' P) :=
    hPc.image_of_continuousOn ((T.crossingChart b).chart.continuousOn_symm.mono hPt)
  have hy₀K : y₀ ∉ (T.crossingChart b).chart.symm '' P := by
    rintro ⟨p, hp, rfl⟩
    exact hy₀ b ((T.crossingChart b).chart.map_target (hPt hp))
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy₀K] with y hy hb' hys hyr
  by_contra hcon
  refine hy ⟨(T.crossingChart b).chart y, hP _ ?_ hcon, (T.crossingChart b).chart.left_inv hys⟩
  have hdisk := (T.crossingChart_radialDisks b s hs hs1).1 ⟨j, hb⟩
  exact ((Set.ext_iff.mp hdisk y).mp ⟨hyr, hys⟩).2
end Geometry
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section PatchDef
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X : Type*} [TopologicalSpace X]

/-- A lift of a neighbourhood of a closed normal disc, in logarithmic coordinates, through `x₀`. -/
structure ShellLiftPatch (T : C.NormalTubes B) (π : X → M) (G : Type*) [Group G] [MulAction G X]
    (j : Fin B.numComponents) (x₀ : X) where
  frame : B.component j
  N : Set ℂ
  isOpen_N : IsOpen N
  b : ℂ → B.component j
  b_mem : letI := T.ambientCharts; letI := T.componentCharts j
    ∀ p ∈ N, b p ∈ (T.tube j).base frame
  δ : ℝ
  δ_pos : 0 < δ
  lift : ℂ × ℂ → X
  lift_cont : ContinuousOn lift (N ×ˢ {w : ℂ | -δ < w.re})
  lift_proj : letI := T.ambientCharts; letI := T.componentCharts j
    ∀ p ∈ N, ∀ w : ℂ, -δ < w.re → C.inclusion (π (lift (p, w))) =
      (T.tube j).extendedChart frame (b p, ksLogPolarPoint w.re w.im)
  m : G
  lift_shift : ∀ p ∈ N, ∀ w : ℂ, -δ < w.re → lift (p, w + ⟨0, 2 * Real.pi⟩) = m • lift (p, w)
  lift_lip : ∀ q ∈ N ×ˢ {w : ℂ | -δ < w.re}, ∃ U ∈ 𝓝 q, ∃ L : ℝ≥0, ∀ q₁ ∈ U, ∀ q₂ ∈ U,
    dist (chartAt E (π (lift q)) (π (lift q₁))) (chartAt E (π (lift q)) (π (lift q₂))) ≤
      L * dist q₁ q₂
  coord : X → ℂ × ℂ
  coord_spec : ∃ U ∈ 𝓝 x₀, ∃ L : ℝ≥0,
    (∀ x ∈ U, (coord x).1 ∈ N ∧ 0 < (coord x).2.re ∧ lift (coord x) = x) ∧
    ∀ x ∈ U, ∀ x' ∈ U, dist (coord x) (coord x') ≤
      L * dist (chartAt E (π x₀) (π x)) (chartAt E (π x₀) (π x'))

end PatchDef
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section GeometryPatchAux

/-- Lifting a continuous map through a covering over an open convex set. -/
theorem shellAux_p_lift {V M X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace X] {π : X → M} (hπ : IsCoveringMap π) {W : Set V}
    (hWo : IsOpen W) (hWc : Convex ℝ W) {Γ : V → M} (hΓ : ContinuousOn Γ W) {q₀ : V}
    (hq₀ : q₀ ∈ W) {x₀ : X} (hx₀ : π x₀ = Γ q₀) :
    ∃ lift : V → X, ContinuousOn lift W ∧ lift q₀ = x₀ ∧ ∀ q ∈ W, π (lift q) = Γ q := by
  have : ContractibleSpace W := hWc.contractibleSpace ⟨q₀, hq₀⟩
  have : SimplyConnectedSpace W := inferInstance
  have : LocallyPathConnectedSpace W := hWo.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts
    (⟨W.domRestrict Γ, hΓ.domRestrict⟩ : C(W, M)) ⟨q₀, hq₀⟩ x₀ hx₀
  classical
  have hval : ∀ q (h : q ∈ W), (fun q => if h : q ∈ W then F ⟨q, h⟩ else x₀) q = F ⟨q, h⟩ :=
    fun q h => dite_eq_left h
  refine ⟨fun q => if h : q ∈ W then F ⟨q, h⟩ else x₀, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext q
    exact hval q.1 q.2
  · exact (hval q₀ hq₀).trans hF0
  · intro q hq
    rw [hval q hq]
    exact congrFun hF ⟨q, hq⟩

/-- A lift of a map which is periodic along `v` is translated by a deck transformation. -/
theorem shellAux_p_deck {V M X G : Type*} [TopologicalSpace V] [AddCommGroup V]
    [ContinuousAdd V] [TopologicalSpace M] [TopologicalSpace X] [Group G] [MulAction G X]
    {π : X → M} (hπ : IsQuotientCoveringMap π G) {W : Set V} (hWc : IsPreconnected W)
    {lift : V → X} (hl : ContinuousOn lift W) {v : V} (hv : ∀ q ∈ W, q + v ∈ W)
    (hper : ∀ q ∈ W, π (lift (q + v)) = π (lift q)) {q₀ : V} (hq₀ : q₀ ∈ W) :
    ∃ m : G, ∀ q ∈ W, lift (q + v) = m • lift q := by
  obtain ⟨m, hm⟩ := hπ.apply_eq_iff_mem_orbit.mp (hper q₀ hq₀)
  have hsmul : ∀ x : X, π (m • x) = π x := fun x =>
    hπ.apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩
  have hcov : IsCoveringMap π := hπ.isCoveringMap π G
  refine ⟨m, hcov.eqOn_of_comp_eqOn (g₁ := fun q => lift (q + v))
    (g₂ := fun q => m • lift q) hWc ?_ ?_ ?_ hq₀ hm.symm⟩
  · exact hl.comp (continuous_id.add continuous_const).continuousOn hv
  · exact (hπ.continuous_const_smul m).comp_continuousOn hl
  · intro q hq
    exact (hper q hq).trans (hsmul _).symm

/-- A `C¹` map into a manifold is Lipschitz in the chart at the image point. -/
theorem shellAux_p_lip_target {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {Γ : V → M} {q : V} (hΓ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) 1 Γ q) :
    ∃ U ∈ 𝓝 q, ∃ L : ℝ≥0, ∀ q₁ ∈ U, ∀ q₂ ∈ U,
      dist (chartAt E (Γ q) (Γ q₁)) (chartAt E (Γ q) (Γ q₂)) ≤ L * dist q₁ q₂ := by
  have h := (contMDiffAt_iff_target.mp hΓ).2
  rw [contMDiffAt_iff_contDiffAt] at h
  obtain ⟨K, t, ht, hK⟩ := h.exists_lipschitzOnWith
  refine ⟨t, ht, K, fun q₁ h₁ q₂ h₂ => ?_⟩
  have := hK.dist_le_mul q₁ h₁ q₂ h₂
  simpa using this

/-- A `C¹` map from a manifold is Lipschitz with respect to the chart at the point. -/
theorem shellAux_p_lip_source {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {f : M → V} {y : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f y) :
    ∃ U ∈ 𝓝 y, ∃ L : ℝ≥0, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      dist (f y₁) (f y₂) ≤ L * dist (chartAt E y y₁) (chartAt E y y₂) := by
  have h := (contMDiffAt_iff.mp hf).2
  have h' : ContDiffAt ℝ 1 (f ∘ (chartAt E y).symm) (chartAt E y y) := by
    simpa [contDiffWithinAt_univ, Function.comp_def] using h
  obtain ⟨K, t, ht, hK⟩ := h'.exists_lipschitzOnWith
  refine ⟨(chartAt E y).source ∩ chartAt E y ⁻¹' t,
    Filter.inter_mem (chart_source_mem_nhds E y)
      ((chartAt E y).continuousAt (mem_chart_source E y) ht), K, ?_⟩
  intro y₁ h₁ y₂ h₂
  have := hK.dist_le_mul _ h₁.2 _ h₂.2
  simpa [Function.comp_def, (chartAt E y).left_inv h₁.1, (chartAt E y).left_inv h₂.1] using this

/-- The logarithmic polar point as an exponential. -/
theorem shellAux_p_polar (w : ℂ) :
    ksLogPolarPoint w.re w.im = Complex.exp (-(starRingEnd ℂ) w) := by
  unfold ksLogPolarPoint
  congr 1
  apply Complex.ext <;> simp

theorem shellAux_p_polar_norm (w : ℂ) : ‖ksLogPolarPoint w.re w.im‖ = Real.exp (-w.re) := by
  rw [shellAux_p_polar, Complex.norm_exp]
  simp

theorem shellAux_p_polar_ne (w : ℂ) : ksLogPolarPoint w.re w.im ≠ 0 := by
  rw [shellAux_p_polar]
  exact Complex.exp_ne_zero _

theorem shellAux_p_polar_shift (w : ℂ) :
    ksLogPolarPoint (w + ⟨0, 2 * Real.pi⟩).re (w + ⟨0, 2 * Real.pi⟩).im =
      ksLogPolarPoint w.re w.im := by
  rw [shellAux_p_polar, shellAux_p_polar]
  have : -(starRingEnd ℂ) (w + ⟨0, 2 * Real.pi⟩) = -(starRingEnd ℂ) w + 2 * Real.pi * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [this]
  exact Complex.exp_periodic _

/-- The branch of the logarithmic coordinate near `z`. -/
theorem shellAux_p_polar_log {z ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ≠ 0) :
    ksLogPolarPoint (-(starRingEnd ℂ) (Complex.log z + Complex.log (ζ / z))).re
      (-(starRingEnd ℂ) (Complex.log z + Complex.log (ζ / z))).im = ζ := by
  rw [shellAux_p_polar]
  rw [map_neg, neg_neg, Complex.conj_conj, Complex.exp_add, Complex.exp_log hz,
    Complex.exp_log (div_ne_zero hζ hz)]
  field_simp

/-- Shrinking the base so that the punctured fibres, slightly beyond the unit circle, stay in an
open set. -/
theorem shellAux_p_domain {D A : Type*} [TopologicalSpace D] [TopologicalSpace A]
    (e : OpenPartialHomeomorph (D × ℂ) A) {base : Set D} (hbase : IsOpen base) {R : ℝ}
    (hR : 1 < R) (hsrc : e.source = base ×ˢ Metric.ball (0 : ℂ) R)
    (ψ : OpenPartialHomeomorph D ℂ) {β : D} (hβψ : β ∈ ψ.source) (hβb : β ∈ base)
    {O : Set D} (hO : IsOpen O) (hβO : β ∈ O) {V : Set A} (hV : IsOpen V)
    (hfib : ∀ b ∈ O, b ∈ base → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → e (b, ζ) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Metric.ball (ψ β) r, p ∈ ψ.target ∧
      ψ.symm p ∈ base ∧ ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < Real.exp δ →
        (ψ.symm p, ζ) ∈ e.source ∧ e (ψ.symm p, ζ) ∈ V := by
  set N₀ : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' (O ∩ base) with hN₀
  have hN₀o : IsOpen N₀ := ψ.symm.isOpen_inter_preimage (hO.inter hbase)
  have hp₀ : ψ β ∈ N₀ := ⟨ψ.map_source hβψ, by
    rw [Set.mem_preimage, ψ.left_inv hβψ]; exact ⟨hβO, hβb⟩⟩
  have hmaps : Set.MapsTo (fun q : ℂ × ℂ => (ψ.symm q.1, q.2)) (N₀ ×ˢ Metric.ball (0 : ℂ) R)
      e.source := by
    intro q hq
    rw [hsrc]
    exact ⟨hq.1.2.2, hq.2⟩
  have hcont : ContinuousOn (fun q : ℂ × ℂ => e (ψ.symm q.1, q.2))
      (N₀ ×ˢ Metric.ball (0 : ℂ) R) := by
    refine e.continuousOn.comp (ContinuousOn.prodMk ?_ continuousOn_snd) hmaps
    exact ψ.symm.continuousOn.comp continuousOn_fst fun q hq => hq.1.1
  have hΩ : IsOpen ((N₀ ×ˢ Metric.ball (0 : ℂ) R) ∩
      (fun q : ℂ × ℂ => e (ψ.symm q.1, q.2)) ⁻¹' V) :=
    hcont.isOpen_inter_preimage (hN₀o.prod Metric.isOpen_ball) hV
  obtain ⟨u, v, hu, hv, hpu, hSv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := ψ β))
    (isCompact_sphere (0 : ℂ) 1) hΩ (by
      rintro ⟨p, ζ⟩ ⟨hp, hζ⟩
      obtain rfl : p = ψ β := hp
      have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
      have hζ0 : ζ ≠ 0 := by
        intro h
        simp [h] at hζ1
      refine ⟨⟨hp₀, by simpa [hζ1] using hR⟩, ?_⟩
      exact hfib _ hp₀.2.1 hp₀.2.2 ζ hζ0 hζ1.le)
  obtain ⟨ε, hε, hεv⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hv hSv
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (hu.inter hN₀o) (ψ β)
    ⟨hpu (Set.mem_singleton _), hp₀⟩
  refine ⟨r, hr, Real.log (1 + ε), Real.log_pos (by linarith), ?_⟩
  intro p hp
  obtain ⟨hpu', hpN⟩ := hru hp
  refine ⟨hpN.1, hpN.2.2, ?_⟩
  intro ζ hζ hζε
  rw [Real.exp_log (by linarith)] at hζε
  rcases le_or_gt ‖ζ‖ 1 with h1 | h1
  · refine ⟨hmaps (show (p, ζ) ∈ N₀ ×ˢ Metric.ball (0 : ℂ) R from ⟨hpN, ?_⟩),
      hfib _ hpN.2.1 hpN.2.2 ζ hζ h1⟩
    simpa using h1.trans_lt hR
  · have hζn : (0 : ℝ) < ‖ζ‖ := norm_pos_iff.mpr hζ
    have hζv : ζ ∈ v := by
      apply hεv
      rw [Metric.mem_thickening_iff]
      refine ⟨(‖ζ‖⁻¹ : ℝ) • ζ, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hζn.ne']
      · have hdist : dist ζ ((‖ζ‖⁻¹ : ℝ) • ζ) = ‖ζ‖ - 1 := by
          rw [dist_eq_norm]
          have : ζ - (‖ζ‖⁻¹ : ℝ) • ζ = ((1 : ℝ) - ‖ζ‖⁻¹) • ζ := by rw [sub_smul, one_smul]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg, sub_mul, one_mul,
            inv_mul_cancel₀ hζn.ne']
          rw [sub_nonneg]
          exact inv_le_one_of_one_le₀ h1.le
        rw [hdist]
        linarith
    have := huv (show (p, ζ) ∈ u ×ˢ v from ⟨hpu', hζv⟩)
    exact ⟨hmaps this.1, this.2⟩

/-- The model map of the logarithmic coordinates is smooth. -/
theorem shellAux_p_model_smooth {D A : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) D] [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    (e : OpenPartialHomeomorph (D × ℂ) A)
    (hes : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) e e.source) (β : D)
    {W : Set (ℂ × ℂ)} (hW1 : ∀ q ∈ W, q.1 ∈ (chartAt ℂ β).target)
    (hW2 : ∀ q ∈ W, ((chartAt ℂ β).symm q.1, ksLogPolarPoint q.2.re q.2.im) ∈ e.source) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℂ × ℂ => e ((chartAt ℂ β).symm q.1, ksLogPolarPoint q.2.re q.2.im)) W := by
  refine hes.comp (ContMDiffOn.prodMk ?_ ?_) hW2
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (x := β)).comp
      (contDiff_fst.contMDiff.contMDiffOn (s := W)) hW1
  · have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℂ × ℂ => Complex.exp (-(Complex.conjCLE q.2))) :=
      Complex.contDiff_exp.comp (Complex.conjCLE.contDiff.comp contDiff_snd).neg
    refine (h.contMDiff.contMDiffOn (s := W)).congr fun q _ => ?_
    rw [shellAux_p_polar]
    rfl

/-- The inverse logarithmic coordinates are smooth. -/
theorem shellAux_p_coord_smooth {D A : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) D] [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    (e : OpenPartialHomeomorph (D × ℂ) A)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm e.target) (β : D) {z : ℂ}
    (hz : z ≠ 0) (hβz : (β, z) ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : A => (chartAt ℂ β (e.symm y).1,
      -(starRingEnd ℂ) (Complex.log z + Complex.log ((e.symm y).2 / z)))) (e (β, z)) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm (e (β, z)) :=
    hei.contMDiffAt (e.open_target.mem_nhds (e.map_source hβz))
  have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : D × ℂ =>
      (chartAt ℂ β s.1, -(starRingEnd ℂ) (Complex.log z + Complex.log (s.2 / z)))) (β, z) := by
    refine ContMDiffAt.prodMk_space ?_ ?_
    · exact ContMDiffAt.comp (β, z) ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (x := β)).contMDiffAt
        (chart_source_mem_nhds ℂ β)) contMDiffAt_fst
    · have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ : ℂ => Complex.log (ζ / z)) z := by
        have h0 : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.log (z / z) := by
          refine Complex.contDiffAt_log ?_
          rw [div_self hz]
          exact Complex.one_mem_slitPlane
        have hd : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ : ℂ => ζ / z) z :=
          contDiffAt_id.div_const z
        exact (ContDiffAt.comp (g := Complex.log) (f := fun ζ : ℂ => ζ / z) z h0 hd).restrict_scalars ℝ
      have hfun : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun ζ : ℂ => -(Complex.conjCLE (Complex.log z + Complex.log (ζ / z)))) z :=
        (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_const.add hlog)).neg
      exact ContMDiffAt.comp (g := fun ζ : ℂ => -(Complex.conjCLE (Complex.log z + Complex.log (ζ / z))))
        (f := fun s : D × ℂ => s.2) (β, z) hfun.contMDiffAt contMDiffAt_snd
  have h3 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : D × ℂ =>
      (chartAt ℂ β s.1, -(starRingEnd ℂ) (Complex.log z + Complex.log (s.2 / z))))
      (e.symm (e (β, z))) := by
    rw [e.left_inv hβz]
    exact h2
  exact h3.comp _ h1

/-- The abstract patch: a local model `e` of the tube, an open embedding `ι` of the interior and a
regular covering `π`. -/
theorem shellAux_p_abstract {A D E M X G : Type*} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [Group G] [MulAction G X] {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {ι : M → A} (hιo : IsOpen (Set.range ι)) (hιs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) ι)
    {κ : A → M} (hκι : ∀ x, κ (ι x) = x)
    (hκs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) κ (Set.range ι))
    (e : OpenPartialHomeomorph (D × ℂ) A) {base : Set D} (hbase : IsOpen base) {R : ℝ}
    (hR : 1 < R) (hsrc : e.source = base ×ˢ Metric.ball (0 : ℂ) R)
    (hes : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm e.target)
    {O : Set D} (hO : IsOpen O) {β : D} (hβO : β ∈ O) (hβb : β ∈ base)
    (hfib : ∀ b ∈ O, b ∈ base → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → e (b, ζ) ∈ Set.range ι)
    {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) {x₀ : X} (hx₀ : ι (π x₀) = e (β, z)) :
    ∃ (N : Set ℂ) (b : ℂ → D) (δ : ℝ) (lift : ℂ × ℂ → X) (m : G) (coord : X → ℂ × ℂ),
      IsOpen N ∧ (∀ p ∈ N, b p ∈ base) ∧ 0 < δ ∧
      ContinuousOn lift (N ×ˢ {w : ℂ | -δ < w.re}) ∧
      (∀ p ∈ N, ∀ w : ℂ, -δ < w.re →
        ι (π (lift (p, w))) = e (b p, ksLogPolarPoint w.re w.im)) ∧
      (∀ p ∈ N, ∀ w : ℂ, -δ < w.re → lift (p, w + ⟨0, 2 * Real.pi⟩) = m • lift (p, w)) ∧
      (∀ q ∈ N ×ˢ {w : ℂ | -δ < w.re}, ∃ U ∈ 𝓝 q, ∃ L : ℝ≥0, ∀ q₁ ∈ U, ∀ q₂ ∈ U,
        dist (chartAt E (π (lift q)) (π (lift q₁))) (chartAt E (π (lift q)) (π (lift q₂))) ≤
          L * dist q₁ q₂) ∧
      ∃ U ∈ 𝓝 x₀, ∃ L : ℝ≥0,
        (∀ x ∈ U, (coord x).1 ∈ N ∧ 0 < (coord x).2.re ∧ lift (coord x) = x) ∧
        ∀ x ∈ U, ∀ x' ∈ U, dist (coord x) (coord x') ≤
          L * dist (chartAt E (π x₀) (π x)) (chartAt E (π x₀) (π x')) := by
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcov : IsCoveringMap π := hπ.isCoveringMap π G
  obtain ⟨r, hr, δ, hδ, hdom⟩ := shellAux_p_domain e hbase hR hsrc (chartAt ℂ β)
    (mem_chart_source ℂ β) hβb hO hβO hιo hfib
  set N : Set ℂ := Metric.ball (chartAt ℂ β β) r with hN
  set W : Set (ℂ × ℂ) := N ×ˢ {w : ℂ | -δ < w.re} with hW
  have hWo : IsOpen W :=
    Metric.isOpen_ball.prod (isOpen_lt continuous_const Complex.continuous_re)
  have hWc : Convex ℝ W := (convex_ball _ _).prod (convex_halfSpace_re_gt _)
  have hpol : ∀ w : ℂ, -δ < w.re → ‖ksLogPolarPoint w.re w.im‖ < Real.exp δ := by
    intro w hw
    rw [shellAux_p_polar_norm]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hall : ∀ q ∈ W, ((chartAt ℂ β).symm q.1, ksLogPolarPoint q.2.re q.2.im) ∈ e.source ∧
      e ((chartAt ℂ β).symm q.1, ksLogPolarPoint q.2.re q.2.im) ∈ Set.range ι := fun q hq =>
    (hdom q.1 hq.1).2.2 _ (shellAux_p_polar_ne _) (hpol _ hq.2)
  let Φ : ℂ × ℂ → A := fun q => e ((chartAt ℂ β).symm q.1, ksLogPolarPoint q.2.re q.2.im)
  have hΦs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) Φ W :=
    shellAux_p_model_smooth e hes β (fun q hq => (hdom q.1 hq.1).1) (fun q hq => (hall q hq).1)
  have hΦr : ∀ q ∈ W, Φ q ∈ Set.range ι := fun q hq => (hall q hq).2
  let Γ : ℂ × ℂ → M := fun q => κ (Φ q)
  have hΓs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) Γ W := hκs.comp hΦs hΦr
  have hιΓ : ∀ q ∈ W, ι (Γ q) = Φ q := by
    intro q hq
    obtain ⟨y, hy⟩ := hΦr q hq
    change ι (κ (Φ q)) = Φ q
    rw [← hy, hκι]
  let w₀ : ℂ := -(starRingEnd ℂ) (Complex.log z)
  have hβz : (β, z) ∈ e.source := by
    rw [hsrc]
    exact ⟨hβb, by simpa using hz1.trans hR⟩
  let cA : A → ℂ × ℂ := fun y => (chartAt ℂ β (e.symm y).1,
    -(starRingEnd ℂ) (Complex.log z + Complex.log ((e.symm y).2 / z)))
  have hcA : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) cA (e (β, z)) :=
    shellAux_p_coord_smooth e hei β hz hβz
  have hcA0 : cA (e (β, z)) = (chartAt ℂ β β, w₀) := by
    simp [cA, e.left_inv hβz, div_self hz, w₀]
  have hw₀ : 0 < w₀.re := by
    have h : w₀.re = -Real.log ‖z‖ := by simp [w₀, Complex.log_re]
    rw [h]
    linarith [Real.log_neg (norm_pos_iff.mpr hz) hz1]
  have hq₀ : (chartAt ℂ β β, w₀) ∈ W := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    change -δ < w₀.re
    linarith
  have hΦcA : ∀ᶠ y in 𝓝 (e (β, z)), Φ (cA y) = y := by
    have h1 : ∀ᶠ y in 𝓝 (e (β, z)), y ∈ e.target :=
      e.open_target.mem_nhds (e.map_source hβz)
    have hc : ContinuousAt e.symm (e (β, z)) := e.symm.continuousAt (e.map_source hβz)
    have h2 : ∀ᶠ y in 𝓝 (e (β, z)), e.symm y ∈ (chartAt ℂ β).source ×ˢ ({0}ᶜ : Set ℂ) := by
      refine hc ?_
      rw [e.left_inv hβz]
      exact ((chartAt ℂ β).open_source.prod isOpen_compl_singleton).mem_nhds
        ⟨mem_chart_source ℂ β, hz⟩
    filter_upwards [h1, h2] with y hy1 hy2
    change e ((chartAt ℂ β).symm (chartAt ℂ β (e.symm y).1), ksLogPolarPoint
      (-(starRingEnd ℂ) (Complex.log z + Complex.log ((e.symm y).2 / z))).re
      (-(starRingEnd ℂ) (Complex.log z + Complex.log ((e.symm y).2 / z))).im) = y
    rw [(chartAt ℂ β).left_inv hy2.1, shellAux_p_polar_log hz hy2.2]
    exact e.right_inv hy1
  have hΦ0 : Φ (chartAt ℂ β β, w₀) = e (β, z) := by
    rw [← hcA0]
    exact hΦcA.self_of_nhds
  have hΓ0 : π x₀ = Γ (chartAt ℂ β β, w₀) := by
    change π x₀ = κ (Φ (chartAt ℂ β β, w₀))
    rw [hΦ0, ← hx₀, hκι]
  obtain ⟨lift, hlc, hl0, hlΓ⟩ := shellAux_p_lift hcov hWo hWc hΓs.continuousOn hq₀ hΓ0
  have hshift : ∀ q ∈ W, q + ((0 : ℂ), (⟨0, 2 * Real.pi⟩ : ℂ)) ∈ W := by
    intro q hq
    refine ⟨by simpa using hq.1, ?_⟩
    change -δ < (q.2 + ⟨0, 2 * Real.pi⟩).re
    simpa using hq.2
  have hΦper : ∀ q : ℂ × ℂ, Φ (q + ((0 : ℂ), (⟨0, 2 * Real.pi⟩ : ℂ))) = Φ q := by
    intro q
    change e ((chartAt ℂ β).symm (q.1 + 0), ksLogPolarPoint (q.2 + ⟨0, 2 * Real.pi⟩).re
      (q.2 + ⟨0, 2 * Real.pi⟩).im) = e ((chartAt ℂ β).symm q.1, ksLogPolarPoint q.2.re q.2.im)
    rw [add_zero, shellAux_p_polar_shift]
  obtain ⟨m, hm⟩ := shellAux_p_deck hπ hWc.isPreconnected hlc hshift (fun q hq => by
    rw [hlΓ _ (hshift q hq), hlΓ q hq]
    change κ (Φ _) = κ (Φ q)
    rw [hΦper]) hq₀
  have hcoordM : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : M => cA (ι y)) (π x₀) := by
    refine ContMDiffAt.comp (g := cA) (f := ι) (π x₀) ?_ (hιs (π x₀))
    rw [hx₀]
    exact hcA
  refine ⟨N, (chartAt ℂ β).symm, δ, lift, m, fun x => cA (ι (π x)), Metric.isOpen_ball,
    fun p hp => (hdom p hp).2.1, hδ, hlc, ?_, ?_, ?_, ?_⟩
  · intro p hp w hw
    rw [hlΓ (p, w) ⟨hp, hw⟩, hιΓ (p, w) ⟨hp, hw⟩]
  · intro p hp w hw
    have h := hm (p, w) ⟨hp, hw⟩
    rwa [Prod.mk_add_mk, add_zero] at h
  · intro q hq
    have hs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) 1 Γ q :=
      (hΓs.contMDiffAt (hWo.mem_nhds hq)).of_le hone
    obtain ⟨U, hU, L, hL⟩ := shellAux_p_lip_target hs
    refine ⟨U ∩ W, Filter.inter_mem hU (hWo.mem_nhds hq), L, ?_⟩
    intro q₁ h₁ q₂ h₂
    rw [hlΓ q hq, hlΓ q₁ h₁.2, hlΓ q₂ h₂.2]
    exact hL q₁ h₁.1 q₂ h₂.1
  · obtain ⟨U, hU, L, hL⟩ := shellAux_p_lip_source (hcoordM.of_le hone)
    have hπc : ContinuousAt π x₀ := hcov.continuous.continuousAt
    have hcc : ContinuousAt (fun x : X => cA (ι (π x))) x₀ :=
      ContinuousAt.comp (g := fun y : M => cA (ι y)) (f := π) hcoordM.continuousAt hπc
    have hc0 : cA (ι (π x₀)) = (chartAt ℂ β β, w₀) := by rw [hx₀, hcA0]
    have hev1 : ∀ᶠ x in 𝓝 x₀, cA (ι (π x)) ∈ N ×ˢ {w : ℂ | 0 < w.re} := by
      refine hcc ?_
      change N ×ˢ {w : ℂ | 0 < w.re} ∈ 𝓝 (cA (ι (π x₀)))
      rw [hc0]
      exact (Metric.isOpen_ball.prod (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds
        ⟨Metric.mem_ball_self hr, hw₀⟩
    have hev2 : ∀ᶠ x in 𝓝 x₀, Φ (cA (ι (π x))) = ι (π x) := by
      have ht : Filter.Tendsto (fun x : X => ι (π x)) (𝓝 x₀) (𝓝 (e (β, z))) := by
        rw [← hx₀]
        exact (hιs.continuous.comp hcov.continuous).continuousAt
      exact ht.eventually hΦcA
    obtain ⟨f, hf0, hf⟩ := (hπ.isLocalHomeomorph π G) x₀
    have hV : f.source ∈ 𝓝 x₀ := f.open_source.mem_nhds hf0
    have hinj : Set.InjOn π f.source := by
      rw [hf]
      exact f.injOn
    have hev3 : ∀ᶠ x in 𝓝 x₀, lift (cA (ι (π x))) ∈ f.source := by
      have hlcont : ContinuousAt lift (cA (ι (π x₀))) := by
        rw [hc0]
        exact hlc.continuousAt (hWo.mem_nhds hq₀)
      have hcomp : ContinuousAt (fun x : X => lift (cA (ι (π x)))) x₀ :=
        ContinuousAt.comp (g := lift) (f := fun x : X => cA (ι (π x))) hlcont hcc
      refine hcomp ?_
      change f.source ∈ 𝓝 (lift (cA (ι (π x₀))))
      rw [hc0, hl0]
      exact hV
    refine ⟨{x | cA (ι (π x)) ∈ N ×ˢ {w : ℂ | 0 < w.re} ∧ Φ (cA (ι (π x))) = ι (π x) ∧
      lift (cA (ι (π x))) ∈ f.source ∧ x ∈ f.source ∧ π x ∈ U}, ?_, L, ?_, ?_⟩
    · filter_upwards [hev1, hev2, hev3, hV, hπc hU] with x h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    · rintro x ⟨h1, h2, h3, h4, -⟩
      refine ⟨h1.1, h1.2, hinj h3 h4 ?_⟩
      have hxW : cA (ι (π x)) ∈ W := by
        refine ⟨h1.1, ?_⟩
        have h0 : 0 < (cA (ι (π x))).2.re := h1.2
        change -δ < (cA (ι (π x))).2.re
        linarith
      rw [hlΓ _ hxW]
      change κ (Φ (cA (ι (π x)))) = π x
      rw [h2, hκι]
    · rintro x ⟨-, -, -, -, h5⟩ x' ⟨-, -, -, -, h5'⟩
      exact hL _ h5 _ h5'

end GeometryPatchAux

section Geometry
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary}

variable {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

theorem shellAux_exists_patch (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {j : Fin B.numComponents} {x₀ : X} (β : B.component j) (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hβ : ∀ i, i ≠ j → (β : C.analyticSpace) ∉ B.component i)
    (hx₀ : letI := T.ambientCharts; letI := T.componentCharts j
      C.inclusion (π x₀) = (T.tube j).extendedChart β (β, z)) :
    Nonempty (ShellLiftPatch T π G j x₀) := by
  letI := T.ambientCharts
  have := T.ambientComplex
  have := T.ambientReal
  letI := T.componentCharts j
  have := T.componentReal j
  have : Nonempty M := ⟨π x₀⟩
  have hemb : Topology.IsEmbedding C.inclusion := C.interior_embedding
  have hopen : IsOpen (Set.range C.inclusion) := C.interior_open
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) C.inclusion :=
    ((poincareInclusionHolomorphic T).contMDiff
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrictScalars ℝ
  have hκs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.invFun C.inclusion) (Set.range C.inclusion) :=
    smoothDensity_inverseInterior_smooth (N := T)
  have hO : IsOpen {b : B.component j |
      ∀ i, i ≠ j → (b : C.analyticSpace) ∉ B.component i} := by
    have h : {b : B.component j | ∀ i, i ≠ j → (b : C.analyticSpace) ∉ B.component i} =
        ⋂ i, ⋂ (_ : i ≠ j), (Subtype.val ⁻¹' (B.component i)ᶜ : Set (B.component j)) := by
      ext b
      simp
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (B.component_closed i).isOpen_compl.preimage continuous_subtype_val
  obtain ⟨N, b, δ, lift, m, coord, hN, hb, hδ, hlc, hlp, hls, hll, hco⟩ :=
    shellAux_p_abstract hπ hopen hs (Function.leftInverse_invFun hemb.injective) hκs
      ((T.tube j).extendedChart β) ((T.tube j).base β).isOpen (T.tube j).one_lt_extensionRadius
      ((T.tube j).extended_source_eq β) ((T.tube j).extended_smooth β)
      ((T.tube j).extended_smooth_inv β) hO hβ ((T.tube j).base_mem β)
      (fun b hbO hbb ζ hζ hζ1 => shellAux_fibre_mem_range T b hbO ζ hζ hζ1 β hbb) hz hz1 hx₀
  exact ⟨{
    frame := β
    N := N
    isOpen_N := hN
    b := b
    b_mem := hb
    δ := δ
    δ_pos := hδ
    lift := lift
    lift_cont := hlc
    lift_proj := hlp
    m := m
    lift_shift := hls
    lift_lip := hll
    coord := coord
    coord_spec := hco }⟩

end Geometry
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

/-- `f` is Lipschitz near `x₀` on `O` with respect to the coordinate `φ`. -/
def ShellLipNear {X E Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E] [PseudoMetricSpace Z]
    (φ : X → E) (x₀ : X) (O : Set X) (f : X → Z) : Prop :=
  ∃ U ∈ 𝓝 x₀, ∃ L : ℝ≥0, ∀ x ∈ U ∩ O, ∀ y ∈ U ∩ O, dist (f x) (f y) ≤ L * dist (φ x) (φ y)

theorem shellAux_c_lip_congr {X E Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [PseudoMetricSpace Z] {φ : X → E} {x₀ : X} {O : Set X} {f g : X → Z}
    (hf : ShellLipNear φ x₀ O f) (h : ∀ᶠ x in 𝓝 x₀, x ∈ O → g x = f x) : ShellLipNear φ x₀ O g := by
  obtain ⟨U, hU, L, hL⟩ := hf
  refine ⟨U ∩ {x | x ∈ O → g x = f x}, Filter.inter_mem hU h, L, ?_⟩
  rintro x ⟨⟨hx, hx'⟩, hxO⟩ y ⟨⟨hy, hy'⟩, hyO⟩
  rw [hx' hxO, hy' hyO]
  exact hL x ⟨hx, hxO⟩ y ⟨hy, hyO⟩

theorem shellAux_c_lip_mono {X E Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [PseudoMetricSpace Z] {φ : X → E} {x₀ : X} {O O' : Set X} {f : X → Z}
    (hf : ShellLipNear φ x₀ O f) (h : O' ⊆ O) : ShellLipNear φ x₀ O' f := by
  obtain ⟨U, hU, L, hL⟩ := hf
  exact ⟨U, hU, L, fun x hx y hy => hL x ⟨hx.1, h hx.2⟩ y ⟨hy.1, h hy.2⟩⟩

/-- Composition with a map which is Lipschitz near the image point. -/
theorem shellAux_c_lip_comp {X E W Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [PseudoMetricSpace W] [PseudoMetricSpace Z] {φ : X → E} {x₀ : X} {q : X → W} {h : W → Z}
    (hφ : ContinuousAt φ x₀)
    (hq : ShellLipNear φ x₀ Set.univ q) (hh : ∃ V ∈ 𝓝 (q x₀), ∃ L : ℝ≥0, LipschitzOnWith L h V) :
    ShellLipNear φ x₀ Set.univ (fun x => h (q x)) := by
  obtain ⟨U, hU, L, hL⟩ := hq
  obtain ⟨V, hV, K, hK⟩ := hh
  have hqc : ContinuousAt q x₀ := by
    have h0 : Filter.Tendsto (fun x => (L : ℝ) * dist (φ x) (φ x₀)) (𝓝 x₀) (𝓝 0) := by
      have := (hφ.dist (continuousAt_const (y := φ x₀))).const_mul (L : ℝ)
      simpa [ContinuousAt] using this
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [hU] with x hx
    exact hL x ⟨hx, trivial⟩ x₀ ⟨mem_of_mem_nhds hU, trivial⟩
  refine ⟨U ∩ q ⁻¹' V, Filter.inter_mem hU (hqc hV), K * L, ?_⟩
  rintro x ⟨⟨hx, hxV⟩, -⟩ y ⟨⟨hy, hyV⟩, -⟩
  calc dist (h (q x)) (h (q y)) ≤ K * dist (q x) (q y) := hK.dist_le_mul _ hxV _ hyV
    _ ≤ K * (L * dist (φ x) (φ y)) := by gcongr; exact hL x ⟨hx, trivial⟩ y ⟨hy, trivial⟩
    _ = _ := by push_cast; ring

/-- Boundedness of the distance of two maps Lipschitz near `x₀`. -/
theorem shellAux_c_lip_dist_bound {X E Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [PseudoMetricSpace Z] {φ : X → E} {x₀ : X} {O : Set X} {f g : X → Z} (hφ : ContinuousAt φ x₀)
    (hf : ShellLipNear φ x₀ O f) (hg : ShellLipNear φ x₀ O g) :
    ∃ U ∈ 𝓝 x₀, ∃ M : ℝ≥0, ∀ x ∈ U ∩ O, dist (f x) (g x) ≤ M := by
  obtain ⟨U, hU, L, hL⟩ := hf
  obtain ⟨V, hV, K, hK⟩ := hg
  have hW : U ∩ V ∩ φ ⁻¹' Metric.ball (φ x₀) 1 ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem hU hV) (hφ (Metric.ball_mem_nhds _ one_pos))
  by_cases hne : (U ∩ V ∩ φ ⁻¹' Metric.ball (φ x₀) 1 ∩ O).Nonempty
  · obtain ⟨x₁, ⟨⟨hx₁U, hx₁V⟩, hx₁b⟩, hx₁O⟩ := hne
    refine ⟨_, hW, 2 * L + ⟨dist (f x₁) (g x₁), dist_nonneg⟩ + 2 * K, ?_⟩
    rintro x ⟨⟨⟨hxU, hxV⟩, hxb⟩, hxO⟩
    have h1 := hL x ⟨hxU, hxO⟩ x₁ ⟨hx₁U, hx₁O⟩
    have h2 := hK x₁ ⟨hx₁V, hx₁O⟩ x ⟨hxV, hxO⟩
    have hd : dist (φ x) (φ x₁) ≤ 2 := by
      have := dist_triangle_right (φ x) (φ x₁) (φ x₀)
      have a : dist (φ x) (φ x₀) < (1 : ℝ) := hxb
      have b : dist (φ x₁) (φ x₀) < (1 : ℝ) := hx₁b
      linarith
    have h1' : dist (f x) (f x₁) ≤ L * 2 := h1.trans (by gcongr)
    have h2' : dist (g x₁) (g x) ≤ K * 2 := h2.trans (by rw [dist_comm]; gcongr)
    have := dist_triangle4 (f x) (f x₁) (g x₁) (g x)
    push_cast
    change _ ≤ 2 * (L : ℝ) + dist (f x₁) (g x₁) + 2 * K
    linarith
  · exact ⟨_, hW, 0, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- Interpolation of maps Lipschitz near `x₀`. -/
theorem shellAux_c_lip_interpolate {X E Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [MetricSpace Z] [IsCATZeroSpace Z] {φ : X → E} {x₀ : X} {O : Set X} {f g : X → Z} {η : X → ℝ}
    (hφ : ContinuousAt φ x₀) (hf : ShellLipNear φ x₀ O f) (hg : ShellLipNear φ x₀ O g)
    (hη : ShellLipNear φ x₀ O η) (hr : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    ShellLipNear φ x₀ O (fun x => catZeroGeodesic (f x) (g x) (η x)) := by
  obtain ⟨W, hW, M, hM⟩ := shellAux_c_lip_dist_bound hφ hf hg
  obtain ⟨U, hU, L, hL⟩ := hf
  obtain ⟨V, hV, K, hK⟩ := hg
  obtain ⟨Y, hY, J, hJ⟩ := hη
  refine ⟨U ∩ V ∩ Y ∩ W, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU hV) hY) hW,
    L + K + J * M, ?_⟩
  rintro x ⟨⟨⟨⟨hxU, hxV⟩, hxY⟩, hxW⟩, hxO⟩ y ⟨⟨⟨⟨hyU, hyV⟩, hyY⟩, hyW⟩, hyO⟩
  have h0 := diskExhaustion_distInterpolate (f x) (f y) (g x) (g y) (hr x) (hr y)
  have h1 := hL x ⟨hxU, hxO⟩ y ⟨hyU, hyO⟩
  have h2 := hK x ⟨hxV, hxO⟩ y ⟨hyV, hyO⟩
  have h3 := hJ x ⟨hxY, hxO⟩ y ⟨hyY, hyO⟩
  rw [Real.dist_eq] at h3
  have h4 := hM x ⟨hxW, hxO⟩
  have h5 : |η x - η y| * dist (f x) (g x) ≤ J * dist (φ x) (φ y) * M := by gcongr
  push_cast
  calc _ ≤ _ := h0
    _ ≤ L * dist (φ x) (φ y) + K * dist (φ x) (φ y) + J * dist (φ x) (φ y) * M := by linarith
    _ = _ := by ring

/-- The gluing step: outside `O` the cutoff vanishes. -/
theorem shellAux_c_lip_glue {X E Z : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [MetricSpace Z] [IsCATZeroSpace Z] {φ : X → E} {x₀ : X} {O : Set X} {k J v : X → Z} {η : X → ℝ}
    (hφ : ContinuousAt φ x₀) (hk : ShellLipNear φ x₀ Set.univ k) (hJ : ShellLipNear φ x₀ O J)
    (hη : ShellLipNear φ x₀ Set.univ η) (hr : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ x, v x = catZeroGeodesic (k x) (J x) (η x)) (hO : ∀ x, x ∉ O → η x = 0) :
    ShellLipNear φ x₀ Set.univ v := by
  have hkO := shellAux_c_lip_mono hk (Set.subset_univ O)
  have hηO := shellAux_c_lip_mono hη (Set.subset_univ O)
  obtain ⟨W, hW, M, hM⟩ := shellAux_c_lip_dist_bound hφ hkO hJ
  obtain ⟨U₁, hU₁, L₁, hL₁⟩ := shellAux_c_lip_interpolate hφ hkO hJ hηO hr
  obtain ⟨U, hU, L, hL⟩ := hk
  obtain ⟨Y, hY, K, hK⟩ := hη
  -- mixed estimate
  have mixed : ∀ x ∈ U ∩ Y ∩ W, ∀ y ∈ U ∩ Y ∩ W, x ∉ O → y ∈ O →
      dist (v x) (v y) ≤ (L + K * M) * dist (φ x) (φ y) := by
    rintro x ⟨⟨hxU, hxY⟩, hxW⟩ y ⟨⟨hyU, hyY⟩, hyW⟩ hx hy
    have hvx : v x = k x := by rw [hv, hO x hx, catZeroGeodesic_zero]
    have h1 := hL x ⟨hxU, trivial⟩ y ⟨hyU, trivial⟩
    have h3 := hK x ⟨hxY, trivial⟩ y ⟨hyY, trivial⟩
    rw [Real.dist_eq, hO x hx, zero_sub, abs_neg, abs_of_nonneg (hr y).1] at h3
    have h2 : dist (k y) (v y) = η y * dist (k y) (J y) := by
      rw [hv]
      have := (isGeodesicSegment_catZeroGeodesic (k y) (J y)).dist_eq 0 (by simp) (η y) (hr y)
      rw [catZeroGeodesic_zero] at this
      simpa [abs_of_nonneg (hr y).1] using this
    have h4 := hM y ⟨hyW, hy⟩
    have h5 : η y * dist (k y) (J y) ≤ K * dist (φ x) (φ y) * M := by
      gcongr
    rw [hvx]
    calc _ ≤ dist (k x) (k y) + dist (k y) (v y) := dist_triangle _ _ _
      _ ≤ L * dist (φ x) (φ y) + K * dist (φ x) (φ y) * M := by rw [h2]; linarith
      _ = _ := by ring
  refine ⟨U₁ ∩ (U ∩ Y ∩ W), Filter.inter_mem hU₁ (Filter.inter_mem (Filter.inter_mem hU hY) hW),
    L₁ + L + K * M, ?_⟩
  rintro x ⟨⟨hx₁, hx⟩, -⟩ y ⟨⟨hy₁, hy⟩, -⟩
  have hd := dist_nonneg (x := φ x) (y := φ y)
  have hL₁0 := L₁.coe_nonneg
  have hL0 := L.coe_nonneg
  have hKM : (0 : ℝ) ≤ K * M := by positivity
  push_cast
  by_cases hxO : x ∈ O <;> by_cases hyO : y ∈ O
  · have := hL₁ x ⟨hx₁, hxO⟩ y ⟨hy₁, hyO⟩
    simp only [← hv] at this
    nlinarith [mul_nonneg hL0 hd, mul_nonneg hKM hd]
  · have := mixed y hy x hx hyO hxO
    rw [dist_comm, dist_comm (φ y)] at this
    nlinarith [mul_nonneg hL₁0 hd]
  · have := mixed x hx y hy hxO hyO
    nlinarith [mul_nonneg hL₁0 hd]
  · have h1 := hL x ⟨hx.1.1, trivial⟩ y ⟨hy.1.1, trivial⟩
    have hvx : v x = k x := by rw [hv, hO x hxO, catZeroGeodesic_zero]
    have hvy : v y = k y := by rw [hv, hO y hyO, catZeroGeodesic_zero]
    rw [hvx, hvy]
    nlinarith [mul_nonneg hL₁0 hd, mul_nonneg hKM hd]
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

theorem shellAux_c_ambient_zpow {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} (u : DiskSection 1 I)
    {p : ℂ} (hp : 0 < p.re) (n : ℤ) :
    u.ambient (p + ⟨0, n * (2 * Real.pi)⟩) = (I ^ n) (u.ambient p) := by
  have step : ∀ m : ℤ, u.ambient (p + ⟨0, (m + 1 : ℤ) * (2 * Real.pi)⟩) =
      I (u.ambient (p + ⟨0, m * (2 * Real.pi)⟩)) := by
    intro m
    rw [← diskDirichlet_twistInterior u (by simpa using hp)]
    congr 1
    apply Complex.ext
    · simp
    · simp; ring
  induction n using Int.induction_on with
  | zero => simp; congr 1; apply Complex.ext <;> simp
  | succ n ih =>
    rw [step, ih, zpow_add_one, ← (Commute.refl I).zpow_right n |>.eq]; rfl
  | pred n ih =>
    have h := step (-(n : ℤ) - 1)
    rw [show (-(n : ℤ) - 1 + 1) = -n by ring, ih] at h
    apply I.injective
    rw [← h, ← IsometryEquiv.mul_apply, ← zpow_one_add]
    congr 2; ring

theorem shellAux_c_sublog_rotate {Z : Type*} [MetricSpace Z] {I I' : Z ≃ᵢ Z} {u : DiskSection 1 I}
    {u' : DiskSection 1 I'} (hu : u.HasSublogarithmicGrowth) (φ : ℝ) (g : Z ≃ᵢ Z)
    (h : ∀ w : ℂ, 0 < w.re → u'.ambient w = g (u.ambient (w + ⟨0, φ⟩))) :
    u'.HasSublogarithmicGrowth := by
  obtain ⟨P, hP⟩ := hu
  refine ⟨g P, ?_⟩
  unfold DiskSection.IsSublogarithmicAt at hP ⊢
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Asymptotics.isLittleO_iff] at hP ⊢
  intro c hc
  have h1 := hP (half_pos hc)
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop] at h1 ⊢
  obtain ⟨T, hT⟩ := h1
  set n₀ : ℤ := ⌊φ / (2 * Real.pi)⌋ with hn₀
  set D : ℝ := max (dist ((I ^ n₀) P) P) (dist ((I ^ (n₀ + 1)) P) P) with hD
  have hD0 : 0 ≤ D := le_max_of_le_left dist_nonneg
  refine ⟨max (max T 1) (2 * D / c), fun t ht x hx hxs => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htD : 2 * D / c ≤ t := (le_max_right _ _).trans ht
  have hx0 : 0 < x.1.re := by rw [hx]; linarith
  have hxs' : x.1.im ∈ Set.Ico 0 (2 * Real.pi) := hxs
  set n : ℤ := ⌊(x.1.im + φ) / (2 * Real.pi)⌋ with hn
  have hnn : n = n₀ ∨ n = n₀ + 1 := by
    have a1 : n₀ ≤ n := Int.floor_le_floor (by gcongr; linarith [hxs'.1])
    have a2 : n < n₀ + 2 := by
      rw [hn, Int.floor_lt]
      have : (x.1.im + φ) / (2 * Real.pi) < 1 + φ / (2 * Real.pi) := by
        rw [add_div]; gcongr; rw [div_lt_one h2pi]; exact hxs'.2
      have b := Int.lt_floor_add_one (φ / (2 * Real.pi))
      push_cast; rw [← hn₀] at b; linarith
    omega
  set y : ℂ := x.1 + ⟨0, φ⟩ + ⟨0, (-n : ℤ) * (2 * Real.pi)⟩ with hy
  have hyre : y.re = x.1.re := by simp [hy]
  have hyim : y.im = x.1.im + φ - n * (2 * Real.pi) := by simp [hy]; ring
  have hyh : y ∈ diskHalfCylinder 1 := by
    change diskLogRadius 1 < y.re
    rw [diskProto_log_one, hyre]; exact hx0
  have hys : (⟨y, hyh⟩ : diskHalfCylinder 1) ∈ diskSector 1 := by
    change y.im ∈ Set.Ico 0 (2 * Real.pi)
    rw [hyim]
    have b1 := Int.floor_le ((x.1.im + φ) / (2 * Real.pi))
    have b2 := Int.lt_floor_add_one ((x.1.im + φ) / (2 * Real.pi))
    rw [← hn] at b1 b2
    rw [le_div_iff₀ h2pi] at b1
    rw [div_lt_iff₀ h2pi] at b2
    constructor <;> nlinarith
  have h3 := hT t htT ⟨y, hyh⟩ (by change y.re = t; rw [hyre]; exact hx) hys
  have hxe : x.1 + ⟨0, φ⟩ = y + ⟨0, n * (2 * Real.pi)⟩ := by
    apply Complex.ext <;> simp [hy]
  have e1 : u'.toFun x = g ((I ^ n) (u.toFun ⟨y, hyh⟩)) := by
    rw [← diskProto_ambient_eq u' x.2, h _ hx0, hxe, shellAux_c_ambient_zpow u (by rw [hyre]; exact hx0),
      diskProto_ambient_eq u hyh]
  have hDn : dist ((I ^ n) P) P ≤ D := by
    rcases hnn with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have e3 : ‖(⟨y, hyh⟩ : diskHalfCylinder 1).1.re‖ = t := by
    change ‖y.re‖ = t
    rw [hyre, hx]; exact Real.norm_of_nonneg (by linarith)
  have e4 : ‖x.1.re‖ = t := by rw [hx]; exact Real.norm_of_nonneg (by linarith)
  rw [Real.norm_of_nonneg dist_nonneg] at h3 ⊢
  rw [e3] at h3
  rw [e4]
  rw [e1, g.dist_eq]
  have h4 := dist_triangle ((I ^ n) (u.toFun ⟨y, hyh⟩)) ((I ^ n) P) P
  rw [(I ^ n).dist_eq] at h4
  have h5 : D ≤ c / 2 * t := by
    rw [div_le_iff₀ hc] at htD; nlinarith
  linarith

theorem shellAux_c_frame_compare {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A]
    {D : Set A} [ChartedSpace ℂ D] (T : UnitaryNormalTube D) {x x' b b' : D} {ζ ζ' : ℂ}
    (hb : b ∈ T.base x) (hb' : b' ∈ T.base x') (hζ : ‖ζ‖ < T.extensionRadius)
    (hζ' : ‖ζ'‖ < T.extensionRadius)
    (h : T.extendedChart x (b, ζ) = T.extendedChart x' (b', ζ')) :
    b = b' ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ζ' = c * ζ ∧
      ∀ ξ : ℂ, ‖ξ‖ < T.extensionRadius →
        T.extendedChart x (b, ξ) = T.extendedChart x' (b, c * ξ) := by
  have s1 : ((b, ζ) : D × ℂ) ∈ (T.extendedChart x).source := by
    rw [T.extended_source_eq]; exact ⟨hb, by simpa using hζ⟩
  have s2 : ((b', ζ') : D × ℂ) ∈ (T.extendedChart x').source := by
    rw [T.extended_source_eq]; exact ⟨hb', by simpa using hζ'⟩
  have t1 := (T.extendedChart x).map_source s1
  have t2 := (T.extendedChart x').map_source s2
  have t1' := t1
  rw [T.extended_target_eq] at t1'
  obtain ⟨t, ht, -⟩ := t1'
  have p1 := T.extended_projection_eq x t (by rw [ht]; exact t1)
  have p2 := T.extended_projection_eq x' t (by rw [ht, h]; exact t2)
  rw [ht, (T.extendedChart x).left_inv s1] at p1
  rw [ht, h, (T.extendedChart x').left_inv s2] at p2
  have hbb : b = b' := p1.trans p2.symm
  subst hbb
  refine ⟨rfl, (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1), ?_, ?_⟩
  · have n1 := T.normSq_frame x' ⟨b, hb'⟩ ((T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1))
    rw [LinearEquiv.apply_symm_apply, T.normSq_frame x ⟨b, hb⟩ 1] at n1
    have : ‖(T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1)‖ ^ 2 = 1 := by rw [← n1]; simp
    nlinarith [norm_nonneg ((T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1))]
  · have lin : ∀ ξ : ℂ, (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ ξ) =
        (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1) * ξ := by
      intro ξ
      have : ξ = ξ • (1 : ℂ) := by simp
      conv_lhs => rw [this, map_smul, map_smul]
      rw [smul_eq_mul, mul_comm]
    have tr : ∀ ξ : ℂ, ‖ξ‖ < T.extensionRadius → T.extendedChart x (b, ξ) =
        T.extendedChart x' (b, (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1) * ξ) := by
      intro ξ hξ
      rw [T.extended_transition x x' b hb hb' ξ hξ, lin]
    refine ⟨?_, tr⟩
    have n1 := T.normSq_frame x' ⟨b, hb'⟩ ((T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ ζ))
    rw [LinearEquiv.apply_symm_apply, T.normSq_frame x ⟨b, hb⟩ ζ] at n1
    have n2 : ‖(T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ ζ)‖ = ‖ζ‖ := by
      have := norm_nonneg ((T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ ζ))
      have := norm_nonneg ζ
      nlinarith
    have s3 : ((b, (T.frame x' ⟨b, hb'⟩).symm (T.frame x ⟨b, hb⟩ 1) * ζ) : D × ℂ) ∈
        (T.extendedChart x').source := by
      rw [T.extended_source_eq]; exact ⟨hb', by rw [← lin]; simpa [n2] using hζ⟩
    have := (T.extendedChart x').injOn s2 s3 (h.symm.trans (tr ζ hζ))
    exact congrArg Prod.snd this
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Geometry
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary}

theorem shellAux_c_inclusion_injective (C : QPCompactification S) :
    Function.Injective C.inclusion := C.interior_embedding.injective

theorem shellAux_c_inclusion_continuous (C : QPCompactification S) :
    Continuous C.inclusion := C.interior_embedding.continuous

variable {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

theorem shellAux_c_free {π : X → M} (hπ : IsQuotientCoveringMap π G) {x : X} {g h : G}
    (e : g • x = h • x) : g = h := by
  obtain ⟨U, hU, hd⟩ := hπ.disjoint x
  have h1 : (h⁻¹ * g) • x = x := by rw [mul_smul, e, inv_smul_smul]
  have h2 := hd (h⁻¹ * g) ⟨x, ⟨x, mem_of_mem_nhds hU, h1⟩, mem_of_mem_nhds hU⟩
  exact (inv_mul_eq_one.1 h2).symm

theorem shellAux_c_semisimple (T : C.NormalTubes B) {π : X → M} {Z : Type*} [MetricSpace Z]
    {ρ : G →* (Z ≃ᵢ Z)} (hss : PrototypePeripheralSemisimple T π ρ) {j : Fin B.numComponents}
    {x₀ : X} (Q : ShellLiftPatch T π G j x₀) : Metric.IsSemisimple (ρ Q.m) := by
  let _ := T.ambientCharts; let _ := T.componentCharts j
  obtain ⟨U, hU, L, h1, -⟩ := Q.coord_spec
  have hp := (h1 x₀ (mem_of_mem_nhds hU)).1
  set p := (Q.coord x₀).1
  have hδ := Q.δ_pos
  refine hss j Q.frame (Q.b p) (Q.b_mem p hp) 1 one_pos le_rfl 0
    (fun t => Q.lift (p, ⟨0, 2 * Real.pi * t⟩)) Q.m ?_ ?_ ?_
  · refine Q.lift_cont.comp (Continuous.continuousOn ?_) ?_
    · exact continuous_const.prodMk (by
        have : (fun t : ℝ => (⟨0, 2 * Real.pi * t⟩ : ℂ)) =
            fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
          funext t; apply Complex.ext <;> simp
        rw [this]; fun_prop)
    · intro t _; exact ⟨hp, by simpa using hδ⟩
  · intro t _
    rw [Q.lift_proj p hp _ (by simpa using hδ), diskProto_log_one, zero_add]
  · have := Q.lift_shift p hp ⟨0, 0⟩ (by simpa using hδ)
    simp only [mul_one, mul_zero]
    rw [← this]; congr 2; apply Complex.ext <;> simp

set_option maxHeartbeats 1000000 in
/-- Comparison of the patch lift with the lift of a prototype chart over the same normal circle. -/
theorem shellAux_c_compare_lifts (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} {x₀ : X} (P : PrototypeNormalChart (π := π) T k)
    (Q : ShellLiftPatch T π G P.component x₀) (p' : P.base)
    (u : diskHalfCylinder 1) (g : G) {p : ℂ} (hp : p ∈ Q.N) {w : ℂ} (hw : 0 < w.re)
    (h : Q.lift (p, w) = g • P.liftPoint p' u.1) :
    ∃ φ : ℝ, w + ⟨0, φ⟩ = u.1 ∧
      Set.EqOn (fun w' : ℂ => Q.lift (p, w')) (fun w' : ℂ => g • P.liftPoint p' (w' + ⟨0, φ⟩))
        {w' : ℂ | 0 ≤ w'.re} ∧ Q.m * g = g * P.meridian := by
  let _ := T.ambientCharts; let _ := T.componentCharts P.component
  have hu : 0 < u.1.re := by simpa [diskHalfCylinder, diskProto_log_one] using u.2
  have hδ := Q.δ_pos
  have hπg : ∀ y : X, π (g • y) = π y := fun y => hπ.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hext := (T.tube P.component).one_lt_extensionRadius
  have hnorm : ∀ w : ℂ, ‖ksLogPolarPoint w.re w.im‖ = Real.exp (-w.re) := by
    intro w; rw [ksLogPolarPoint, Complex.norm_exp]; simp
  have hnlt : ∀ w : ℂ, 0 ≤ w.re → ‖ksLogPolarPoint w.re w.im‖ < (T.tube P.component).extensionRadius := by
    intro w hw; rw [hnorm]
    exact (Real.exp_le_one_iff.2 (by linarith)).trans_lt hext
  have e1 := Q.lift_proj p hp w (by linarith)
  obtain ⟨hpb, e2⟩ := P.projection_eq p' u.1 (by rw [diskProto_log_one]; exact hu.le)
  rw [h, hπg, e2] at e1
  obtain ⟨hbb, c, hc, hcζ, hcomp⟩ := shellAux_c_frame_compare (T.tube P.component) (Q.b_mem p hp) hpb
    (hnlt w hw.le) (hnlt u.1 hu.le) e1.symm
  have hre : u.1.re = w.re := by
    have := congrArg norm hcζ
    rw [norm_mul, hc, one_mul, hnorm, hnorm] at this
    have := Real.exp_injective this; linarith
  set φ : ℝ := u.1.im - w.im with hφ
  have hcφ : c = Complex.exp ((φ : ℂ) * Complex.I) := by
    have hne : ksLogPolarPoint w.re w.im ≠ 0 := Complex.exp_ne_zero _
    refine mul_right_cancel₀ hne (hcζ.symm.trans ?_)
    rw [ksLogPolarPoint, ksLogPolarPoint, ← Complex.exp_add, hre]
    congr 1; rw [hφ]; push_cast; ring
  have hrot : ∀ w' : ℂ, c * ksLogPolarPoint w'.re w'.im =
      ksLogPolarPoint (w' + ⟨0, φ⟩).re (w' + ⟨0, φ⟩).im := by
    intro w'
    rw [hcφ, ksLogPolarPoint, ksLogPolarPoint, ← Complex.exp_add]
    congr 1; simp; ring
  have huw : w + ⟨0, φ⟩ = u.1 := by
    apply Complex.ext
    · simp [hre]
    · simp [hφ]
  -- comparison of the two lifts on the closed half plane
  have hS : IsPreconnected {w' : ℂ | 0 ≤ w'.re} := (convex_halfSpace_re_ge 0).isPreconnected
  have hshift : Continuous fun w' : ℂ => w' + (⟨0, φ⟩ : ℂ) := by fun_prop
  have := hπ.toContinuousConstSMul
  have hEq : Set.EqOn (fun w' : ℂ => Q.lift (p, w')) (fun w' : ℂ => g • P.liftPoint p' (w' + ⟨0, φ⟩))
      {w' : ℂ | 0 ≤ w'.re} := by
    refine hπ.isCoveringMap.eqOn_of_comp_eqOn hS ?_ ?_ ?_ (a := w) hw.le ?_
    · refine Q.lift_cont.comp (Continuous.continuousOn (by fun_prop)) ?_
      intro w' hw'; exact ⟨hp, by have : 0 ≤ w'.re := hw'; change -Q.δ < w'.re; linarith⟩
    · refine ContinuousOn.const_smul ?_ g
      refine P.continuous_lift.comp (f := fun w' : ℂ => (p', w' + (⟨0, φ⟩ : ℂ)))
        (Continuous.continuousOn (by fun_prop)) ?_
      intro w' hw'
      change diskLogRadius 1 ≤ (w' + (⟨0, φ⟩ : ℂ)).re
      rw [diskProto_log_one]; simpa using hw'
    · intro w' hw'
      have hw'0 : 0 ≤ w'.re := hw'
      apply shellAux_c_inclusion_injective C
      simp only [Function.comp_apply]
      rw [hπg, Q.lift_proj p hp w' (by linarith), hcomp _ (hnlt w' hw'0), hrot, hbb]
      have h2 := (P.projection_eq p' (w' + ⟨0, φ⟩) (by rw [diskProto_log_one]; simpa using hw'0)).2
      rw [h2]
    · simp only [huw]; exact h
  -- monodromy
  have hm : Q.m * g = g * P.meridian := by
    apply shellAux_c_free hπ (x := P.liftPoint p' u.1)
    have a1 := Q.lift_shift p hp w (by linarith)
    have a2 := hEq (x := w + ⟨0, 2 * Real.pi⟩) (by simpa using hw.le)
    simp only at a2
    rw [show w + ⟨0, 2 * Real.pi⟩ + (⟨0, φ⟩ : ℂ) = u.1 + ⟨0, 2 * Real.pi⟩ by rw [← huw]; ring,
      P.shift p' u.1 (by rw [diskProto_log_one]; exact hu.le), a1, h] at a2
    rw [mul_smul, mul_smul]; exact a2
  exact ⟨φ, huw, hEq, hm⟩

set_option maxHeartbeats 1000000 in
theorem shellAux_c_identify (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} {j : Fin B.numComponents} {x₀ : X} (Q : ShellLiftPatch T π G j x₀)
    {H : ℂ × ℂ → Z}
    (hH : ∀ p ∈ Q.N, ∀ (u : DiskSection 1 (ρ Q.m)) (U : ℂ → Z),
        IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U → u.IsClosedLift U →
        (∀ θ : ℝ, U ⟨0, θ⟩ = k (Q.lift (p, ⟨0, θ⟩))) → u.HasSublogarithmicGrowth →
        ∀ w : ℂ, 0 < w.re → U w = H (p, w))
    (P : PrototypeNormalChart (π := π) T k) (hP : P.component = j) (p' : P.base)
    (u : diskHalfCylinder 1) (g : G) {p : ℂ} (hp : p ∈ Q.N) {w : ℂ} (hw : 0 < w.re)
    (h : Q.lift (p, w) = g • P.liftPoint p' u.1) :
    ρ g ((P.diskModel p').toFun u) = H (p, w) := by
  subst hP
  obtain ⟨φ, huw, hEq, hm⟩ := shellAux_c_compare_lifts T hπ P Q p' u g hp hw h
  -- the harmonic representative of the disk model
  have hspec := Classical.choose_spec
    (diskSection_dirichlet P.semisimple (P.traceSection p') _ (P.traceExtension p'))
  change ∃ (U : ℂ → Z) (hu : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) U),
    (P.diskModel p').IsClosedLift U ∧ _ at hspec
  obtain ⟨U, hUh, hUl, hUb, hUg, -⟩ := hspec
  have hhalf : ∀ w' : ℂ, w' ∈ diskHalfCylinder 1 ↔ 0 < w'.re := by
    intro w'; change diskLogRadius 1 < w'.re ↔ _; rw [diskProto_log_one]
  let u' : DiskSection 1 (ρ Q.m) :=
    { toFun := fun w' => ρ g ((P.diskModel p').toFun ⟨w'.1 + ⟨0, φ⟩, by
        rw [hhalf]; simpa using (hhalf _).1 w'.2⟩)
      equivariant := by
        intro w'
        have := (P.diskModel p').equivariant ⟨w'.1 + ⟨0, φ⟩, by
          rw [hhalf]; simpa using (hhalf _).1 w'.2⟩
        have e : ρ Q.m * ρ g = ρ g * ρ P.meridian := by rw [← map_mul, hm, map_mul]
        rw [← IsometryEquiv.mul_apply, e, IsometryEquiv.mul_apply, ← this]
        congr 2
        apply Subtype.ext
        simp only [diskAngularShift]; ring }
  have hset : {q : ℂ | q + (⟨0, φ⟩ : ℂ) ∈ diskHalfCylinder 1} = diskHalfCylinder 1 := by
    ext q; simp only [Set.mem_ofPred_eq, hhalf]; simp
  have hU' : IsKSHarmonicOn 𝓘(ℝ, ℂ) (diskHalfCylinder 1) (fun q => ρ g (U (q + ⟨0, φ⟩))) := by
    have := shellAux_harmonic_isometry (shellAux_harmonic_translate hUh ⟨0, φ⟩) (ρ g)
    rwa [hset] at this
  have hul' : u'.IsClosedLift (fun q => ρ g (U (q + ⟨0, φ⟩))) := by
    refine ⟨fun q => ?_, fun q hq => ?_⟩
    · change ρ g (U (q.1 + ⟨0, φ⟩)) = ρ g _
      rw [← hUl.1]
    · have e : ρ Q.m * ρ g = ρ g * ρ P.meridian := by rw [← map_mul, hm, map_mul]
      simp only
      rw [← IsometryEquiv.mul_apply, e, IsometryEquiv.mul_apply, ← hUl.2 _ (by simpa using hq)]
      congr 2; ring
  have hres := hH p hp u' _ hU' hul' ?_ ?_ w hw
  · rw [← hres]; simp only [huw]; rw [← hUl.1]
  · intro θ
    have a1 := hEq (x := (⟨0, θ⟩ : ℂ)) (by simp)
    simp only at a1 ⊢
    rw [a1, map_smulₛₗ k g, hUb (by simp [diskProto_log_one])]
    rfl
  · have hUg' : (P.diskModel p').HasSublogarithmicGrowth := hUg
    refine shellAux_c_sublog_rotate hUg' φ (ρ g) (fun q hq => ?_)
    rw [diskProto_ambient_eq u' ((hhalf q).2 hq),
      diskProto_ambient_eq (P.diskModel p') ((hhalf _).2 (by simpa using hq))]
end Geometry
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Crossing
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

/-- Logarithmic coordinate of `ζ` near `z`. -/
def shellAux_c_logCoord (z ζ : ℂ) : ℂ := -(starRingEnd ℂ) (Complex.log z + Complex.log (ζ / z))

theorem shellAux_c_logCoord_smooth {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (shellAux_c_logCoord z) z := by
  unfold shellAux_c_logCoord
  have h1 : ContDiffAt ℝ 1 (fun ζ : ℂ => Complex.log (ζ / z)) z := by
    have : ContDiffAt ℂ 1 (fun ζ : ℂ => Complex.log (ζ / z)) z :=
      ContDiffAt.comp z (g := Complex.log) (Complex.contDiffAt_log (by simp [div_self hz]))
        (contDiffAt_id.div_const z)
    exact this.restrict_scalars ℝ
  exact ((Complex.conjCLE.contDiff.contDiffAt).comp z (contDiffAt_const.add h1)).neg

theorem shellAux_c_chart_ne_zero (T : C.NormalTubes B) (b : B.crossings) (y : M)
    (hy : letI := T.ambientCharts; C.inclusion y ∈ (T.crossingChart b).chart.source) :
    letI := T.ambientCharts
    ((T.crossingChart b).chart (C.inclusion y)).1 ≠ 0 ∧
      ((T.crossingChart b).chart (C.inclusion y)).2 ≠ 0 := by
  let _ := T.ambientCharts
  have key : ∀ a : Bool, (if a then ((T.crossingChart b).chart (C.inclusion y)).2
      else ((T.crossingChart b).chart (C.inclusion y)).1) ≠ 0 := by
    intro a h0
    obtain ⟨j, hj⟩ := (T.crossingChart b).axis.surjective a
    have := ((T.crossingChart b).component_eq j ⟨C.inclusion y, hy⟩).2 (by rw [hj]; exact h0)
    exact poincareInclusionOff y j.1 this
  exact ⟨key false, key true⟩

theorem shellAux_c_crossing_lift (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] {ρ : G →* (Z ≃ᵢ Z)} {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) (x₀ : X)
    (hx₀ : letI := T.ambientCharts; C.inclusion (π x₀) ∈ (T.crossingChart b).chart.source) :
    letI := T.ambientCharts
    ∃ (g : G) (ω : X → ℂ × ℂ),
      ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ ω ∧
      ∀ᶠ x in 𝓝 x₀, C.inclusion (π x) ∈ (T.crossingChart b).chart.source ∧
        diskLogRadius (T.crossingChart b).firstRadius < (ω x).1.re ∧
        diskLogRadius (T.crossingChart b).secondRadius < (ω x).2.re ∧
        x = g • H.liftPoint (ω x) ∧
        (T.crossingChart b).chart (C.inclusion (π x)) =
          (ksLogPolarPoint (ω x).1.re (ω x).1.im, ksLogPolarPoint (ω x).2.re (ω x).2.im) := by
  let _ := T.ambientCharts
  have := T.ambientComplex
  have := T.ambientReal
  have hπc : Continuous π := hπ.continuous
  have hιc := shellAux_c_inclusion_continuous C
  set c := (T.crossingChart b).chart with hc
  obtain ⟨hz1, hz2⟩ := shellAux_c_chart_ne_zero T b (π x₀) hx₀
  set z₁ := (c (C.inclusion (π x₀))).1 with hz₁
  set z₂ := (c (C.inclusion (π x₀))).2 with hz₂
  let F : M → ℂ × ℂ := fun y => (shellAux_c_logCoord z₁ (c (C.inclusion y)).1,
    shellAux_c_logCoord z₂ (c (C.inclusion y)).2)
  have hFs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) 1 F (π x₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) 1 c (C.inclusion (π x₀)) := by
      have := ((T.crossingChart b).holo.contMDiffOn (n := 1) c.open_source).contMDiffAt
        (c.open_source.mem_nhds hx₀)
      exact this.restrictScalars ℝ
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) 1 C.inclusion (π x₀) :=
      (((poincareInclusionHolomorphic T).contMDiff (n := 1)).restrictScalars ℝ).contMDiffAt
    have h3 : ContDiffAt ℝ 1 (fun ζ : ℂ × ℂ => (shellAux_c_logCoord z₁ ζ.1,
        shellAux_c_logCoord z₂ ζ.2)) (c (C.inclusion (π x₀))) :=
      ((shellAux_c_logCoord_smooth hz1).comp _ contDiffAt_fst).prodMk
        ((shellAux_c_logCoord_smooth hz2).comp _ contDiffAt_snd)
    exact h3.contMDiffAt.comp (π x₀) (h1.comp (π x₀) h2)
  obtain ⟨V, hV, L, hL⟩ := shellAux_p_lip_source hFs
  let ω : X → ℂ × ℂ := fun x => F (π x)
  have hωc : ContinuousAt ω x₀ := ContinuousAt.comp (f := π) (g := F) hFs.continuousAt hπc.continuousAt
  have hpol : ∀ y : M, C.inclusion y ∈ c.source → c (C.inclusion y) =
      (ksLogPolarPoint (F y).1.re (F y).1.im, ksLogPolarPoint (F y).2.re (F y).2.im) := by
    intro y hy
    obtain ⟨h1, h2⟩ := shellAux_c_chart_ne_zero T b y hy
    exact Prod.ext (shellAux_p_polar_log hz1 h1).symm (shellAux_p_polar_log hz2 h2).symm
  have hrad : ∀ y : M, C.inclusion y ∈ c.source →
      diskLogRadius (T.crossingChart b).firstRadius < (F y).1.re ∧
      diskLogRadius (T.crossingChart b).secondRadius < (F y).2.re := by
    intro y hy
    have ht := c.map_source hy
    rw [hc, (T.crossingChart b).target_eq, ← hc, hpol y hy] at ht
    have h1 : ‖ksLogPolarPoint (F y).1.re (F y).1.im‖ < (T.crossingChart b).firstRadius := by
      simpa using ht.1
    have h2 : ‖ksLogPolarPoint (F y).2.re (F y).2.im‖ < (T.crossingChart b).secondRadius := by
      simpa using ht.2
    rw [shellAux_p_polar_norm] at h1 h2
    have aux : ∀ {r t : ℝ}, 0 < r → Real.exp (-t) < r → diskLogRadius r < t := by
      intro r t hr h
      rw [diskLogRadius, one_div, Real.log_inv]
      have := (Real.lt_log_iff_exp_lt hr).2 h
      linarith
    exact ⟨aux (T.crossingChart b).firstRadius_pos h1, aux (T.crossingChart b).secondRadius_pos h2⟩
  have hproj : ∀ y : M, C.inclusion y ∈ c.source → π (H.liftPoint (F y)) = y := by
    intro y hy
    apply shellAux_c_inclusion_injective C
    rw [H.projection_eq (F y) (hrad y hy).1 (hrad y hy).2, ← hpol y hy, ← hc, c.left_inv hy]
  obtain ⟨g, hg⟩ : ∃ g : G, g • H.liftPoint (ω x₀) = x₀ :=
    hπ.apply_eq_iff_mem_orbit.1 (hproj (π x₀) hx₀).symm
  refine ⟨g, ω, ⟨π ⁻¹' V, hπc.continuousAt hV, L, fun x hx y hy => hL _ hx.1 _ hy.1⟩, ?_⟩
  have hsrc : ∀ᶠ x in 𝓝 x₀, C.inclusion (π x) ∈ c.source :=
    (hιc.comp hπc).continuousAt (c.open_source.mem_nhds hx₀)
  have hlc : ContinuousAt (fun x => g • H.liftPoint (ω x)) x₀ := by
    have := hπ.toContinuousConstSMul
    have hD : IsOpen {w : ℂ × ℂ | diskLogRadius (T.crossingChart b).firstRadius < w.1.re ∧
         diskLogRadius (T.crossingChart b).secondRadius < w.2.re} :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
    have h1 : ContinuousAt H.liftPoint (ω x₀) :=
      H.continuous_lift.continuousAt (hD.mem_nhds (hrad (π x₀) hx₀))
    exact (ContinuousAt.comp (f := ω) (g := H.liftPoint) h1 hωc).const_smul g
  obtain ⟨W, hW, hWi⟩ : ∃ W ∈ 𝓝 x₀, Set.InjOn π W := by
    obtain ⟨e, he, hee⟩ := (IsQuotientCoveringMap.isLocalHomeomorph π G hπ) x₀
    exact ⟨e.source, e.open_source.mem_nhds he, by rw [hee]; exact e.injOn⟩
  have hlc' : ∀ᶠ x in 𝓝 x₀, g • H.liftPoint (ω x) ∈ W := by
    have h1 := hlc.tendsto
    rw [hg] at h1
    exact h1 hW
  filter_upwards [hsrc, hlc', hW] with x hx hx1 hx2
  refine ⟨hx, (hrad _ hx).1, (hrad _ hx).2, ?_, hpol _ hx⟩
  apply hWi hx2 hx1
  rw [hπ.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩]
  exact (hproj _ hx).symm

/-- The angular crossing model is Lipschitz. -/
theorem shellAux_c_value_lipschitz (T : C.NormalTubes B) {π : X → M}
    {Z : Type*} [MetricSpace Z] {ρ : G →* (Z ≃ᵢ Z)} {b : B.crossings}
    (H : PrototypeCrossingModel (π := π) (ρ := ρ) T b) : ∃ L : ℝ≥0, LipschitzWith L H.value := by
  set a₁ := Metric.translationLength (ρ H.meridian₁) / (2 * Real.pi)
  set a₂ := Metric.translationLength (ρ H.meridian₂) / (2 * Real.pi)
  refine ⟨⟨|a₁| + |a₂|, by positivity⟩, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
  change dist (H.angular (w.1.im, w.2.im)) (H.angular (w'.1.im, w'.2.im)) ≤ (|a₁| + |a₂|) * dist w w'
  have h1 : dist (H.angular (w.1.im, w.2.im)) (H.angular (w'.1.im, w.2.im)) = a₁ * |w.1.im - w'.1.im| := by
    rw [H.speed₁]; ring
  have h2 : dist (H.angular (w'.1.im, w.2.im)) (H.angular (w'.1.im, w'.2.im)) = a₂ * |w.2.im - w'.2.im| := by
    rw [H.speed₂]; ring
  have d1 : |w.1.im - w'.1.im| ≤ dist w w' :=
    (diskExhaustion_imDist w.1 w'.1).trans (le_max_left _ _)
  have d2 : |w.2.im - w'.2.im| ≤ dist w w' :=
    (diskExhaustion_imDist w.2 w'.2).trans (le_max_right _ _)
  calc _ ≤ _ := dist_triangle _ (H.angular (w'.1.im, w.2.im)) _
    _ ≤ |a₁| * dist w w' + |a₂| * dist w w' := by
      rw [h1, h2]
      gcongr
      · exact le_abs_self _
      · exact le_abs_self _
    _ = _ := by ring
end Crossing
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section TubeMem
variable {A : Type} [TopologicalSpace A] [ChartedSpace (ℂ × ℂ) A] {D : Set A} [ChartedSpace ℂ D]

theorem shellAux_c_mem_region (T : UnitaryNormalTube D) {a b : D} {ζ : ℂ} (hb : b ∈ T.base a)
    (hζ : ‖ζ‖ < 1) : T.extendedChart a (b, ζ) ∈ (T.region : Set A) := by
  rw [shellAux_g_ext_eq_prod T hb hζ]
  have h := (T.productChart a).map_source (shellAux_g_prod_source T hb hζ)
  rw [T.target_eq] at h
  obtain ⟨t, ht, -⟩ := h
  rw [← ht]; exact t.2

theorem shellAux_c_mem_closedRegion (T : UnitaryNormalTube D) {a b : D} {ζ : ℂ} (hb : b ∈ T.base a)
    (hζ : ‖ζ‖ ≤ 1) : T.extendedChart a (b, ζ) ∈ T.closedRegion :=
  Set.mem_iUnion.2 ⟨a, (b, ζ), ⟨hb, by simpa using hζ⟩, rfl⟩

theorem shellAux_c_mem_radius (T : UnitaryNormalTube D) {a b : D} {ζ : ℂ} (hb : b ∈ T.base a)
    (hζ : ‖ζ‖ < 1) {s : ℝ} (hs : ‖ζ‖ < s) : T.extendedChart a (b, ζ) ∈ T.radiusRegion s := by
  rw [shellAux_g_ext_eq_prod T hb hζ]
  exact Set.mem_iUnion.2 ⟨a, (b, ζ), ⟨hb, by simpa using hζ, by simpa using hs⟩, rfl⟩

theorem shellAux_c_radius_subset (T : UnitaryNormalTube D) (s : ℝ) :
    T.radiusRegion s ⊆ T.openRegionAtRadius s := by
  intro y hy
  obtain ⟨a, ⟨b, ζ⟩, ⟨hb, hζ, hs⟩, rfl⟩ := Set.mem_iUnion.1 hy
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  have hsrc := shellAux_g_prod_source T hb hζ'
  refine Set.mem_iUnion.2 ⟨a, (T.productChart a).map_source hsrc, ?_⟩
  change ‖((T.productChart a).symm (T.productChart a (b, ζ))).2‖ < s
  rw [(T.productChart a).left_inv hsrc]; simpa using hs

theorem shellAux_c_openRegion_closed (T : UnitaryNormalTube D) {s : ℝ} {y : A}
    (hy : y ∈ T.openRegionAtRadius s) : y ∈ T.closedRegion := by
  obtain ⟨x, b, hb, z, hz, -, rfl⟩ := shellAux_g_openRegion T hy
  exact shellAux_c_mem_closedRegion T hb hz.le
end TubeMem

section Crossing
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

/-- In a crossing chart, away from the tube of the other branch, membership in the tube union is
smallness of the normal coordinate. -/
theorem shellAux_c_normal_small (T : C.NormalTubes B) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {b : B.crossings} {j : Fin B.numComponents} (hbj : b.1 ∈ B.component j) {y : M}
    (hy : letI := T.ambientCharts; C.inclusion y ∈ (T.crossingChart b).chart.source)
    (hyO : y ∈ T.openTubeUnion s)
    (ht : letI := T.ambientCharts
      s < ‖if (T.crossingChart b).axis ⟨j, hbj⟩ then ((T.crossingChart b).chart (C.inclusion y)).1
        else ((T.crossingChart b).chart (C.inclusion y)).2‖) :
    letI := T.ambientCharts
    ‖if (T.crossingChart b).axis ⟨j, hbj⟩ then ((T.crossingChart b).chart (C.inclusion y)).2
        else ((T.crossingChart b).chart (C.inclusion y)).1‖ < s := by
  let _ := T.ambientCharts; let _ := T.componentCharts
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show C.inclusion y ∈ ⋃ i, (T.tube i).openRegionAtRadius s from hyO)
  have hbi : b.1 ∈ B.component i := by
    by_contra h
    exact Set.disjoint_left.1 (T.crossing_tube_disjoint b i h)
      (shellAux_c_openRegion_closed (T.tube i) hi) hy
  have hrd := (QPCompactification.NormalTubes.crossingChart_radialDisks T b s hs hs1).1 ⟨i, hbi⟩
  have hmem : C.inclusion y ∈ (T.tube i).openRegionAtRadius s ∩ (T.crossingChart b).chart.source :=
    ⟨hi, hy⟩
  rw [show (T.tube i).openRegionAtRadius s ∩ (T.crossingChart b).chart.source = _ from hrd] at hmem
  have h2 := hmem.2
  by_cases hax : (T.crossingChart b).axis ⟨i, hbi⟩ = (T.crossingChart b).axis ⟨j, hbj⟩
  · rw [hax] at h2; exact h2
  · exfalso
    have hne : (T.crossingChart b).axis ⟨i, hbi⟩ = !(T.crossingChart b).axis ⟨j, hbj⟩ := by
      revert hax
      cases (T.crossingChart b).axis ⟨i, hbi⟩ <;> cases (T.crossingChart b).axis ⟨j, hbj⟩ <;> simp
    rw [hne] at h2
    revert h2 ht
    cases (T.crossingChart b).axis ⟨j, hbj⟩
    · intro h1 h2; exact absurd h2 (not_lt.2 (by simpa using h1.le))
    · intro h1 h2; exact absurd h2 (not_lt.2 (by simpa using h1.le))

/-- The wing formula, transported to an arbitrary point over the crossing chart. -/
theorem shellAux_c_wing (T : C.NormalTubes B) {π : X → M}
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} (V : PrototypeSectionData (π := π) T k) {b : B.crossings}
    {j : Fin B.numComponents} (hbj : b.1 ∈ B.component j) {x : X} {g : G} {w : ℂ × ℂ}
    (hx : x = g • (V.crossing b).liftPoint w)
    (h1 : letI := T.ambientCharts; diskLogRadius (T.crossingChart b).firstRadius < w.1.re)
    (h2 : letI := T.ambientCharts; diskLogRadius (T.crossingChart b).secondRadius < w.2.re)
    (hr : letI := T.ambientCharts
      prototypeTangentialRadius T b ((T.crossingChart b).axis ⟨j, hbj⟩) w ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hn : letI := T.ambientCharts
      (if (T.crossingChart b).axis ⟨j, hbj⟩ then Real.exp (-w.2.re) else Real.exp (-w.1.re)) <
        V.modelRadius) :
    letI := T.ambientCharts
    ∃ (P : PrototypeNormalChart (π := π) T k) (p : P.base) (u : diskHalfCylinder 1) (g' : G),
      P.component = j ∧ x = g' • P.liftPoint p u.1 ∧
      V.joined x = catZeroGeodesic (ρ g ((V.crossing b).value w))
        (ρ g' ((P.diskModel p).toFun u))
        (V.χ (prototypeTangentialRadius T b ((T.crossingChart b).axis ⟨j, hbj⟩) w)) := by
  let _ := T.ambientCharts
  obtain ⟨P, -, p, u, g', ⟨j', hj', hax⟩, hl, hJ⟩ := V.crossing_wing b w _ h1 h2 hr hn
  refine ⟨P, p, u, g * g', ?_, ?_, ?_⟩
  · rw [← hj']
    exact congrArg Subtype.val ((T.crossingChart b).axis.injective hax)
  · rw [hx, hl, mul_smul]
  · rw [hx, map_smulₛₗ V.joined g, hJ]
    change ρ g (catZeroGeodesic _ _ _) = _
    rw [map_mul, IsometryEquiv.mul_apply]
    exact Metric.catZeroGeodesic_isometryEquiv (ρ g) _ _ _
end Crossing
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Joined
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

/-- The harmonic normal model in a lift patch, Lipschitz near the centre, and its identification
with every prototype chart. -/
theorem shellAux_c_patch_model (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hss : PrototypePeripheralSemisimple T π ρ) {j : Fin B.numComponents} {x₀ : X}
    (Q : ShellLiftPatch T π G j x₀) :
    ∃ J : X → Z, ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ J ∧
      ∀ᶠ x in 𝓝 x₀, ∀ (P : PrototypeNormalChart (π := π) T k), P.component = j →
        ∀ (p' : P.base) (u : diskHalfCylinder 1) (g : G), x = g • P.liftPoint p' u.1 →
          ρ g ((P.diskModel p').toFun u) = J x := by
  have hπc : Continuous π := hπ.continuous
  have hδ := Q.δ_pos
  have hopen : IsOpen (Q.N ×ˢ {w : ℂ | -Q.δ < w.re}) :=
    Q.isOpen_N.prod (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨H, hH, hHL⟩ := shellAux_dirichlet_family (shellAux_c_semisimple T hss Q) Q.isOpen_N hδ
    (κ := fun q => k (Q.lift q))
    (fun p hp w hw => by
      change k (Q.lift (p, w + ⟨0, 2 * Real.pi⟩)) = _
      rw [Q.lift_shift p hp w hw, map_smulₛₗ k Q.m]; rfl)
    (by
      intro q hq
      obtain ⟨U, hU, L, hL⟩ := Q.lift_lip q hq
      obtain ⟨W, hW, K, -, hK⟩ := hk (Q.lift q)
      have hc : ContinuousAt Q.lift q := Q.lift_cont.continuousAt (hopen.mem_nhds hq)
      refine ⟨U ∩ Q.lift ⁻¹' W, Filter.inter_mem hU (hc hW), K * L,
        LipschitzOnWith.of_dist_le_mul ?_⟩
      rintro q₁ ⟨h1, h1'⟩ q₂ ⟨h2, h2'⟩
      calc _ ≤ _ := hK _ h1' _ h2'
        _ ≤ K * (L * dist q₁ q₂) := by gcongr; exact hL _ h1 _ h2
        _ = _ := by push_cast; ring)
  obtain ⟨U₀, hU₀, L₀, hc1, hc2⟩ := Q.coord_spec
  have hφ : ContinuousAt (fun x => chartAt E (π x₀) (π x)) x₀ :=
    ((chartAt E (π x₀)).continuousAt (mem_chart_source E (π x₀))).comp hπc.continuousAt
  have h0 := hc1 x₀ (mem_of_mem_nhds hU₀)
  refine ⟨fun x => H (Q.coord x), shellAux_c_lip_comp hφ
    ⟨U₀, hU₀, L₀, fun x hx y hy => hc2 x hx.1 y hy.1⟩ (hHL _ h0.1 _ h0.2.1), ?_⟩
  filter_upwards [hU₀] with x hx P hP p' u g h
  obtain ⟨a1, a2, a3⟩ := hc1 x hx
  exact shellAux_c_identify T hπ Q hH P hP p' u g a1 a2 (a3.trans h)

/-- A point of a prototype chart lies in the open tube of its component. -/
theorem shellAux_c_chart_region (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} (P : PrototypeNormalChart (π := π) T k) (p' : P.base)
    (u : diskHalfCylinder 1) (g : G) :
    letI := T.ambientCharts; letI := T.componentCharts P.component
    C.inclusion (π (g • P.liftPoint p' u.1)) ∈ ((T.tube P.component).region : Set C.analyticSpace) := by
  let _ := T.ambientCharts; let _ := T.componentCharts P.component
  have hu : 0 < u.1.re := by simpa [diskHalfCylinder, diskProto_log_one] using u.2
  obtain ⟨hb, he⟩ := P.projection_eq p' u.1 (by rw [diskProto_log_one]; exact hu.le)
  rw [hπ.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩, he]
  refine shellAux_c_mem_region _ hb ?_
  rw [shellAux_p_polar_norm]
  exact (Real.exp_lt_exp.2 (show -u.1.re < 0 by linarith)).trans_eq Real.exp_zero

/-- Case of a point outside all crossing charts. -/
theorem shellAux_c_joined_away (T : C.NormalTubes B) {π : X → M} (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} (V : PrototypeSectionData (π := π) T k)
    (hs : 0 < V.modelRadius) (hs4 : V.modelRadius ≤ 1 / 4) {j : Fin B.numComponents} {x₀ : X}
    (hreg : letI := T.ambientCharts; letI := T.componentCharts j
      C.inclusion (π x₀) ∈ (T.tube j).radiusRegion (2 * V.modelRadius))
    (hA : letI := T.ambientCharts
      ∀ b : B.crossings, C.inclusion (π x₀) ∉ (T.crossingChart b).chart.source)
    {J : X → Z} (hJ : ∀ᶠ x in 𝓝 x₀, ∀ (P : PrototypeNormalChart (π := π) T k), P.component = j →
        ∀ (p' : P.base) (u : diskHalfCylinder 1) (g : G), x = g • P.liftPoint p' u.1 →
          ρ g ((P.diskModel p').toFun u) = J x) :
    ∀ᶠ x in 𝓝 x₀, π x ∈ T.openTubeUnion V.modelRadius → V.joined x = J x := by
  let _ := T.ambientCharts; let _ := T.componentCharts
  have hcont : Continuous fun x => C.inclusion (π x) :=
    (shellAux_c_inclusion_continuous C).comp hπ.continuous
  have h2s := V.model_small_crossing
  have hav := hcont.continuousAt.eventually (shellAux_crossing_avoid T (j := j)
    (s := 2 * V.modelRadius) (by linarith) (by linarith)
    (fun b => ⟨by linarith [(h2s b).1], by linarith [(h2s b).2]⟩) hA)
  have hrg : ∀ᶠ x in 𝓝 x₀, C.inclusion (π x) ∈ (T.tube j).radiusRegion (2 * V.modelRadius) :=
    hcont.continuousAt ((shellAux_g_radius_open (T.tube j) _).mem_nhds hreg)
  filter_upwards [hJ, hav, hrg] with x hJx havx hrx hxO
  have hrj : C.inclusion (π x) ∈ ((T.tube j).region : Set C.analyticSpace) := by
    obtain ⟨a, b, hb, z, hz, -, h⟩ := shellAux_g_openRegion (T.tube j) (shellAux_c_radius_subset _ _ hrx)
    rw [h]; exact shellAux_c_mem_region _ hb hz
  by_cases hb : ∃ b : B.crossings, C.inclusion (π x) ∈ (T.crossingChart b).chart.source
  · obtain ⟨b, hb⟩ := hb
    have hbj : b.1 ∈ B.component j := by
      by_contra h
      exact Set.disjoint_left.1 (T.crossing_tube_disjoint b j h)
        (shellAux_c_openRegion_closed _ (shellAux_c_radius_subset _ _ hrx)) hb
    have hratio := havx b hbj hb (shellAux_c_radius_subset _ _ hrx)
    have hR1 := (T.crossingChart b).firstRadius_pos
    have hR2 := (T.crossingChart b).secondRadius_pos
    have hsm := h2s b
    have ht : V.modelRadius < ‖if (T.crossingChart b).axis ⟨j, hbj⟩ then
        ((T.crossingChart b).chart (C.inclusion (π x))).1
        else ((T.crossingChart b).chart (C.inclusion (π x))).2‖ := by
      revert hratio
      cases (T.crossingChart b).axis ⟨j, hbj⟩
      · intro h
        have h : 3 / 4 < ‖((T.crossingChart b).chart (C.inclusion (π x))).2‖ /
          (T.crossingChart b).secondRadius := by simpa using h
        rw [lt_div_iff₀ hR2] at h
        have : V.modelRadius < ‖((T.crossingChart b).chart (C.inclusion (π x))).2‖ := by
          linarith [hsm.2]
        simpa using this
      · intro h
        have h : 3 / 4 < ‖((T.crossingChart b).chart (C.inclusion (π x))).1‖ /
          (T.crossingChart b).firstRadius := by simpa using h
        rw [lt_div_iff₀ hR1] at h
        have : V.modelRadius < ‖((T.crossingChart b).chart (C.inclusion (π x))).1‖ := by
          linarith [hsm.1]
        simpa using this
    have hn := shellAux_c_normal_small T hs (by linarith) hbj hb hxO ht
    obtain ⟨g, ω, -, hω⟩ := shellAux_c_crossing_lift T hπ (V.crossing b) x hb
    obtain ⟨-, w1, w2, hxg, hcw⟩ := hω.self_of_nhds
    have htgt := (T.crossingChart b).chart.map_source hb
    rw [(T.crossingChart b).target_eq] at htgt
    have t1 : ‖((T.crossingChart b).chart (C.inclusion (π x))).1‖ < (T.crossingChart b).firstRadius := by
      simpa using htgt.1
    have t2 : ‖((T.crossingChart b).chart (C.inclusion (π x))).2‖ < (T.crossingChart b).secondRadius := by
      simpa using htgt.2
    have n1 : ‖((T.crossingChart b).chart (C.inclusion (π x))).1‖ = Real.exp (-(ω x).1.re) := by
      rw [hcw, shellAux_p_polar_norm]
    have n2 : ‖((T.crossingChart b).chart (C.inclusion (π x))).2‖ = Real.exp (-(ω x).2.re) := by
      rw [hcw, shellAux_p_polar_norm]
    have hr34 : 3 / 4 < prototypeTangentialRadius T b ((T.crossingChart b).axis ⟨j, hbj⟩) (ω x) ∧
        prototypeTangentialRadius T b ((T.crossingChart b).axis ⟨j, hbj⟩) (ω x) < 1 := by
      revert hratio
      unfold prototypeTangentialRadius
      cases (T.crossingChart b).axis ⟨j, hbj⟩
      · intro h
        simp only [Bool.false_eq_true, ite_false] at h ⊢
        rw [n2] at h t2
        exact ⟨h, (div_lt_one hR2).2 t2⟩
      · intro h
        simp only [ite_true] at h ⊢
        rw [n1] at h t1
        exact ⟨h, (div_lt_one hR1).2 t1⟩
    obtain ⟨P, p, u, g', hPj, hxg', hjo⟩ := shellAux_c_wing T V hbj hxg w1 w2
      ⟨by linarith [hr34.1], hr34.2⟩ (by
        revert hn
        cases (T.crossingChart b).axis ⟨j, hbj⟩
        · intro h; simp only [Bool.false_eq_true, ite_false] at h ⊢; rwa [n1] at h
        · intro h; simp only [ite_true] at h ⊢; rwa [n2] at h)
    rw [hjo, V.χ_one _ hr34.1.le, catZeroGeodesic_one]
    exact hJx P hPj p u g' hxg'
  · obtain ⟨P, -, p', u, g, hxg, hjo⟩ := V.away_model x (fun b h => hb ⟨b, h⟩) hxO
    have hPj : P.component = j := by
      by_contra hne
      have h1 := shellAux_c_chart_region T hπ P p' u g
      rw [← hxg] at h1
      obtain ⟨b, hb'⟩ := Set.mem_iUnion.1 (T.tube_overlap P.component j hne ⟨h1, hrj⟩)
      exact hb ⟨b.1, hb'⟩
    rw [hjo]; exact hJx P hPj p' u g hxg
end Joined
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Joined
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

theorem shellAux_c_tangential_smooth (T : C.NormalTubes B) (b : B.crossings) (a : Bool)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (w : ℂ × ℂ) :
    ∃ U ∈ 𝓝 w, ∃ L : ℝ≥0, LipschitzOnWith L (fun w => χ (prototypeTangentialRadius T b a w)) U := by
  have h1 : ContDiff ℝ 1 (fun w : ℂ × ℂ => χ (prototypeTangentialRadius T b a w)) := by
    refine (hχ.of_le (by exact_mod_cast le_top)).comp ?_
    have e1 : ContDiff ℝ 1 (fun w : ℂ × ℂ => w.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
    have e2 : ContDiff ℝ 1 (fun w : ℂ × ℂ => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
    unfold prototypeTangentialRadius
    cases a
    · simpa using (Real.contDiff_exp.comp e2.neg).div_const _
    · simpa using (Real.contDiff_exp.comp e1.neg).div_const _
  obtain ⟨K, t, ht, hK⟩ := h1.contDiffAt.exists_lipschitzOnWith (x := w)
  exact ⟨t, ht, K, hK⟩

/-- Case of a point inside a crossing chart. -/
theorem shellAux_c_joined_crossing (T : C.NormalTubes B) {π : X → M}
    (hπ : IsQuotientCoveringMap π G)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)}
    {k : FlatBundleSection ρ X} (V : PrototypeSectionData (π := π) T k)
    (hs : 0 < V.modelRadius) (hs4 : V.modelRadius ≤ 1 / 4) {j : Fin B.numComponents} {x₀ : X}
    (hreg : letI := T.ambientCharts; letI := T.componentCharts j
      ∀ σ, V.modelRadius < σ → σ ≤ 1 → C.inclusion (π x₀) ∈ (T.tube j).radiusRegion σ)
    {b : B.crossings}
    (hb : letI := T.ambientCharts; C.inclusion (π x₀) ∈ (T.crossingChart b).chart.source)
    {J : X → Z} (hJL : ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ J)
    (hJ : ∀ᶠ x in 𝓝 x₀, ∀ (P : PrototypeNormalChart (π := π) T k), P.component = j →
        ∀ (p' : P.base) (u : diskHalfCylinder 1) (g : G), x = g • P.liftPoint p' u.1 →
          ρ g ((P.diskModel p').toFun u) = J x) :
    ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ {x | π x ∈ T.openTubeUnion V.modelRadius}
      V.joined := by
  let _ := T.ambientCharts; let _ := T.componentCharts
  have hπc : Continuous π := hπ.continuous
  have hcont : Continuous fun x => C.inclusion (π x) :=
    (shellAux_c_inclusion_continuous C).comp hπc
  have hφ : ContinuousAt (fun x => chartAt E (π x₀) (π x)) x₀ :=
    ((chartAt E (π x₀)).continuousAt (mem_chart_source E (π x₀))).comp hπc.continuousAt
  have hsm := V.model_small_crossing b
  have hR1 := (T.crossingChart b).firstRadius_pos
  have hR2 := (T.crossingChart b).secondRadius_pos
  have hbj : b.1 ∈ B.component j := by
    by_contra h
    exact Set.disjoint_left.1 (T.crossing_tube_disjoint b j h)
      (shellAux_c_openRegion_closed _ (shellAux_c_radius_subset _ _ (hreg 1 (by linarith) le_rfl))) hb
  obtain ⟨g, ω, hωL, hωe⟩ := shellAux_c_crossing_lift T hπ (V.crossing b) x₀ hb
  obtain ⟨L, hL⟩ := shellAux_c_value_lipschitz T (V.crossing b)
  have hval : ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ
      (fun x => ρ g ((V.crossing b).value (ω x))) :=
    shellAux_c_lip_comp (h := fun w => ρ g ((V.crossing b).value w)) hφ hωL
      ⟨Set.univ, Filter.univ_mem, L, fun w _ w' _ => by
        rw [(ρ g).edist_eq]; exact hL w w'⟩
  -- the core formula
  have hcore : ∀ x, C.inclusion (π x) ∈ (T.crossingChart b).chart.source →
      x = g • (V.crossing b).liftPoint (ω x) → π x ∈ T.openTubeUnion V.modelRadius →
      Real.exp (-(ω x).1.re) ≤ (T.crossingChart b).firstRadius / 2 →
      Real.exp (-(ω x).2.re) ≤ (T.crossingChart b).secondRadius / 2 →
      V.joined x = ρ g ((V.crossing b).value (ω x)) := by
    intro x _ hxg hxO h1 h2
    have hpp : π ((V.crossing b).liftPoint (ω x)) = π x := by
      conv_rhs => rw [hxg]
      exact (hπ.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).symm
    have := V.crossing_core b (ω x) h1 h2 (by rw [hpp]; exact hxO)
    conv_lhs => rw [hxg]
    rw [map_smulₛₗ V.joined g, this]; rfl
  set c := (T.crossingChart b).chart with hc
  have hcc : ContinuousAt (fun x => c (C.inclusion (π x))) x₀ :=
    ContinuousAt.comp (f := fun x => C.inclusion (π x)) (g := c) (c.continuousAt hb) hcont.continuousAt
  have hc1 : ContinuousAt (fun x => ‖(c (C.inclusion (π x))).1‖) x₀ := hcc.fst.norm
  have hc2 : ContinuousAt (fun x => ‖(c (C.inclusion (π x))).2‖) x₀ := hcc.snd.norm
  -- normal coordinate at the centre
  have hnorm0 : ∀ σ, V.modelRadius < σ → σ ≤ 1 → ‖if (T.crossingChart b).axis ⟨j, hbj⟩ then
      (c (C.inclusion (π x₀))).2 else (c (C.inclusion (π x₀))).1‖ < σ := fun σ h1 h2 =>
    (T.crossing_radius b ⟨j, hbj⟩ σ (by linarith) h2 _ hb).1 (hreg σ h1 h2)
  -- final wing/core comparison along one branch
  have main : ∀ (tn nm : X → ℝ) (Rt : ℝ), ContinuousAt tn x₀ → ContinuousAt nm x₀ →
      V.modelRadius < Rt / 2 →
      (∀ x, tn x = ‖if (T.crossingChart b).axis ⟨j, hbj⟩ then (c (C.inclusion (π x))).1
        else (c (C.inclusion (π x))).2‖) →
      (∀ x, nm x = ‖if (T.crossingChart b).axis ⟨j, hbj⟩ then (c (C.inclusion (π x))).2
        else (c (C.inclusion (π x))).1‖) →
      (∀ᶠ x in 𝓝 x₀, tn x ≤ Rt / 2 → Real.exp (-(ω x).1.re) ≤ (T.crossingChart b).firstRadius / 2 ∧
        Real.exp (-(ω x).2.re) ≤ (T.crossingChart b).secondRadius / 2) →
      (∀ᶠ x in 𝓝 x₀, prototypeTangentialRadius T b ((T.crossingChart b).axis ⟨j, hbj⟩) (ω x) =
        tn x / Rt ∧ tn x < Rt ∧
        (if (T.crossingChart b).axis ⟨j, hbj⟩ then Real.exp (-(ω x).2.re)
          else Real.exp (-(ω x).1.re)) = nm x) →
      ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ {x | π x ∈ T.openTubeUnion V.modelRadius}
        V.joined := by
    intro tn nm Rt htc hnc hRt htn hnm hcr hwr
    by_cases ht : tn x₀ < Rt / 2
    · refine shellAux_c_lip_congr (shellAux_c_lip_mono hval (Set.subset_univ _)) ?_
      filter_upwards [hωe, hcr, htc.eventually_lt_const ht] with x hx hx1 hx2 hxO
      exact hcore x hx.1 hx.2.2.2.1 hxO (hx1 hx2.le).1 (hx1 hx2.le).2
    · have ht' : V.modelRadius < tn x₀ := by linarith [not_lt.1 ht]
      have hη : ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ
          (fun x => V.χ (prototypeTangentialRadius T b ((T.crossingChart b).axis ⟨j, hbj⟩) (ω x))) :=
        shellAux_c_lip_comp (h := fun w => V.χ (prototypeTangentialRadius T b
          ((T.crossingChart b).axis ⟨j, hbj⟩) w)) hφ hωL
          (shellAux_c_tangential_smooth T b _ V.χ_smooth (ω x₀))
      refine shellAux_c_lip_congr (shellAux_c_lip_mono (shellAux_c_lip_interpolate hφ hval hJL hη
        (fun x => V.χ_range _)) (Set.subset_univ _)) ?_
      filter_upwards [hωe, hcr, hwr, htc.eventually_const_lt ht', hJ] with x hx hx1 hx2 hx3 hx4 hxO
      by_cases hle : tn x ≤ Rt / 2
      · rw [V.χ_zero, catZeroGeodesic_zero]
        · exact hcore x hx.1 hx.2.2.2.1 hxO (hx1 hle).1 (hx1 hle).2
        · rw [hx2.1, div_le_iff₀ (by linarith)]; linarith
      · have hn := shellAux_c_normal_small T hs (by linarith) hbj hx.1 hxO (by rw [htn] at hx3; exact hx3)
        rw [← hnm] at hn
        have hRt0 : 0 < Rt := by linarith
        obtain ⟨P, p, u, g', hPj, hxg', hjo⟩ := shellAux_c_wing T V hbj hx.2.2.2.1 hx.2.1 hx.2.2.1
          (by rw [hx2.1]
              exact ⟨by rw [lt_div_iff₀ hRt0]; linarith [not_le.1 hle], (div_lt_one hRt0).2 hx2.2.1⟩)
          (by rw [hx2.2.2]; exact hn)
        rw [hjo, hx4 P hPj p u g' hxg']
  have hEv : ∀ᶠ x in 𝓝 x₀, ‖(c (C.inclusion (π x))).1‖ = Real.exp (-(ω x).1.re) ∧
      ‖(c (C.inclusion (π x))).2‖ = Real.exp (-(ω x).2.re) ∧
      ‖(c (C.inclusion (π x))).1‖ < (T.crossingChart b).firstRadius ∧
      ‖(c (C.inclusion (π x))).2‖ < (T.crossingChart b).secondRadius := by
    filter_upwards [hωe] with x hx
    have htgt := c.map_source hx.1
    rw [hc, (T.crossingChart b).target_eq, ← hc] at htgt
    refine ⟨?_, ?_, by simpa using htgt.1, by simpa using htgt.2⟩
    · rw [hx.2.2.2.2, shellAux_p_polar_norm]
    · rw [hx.2.2.2.2, shellAux_p_polar_norm]
  revert main hnorm0
  unfold prototypeTangentialRadius
  cases (T.crossingChart b).axis ⟨j, hbj⟩
  · intro hnorm0 main
    simp only [Bool.false_eq_true, ite_false] at hnorm0 main
    have h0 := hnorm0 (min 1 ((T.crossingChart b).firstRadius / 2))
      (lt_min (by linarith) hsm.1) (min_le_left _ _)
    refine main (fun x => ‖(c (C.inclusion (π x))).2‖) (fun x => ‖(c (C.inclusion (π x))).1‖)
      (T.crossingChart b).secondRadius hc2 hc1 hsm.2 (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · filter_upwards [hEv, hc1.eventually_lt_const (h0.trans_le (min_le_right _ _))] with x hx hx1 hx2
      rw [← hx.1, ← hx.2.1]; exact ⟨hx1.le, hx2⟩
    · filter_upwards [hEv] with x hx
      rw [← hx.1, ← hx.2.1]; exact ⟨rfl, hx.2.2.2, rfl⟩
  · intro hnorm0 main
    simp only [ite_true] at hnorm0 main
    have h0 := hnorm0 (min 1 ((T.crossingChart b).secondRadius / 2))
      (lt_min (by linarith) hsm.2) (min_le_left _ _)
    refine main (fun x => ‖(c (C.inclusion (π x))).1‖) (fun x => ‖(c (C.inclusion (π x))).2‖)
      (T.crossingChart b).firstRadius hc1 hc2 hsm.1 (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · filter_upwards [hEv, hc2.eventually_lt_const (h0.trans_le (min_le_right _ _))] with x hx hx1 hx2
      rw [← hx.1, ← hx.2.1]; exact ⟨hx2, hx1.le⟩
    · filter_upwards [hEv] with x hx
      rw [← hx.1, ← hx.2.1]; exact ⟨rfl, hx.2.2.1, rfl⟩
end Joined
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Final
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ⊤ M] [ConnectedSpace M]
  {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
  {B : C.SNCBoundary} {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

theorem shellAux_c_joined_lip (T : C.NormalTubes B) {π : X → M}
    (hπ : IsQuotientCoveringMap π G) {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)} {k : FlatBundleSection ρ X}
    (hk : PrototypeLocallyLipschitz E π (k : X → Z)) (hss : PrototypePeripheralSemisimple T π ρ)
    (V : PrototypeSectionData (π := π) T k) (x₀ : X) :
    ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ {x | π x ∈ T.openTubeUnion V.modelRadius}
      V.joined := by
  let _ := T.ambientCharts; let _ := T.componentCharts
  have hπc : Continuous π := hπ.continuous
  have hs : 0 < V.modelRadius := V.inner_pos.trans V.inner_small
  have hs4 : V.modelRadius ≤ 1 / 4 := V.model_small
  by_cases hcl : x₀ ∈ closure {x | π x ∈ T.openTubeUnion V.modelRadius}
  · have hy : π x₀ ∈ closure (T.openTubeUnion V.modelRadius) :=
      map_mem_closure hπc hcl (fun x hx => hx)
    obtain ⟨j, β, z, hz, hzs, hxe, hβ⟩ := shellAux_closure_tube T hs (by linarith)
      (fun b => ⟨by linarith [(V.model_small_crossing b).1, (T.crossingChart b).firstRadius_pos],
        by linarith [(V.model_small_crossing b).2, (T.crossingChart b).secondRadius_pos]⟩) hy
    obtain ⟨Q⟩ := shellAux_exists_patch T hπ β z hz (by linarith) hβ hxe
    obtain ⟨J, hJL, hJ⟩ := shellAux_c_patch_model T hπ hk hss Q
    have hreg : ∀ σ, V.modelRadius < σ → σ ≤ 1 →
        C.inclusion (π x₀) ∈ (T.tube j).radiusRegion σ := by
      intro σ h1 _
      rw [hxe]
      exact shellAux_c_mem_radius _ ((T.tube j).base_mem β) (by linarith) (by linarith)
    by_cases hA : ∀ b : B.crossings, C.inclusion (π x₀) ∉ (T.crossingChart b).chart.source
    · refine shellAux_c_lip_congr (shellAux_c_lip_mono hJL (Set.subset_univ _)) ?_
      exact shellAux_c_joined_away T hπ V hs hs4 (hreg _ (by linarith) (by linarith)) hA hJ
    · push Not at hA
      obtain ⟨b, hb⟩ := hA
      exact shellAux_c_joined_crossing T hπ V hs hs4 hreg hb hJL hJ
  · refine ⟨(closure {x | π x ∈ T.openTubeUnion V.modelRadius})ᶜ,
      isClosed_closure.isOpen_compl.mem_nhds hcl, 0, ?_⟩
    rintro x ⟨hx, hxO⟩
    exact (hx (subset_closure hxO)).elim

theorem shellAux_prototype_locallyLipschitz (T : C.NormalTubes B) {π : X → M}
    (hπ : IsQuotientCoveringMap π G) {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {ρ : G →* (Z ≃ᵢ Z)} {k : FlatBundleSection ρ X}
    (hk : PrototypeLocallyLipschitz E π (k : X → Z)) (hss : PrototypePeripheralSemisimple T π ρ)
    (V : PrototypeSectionData (π := π) T k) :
    PrototypeLocallyLipschitz E π (prototypeSection T k V : X → Z) := by
  intro x₀
  have hπc : Continuous π := hπ.continuous
  have hsrc : π ⁻¹' (chartAt E (π x₀)).source ∈ 𝓝 x₀ :=
    hπc.continuousAt ((chartAt E (π x₀)).open_source.mem_nhds (mem_chart_source E (π x₀)))
  have hφ : ContinuousAt (fun x => chartAt E (π x₀) (π x)) x₀ :=
    ((chartAt E (π x₀)).continuousAt (mem_chart_source E (π x₀))).comp hπc.continuousAt
  have hkL : ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ (k : X → Z) := by
    obtain ⟨U, hU, L, -, h⟩ := hk x₀
    exact ⟨U, hU, L, fun x hx y hy => h x hx.1 y hy.1⟩
  have hηL : ShellLipNear (fun x => chartAt E (π x₀) (π x)) x₀ Set.univ
      (fun x => V.cutoff (π x)) := by
    obtain ⟨U, hU, L, h⟩ := shellAux_p_lip_source (E := E) (V := ℝ) (f := V.cutoff) (y := π x₀)
      ((V.cutoff_smooth.of_le (by exact_mod_cast le_top)).contMDiffAt)
    exact ⟨π ⁻¹' U, hπc.continuousAt hU, L, fun x hx y hy => h _ hx.1 _ hy.1⟩
  have hO : ∀ x, x ∉ {x | π x ∈ T.openTubeUnion V.modelRadius} → V.cutoff (π x) = 0 :=
    fun x hx => V.cutoff_zero (π x) hx
  obtain ⟨U, hU, L, h⟩ := shellAux_c_lip_glue hφ hkL (shellAux_c_joined_lip T hπ hk hss V x₀) hηL
    (fun x => V.cutoff_range (π x)) (v := (V.sectionMap : X → Z)) V.collar_formula hO
  exact ⟨U ∩ π ⁻¹' (chartAt E (π x₀)).source, Filter.inter_mem hU hsrc, L, fun x hx => hx.2,
    fun x hx y hy => h x ⟨hx.1, trivial⟩ y ⟨hy.1, trivial⟩⟩
end Final
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Density
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}
  {P : C.PoincareKahlerInput N} {K : C.PoincareKahler P}
  {j : Fin B.numComponents} {Ω : Set ℂ}
variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
variable {X G Z : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
  [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z] {π : X → M} {ρ : G →* (Z ≃ᵢ Z)}

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The scalar functions of a tube patch extend continuously to the closed base. -/
theorem shellAux_d_scalars_continuous (D : PoincareTubeCoordinates K j Ω) :
    ∃ g₁ g₂ : ℂ → ℝ, ContinuousOn g₁ (closure Ω) ∧ ContinuousOn g₂ (closure Ω) ∧
      (∀ u ∈ Ω, D.lambda u = g₁ u) ∧ (∀ u ∈ Ω, D.kappa u = g₂ u) := by
  let := N.ambientCharts
  let := N.ambientReal
  let := N.ambientComplex
  have : IsManifold 𝓘(ℂ, ℂ × ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) C.analyticSpace := IsManifold.of_le le_top
  obtain ⟨radius, hr, -, -, W, hW, hsub, hsource, -, havoid⟩ :=
    smoothDensity_goodProduct D one_pos
  have hmaps : Set.MapsTo (fun u : ℂ => (u, (0 : ℂ))) (closure Ω) W := fun u hu =>
    hsub ⟨hu, Metric.mem_closedBall_self hr.le⟩
  have hc : ContinuousOn (fun u : ℂ => (u, (0 : ℂ))) (closure Ω) := by fun_prop
  have h1 := (smoothDensity_regular_contDiff D hW hsource havoid (1, 0) (1, 0)).continuousOn
  have h2 := (smoothDensity_smoothTwoForm_pullback hW
    ((smoothDensity_point_smooth D).mono hsource) (K.curvature j) (1, 0) (1, 0)).continuousOn
  refine ⟨_, _, h1.comp hc hmaps, h2.comp hc hmaps, fun u hu => ?_, fun u hu => ?_⟩
  · have h := (smoothDensity_zeroBlocks D hu 1 1).1
    simp only [star_one, mul_one, Complex.one_re] at h
    exact h.symm
  · have h := (smoothDensity_zeroBlocks D hu 1 1).2
    simp only [star_one, mul_one, Complex.one_re] at h
    exact h.symm

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_scalars_regular (D : PoincareTubeCoordinates K j Ω) :
    ∃ Λ : ℝ, 0 < Λ ∧
      (∀ u ∈ Ω, 0 < D.lambda u ∧ D.lambda u ≤ Λ ∧ |D.kappa u| ≤ Λ ∧ |D.A u| ≤ Λ) ∧
      AEStronglyMeasurable D.lambda (volume.restrict Ω) ∧
      AEStronglyMeasurable D.kappa (volume.restrict Ω) ∧
      AEStronglyMeasurable D.A (volume.restrict Ω) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, h₁, h₂⟩ := shellAux_d_scalars_continuous D
  obtain ⟨⟨W, -, hW, -, hA⟩, -⟩ := D.taylor_control_09129439dc
  have hA' : ContinuousOn D.A (closure Ω) := hA.mono hW
  obtain ⟨L₁, hL₁⟩ := D.compact_base.exists_bound_of_continuousOn hg₁
  obtain ⟨L₂, hL₂⟩ := D.compact_base.exists_bound_of_continuousOn hg₂
  obtain ⟨L₃, hL₃⟩ := D.compact_base.exists_bound_of_continuousOn hA'
  obtain ⟨lower, hlower, hlam⟩ := smoothDensity_lambda_lower D
  have hm : MeasurableSet Ω := D.isOpen_base.measurableSet
  have hs : Ω ⊆ closure Ω := subset_closure
  refine ⟨max 1 (max L₁ (max L₂ L₃)), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun u hu => ⟨hlower.trans_le (hlam u hu), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [h₁ u hu]
    exact ((le_abs_self _).trans (hL₁ u (hs hu))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [h₂ u hu]
    exact (hL₂ u (hs hu)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hL₃ u (hs hu)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact ((hg₁.mono hs).congr h₁).aestronglyMeasurable hm
  · exact ((hg₂.mono hs).congr h₂).aestronglyMeasurable hm
  · exact (hA'.mono hs).aestronglyMeasurable hm

theorem shellAux_d_shellChart_mono {r R : ℝ} (hrR : r ≤ R) (θ : ℝ) :
    poincareTubeShellChart Ω r θ ⊆ poincareTubeShellChart Ω R θ :=
  fun _ hq => ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.trans_le hrR⟩, hq.2⟩

/-- The Jacobian factor of the shell density, for every admissible outer radius. -/
theorem shellAux_d_volume_density (D : PoincareTubeCoordinates K j Ω) {R : ℝ}
    (hR : R ≤ D.patchRadius)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (u, z) ∈ Set.range C.inclusion) :
    ∀ᵐ q ∂(poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω R 0),
      ((D.shellVolume R 0).rnDeriv (poincareTubeReferenceMeasure Ω) q).toReal =
        Real.sqrt (D.shellMetric q).det := by
  have h := smoothDensity_openPoint_smooth_injOn D hR
    (fun u hu z hz hzr => hinside u hu z hz (hzr.trans_le (hR.trans D.patchRadius_lt_one.le))) 0
  exact smoothDensity_shell_volume_density D (h.1.mono Set.inter_subset_left) h.2

theorem shellAux_density_congr (D : PoincareTubeCoordinates K j Ω) {r R : ℝ} (hrR : r ≤ R)
    (hR : R ≤ D.patchRadius)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (u, z) ∈ Set.range C.inclusion)
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {f : NormalTubeCylinderSection Ω Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    ∀ᵐ q ∂(poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω r 0),
      D.shellEnergyDensity r 0 hf q = D.shellEnergyDensity R 0 hf q := by
  filter_upwards [shellAux_d_volume_density D (hrR.trans hR) hinside,
    ae_restrict_of_ae_restrict_of_subset (shellAux_d_shellChart_mono hrR 0)
      (shellAux_d_volume_density D hR hinside)] with q h1 h2
  unfold PoincareTubeCoordinates.shellEnergyDensity
  rw [h1, h2]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The part of the cylinder on which the product point is defined and lies in
the open manifold. -/
def shellAux_d_goodSet (D : PoincareTubeCoordinates K j Ω) : Set NormalTubeCylinder :=
  {q | normalTubeCylinderProjection q ∈ (smoothDensity_productChart D).source ∧
    D.point (normalTubeCylinderProjection q) ∈ Set.range C.inclusion}

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_goodSet_open (D : PoincareTubeCoordinates K j Ω) :
    IsOpen (shellAux_d_goodSet D) :=
  ((smoothDensity_productChart D).isOpen_inter_preimage C.interior_open).preimage
    smoothDensity_projection_smooth.continuous

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_inclusion_openPoint (D : PoincareTubeCoordinates K j Ω)
    {q : NormalTubeCylinder} (hq : q ∈ shellAux_d_goodSet D) :
    C.inclusion (D.openPoint q) = D.point (normalTubeCylinderProjection q) := by
  unfold PoincareTubeCoordinates.openPoint
  exact Function.invFun_eq hq.2

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_openPoint_smooth (D : PoincareTubeCoordinates K j Ω) :
    ContMDiffOn 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) D.openPoint
      (shellAux_d_goodSet D) := by
  let := N.ambientCharts
  have h1 := smoothDensity_inverseInterior_smooth (N := N)
  have h2 := smoothDensity_point_smooth D
  have h3 := smoothDensity_projection_smooth.contMDiff.contMDiffOn (s := shellAux_d_goodSet D)
  exact h1.comp (h2.comp h3 (fun q hq => hq.1)) (fun q hq => hq.2)

theorem shellAux_d_projection_deriv_injective (q v : NormalTubeCylinder)
    (h : mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, ℂ × ℂ) normalTubeCylinderProjection q v = 0) :
    v = 0 := by
  have h' := (smoothDensity_projection_deriv q v).symm.trans h
  have hz : (normalTubeCylinderProjection q).2 ≠ 0 := Complex.exp_ne_zero _
  have h1 : (v 0 : ℂ) + (v 1 : ℂ) * Complex.I = 0 := congrArg Prod.fst h'
  have h2 : (normalTubeCylinderProjection q).2 * (-(v 2 : ℂ) + (v 3 : ℂ) * Complex.I) = 0 :=
    congrArg Prod.snd h'
  have h3 := (mul_eq_zero.mp h2).resolve_left hz
  have e0 := congrArg Complex.re h1
  have e1 := congrArg Complex.im h1
  have e2 := congrArg Complex.re h3
  have e3 := congrArg Complex.im h3
  simp at e0 e1 e2 e3
  ext i
  fin_cases i <;> simp_all

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The inverse of the product chart is differentiable. -/
theorem shellAux_d_chart_symm_mdiff (D : PoincareTubeCoordinates K j Ω) {y : C.analyticSpace}
    (hy : y ∈ (smoothDensity_productChart D).target) :
    letI := N.ambientCharts
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (smoothDensity_productChart D).symm y := by
  let := N.ambientCharts
  let := N.componentCharts j
  let T := (N.tube j).productChart D.center
  have hy1 : y ∈ T.target := hy.1
  have hy2 : (T.symm y).1 ∈ D.chart.source := hy.2.1
  have hT : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) T.symm y :=
    (((N.tube j).smooth_product_inv D.center).contMDiffAt
      (T.open_target.mem_nhds hy1)).mdifferentiableAt (by simp)
  have hT1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => (T.symm y).1) y :=
    mdifferentiableAt_fst.comp y hT
  have hT2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => (T.symm y).2) y :=
    mdifferentiableAt_snd.comp y hT
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.chart (T.symm y).1 :=
    ((D.holo _ hy2).mdifferentiableAt (D.chart.open_source.mem_nhds hy2)).restrictScalars ℝ
  have hc' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => D.chart (T.symm y).1) y :=
    hc.comp y hT1
  exact hc'.prodMk_space hT2

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The product coordinates in the open manifold are immersive. -/
theorem shellAux_d_openPoint_deriv_injective (D : PoincareTubeCoordinates K j Ω)
    {q : NormalTubeCylinder} (hq : q ∈ shellAux_d_goodSet D) (v : NormalTubeCylinder)
    (hv : mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q v = 0) : v = 0 := by
  let := N.ambientCharts
  have hinc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) C.inclusion (D.openPoint q) :=
    (smoothDensity_inclusion_holo (N := N) (D.openPoint q)).restrictScalars ℝ
  have hopen : MDifferentiableAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q :=
    ((shellAux_d_openPoint_smooth D).contMDiffAt
      ((shellAux_d_goodSet_open D).mem_nhds hq)).mdifferentiableAt (by simp)
  have htarget : C.inclusion (D.openPoint q) ∈ (smoothDensity_productChart D).target := by
    rw [shellAux_d_inclusion_openPoint D hq]
    exact (smoothDensity_productChart D).map_source hq.1
  have hsymm := shellAux_d_chart_symm_mdiff D htarget
  have hEq : (fun p => (smoothDensity_productChart D).symm (C.inclusion (D.openPoint p)))
      =ᶠ[𝓝 q] normalTubeCylinderProjection := by
    filter_upwards [(shellAux_d_goodSet_open D).mem_nhds hq] with p hp
    rw [shellAux_d_inclusion_openPoint D hp]
    exact (smoothDensity_productChart D).left_inv hp.1
  apply shellAux_d_projection_deriv_injective q v
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ)
      ((smoothDensity_productChart D).symm ∘ C.inclusion) (D.openPoint q) := hsymm.comp _ hinc
  have hB := (h1.hasMFDerivAt.comp q hopen.hasMFDerivAt).congr_of_eventuallyEq_abuse hEq.symm
  have hC := congrArg (fun A => A v) hB.mfderiv
  refine hC.trans ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) ((smoothDensity_productChart D).symm ∘ C.inclusion)
    (D.openPoint q) (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q v) = 0
  rw [hv]
  exact map_zero _

open scoped TauCeti.ComplexManifold in
omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_shellMetric_continuous (D : PoincareTubeCoordinates K j Ω) (i k : Fin 4) :
    ContinuousOn (fun q => D.shellMetric q i k) (shellAux_d_goodSet D) :=
  (smoothDensity_pullbackMetric_smooth K.openData.pair.metric (shellAux_d_goodSet_open D)
    (shellAux_d_openPoint_smooth D) (poincareTubeFrame i) (poincareTubeFrame k)).continuousOn

open scoped TauCeti.ComplexManifold in
omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_shellMetric_det_pos (D : PoincareTubeCoordinates K j Ω)
    {q : NormalTubeCylinder} (hq : q ∈ shellAux_d_goodSet D) :
    0 < (D.shellMetric q).det := by
  have hpd : (D.shellMetric q).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · refine Matrix.IsHermitian.ext fun i k => ?_
      rw [star_trivial]
      exact K.openData.pair.metric.symm _ _ _
    · intro x hx
      let d : NormalTubeCylinder →L[ℝ] E :=
        mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) D.openPoint q
      let g : E →L[ℝ] E →L[ℝ] ℝ := K.openData.pair.metric.inner (D.openPoint q)
      let w : NormalTubeCylinder := ∑ i, x i • poincareTubeFrame i
      have hwk : ∀ k, w k = x k * (if k = 2 then -1 else 1) := by
        intro k
        have h1 : w k = ∑ i, x i * poincareTubeFrame i k := by
          simp [w]
        rw [h1, Finset.sum_eq_single k]
        · simp [poincareTubeFrame]
        · intro i _ hik
          simp [poincareTubeFrame, hik.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hw : w ≠ 0 := by
        intro h
        apply hx
        funext k
        have hk := hwk k
        rw [h] at hk
        have hk' : x k * (if k = 2 then (-1 : ℝ) else 1) = 0 := hk.symm
        rcases mul_eq_zero.mp hk' with h0 | h0
        · exact h0
        · split_ifs at h0 <;> norm_num at h0
      have hdw : d w ≠ 0 := fun h => hw (shellAux_d_openPoint_deriv_injective D hq w h)
      have hpos : 0 < g (d w) (d w) := K.openData.pair.metric.pos (D.openPoint q) (d w) hdw
      have hsum : star x ⬝ᵥ (D.shellMetric q).mulVec x = g (d w) (d w) := by
        have hG : ∀ i k, D.shellMetric q i k = g (d (poincareTubeFrame i)) (d (poincareTubeFrame k)) :=
          fun _ _ => rfl
        simp only [w, map_sum, map_smul, _root_.sum_apply,
          _root_.smul_apply, dotProduct, Matrix.mulVec, hG, smul_eq_mul, star_trivial,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rwa [hsum]
  exact hpd.det_pos

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The weights of the shell energy density are bounded on compact sets. -/
theorem shellAux_d_weight_bound (D : PoincareTubeCoordinates K j Ω)
    {K₀ : Set NormalTubeCylinder} (hK : IsCompact K₀) (hsub : K₀ ⊆ shellAux_d_goodSet D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ K₀, ∀ i k,
      |Real.sqrt (D.shellMetric q).det * (D.shellMetric q)⁻¹ i k| ≤ L := by
  have hG : ContinuousOn (fun q => D.shellMetric q) (shellAux_d_goodSet D) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k =>
      shellAux_d_shellMetric_continuous D i k
  have hdet : ContinuousOn (fun q => (D.shellMetric q).det) (shellAux_d_goodSet D) :=
    (Continuous.matrix_det continuous_id).comp_continuousOn hG
  have hent : ∀ i k, ContinuousOn
      (fun q => Real.sqrt (D.shellMetric q).det * (D.shellMetric q)⁻¹ i k)
      (shellAux_d_goodSet D) := by
    intro i k
    have hadj : ContinuousOn (fun q => (D.shellMetric q).adjugate i k) (shellAux_d_goodSet D) :=
      ((Continuous.matrix_adjugate continuous_id).matrix_elem i k).comp_continuousOn hG
    have h := (Real.continuous_sqrt.comp_continuousOn hdet).mul
      ((hdet.inv₀ fun q hq => (shellAux_d_shellMetric_det_pos D hq).ne').mul hadj)
    refine h.congr fun q _ => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Function.comp_apply, Pi.mul_apply, Pi.inv_apply]
  choose L hL using fun i k => hK.exists_bound_of_continuousOn ((hent i k).mono hsub)
  refine ⟨∑ i, ∑ k, |L i k|, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _,
    fun q hq i k => ?_⟩
  calc _ ≤ L i k := hL i k q hq
    _ ≤ |L i k| := le_abs_self _
    _ ≤ ∑ k, |L i k| := Finset.single_le_sum (f := fun k => |L i k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ k, |L i k|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)

theorem shellAux_d_point_continuous :
    Continuous fun p : ℂ × ℝ × ℝ => normalTubeCylinderPoint p.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

theorem shellAux_d_point_eta (q : NormalTubeCylinder) :
    normalTubeCylinderPoint ⟨q 0, q 1⟩ (q 2) (q 3) = q := by
  ext i
  fin_cases i <;> rfl

/-- A compact box in the cylinder. -/
def shellAux_d_box (S : Set ℂ) (t₀ t₁ : ℝ) : Set NormalTubeCylinder :=
  (fun p : ℂ × ℝ × ℝ => normalTubeCylinderPoint p.1 p.2.1 p.2.2) ''
    (S ×ˢ Set.Icc t₀ t₁ ×ˢ Set.Icc 0 (2 * Real.pi))

theorem shellAux_d_box_compact {S : Set ℂ} (hS : IsCompact S) (t₀ t₁ : ℝ) :
    IsCompact (shellAux_d_box S t₀ t₁) :=
  (hS.prod (isCompact_Icc.prod isCompact_Icc)).image shellAux_d_point_continuous

theorem shellAux_d_mem_box {S : Set ℂ} {t₀ t₁ : ℝ} {q : NormalTubeCylinder}
    (h : (⟨q 0, q 1⟩ : ℂ) ∈ S) (h2 : q 2 ∈ Set.Icc t₀ t₁) (h3 : q 3 ∈ Set.Icc 0 (2 * Real.pi)) :
    q ∈ shellAux_d_box S t₀ t₁ :=
  ⟨(⟨q 0, q 1⟩, q 2, q 3), ⟨h, h2, h3⟩, shellAux_d_point_eta q⟩

theorem shellAux_d_box_sub {S : Set ℂ} {t₀ t₁ : ℝ} {q : NormalTubeCylinder}
    (hq : q ∈ shellAux_d_box S t₀ t₁) :
    (⟨q 0, q 1⟩ : ℂ) ∈ S ∧ q 2 ∈ Set.Icc t₀ t₁ ∧ q 3 ∈ Set.Icc 0 (2 * Real.pi) := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact hp

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_mem_goodSet (D : PoincareTubeCoordinates K j Ω)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (u, z) ∈ Set.range C.inclusion)
    {q : NormalTubeCylinder} (hq : (⟨q 0, q 1⟩ : ℂ) ∈ closure Ω) (hq2 : 0 < q 2) :
    q ∈ shellAux_d_goodSet D := by
  have hn : ‖(normalTubeCylinderProjection q).2‖ < 1 := by
    rw [smoothDensity_projection_norm]
    have h := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hq2)
    rwa [Real.exp_zero] at h
  exact ⟨smoothDensity_product_source D ⟨hq, mem_ball_zero_iff.mpr hn⟩,
    hinside _ hq _ (Complex.exp_ne_zero _) hn⟩

/-- Off-diagonal entries of a nonnegative symmetric form. -/
theorem shellAux_d_young {V : Type*} [AddCommGroup V] [Module ℝ V] (p : LinearMap.BilinForm ℝ V)
    (hs : ∀ v w, p v w = p w v) (hp : ∀ v, 0 ≤ p v v) (v w : V) :
    |p v w| ≤ (p v v + p w w) / 2 := by
  have h1 := hp (v + w)
  have h2 := hp (v - w)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  rw [hs w v] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- The reversed radial vector has the same energy as the coordinate vector. -/
theorem shellAux_d_frame_diag (p : LinearMap.BilinForm ℝ NormalTubeCylinder) (i : Fin 4) :
    p (poincareTubeFrame i) (poincareTubeFrame i) =
      p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  unfold poincareTubeFrame
  split_ifs with h
  · have h1 : (EuclideanSpace.single i (-1 : ℝ) : NormalTubeCylinder) =
        -EuclideanSpace.single i 1 := by
      ext k
      by_cases hk : k = i <;> simp [hk]
    rw [h1]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  · rfl

/-- Properties holding almost everywhere for the Riemannian volume of the
cylinder hold almost everywhere for the coordinate volume. -/
theorem shellAux_d_ae_volume {A : Set NormalTubeCylinder} {p : NormalTubeCylinder → Prop}
    (h : ∀ᵐ q ∂(riemannianVolume 𝓘(ℝ, NormalTubeCylinder) NormalTubeCylinder).restrict A, p q) :
    ∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict A, p q :=
  (smoothDensity_cylinder_volume_ac.restrict A).ae_le h

theorem shellAux_density_outer (D : PoincareTubeCoordinates K j Ω) {R : ℝ} (hR0 : 0 < R)
    (hR : R ≤ D.patchRadius)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (u, z) ∈ Set.range C.inclusion)
    (T : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
      {f : NormalTubeCylinderSection Ω Z}
      (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift),
      ∀ᵐ q ∂(poincareTubeReferenceMeasure Ω).restrict (poincareTubeShellChart Ω R 0),
        q 2 ≤ T → D.shellEnergyDensity R 0 hf q ≤
          C₁ * (normalTubePerpEnergy hf q + normalTubeParallelEnergy hf q) := by
  have hR1 : R < 1 := hR.trans_lt D.patchRadius_lt_one
  have ht₀ : 0 < -Real.log R := neg_pos.mpr (Real.log_neg hR0 hR1)
  obtain ⟨L, hL0, hL⟩ := shellAux_d_weight_bound D
    (shellAux_d_box_compact D.compact_base (-Real.log R) T)
    (fun q hq => shellAux_d_mem_goodSet D hinside (shellAux_d_box_sub hq).1
      (ht₀.trans_le (shellAux_d_box_sub hq).2.1.1))
  refine ⟨4 * L, by positivity, ?_⟩
  intro Z _ _ _ f hf
  have hsymm := shellAux_d_ae_volume (ksPullbackTensor_ae_symmetric_nonnegative _ hf)
  have hopen := smoothDensity_shellChart_open D.isOpen_base R 0
  filter_upwards [shellAux_d_volume_density D hR hinside, ae_restrict_of_ae hsymm,
    ae_restrict_mem hopen.measurableSet] with q hdens hq hmem hqT
  have hbox : q ∈ shellAux_d_box (closure Ω) (-Real.log R) T := by
    refine shellAux_d_mem_box (subset_closure hmem.1.1.1) ⟨?_, hqT⟩ ⟨hmem.2.1.le, ?_⟩
    · have h := hmem.1.2.2
      rw [smoothDensity_projection_norm] at h
      have h' := (Real.lt_log_iff_exp_lt hR0).mpr h
      linarith
    · have h := hmem.2.2.le
      rwa [zero_add] at h
  have hw := hL q hbox
  let p : LinearMap.BilinForm ℝ NormalTubeCylinder :=
    (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form q
  let e : Fin 4 → ℝ := fun i => p (poincareTubeFrame i) (poincareTubeFrame i)
  have hsum : normalTubePerpEnergy hf q + normalTubeParallelEnergy hf q = ∑ i, e i := by
    have he : ∀ i, e i = normalTubeDirectionalEnergy hf i q := fun i => shellAux_d_frame_diag p i
    rw [Fin.sum_univ_four, he, he, he, he]
    unfold normalTubePerpEnergy normalTubeParallelEnergy
    ring
  have hterm : ∀ i k : Fin 4, Real.sqrt (D.shellMetric q).det * ((D.shellMetric q)⁻¹ i k *
      p (poincareTubeFrame i) (poincareTubeFrame k)) ≤ L * ((e i + e k) / 2) := by
    intro i k
    rw [← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hw i k) (shellAux_d_young p hq.1 hq.2 _ _) (abs_nonneg _) hL0
  unfold PoincareTubeCoordinates.shellEnergyDensity
  rw [hdens, hsum]
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_four]
  ring

/-- Every point of the plane times the punctured plane is a cylinder projection. -/
theorem shellAux_d_projection_point (u z : ℂ) (hz : z ≠ 0) :
    normalTubeCylinderProjection (normalTubeCylinderPoint u (-Real.log ‖z‖) z.arg) = (u, z) := by
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  refine Prod.ext ?_ ?_
  · exact Complex.ext rfl rfl
  · change Complex.exp (-((-Real.log ‖z‖ : ℝ) : ℂ) + (z.arg : ℂ) * Complex.I) = z
    rw [Complex.ofReal_neg, neg_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn,
      Complex.norm_mul_exp_arg_mul_I]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- On the cylinder over the larger disk, the lift covers the product chart. -/
theorem shellAux_d_lift_point (Q : PrototypeTubeDiskPatch (G := G) N π)
    (D : PoincareTubeCoordinates K Q.component Q.disk)
    (hcenter : D.center = Q.frameCenter) (hchart : D.chart = Q.chart)
    {q : NormalTubeCylinder}
    (hq : q ∈ normalTubeCylinderDomain (Metric.ball Q.center Q.outerRadius)) :
    C.inclusion (π (Q.liftPoint q)) = D.point (normalTubeCylinderProjection q) := by
  rw [Q.lift_projection q hq]
  unfold UnitaryNormalTube.cylinderParametrization PoincareTubeCoordinates.point
  rw [hcenter, hchart]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_d_closure_disk (Q : PrototypeTubeDiskPatch (G := G) N π) :
    closure Q.disk ⊆ Metric.ball Q.center Q.outerRadius :=
  (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball Q.radius_lt)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_patch_inside (Q : PrototypeTubeDiskPatch (G := G) N π)
    (D : PoincareTubeCoordinates K Q.component Q.disk)
    (hcenter : D.center = Q.frameCenter) (hchart : D.chart = Q.chart) :
    ∀ u ∈ closure Q.disk, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (u, z) ∈ Set.range C.inclusion := by
  intro u hu z hz hz1
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hq : normalTubeCylinderPoint u (-Real.log ‖z‖) z.arg ∈
      normalTubeCylinderDomain (Metric.ball Q.center Q.outerRadius) :=
    ⟨shellAux_d_closure_disk Q hu, by
      change 0 < -Real.log ‖z‖
      exact neg_pos.mpr (Real.log_neg hn hz1)⟩
  refine ⟨π (Q.liftPoint (normalTubeCylinderPoint u (-Real.log ‖z‖) z.arg)), ?_⟩
  rw [shellAux_d_lift_point Q D hcenter hchart hq, shellAux_d_projection_point u z hz]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The product coordinates of a disk patch are covered by its lift. -/
theorem shellAux_d_openPoint_eq (Q : PrototypeTubeDiskPatch (G := G) N π)
    (D : PoincareTubeCoordinates K Q.component Q.disk)
    (hcenter : D.center = Q.frameCenter) (hchart : D.chart = Q.chart)
    {q : NormalTubeCylinder}
    (hq : q ∈ normalTubeCylinderDomain (Metric.ball Q.center Q.outerRadius)) :
    D.openPoint q = π (Q.liftPoint q) := by
  unfold PoincareTubeCoordinates.openPoint
  rw [← shellAux_d_lift_point Q D hcenter hchart hq]
  exact Function.leftInverse_invFun C.interior_embedding.injective _

theorem shellAux_d_domain_open {A : Set ℂ} (hA : IsOpen A) :
    IsOpen (normalTubeCylinderDomain A) := by
  have h1 : Continuous fun q : NormalTubeCylinder => (normalTubeCylinderProjection q).1 :=
    continuous_fst.comp smoothDensity_projection_smooth.continuous
  have h2 : Continuous fun q : NormalTubeCylinder => q 2 := by fun_prop
  have h3 : IsOpen {q : NormalTubeCylinder | 0 < q 2} := isOpen_lt continuous_const h2
  exact (hA.preimage h1).inter h3

open scoped TauCeti.ComplexManifold in
omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [CompleteSpace Z] [IsCATZeroSpace Z] in
/-- The pulled back map is Lipschitz near every point of the cylinder over the closed disk. -/
theorem shellAux_d_lipschitz_near (Q : PrototypeTubeDiskPatch (G := G) N π)
    (D : PoincareTubeCoordinates K Q.component Q.disk)
    (hcenter : D.center = Q.frameCenter) (hchart : D.chart = Q.chart)
    {F : X → Z} (hF : PrototypeLocallyLipschitz E π F)
    {q : NormalTubeCylinder} (hq : (⟨q 0, q 1⟩ : ℂ) ∈ closure Q.disk) (hq2 : 0 < q 2) :
    ∃ V : Set NormalTubeCylinder, IsOpen V ∧ q ∈ V ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L (fun p => F (Q.liftPoint p)) V := by
  let W := normalTubeCylinderDomain (Metric.ball Q.center Q.outerRadius)
  have hWo : IsOpen W := shellAux_d_domain_open Metric.isOpen_ball
  have hqW : q ∈ W := ⟨shellAux_d_closure_disk Q hq, hq2⟩
  have hqG : q ∈ shellAux_d_goodSet D :=
    shellAux_d_mem_goodSet D (shellAux_patch_inside Q D hcenter hchart) hq hq2
  obtain ⟨U, hU, L, hmaps, hL⟩ := hF (Q.liftPoint q)
  have hc : ContinuousAt Q.liftPoint q := Q.lift_continuous.continuousAt (hWo.mem_nhds hqW)
  let h : NormalTubeCylinder → E := fun p => chartAt E (π (Q.liftPoint q)) (D.openPoint p)
  have hx : D.openPoint q ∈ (chartAt E (π (Q.liftPoint q))).source := by
    rw [shellAux_d_openPoint_eq Q D hcenter hchart hqW]
    exact mem_chart_source _ _
  have hopen : ContMDiffAt 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, E) 1 D.openPoint q :=
    ((shellAux_d_openPoint_smooth D).contMDiffAt
      ((shellAux_d_goodSet_open D).mem_nhds hqG)).of_le (by exact_mod_cast le_top)
  have hchartS : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartAt E (π (Q.liftPoint q)))
      (D.openPoint q) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (π (Q.liftPoint q))).open_source.mem_nhds hx)
  have hh : ContDiffAt ℝ 1 h q := (hchartS.comp q hopen).contDiffAt
  obtain ⟨L', t, ht, hL'⟩ := hh.exists_lipschitzOnWith
  have hn : t ∩ Q.liftPoint ⁻¹' U ∩ W ∈ 𝓝 q :=
    Filter.inter_mem (Filter.inter_mem ht (hc.preimage_mem_nhds hU)) (hWo.mem_nhds hqW)
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.mp hn
  refine ⟨V, hVo, hqV, L * L', LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  obtain ⟨⟨hat, haU⟩, haW⟩ := hV ha
  obtain ⟨⟨hbt, hbU⟩, hbW⟩ := hV hb
  have h1 := hL _ haU _ hbU
  have h2 := hL'.dist_le_mul a hat b hbt
  simp only [h, shellAux_d_openPoint_eq Q D hcenter hchart haW,
    shellAux_d_openPoint_eq Q D hcenter hchart hbW] at h2
  refine h1.trans ?_
  rw [NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 L.coe_nonneg

/-- The directional energies are bounded where the map is Lipschitz. -/
theorem shellAux_d_energy_le {A : Set ℂ} {f : NormalTubeCylinderSection A Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain A) f.lift)
    {V : Set NormalTubeCylinder} (hV : IsOpen V) (hVA : V ⊆ normalTubeCylinderDomain A)
    {L : ℝ≥0} (hL : LipschitzOnWith L f.lift V) :
    ∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict V,
      normalTubePerpEnergy hf q + normalTubeParallelEnergy hf q ≤ 4 * (L : ℝ) ^ 2 := by
  obtain ⟨hVf, hform⟩ := ksPullbackTensor_restrict_open 𝓘(ℝ, NormalTubeCylinder) hf hV hVA
    (Set.eqOn_refl f.lift V)
  have hdir : ∀ i : Fin 4, ∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict V,
      normalTubeDirectionalEnergy hf i q ≤ (L : ℝ) ^ 2 := by
    intro i
    apply shellAux_d_ae_volume
    filter_upwards [hform, ksDirectionalEnergy_le_of_lipschitzOnWith 𝓘(ℝ, NormalTubeCylinder) hVf hL
      (fun _ => (EuclideanSpace.single i (1 : ℝ) : NormalTubeCylinder))] with q h1 h2
    rw [h1] at h2
    have h3 : normalTubeDirectionalEnergy hf i q ≤ (L : ℝ) ^ 2 *
        inner ℝ (EuclideanSpace.single i (1 : ℝ) : NormalTubeCylinder)
          (EuclideanSpace.single i (1 : ℝ) : NormalTubeCylinder) := h2
    refine h3.trans (le_of_eq ?_)
    rw [real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow, mul_one]
  filter_upwards [hdir 0, hdir 1, hdir 2, hdir 3] with q h0 h1 h2 h3
  unfold normalTubePerpEnergy normalTubeParallelEnergy
  linarith

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem shellAux_lipschitz_outer_finite (Q : PrototypeTubeDiskPatch (G := G) N π)
    (D : PoincareTubeCoordinates K Q.component Q.disk)
    (hcenter : D.center = Q.frameCenter) (hchart : D.chart = Q.chart)
    {F : X → Z} (hF : PrototypeLocallyLipschitz E π F)
    (f : NormalTubeCylinderSection Q.disk Z) (hfF : ∀ q, f.lift q = F (Q.liftPoint q))
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Q.disk) f.lift)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (T₁ : ℝ) :
    ∃ C₁ : ℝ≥0∞, C₁ < ∞ ∧
      ∫⁻ q in {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ Q.disk ∧ q 2 ∈ Set.Ioo T₀ T₁ ∧
          q 3 ∈ Set.Ioo 0 (2 * Real.pi)},
        ENNReal.ofReal (normalTubePerpEnergy hf q + normalTubeParallelEnergy hf q) ≤ C₁ := by
  let A : Set NormalTubeCylinder := normalTubeCylinderDomain Q.disk
  have hAo : IsOpen A := shellAux_d_domain_open Metric.isOpen_ball
  let K₀ : Set NormalTubeCylinder := shellAux_d_box (closure Q.disk) T₀ T₁
  have hK₀ : IsCompact K₀ := shellAux_d_box_compact D.compact_base T₀ T₁
  let p : Set NormalTubeCylinder → Prop := fun s => ∃ L : ℝ,
    ∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict (s ∩ A),
      normalTubePerpEnergy hf q + normalTubeParallelEnergy hf q ≤ L
  have hp : p K₀ := by
    refine hK₀.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨0, by simp⟩
    · rintro s t hst ⟨L, hL⟩
      exact ⟨L, ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_inter_left A hst) hL⟩
    · rintro s t ⟨L, hL⟩ ⟨L', hL'⟩
      refine ⟨max L L', ?_⟩
      rw [Set.union_inter_distrib_right, ae_restrict_union_iff]
      exact ⟨hL.mono fun _ h => h.trans (le_max_left _ _),
        hL'.mono fun _ h => h.trans (le_max_right _ _)⟩
    · intro q hq
      have hq' := shellAux_d_box_sub hq
      obtain ⟨V, hVo, hqV, L, hL⟩ := shellAux_d_lipschitz_near Q D hcenter hchart hF hq'.1
        (hT₀.trans_le hq'.2.1.1)
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hqV), 4 * (L : ℝ) ^ 2, ?_⟩
      have hL' : LipschitzOnWith L f.lift (V ∩ A) := by
        intro a ha b hb
        rw [hfF, hfF]
        exact hL ha.1 hb.1
      exact shellAux_d_energy_le hf (hVo.inter hAo) Set.inter_subset_right hL'
  obtain ⟨L, hL⟩ := hp
  have hsub : {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ Q.disk ∧ q 2 ∈ Set.Ioo T₀ T₁ ∧
      q 3 ∈ Set.Ioo 0 (2 * Real.pi)} ⊆ K₀ ∩ A := by
    rintro q ⟨h1, h2, h3⟩
    exact ⟨shellAux_d_mem_box (subset_closure h1) ⟨h2.1.le, h2.2.le⟩ ⟨h3.1.le, h3.2.le⟩,
      h1, hT₀.trans h2.1⟩
  refine ⟨ENNReal.ofReal L * volume K₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK₀.measure_lt_top, ?_⟩
  calc _ ≤ ∫⁻ _ in {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ Q.disk ∧ q 2 ∈ Set.Ioo T₀ T₁ ∧
          q 3 ∈ Set.Ioo 0 (2 * Real.pi)}, ENNReal.ofReal L :=
        lintegral_mono_ae ((ae_restrict_of_ae_restrict_of_subset hsub hL).mono
          fun _ h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal L * volume _ := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_right (measure_mono (hsub.trans Set.inter_subset_left)) _
end Density
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

theorem shellAux_s_density (α x : NormalTubeCylinder) :
    chartVolumeDensity (I := 𝓘(ℝ, NormalTubeCylinder)) α x =
      chartVolumeDensity (I := 𝓘(ℝ, NormalTubeCylinder)) (0 : NormalTubeCylinder) 0 := by
  rw [chartVolumeDensity_def, chartVolumeDensity_def]
  congr 2
  ext i j
  rw [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply]
  simp only [Riemannian.Tensor.chartLocalFrame_eq_symmL, TangentBundle.symmL_model_space]
  rfl

theorem shellAux_s_volume :
    riemannianVolume 𝓘(ℝ, NormalTubeCylinder) NormalTubeCylinder = volume := by
  set ρ := chartVolumeDensity (I := 𝓘(ℝ, NormalTubeCylinder)) (0 : NormalTubeCylinder) 0 with hρ
  have hρpos : 0 < ρ := chartVolumeDensity_pos _ (by simp)
  have hmap := map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, NormalTubeCylinder))
    (F := NormalTubeCylinder) (0 : NormalTubeCylinder)
    (ContinuousLinearEquiv.refl ℝ NormalTubeCylinder) (by
      intro v w
      simp only [TangentBundle.symmL_model_space]
      rfl)
  ext s hs
  have h1 := setLIntegral_riemannianVolume_of_subset (I := 𝓘(ℝ, NormalTubeCylinder))
    (α := (0 : NormalTubeCylinder)) (s := s) (by simp) hs (fun _ => 1)
  have himg : (extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)) '' s = s := by
    simp [mfld_simps]
  simp only [lintegral_one, Measure.restrict_apply_univ, shellAux_s_density, mul_one,
    lintegral_const, himg] at h1
  rw [h1, ← hρ]
  have h2 := congrArg (fun μ : Measure NormalTubeCylinder => μ s) hmap
  simp only at h2
  rw [Measure.map_apply] at h2
  · have h3 : (ContinuousLinearEquiv.refl ℝ NormalTubeCylinder : NormalTubeCylinder → NormalTubeCylinder)
        ⁻¹' s = s := rfl
    rw [h3] at h2
    rw [h2, ← hρ, smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
    have h4 : ENNReal.ofReal ρ * (ρ⁻¹.toNNReal : ℝ≥0∞) = 1 := by
      change ENNReal.ofReal ρ * ENNReal.ofReal ρ⁻¹ = 1
      rw [← ENNReal.ofReal_mul hρpos.le, mul_inv_cancel₀ hρpos.ne', ENNReal.ofReal_one]
    rw [h4, one_mul]
  · intro u hu
    have hu' : @MeasurableSet _ (borel NormalTubeCylinder) u := by
      rw [← BorelSpace.measurable_eq (α := NormalTubeCylinder)]
      exact hu
    exact hu'
  · exact hs

/-- The real linear equivalence `(p, w) ↦ (p.re, p.im, w.re, w.im)`. -/
def shellAux_s_equiv : (ℂ × ℂ) ≃L[ℝ] NormalTubeCylinder :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => normalTubeCylinderPoint x.1 x.2.re x.2.im
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [normalTubeCylinderPoint]
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [normalTubeCylinderPoint]
      invFun := fun q => (⟨q 0, q 1⟩, ⟨q 2, q 3⟩)
      left_inv := by
        intro x
        simp [normalTubeCylinderPoint]
      right_inv := by
        intro q
        ext i
        fin_cases i <;> simp [normalTubeCylinderPoint] }

theorem shellAux_s_equiv_apply (p w : ℂ) :
    shellAux_s_equiv (p, w) = normalTubeCylinderPoint p w.re w.im := rfl

theorem shellAux_s_reProdIm (s t : Set ℝ) :
    (volume : Measure ℂ) {z | z.re ∈ s ∧ z.im ∈ t} = volume s * volume t := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv (s ×ˢ t)
  rw [Measure.volume_eq_prod, Measure.prod_prod] at h
  rw [← h]
  rfl

theorem shellAux_s_equiv_mp :
    MeasurePreserving shellAux_s_equiv (volume : Measure (ℂ × ℂ)) (volume : Measure NormalTubeCylinder) := by
  have h1 : MeasurePreserving (fun x : ℂ × ℂ => WithLp.ofLp (shellAux_s_equiv x))
      (volume : Measure (ℂ × ℂ)) (volume : Measure (Fin 4 → ℝ)) := by
    have hmeas : Measurable (fun x : ℂ × ℂ => WithLp.ofLp (shellAux_s_equiv x)) :=
      (WithLp.measurable_ofLp 2 _).comp shellAux_s_equiv.continuous.measurable
    refine ⟨hmeas, ?_⟩
    · symm
      rw [volume_pi]
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
      have : (fun x : ℂ × ℂ => WithLp.ofLp (shellAux_s_equiv x)) ⁻¹' Set.univ.pi s =
          {z : ℂ | z.re ∈ s 0 ∧ z.im ∈ s 1} ×ˢ {z : ℂ | z.re ∈ s 2 ∧ z.im ∈ s 3} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_succ, Set.mem_prod,
          Set.mem_ofPred_eq]
        simp only [Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true, and_assoc]
        exact Iff.rfl
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, shellAux_s_reProdIm, shellAux_s_reProdIm,
        Fin.prod_univ_four]
      ring
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm.comp h1
  exact h2

theorem shellAux_lintegral_cylinder (g : NormalTubeCylinder → ℝ≥0∞) {U : Set ℂ} {I J : Set ℝ}
    (hU : MeasurableSet U) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hg : AEMeasurable g (volume.restrict {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ U ∧ q 2 ∈ I ∧ q 3 ∈ J})) :
    ∫⁻ q in {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ U ∧ q 2 ∈ I ∧ q 3 ∈ J}, g q =
      ∫⁻ p in U, ∫⁻ t in I, ∫⁻ θ in J, g (normalTubeCylinderPoint p t θ) := by
  set S : Set NormalTubeCylinder :=
    {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ U ∧ q 2 ∈ I ∧ q 3 ∈ J} with hS
  have he : MeasurableEmbedding (shellAux_s_equiv : ℂ × ℂ → NormalTubeCylinder) :=
    shellAux_s_equiv.toHomeomorph.measurableEmbedding
  have hΦ : MeasurePreserving (fun x : ℂ × ℝ × ℝ => normalTubeCylinderPoint x.1 x.2.1 x.2.2)
      (volume : Measure (ℂ × ℝ × ℝ)) (volume : Measure NormalTubeCylinder) := by
    have := shellAux_s_equiv_mp.comp ((MeasurePreserving.id (volume : Measure ℂ)).prod
      Complex.volume_preserving_equiv_real_prod.symm)
    exact this
  have hΦe : MeasurableEmbedding
      (fun x : ℂ × ℝ × ℝ => normalTubeCylinderPoint x.1 x.2.1 x.2.2) :=
    he.comp ((MeasurableEquiv.refl ℂ).prodCongr Complex.measurableEquivRealProd.symm).measurableEmbedding
  have hpre : (fun x : ℂ × ℝ × ℝ => normalTubeCylinderPoint x.1 x.2.1 x.2.2) ⁻¹' S =
      U ×ˢ (I ×ˢ J) := by
    ext x
    simp [hS, normalTubeCylinderPoint]
  have h1 := hΦ.setLIntegral_comp_preimage_emb hΦe g S
  rw [← h1, hpre]
  have hg' : AEMeasurable (fun x : ℂ × ℝ × ℝ => g (normalTubeCylinderPoint x.1 x.2.1 x.2.2))
      ((volume : Measure ℂ).restrict U |>.prod ((volume : Measure ℝ).restrict I |>.prod
        ((volume : Measure ℝ).restrict J))) := by
    have h2 := hΦ.restrict_preimage_emb hΦe S
    rw [hpre] at h2
    have h3 := hg.comp_quasiMeasurePreserving h2.quasiMeasurePreserving
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict] at h3
    exact h3
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, lintegral_prod _ hg']
  refine lintegral_congr_ae ?_
  have h4 := hg'.aestronglyMeasurable.prodMk_left
  filter_upwards [h4] with p hp
  exact lintegral_prod _ hp.aemeasurable

theorem shellAux_s_exhaust {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {U : Set X} (hU : IsOpen U) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      ∀ C, IsCompact C → C ⊆ U → ∃ n, C ⊆ K n := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let κ := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' (κ n), fun n => (κ.isCompact n).image continuous_subtype_val,
    fun n => ?_, fun C hC hCU => ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · have h1 : IsCompact (Subtype.val ⁻¹' C : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hCU]
      exact hC
    obtain ⟨n, hn⟩ := κ.exists_superset_of_isCompact h1
    exact ⟨n, fun x hx => ⟨⟨x, hCU hx⟩, hn hx, rfl⟩⟩

theorem shellAux_s_mem_half {w : ℂ} : w ∈ diskHalfCylinder 1 ↔ 0 < w.re := by
  simp [diskHalfCylinder, diskProto_log_one]

theorem shellAux_s_half_open : IsOpen (diskHalfCylinder 1) := by
  have : diskHalfCylinder 1 = {w : ℂ | 0 < w.re} := by
    ext w
    exact shellAux_s_mem_half
  rw [this]
  exact isOpen_lt continuous_const Complex.continuous_re

theorem shellAux_s_add_sq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h := add_sq_le (a := a) (b := b)
  exact_mod_cast h

theorem shellAux_s_edist_sq {Z : Type*} [PseudoEMetricSpace Z] (x y z : Z) :
    edist x z ^ 2 ≤ 2 * (edist x y ^ 2 + edist y z ^ 2) :=
  (pow_le_pow_left' (edist_triangle x y z) 2).trans (shellAux_s_add_sq _ _)

theorem shellAux_s_shift {Z : Type*} [MetricSpace Z] {G : ℂ → Z} {E : ℂ → ℝ≥0∞} (hE : Measurable E)
    {H S K : Set ℂ} (hH : MeasurableSet H) (hS : MeasurableSet S) (hK : MeasurableSet K)
    (c v : ℂ) (h : ℝ)
    (h1 : ∀ z ∈ S, z + c ∈ H) (h2 : ∀ z ∈ S, z + c + h • v ∈ H)
    (h3 : ∀ z ∈ S, ∀ τ ∈ Set.uIcc 0 h, z + (c + τ • v) ∈ K)
    (hline : ∀ᵐ w ∂(volume : Measure ℂ).restrict H, ∀ h : ℝ, w + h • v ∈ H →
      edist (G w) (G (w + h • v)) ^ 2 ≤
        ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, E (w + τ • v)) :
    ∫⁻ z in S, edist (G (z + c)) (G (z + c + h • v)) ^ 2 ≤
      ENNReal.ofReal |h| ^ 2 * ∫⁻ z in K, E z := by
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z + c ∈ H → ∀ h : ℝ, z + c + h • v ∈ H →
      edist (G (z + c)) (G (z + c + h • v)) ^ 2 ≤
        ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, E (z + c + τ • v) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae ((ae_restrict_iff' hH).1 hline)
  calc ∫⁻ z in S, edist (G (z + c)) (G (z + c + h • v)) ^ 2
      ≤ ∫⁻ z in S, ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, E (z + c + τ • v) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hS).2 ?_)
        filter_upwards [hae] with z hz hzS
        exact hz (h1 z hzS) h (h2 z hzS)
    _ = ENNReal.ofReal |h| * ∫⁻ z in S, ∫⁻ τ in Set.uIcc 0 h, E (z + c + τ • v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, ∫⁻ z in S, E (z + c + τ • v) := by
        rw [lintegral_lintegral_swap]
        exact Measurable.aemeasurable (by fun_prop)
    _ ≤ ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, ∫⁻ z in K, E z := by
        refine mul_le_mul_right ?_ _
        refine setLIntegral_mono measurable_const fun τ hτ => ?_
        calc ∫⁻ z in S, E (z + c + τ • v) ≤ ∫⁻ z, K.indicator E (z + (c + τ • v)) := by
              rw [← lintegral_indicator hS]
              refine lintegral_mono fun z => ?_
              by_cases hz : z ∈ S
              · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (h3 z hz τ hτ), add_assoc]
              · rw [Set.indicator_of_notMem hz]
                exact zero_le
          _ = ∫⁻ z in K, E z := by
              rw [lintegral_add_right_eq_self (μ := volume) (K.indicator E), lintegral_indicator hK]
    _ = ENNReal.ofReal |h| ^ 2 * ∫⁻ z in K, E z := by
        rw [setLIntegral_const, Real.volume_interval, sub_zero]
        ring

theorem shellAux_s_norm_le {a b : ℝ} {h : ℂ} (ha : |a| ≤ |h.re|) (hb : |b| ≤ |h.im|) :
    ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖h‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply]
  have h1 := sq_le_sq.2 ha
  have h2 := sq_le_sq.2 hb
  simp only
  nlinarith

theorem shellAux_s_criterion {Z : Type*} [MetricSpace Z] [CompleteSpace Z] {g G₁ G₂ : ℂ → Z}
    {E₁ E₂ : ℂ → ℝ≥0∞} (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    {H : Set ℂ} (hH : IsOpen H)
    (hg : AEStronglyMeasurable g ((volume : Measure ℂ).restrict H))
    (hL2 : ∀ K : Set ℂ, IsCompact K → K ⊆ H → ∀ q : Z, ∫⁻ p in K, edist (g p) q ^ 2 < ⊤)
    (hi₁ : ∀ K : Set ℂ, IsCompact K → K ⊆ H → ∫⁻ p in K, E₁ p < ⊤)
    (hi₂ : ∀ K : Set ℂ, IsCompact K → K ⊆ H → ∫⁻ p in K, E₂ p < ⊤)
    (hG₁ : G₁ =ᵐ[(volume : Measure ℂ).restrict H] g)
    (hG₂ : G₂ =ᵐ[(volume : Measure ℂ).restrict H] g)
    (h₁ : ∀ᵐ w ∂(volume : Measure ℂ).restrict H, ∀ h : ℝ, w + h • (1 : ℂ) ∈ H →
      edist (G₁ w) (G₁ (w + h • (1 : ℂ))) ^ 2 ≤
        ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, E₁ (w + τ • (1 : ℂ)))
    (h₂ : ∀ᵐ w ∂(volume : Measure ℂ).restrict H, ∀ h : ℝ, w + h • Complex.I ∈ H →
      edist (G₂ w) (G₂ (w + h • Complex.I)) ^ 2 ≤
        ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, E₂ (w + τ • Complex.I)) :
    HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) H g := by
  rw [diskExhaustion_energy_iff_ballAverage]
  refine ⟨hH, hg, fun K hK hKH => ⟨fun q => hL2 K hK hKH q, ?_⟩⟩
  obtain ⟨δ, hδ, hδH⟩ := hK.exists_cthickening_subset_open hH hKH
  set K' := Metric.cthickening δ K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  set C₁ := ∫⁻ z in K', E₁ z with hC₁
  set C₂ := ∫⁻ z in K', E₂ z with hC₂
  have hC₀top : C₁ + C₂ < ⊤ := ENNReal.add_lt_top.2 ⟨hi₁ K' hK' hδH, hi₂ K' hK' hδH⟩
  refine ⟨2 * (C₁ + C₂), ENNReal.mul_lt_top (by simp) hC₀top, ⟨δ, hδ.le⟩, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨g', hg', hgg'⟩ := hg
  rw [lintegral_congr_ae (diskExhaustion_ballAverage_congr hKH hgg' r)]
  have hrδ' : (r : ℝ) < δ := hrδ
  have hr0 : (0 : ℝ) < r := hr
  have hnear : ∀ z ∈ K, ∀ h : ℂ, ‖h‖ < r → z + h ∈ K' := by
    intro z hz h hh
    refine Metric.mem_cthickening_of_dist_le (z + h) z δ K hz ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  have hshift : ∀ G : ℂ → Z, G =ᵐ[(volume : Measure ℂ).restrict H] g → ∀ c : ℂ,
      (∀ z ∈ K, z + c ∈ H) → ∀ᵐ z ∂(volume : Measure ℂ).restrict K, g' (z + c) = G (z + c) := by
    intro G hG c hc
    have h0 := (ae_restrict_iff' hH.measurableSet).1 (hG.trans hgg')
    have h1 := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae h0
    refine (ae_restrict_iff' hK.measurableSet).2 ?_
    filter_upwards [h1] with z hz hzK
    exact (hz (hc z hzK)).symm
  have hmeas : ∀ c d : ℂ, Measurable fun z : ℂ => edist (g' (z + c)) (g' (z + d)) ^ 2 := by
    intro c d
    exact ((hg'.comp_measurable (measurable_add_const c)).edist
      (hg'.comp_measurable (measurable_add_const d))).measurable.pow_const 2
  -- the translation estimate
  have key : ∀ h : ℂ, ‖h‖ < r → ∫⁻ z in K, edist (g' z) (g' (z + h)) ^ 2 ≤
      (r : ℝ≥0∞) ^ 2 * (2 * (C₁ + C₂)) := by
    intro h hh
    have hre : |h.re| < r := (Complex.abs_re_le_norm h).trans_lt hh
    have him : |h.im| < r := (Complex.abs_im_le_norm h).trans_lt hh
    have hτ : ∀ {s τ : ℝ}, τ ∈ Set.uIcc 0 s → |τ| ≤ |s| := by
      intro s τ hτ
      rcases Set.mem_uIcc.1 hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
        exact h1
      · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]
        linarith
    have hv1 : ∀ s : ℝ, s • (1 : ℂ) = ⟨s, 0⟩ := fun s => by
      apply Complex.ext <;> simp
    have hv2 : ∀ s : ℝ, h.re • (1 : ℂ) + s • Complex.I = ⟨h.re, s⟩ := fun s => by
      apply Complex.ext <;> simp
    have n1 : ∀ s : ℝ, |s| ≤ |h.re| → ‖s • (1 : ℂ)‖ < r := fun s hs => by
      rw [hv1]
      exact (shellAux_s_norm_le hs (by simp)).trans_lt hh
    have n2 : ∀ s : ℝ, |s| ≤ |h.im| → ‖h.re • (1 : ℂ) + s • Complex.I‖ < r := fun s hs => by
      rw [hv2]
      exact (shellAux_s_norm_le le_rfl hs).trans_lt hh
    have hsplit : h.re • (1 : ℂ) + h.im • Complex.I = h := hv2 h.im
    have hA : ∫⁻ z in K, edist (g' (z + 0)) (g' (z + h.re • (1 : ℂ))) ^ 2 ≤ (r : ℝ≥0∞) ^ 2 * C₁ := by
      have hc0 : ∀ z ∈ K, z + 0 ∈ H := fun z hz => by simpa using hKH hz
      have hc1 : ∀ z ∈ K, z + h.re • (1 : ℂ) ∈ H := fun z hz =>
        hδH (hnear z hz _ (n1 _ le_rfl))
      have h0 := shellAux_s_shift hE₁ hH.measurableSet hK.measurableSet hK'.measurableSet 0 1 h.re
        hc0 (fun z hz => by simpa using hc1 z hz) (fun z hz τ hτ' => by
          rw [zero_add]
          exact hnear z hz _ (n1 _ (hτ hτ'))) h₁
      calc ∫⁻ z in K, edist (g' (z + 0)) (g' (z + h.re • (1 : ℂ))) ^ 2
          = ∫⁻ z in K, edist (G₁ (z + 0)) (G₁ (z + 0 + h.re • (1 : ℂ))) ^ 2 := by
            refine lintegral_congr_ae ?_
            filter_upwards [hshift G₁ hG₁ 0 hc0, hshift G₁ hG₁ _ hc1] with z hz hz'
            rw [hz, hz', add_zero]
        _ ≤ ENNReal.ofReal |h.re| ^ 2 * C₁ := h0
        _ ≤ (r : ℝ≥0∞) ^ 2 * C₁ := by
            refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hre.le
    have hB : ∫⁻ z in K, edist (g' (z + h.re • (1 : ℂ))) (g' (z + h)) ^ 2 ≤ (r : ℝ≥0∞) ^ 2 * C₂ := by
      have hc1 : ∀ z ∈ K, z + h.re • (1 : ℂ) ∈ H := fun z hz =>
        hδH (hnear z hz _ (n1 _ le_rfl))
      have hc2 : ∀ z ∈ K, z + h ∈ H := fun z hz => hδH (hnear z hz _ hh)
      have h0 := shellAux_s_shift hE₂ hH.measurableSet hK.measurableSet hK'.measurableSet
        (h.re • (1 : ℂ)) Complex.I h.im hc1
        (fun z hz => by rw [add_assoc, hsplit]; exact hc2 z hz) (fun z hz τ hτ' =>
          hnear z hz _ (n2 _ (hτ hτ'))) h₂
      calc ∫⁻ z in K, edist (g' (z + h.re • (1 : ℂ))) (g' (z + h)) ^ 2
          = ∫⁻ z in K, edist (G₂ (z + h.re • (1 : ℂ)))
              (G₂ (z + h.re • (1 : ℂ) + h.im • Complex.I)) ^ 2 := by
            refine lintegral_congr_ae ?_
            filter_upwards [hshift G₂ hG₂ _ hc1, hshift G₂ hG₂ _ hc2] with z hz hz'
            rw [hz, hz', add_assoc, hsplit]
        _ ≤ ENNReal.ofReal |h.im| ^ 2 * C₂ := h0
        _ ≤ (r : ℝ≥0∞) ^ 2 * C₂ := by
            refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal him.le
    calc ∫⁻ z in K, edist (g' z) (g' (z + h)) ^ 2
        ≤ ∫⁻ z in K, 2 * (edist (g' (z + 0)) (g' (z + h.re • (1 : ℂ))) ^ 2 +
            edist (g' (z + h.re • (1 : ℂ))) (g' (z + h)) ^ 2) := by
          refine lintegral_mono fun z => ?_
          rw [add_zero]
          exact shellAux_s_edist_sq _ _ _
      _ = 2 * ((∫⁻ z in K, edist (g' (z + 0)) (g' (z + h.re • (1 : ℂ))) ^ 2) +
            ∫⁻ z in K, edist (g' (z + h.re • (1 : ℂ))) (g' (z + h)) ^ 2) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hmeas _ _)]
      _ ≤ 2 * ((r : ℝ≥0∞) ^ 2 * C₁ + (r : ℝ≥0∞) ^ 2 * C₂) := by
          exact mul_le_mul_right (add_le_add hA hB) _
      _ = (r : ℝ≥0∞) ^ 2 * (2 * (C₁ + C₂)) := by ring
  set v := (volume : Measure ℂ) (Metric.eball (0 : ℂ) (r : ℝ≥0∞)) with hv
  have hv0 : v ≠ 0 := by
    rw [hv, Metric.eball_coe]
    exact (Metric.measure_ball_pos volume (0 : ℂ) hr0).ne'
  have hvtop : v ≠ ⊤ := by
    rw [hv, Metric.eball_coe]
    exact measure_ball_lt_top.ne
  have hr2 : (r : ℝ≥0∞) ^ 2 ≠ 0 := by simpa using hr.ne'
  have hr2top : (r : ℝ≥0∞) ^ 2 ≠ ⊤ := by simp
  have hunfold : ∀ p ∈ K, diskExhaustion_ballAverage H g' r p =
      (∫⁻ h in Metric.eball (0 : ℂ) (r : ℝ≥0∞), edist (g' p) (g' (p + h)) ^ 2) *
        ((r : ℝ≥0∞) ^ 2 * v)⁻¹ := by
    intro p hp
    have hsub : Metric.eball p (r : ℝ≥0∞) ∩ H = Metric.eball p (r : ℝ≥0∞) := by
      refine Set.inter_eq_left.2 fun z hz => ?_
      have hz' : ‖z - p‖ < r := by
        rw [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] at hz
        exact hz
      have := hδH (hnear p hp _ hz')
      rwa [add_sub_cancel] at this
    have hpre : (fun h : ℂ => p + h) ⁻¹' Metric.eball p (r : ℝ≥0∞) = Metric.eball (0 : ℂ) (r : ℝ≥0∞) := by
      ext h
      rw [Metric.eball_coe, Metric.eball_coe]
      simp [dist_eq_norm]
    have hvol : (volume : Measure ℂ) (Metric.eball p (r : ℝ≥0∞)) = v := by
      rw [hv, ← hpre, measure_preimage_add]
    have hint : ∫⁻ q in Metric.eball p (r : ℝ≥0∞), edist (g' p) (g' q) ^ 2 =
        ∫⁻ h in Metric.eball (0 : ℂ) (r : ℝ≥0∞), edist (g' p) (g' (p + h)) ^ 2 := by
      rw [← hpre]
      exact ((measurePreserving_add_left volume p).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft p) (fun q => edist (g' p) (g' q) ^ 2) _).symm
    simp only [diskExhaustion_ballAverage]
    rw [hsub, hvol, hint, div_eq_mul_inv]
  rw [setLIntegral_congr_fun hK.measurableSet hunfold,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (mul_ne_zero hr2 hv0)), lintegral_lintegral_swap]
  · calc (∫⁻ h in Metric.eball (0 : ℂ) (r : ℝ≥0∞), ∫⁻ p in K, edist (g' p) (g' (p + h)) ^ 2) *
          ((r : ℝ≥0∞) ^ 2 * v)⁻¹
        ≤ (∫⁻ h in Metric.eball (0 : ℂ) (r : ℝ≥0∞), (r : ℝ≥0∞) ^ 2 * (2 * (C₁ + C₂))) *
          ((r : ℝ≥0∞) ^ 2 * v)⁻¹ := by
          refine mul_le_mul_left (setLIntegral_mono measurable_const fun h hh => key h ?_) _
          rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hh
          exact hh
      _ = (2 * (C₁ + C₂)) * (((r : ℝ≥0∞) ^ 2 * v) * ((r : ℝ≥0∞) ^ 2 * v)⁻¹) := by
          rw [setLIntegral_const, ← hv]
          ring
      _ = 2 * (C₁ + C₂) := by
          rw [ENNReal.mul_inv_cancel (mul_ne_zero hr2 hv0) (ENNReal.mul_ne_top hr2top hvtop), mul_one]
      _ ≤ 2 * (C₁ + C₂) := le_rfl
  · refine Measurable.aemeasurable ?_
    exact ((hg'.comp_measurable measurable_fst).edist
      (hg'.comp_measurable (measurable_fst.add measurable_snd))).measurable.pow_const 2

theorem shellAux_s_line {X : Type*} [MetricSpace X] {c : ℝ → X} {e : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Set.Icc a b))
    (hc : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      dist (c s) (c t) ≤ ∫ r in Set.Icc s t, m r)
    (hd : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Icc a b),
      Filter.Tendsto (fun h : ℝ => dist (c (t + h)) (c t) / |h|) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (e t)))) :
    edist (c a) (c b) ^ 2 ≤
      ENNReal.ofReal (b - a) * ∫⁻ t in Set.Icc a b, ENNReal.ofReal (e t) := by
  have h1 := tcmAux_ofReal_dist_le_lintegral c hab m hm hc
  have h2 := tcmAux_ofReal_sq_div_le_lintegral_sq hab dist_nonneg h1
  have h3 : ∫⁻ t in Set.Icc a b, (Filter.limsup (fun s => edist (c s) (c t) / edist s t)
      (nhdsWithin t (Set.Icc a b \ {t}))) ^ 2 = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (e t) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht htm
    have hne := tcmAux_nhdsWithin_Icc_diff_neBot hab htm
    have hlim : Filter.Tendsto (fun s => edist (c s) (c t) / edist s t)
        (nhdsWithin t (Set.Icc a b \ {t})) (𝓝 (ENNReal.ofReal (Real.sqrt (e t)))) := by
      have h4 : Filter.Tendsto (fun s : ℝ => s - t) (nhdsWithin t (Set.Icc a b \ {t})) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Filter.Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (t - t)) :=
            (continuous_id.sub continuous_const).tendsto t
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_ne_zero.2 hs.2
      have h5 := (ENNReal.continuous_ofReal.tendsto _).comp (ht.comp h4)
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : s ≠ t := hs.2
      simp only [Function.comp]
      rw [add_sub_cancel, ENNReal.ofReal_div_of_pos (abs_pos.2 (sub_ne_zero.2 hst)), edist_dist,
        edist_dist, Real.dist_eq]
    rw [hlim.limsup_eq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rcases le_total 0 (e t) with h | h
    · rw [Real.sq_sqrt h]
    · rw [Real.sqrt_eq_zero_of_nonpos h]
      simp [ENNReal.ofReal_of_nonpos h]
  rw [h3] at h2
  have hba : 0 < b - a := sub_pos.2 hab
  rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
  calc ENNReal.ofReal (dist (c a) (c b) ^ 2)
      = ENNReal.ofReal (b - a) * ENNReal.ofReal (dist (c a) (c b) ^ 2 / (b - a)) := by
        rw [← ENNReal.ofReal_mul hba.le, mul_div_cancel₀ _ hba.ne']
    _ ≤ _ := mul_le_mul_right h2 _

theorem shellAux_s_qmp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (L : E ≃L[ℝ] F) : QuasiMeasurePreserving L μ ν := by
  refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
  have := L.isAddHaarMeasure_map μ
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _

theorem shellAux_s_mem_domain {Ω : Set ℂ} {p w : ℂ} :
    shellAux_s_equiv (p, w) ∈ normalTubeCylinderDomain Ω ↔ p ∈ Ω ∧ w ∈ diskHalfCylinder 1 := by
  rw [shellAux_s_mem_half]
  exact Iff.rfl

theorem shellAux_s_domain_open {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsOpen (normalTubeCylinderDomain Ω) := by
  have : normalTubeCylinderDomain Ω =
      shellAux_s_equiv.symm ⁻¹' (Ω ×ˢ diskHalfCylinder 1) := by
    ext q
    obtain ⟨⟨p, w⟩, rfl⟩ := shellAux_s_equiv.surjective q
    rw [shellAux_s_mem_domain, Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply,
      Set.mem_prod]
  rw [this]
  exact (hΩ.prod shellAux_s_half_open).preimage shellAux_s_equiv.symm.continuous

theorem shellAux_s_emb : MeasurableEmbedding (shellAux_s_equiv : ℂ × ℂ → NormalTubeCylinder) :=
  shellAux_s_equiv.toHomeomorph.measurableEmbedding

theorem shellAux_s_mp_domain (Ω : Set ℂ) :
    MeasurePreserving shellAux_s_equiv
      (((volume : Measure ℂ).restrict Ω).prod ((volume : Measure ℂ).restrict (diskHalfCylinder 1)))
      ((volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)) := by
  have h := shellAux_s_equiv_mp.restrict_preimage_emb shellAux_s_emb (normalTubeCylinderDomain Ω)
  have h1 : shellAux_s_equiv ⁻¹' normalTubeCylinderDomain Ω = Ω ×ˢ diskHalfCylinder 1 := by
    ext ⟨p, w⟩
    exact shellAux_s_mem_domain
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h

theorem shellAux_s_ae_slice {Ω : Set ℂ} {P : NormalTubeCylinder → Prop}
    (h : ∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω), P q) :
    ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω,
      ∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1), P (shellAux_s_equiv (p, w)) :=
  Measure.ae_ae_of_ae_prod ((shellAux_s_mp_domain Ω).quasiMeasurePreserving.ae h)

theorem shellAux_s_slice_finite {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : NormalTubeCylinder → ℝ≥0∞}
    (hΦ : AEMeasurable Φ ((volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)))
    (hfin : ∀ K : Set NormalTubeCylinder, IsCompact K → K ⊆ normalTubeCylinderDomain Ω →
      ∫⁻ q in K, Φ q < ⊤) :
    ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω, ∀ K : Set ℂ, IsCompact K → K ⊆ diskHalfCylinder 1 →
      ∫⁻ w in K, Φ (shellAux_s_equiv (p, w)) < ⊤ := by
  obtain ⟨C, hC, hCΩ, hCsup⟩ := shellAux_s_exhaust hΩ
  obtain ⟨K, hK, hKH, hKsup⟩ := shellAux_s_exhaust shellAux_s_half_open
  have hU : Ω = ⋃ n, C n := by
    refine Set.Subset.antisymm (fun p hp => ?_) (Set.iUnion_subset hCΩ)
    obtain ⟨n, hn⟩ := hCsup {p} isCompact_singleton (Set.singleton_subset_iff.2 hp)
    exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
  have hΦ' : AEMeasurable (fun x : ℂ × ℂ => Φ (shellAux_s_equiv x))
      (((volume : Measure ℂ).restrict Ω).prod ((volume : Measure ℂ).restrict (diskHalfCylinder 1))) :=
    hΦ.comp_quasiMeasurePreserving (shellAux_s_mp_domain Ω).quasiMeasurePreserving
  have h1 : ∀ n m, ∀ᵐ p ∂(volume : Measure ℂ).restrict (C n),
      ∫⁻ w in K m, Φ (shellAux_s_equiv (p, w)) < ⊤ := by
    intro n m
    have hsub : shellAux_s_equiv '' (C n ×ˢ K m) ⊆ normalTubeCylinderDomain Ω := by
      rintro _ ⟨⟨p, w⟩, ⟨hp, hw⟩, rfl⟩
      exact shellAux_s_mem_domain.2 ⟨hCΩ n hp, hKH m hw⟩
    have h2 := hfin _ (((hC n).prod (hK m)).image shellAux_s_equiv.continuous) hsub
    rw [← shellAux_s_equiv_mp.setLIntegral_comp_emb shellAux_s_emb, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at h2
    have h3 : AEMeasurable (fun x : ℂ × ℂ => Φ (shellAux_s_equiv x))
        (((volume : Measure ℂ).restrict (C n)).prod ((volume : Measure ℂ).restrict (K m))) := by
      refine hΦ'.mono_measure ?_
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact Measure.restrict_mono (Set.prod_mono (hCΩ n) (hKH m)) le_rfl
    rw [lintegral_prod _ h3] at h2
    exact ae_lt_top' h3.lintegral_prod_right' h2.ne
  have h2 : ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω, ∀ m,
      ∫⁻ w in K m, Φ (shellAux_s_equiv (p, w)) < ⊤ := by
    rw [hU, ae_restrict_iUnion_iff]
    exact fun n => ae_all_iff.2 fun m => h1 n m
  filter_upwards [h2] with p hp S hS hSH
  obtain ⟨m, hm⟩ := hKsup S hS hSH
  exact (lintegral_mono_set hm).trans_lt (hp m)

/-- The diagonal of the ambient pullback tensor. -/
def shellAux_s_form4 {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {F : NormalTubeCylinder → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) F)
    (e q : NormalTubeCylinder) : ℝ :=
  ksDirectionalEnergy ((ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form q) e

theorem shellAux_s_mfderiv_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → E) (hφ : φ = id) (y e : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y : E →L[ℝ] E) e = e := by
  subst hφ
  rw [mfderiv_id]
  rfl

theorem shellAux_s_constField (U : Set NormalTubeCylinder) (e : NormalTubeCylinder) :
    IsLocallyLipschitzKSVectorField 𝓘(ℝ, NormalTubeCylinder) U (fun _ => e) := by
  intro a s y _
  refine ⟨s, self_mem_nhdsWithin, 0, ?_⟩
  have h : ksVectorFieldInChart 𝓘(ℝ, NormalTubeCylinder) a (fun _ => e) = fun _ => e := by
    funext y
    have h1 : ((extChartAt 𝓘(ℝ, NormalTubeCylinder) a) :
        NormalTubeCylinder → NormalTubeCylinder) = id := by
      simp [mfld_simps]
    exact shellAux_s_mfderiv_id _ h1 _ _
  rw [h]
  exact LipschitzWith.lipschitzOnWith (LipschitzWith.const e)

theorem shellAux_s_form4_integrable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : NormalTubeCylinder → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) F)
    (e : NormalTubeCylinder) {K : Set NormalTubeCylinder} (hK : IsCompact K)
    (hKD : K ⊆ normalTubeCylinderDomain Ω) :
    IntegrableOn (shellAux_s_form4 hf e) K volume := by
  have h := ksPullbackTensor_integrableOn_compact 𝓘(ℝ, NormalTubeCylinder) hf (fun _ => e) (fun _ => e)
    (shellAux_s_constField _ e) (shellAux_s_constField _ e) hK hKD
  rw [shellAux_s_volume] at h
  exact h

theorem shellAux_s_form4_aemeasurable {Ω : Set ℂ} (hΩ : IsOpen Ω) {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {F : NormalTubeCylinder → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) F)
    (e : NormalTubeCylinder) :
    AEMeasurable (shellAux_s_form4 hf e)
      ((volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)) := by
  obtain ⟨C, hC, hCD, hCsup⟩ := shellAux_s_exhaust (shellAux_s_domain_open hΩ)
  have hU : normalTubeCylinderDomain Ω = ⋃ n, C n := by
    refine Set.Subset.antisymm (fun p hp => ?_) (Set.iUnion_subset hCD)
    obtain ⟨n, hn⟩ := hCsup {p} isCompact_singleton (Set.singleton_subset_iff.2 hp)
    exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
  rw [hU, aemeasurable_iUnion_iff]
  exact fun n => (shellAux_s_form4_integrable hf e (hC n) (hCD n)).aestronglyMeasurable.aemeasurable

/-- The line coordinates on the ambient cylinder attached to line coordinates on the disk. -/
def shellAux_s_lineEquiv (L : (ℝ × ℝ) ≃L[ℝ] ℂ) : ((ℂ × ℝ) × ℝ) ≃L[ℝ] NormalTubeCylinder :=
  ((ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr L)).trans shellAux_s_equiv

theorem shellAux_s_lineEquiv_apply (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (p : ℂ) (y s : ℝ) :
    shellAux_s_lineEquiv L ((p, y), s) = shellAux_s_equiv (p, L (y, s)) := rfl

theorem shellAux_s_form_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → E} (hφ : φ = id) (form : (x : E) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x))
    (q e : E) :
    form (φ q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q e) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q e) = form q e e := by
  subst hφ
  rw [mfderiv_id]
  rfl

theorem shellAux_s_slice {Ω : Set ℂ} (hΩ : IsOpen Ω) {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] {F : NormalTubeCylinder → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) F)
    (L : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ} (hB : IsOpen B) (hJ : IsOpen J) (hJo : J.OrdConnected)
    (hL : ∀ y s, L (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ B ∧ s ∈ J)
    {E : NormalTubeCylinder → ℝ≥0∞}
    (hE : E =ᵐ[(volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)]
      fun q => ENNReal.ofReal (shellAux_s_form4 hf (shellAux_s_equiv (0, L (0, 1))) q)) :
    ∃ G : NormalTubeCylinder → Z,
      G =ᵐ[(volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)] F ∧
      ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω,
        (∀ᵐ y ∂(volume : Measure ℝ).restrict B, ∀ a ∈ J, ∀ b ∈ J,
          edist (G (shellAux_s_equiv (p, L (y, a)))) (G (shellAux_s_equiv (p, L (y, b)))) ^ 2 ≤
            ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, E (shellAux_s_equiv (p, L (y, s)))) ∧
        ∀ᵐ y ∂(volume : Measure ℝ).restrict B, ∀ᵐ s ∂(volume : Measure ℝ).restrict J,
          Filter.Tendsto (fun h : ℝ => dist (G (shellAux_s_equiv (p, L (y, s + h))))
            (G (shellAux_s_equiv (p, L (y, s)))) / |h|) (𝓝[≠] 0)
            (𝓝 (Real.sqrt (shellAux_s_form4 hf (shellAux_s_equiv (0, L (0, 1)))
              (shellAux_s_equiv (p, L (y, s)))))) := by
  have hid : ((extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).symm :
      NormalTubeCylinder → NormalTubeCylinder) = id := by
    simp [mfld_simps]
  have hchart : shellAux_s_lineEquiv L '' ((Ω ×ˢ B) ×ˢ J) ⊆
      interior (extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).target ∩
        (extChartAt 𝓘(ℝ, NormalTubeCylinder) (0 : NormalTubeCylinder)).symm ⁻¹'
          normalTubeCylinderDomain Ω := by
    rintro _ ⟨⟨⟨p, y⟩, s⟩, ⟨⟨hp, hy⟩, hs⟩, rfl⟩
    refine ⟨by simp [mfld_simps], ?_⟩
    rw [Set.mem_preimage, hid, shellAux_s_lineEquiv_apply]
    exact shellAux_s_mem_domain.2 ⟨hp, (hL y s).2 ⟨hy, hs⟩⟩
  have hHaar1 : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hHaar2 : (volume : Measure ((ℂ × ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨G, hG, -, hline⟩ := ks_absolutelyContinuous_coordinateLines 𝓘(ℝ, NormalTubeCylinder) hf
    (0 : NormalTubeCylinder) (shellAux_s_lineEquiv L) (Ω ×ˢ B) J (hΩ.prod hB) hJ hJo hchart
  rw [shellAux_s_volume] at hG
  refine ⟨G, hG, ?_⟩
  -- the representative of the density along lines
  have hElines : ∀ᵐ x ∂(volume : Measure (ℂ × ℝ)), ∀ᵐ s ∂(volume : Measure ℝ),
      shellAux_s_lineEquiv L (x, s) ∈ normalTubeCylinderDomain Ω →
        E (shellAux_s_lineEquiv L (x, s)) = ENNReal.ofReal
          (shellAux_s_form4 hf (shellAux_s_equiv (0, L (0, 1))) (shellAux_s_lineEquiv L (x, s))) := by
    have h1 := (ae_restrict_iff' (shellAux_s_domain_open hΩ).measurableSet).1 hE
    have h2 := (shellAux_s_qmp (volume : Measure ((ℂ × ℝ) × ℝ)) (volume : Measure NormalTubeCylinder)
      (shellAux_s_lineEquiv L)).ae h1
    exact Measure.ae_ae_of_ae_prod h2
  have hmain : ∀ᵐ x ∂((volume : Measure ℂ).restrict Ω).prod ((volume : Measure ℝ).restrict B),
      (∀ a ∈ J, ∀ b ∈ J,
          edist (G (shellAux_s_lineEquiv L (x, a))) (G (shellAux_s_lineEquiv L (x, b))) ^ 2 ≤
            ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, E (shellAux_s_lineEquiv L (x, s))) ∧
        ∀ᵐ s ∂(volume : Measure ℝ).restrict J,
          Filter.Tendsto (fun h : ℝ => dist (G (shellAux_s_lineEquiv L (x, s + h)))
            (G (shellAux_s_lineEquiv L (x, s))) / |h|) (𝓝[≠] 0)
            (𝓝 (Real.sqrt (shellAux_s_form4 hf (shellAux_s_equiv (0, L (0, 1)))
              (shellAux_s_lineEquiv L (x, s))))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [hline, ae_restrict_of_ae hElines,
      ae_restrict_mem (hΩ.measurableSet.prod hB.measurableSet)] with x hx hxE hxm
    have hderiv : ∀ᵐ s ∂(volume : Measure ℝ).restrict J,
          Filter.Tendsto (fun h : ℝ => dist (G (shellAux_s_lineEquiv L (x, s + h)))
            (G (shellAux_s_lineEquiv L (x, s))) / |h|) (𝓝[≠] 0)
            (𝓝 (Real.sqrt (shellAux_s_form4 hf (shellAux_s_equiv (0, L (0, 1)))
              (shellAux_s_lineEquiv L (x, s))))) := by
      filter_upwards [hx.2] with s hs
      have h1 := shellAux_s_form_id hid (ksPullbackTensor 𝓘(ℝ, NormalTubeCylinder) hf).form
        (shellAux_s_lineEquiv L (x, s)) (shellAux_s_lineEquiv L (0, 1))
      have h2 := congrArg (fun r : ℝ => 𝓝 (Real.sqrt r)) h1
      have h3 := hs.trans_eq h2
      simp only [hid, id] at h3
      exact h3
    refine ⟨?_, hderiv⟩
    have hlt : ∀ a ∈ J, ∀ b ∈ J, a < b →
        edist (G (shellAux_s_lineEquiv L (x, a))) (G (shellAux_s_lineEquiv L (x, b))) ^ 2 ≤
          ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, E (shellAux_s_lineEquiv L (x, s)) := by
      intro a ha b hb hab
      have hsub : Set.Icc a b ⊆ J := hJo.out ha hb
      obtain ⟨m, hm, hmc⟩ := hx.1 a b hab.le hsub
      simp only [hid, id] at hmc
      have h2 := shellAux_s_line (c := fun s => G (shellAux_s_lineEquiv L (x, s))) hab hm hmc
        (ae_restrict_of_ae_restrict_of_subset hsub hderiv)
      rw [abs_of_pos (sub_pos.2 hab), Set.uIcc_of_le hab.le]
      refine h2.trans_eq ?_
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hxE, ae_restrict_mem measurableSet_Icc] with s hs hsm
      refine (hs ?_).symm
      exact shellAux_s_mem_domain.2 ⟨hxm.1, (hL _ _).2 ⟨hxm.2, hsub hsm⟩⟩
    intro a ha b hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact hlt a ha b hb h
    · simp
    · rw [edist_comm, abs_sub_comm, Set.uIcc_comm]
      exact hlt b hb a ha h
  have h3 := Measure.ae_ae_of_ae_prod hmain
  filter_upwards [h3] with p hp
  refine ⟨?_, ?_⟩
  · filter_upwards [hp] with y hy
    exact hy.1
  · filter_upwards [hp] with y hy
    exact hy.2

theorem shellAux_s_toPoint {Z : Type*} [MetricSpace Z] (L : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ}
    (hB : IsOpen B) (hL : ∀ y s, L (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ B ∧ s ∈ J)
    {v : ℂ} (hv : L (0, 1) = v) {g : ℂ → Z} {e : ℂ → ℝ≥0∞}
    (h : ∀ᵐ y ∂(volume : Measure ℝ).restrict B, ∀ a ∈ J, ∀ b ∈ J,
      edist (g (L (y, a))) (g (L (y, b))) ^ 2 ≤
        ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, e (L (y, s))) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1), ∀ h : ℝ,
      w + h • v ∈ diskHalfCylinder 1 →
      edist (g w) (g (w + h • v)) ^ 2 ≤
        ENNReal.ofReal |h| * ∫⁻ τ in Set.uIcc 0 h, e (w + τ • v) := by
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hq : QuasiMeasurePreserving (fun w : ℂ => (L.symm w).1) (volume : Measure ℂ)
      (volume : Measure ℝ) :=
    Measure.quasiMeasurePreserving_fst.comp
      (shellAux_s_qmp (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) L.symm)
  have h1 := hq.ae ((ae_restrict_iff' hB.measurableSet).1 h)
  refine (ae_restrict_iff' shellAux_s_half_open.measurableSet).2 ?_
  filter_upwards [h1] with w hw hwH t ht
  obtain ⟨⟨y, s⟩, rfl⟩ := L.surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply] at hw
  have hadd : ∀ τ : ℝ, L (y, s) + τ • v = L (y, s + τ) := by
    intro τ
    rw [← hv, ← map_smul, ← map_add]
    congr 1
    simp
  have hys := (hL y s).1 hwH
  rw [hadd] at ht
  have hyt := (hL y (s + t)).1 ht
  have h2 := hw hys.1 s hys.2 (s + t) hyt.2
  rw [add_sub_cancel_left] at h2
  rw [hadd]
  refine h2.trans_eq ?_
  congr 1
  simp only [hadd]
  have h3 := (measurePreserving_add_left (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft s) (fun σ => e (L (y, σ))) (Set.uIcc s (s + t))
  rw [← h3, Set.preimage_const_add_uIcc]
  simp

theorem shellAux_s_ae_lines (L : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ}
    (hB : IsOpen B) (hJ : IsOpen J)
    (hL : ∀ y s, L (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ B ∧ s ∈ J) {P : ℂ → Prop}
    (h : ∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1), P w) :
    ∀ᵐ y ∂(volume : Measure ℝ).restrict B, ∀ᵐ s ∂(volume : Measure ℝ).restrict J, P (L (y, s)) := by
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h1 := (shellAux_s_qmp (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) L).ae
    ((ae_restrict_iff' shellAux_s_half_open.measurableSet).1 h)
  refine Measure.ae_ae_of_ae_prod (p := fun x => P (L x)) ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine (ae_restrict_iff' (hB.measurableSet.prod hJ.measurableSet)).2 ?_
  filter_upwards [h1] with x hx hxm
  exact hx ((hL x.1 x.2).2 hxm)

theorem shellAux_s_ae_of_lines (L : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ}
    (hB : IsOpen B) (hJ : IsOpen J)
    (hL : ∀ y s, L (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ B ∧ s ∈ J) {P : ℂ → Prop}
    (hP : MeasurableSet {w | P w})
    (h : ∀ᵐ y ∂(volume : Measure ℝ).restrict B, ∀ᵐ s ∂(volume : Measure ℝ).restrict J, P (L (y, s))) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1), P w := by
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h1 := (Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × ℝ => P (L x))
    (hP.preimage L.continuous.measurable)).2 h
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have h2 := (shellAux_s_qmp (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) L.symm).ae
    ((ae_restrict_iff' (hB.measurableSet.prod hJ.measurableSet)).1 h1)
  refine (ae_restrict_iff' shellAux_s_half_open.measurableSet).2 ?_
  filter_upwards [h2] with w hw hwH
  rw [ContinuousLinearEquiv.apply_symm_apply] at hw
  refine hw ?_
  have h3 := (hL (L.symm w).1 (L.symm w).2).1 (by simpa using hwH)
  exact h3

theorem shellAux_s_speed_unique {Z : Type*} [MetricSpace Z] {c₁ c₂ : ℝ → Z} {J : Set ℝ}
    (hJ : IsOpen J) (heq : ∀ᵐ s ∂(volume : Measure ℝ).restrict J, c₁ s = c₂ s) {s : ℝ}
    (hs : s ∈ J) (h0 : c₁ s = c₂ s) {a b : ℝ}
    (h1 : Filter.Tendsto (fun h : ℝ => dist (c₁ (s + h)) (c₁ s) / |h|) (𝓝[≠] 0) (𝓝 a))
    (h2 : Filter.Tendsto (fun h : ℝ => dist (c₂ (s + h)) (c₂ s) / |h|) (𝓝[≠] 0) (𝓝 b)) : a = b := by
  refine tendsto_nhds_unique_of_frequently_eq h1 h2 ?_
  have h3 := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hJ.measurableSet).1 heq)
  have h4 : ∀ᵐ h ∂(volume : Measure ℝ), h ≠ 0 := by
    simp [ae_iff]
  have h5 := (Measure.dense_of_ae (h3.and h4)).closure_eq
  have h6 : (0 : ℝ) ∈ closure {h : ℝ | (s + h ∈ J → c₁ (s + h) = c₂ (s + h)) ∧ h ≠ 0} := by
    rw [h5]
    trivial
  have h7 : ∀ᶠ h : ℝ in 𝓝 0, s + h ∈ J := by
    have : ContinuousAt (fun h : ℝ => s + h) 0 := by fun_prop
    exact this.eventually_mem (by simpa using hJ.mem_nhds hs)
  rw [frequently_nhdsWithin_iff]
  refine ((mem_closure_iff_frequently.1 h6).and_eventually h7).mono ?_
  rintro h ⟨⟨h8, h9⟩, h10⟩
  exact ⟨by rw [h8 h10, h0], h9⟩

theorem shellAux_s_ofReal_sqrt (x : ℝ) : ENNReal.ofReal (Real.sqrt x) ^ 2 = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  rcases le_total 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    simp [ENNReal.ofReal_of_nonpos h]

theorem shellAux_s_form2_aemeasurable {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {g : ℂ → Z}
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) g) (v : ℂ) :
    AEMeasurable (fun w => (ksPullbackTensor 𝓘(ℝ, ℂ) hs).form w v v)
      ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) := by
  obtain ⟨C, hC, hCD, hCsup⟩ := shellAux_s_exhaust shellAux_s_half_open
  have hU : diskHalfCylinder 1 = ⋃ n, C n := by
    refine Set.Subset.antisymm (fun p hp => ?_) (Set.iUnion_subset hCD)
    obtain ⟨n, hn⟩ := hCsup {p} isCompact_singleton (Set.singleton_subset_iff.2 hp)
    exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
  have h1 : ∀ n, AEMeasurable (fun w => (ksPullbackTensor 𝓘(ℝ, ℂ) hs).form w v v)
      ((volume : Measure ℂ).restrict (C n)) := by
    intro n
    have := diskProto_diagMeasurable hs v (hC n) (hCD n)
    rwa [diskProto_volume] at this
  have h2 := aemeasurable_iUnion_iff.2 h1
  rwa [← hU] at h2

theorem shellAux_s_form2 {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {g G : ℂ → Z}
    (hs : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) g)
    (L : (ℝ × ℝ) ≃L[ℝ] ℂ) {B J : Set ℝ} (hB : IsOpen B) (hJ : IsOpen J) (hJo : J.OrdConnected)
    (hL : ∀ y s, L (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ B ∧ s ∈ J)
    {v : ℂ} (hv : L (0, 1) = v)
    (hG : G =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)] g)
    {ρ : ℂ → ℝ} {e : ℂ → ℝ≥0∞} (he : Measurable e)
    (heρ : e =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)] fun w => ENNReal.ofReal (ρ w))
    (hder : ∀ᵐ y ∂(volume : Measure ℝ).restrict B, ∀ᵐ s ∂(volume : Measure ℝ).restrict J,
      Filter.Tendsto (fun h : ℝ => dist (G (L (y, s + h))) (G (L (y, s))) / |h|) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (ρ (L (y, s)))))) :
    e =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)]
      fun w => ENNReal.ofReal ((ksPullbackTensor 𝓘(ℝ, ℂ) hs).form w v v) := by
  have hid : ((extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).symm : ℂ → ℂ) = id := by
    simp [mfld_simps]
  have hchart : L '' (B ×ˢ J) ⊆ interior (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).target ∩
        (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).symm ⁻¹' diskHalfCylinder 1 := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    refine ⟨by simp [mfld_simps], ?_⟩
    rw [Set.mem_preimage, hid]
    exact (hL y s).2 ⟨hy, hs⟩
  obtain ⟨g₂, hg₂, -, hline⟩ := ks_absolutelyContinuous_coordinateLines 𝓘(ℝ, ℂ) hs
    (0 : ℂ) L B J hB hJ hJo hchart
  rw [diskProto_volume] at hg₂
  have hm := (shellAux_s_form2_aemeasurable hs v).ennreal_ofReal
  have hkey : ∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1), e w = hm.mk _ w := by
    refine shellAux_s_ae_of_lines L hB hJ hL (measurableSet_eq_fun he hm.measurable_mk) ?_
    filter_upwards [hline, hder, shellAux_s_ae_lines L hB hJ hL (hG.trans hg₂.symm),
      shellAux_s_ae_lines L hB hJ hL heρ, shellAux_s_ae_lines L hB hJ hL hm.ae_eq_mk]
      with y hy1 hy2 hy3 hy4 hy5
    filter_upwards [hy1.2, hy2, hy3, hy4, hy5, ae_restrict_mem hJ.measurableSet]
      with s hs1 hs2 hs3 hs4 hs5 hsJ
    have h1 := shellAux_s_form_id hid (ksPullbackTensor 𝓘(ℝ, ℂ) hs).form (L (y, s)) (L (0, 1))
    have h2 := congrArg (fun r : ℝ => 𝓝 (Real.sqrt r)) h1
    have h3 := hs1.trans_eq h2
    simp only [hid, id] at h3
    have h4 := shellAux_s_speed_unique (c₁ := fun s => G (L (y, s))) (c₂ := fun s => g₂ (L (y, s)))
      hJ hy3 hsJ hs3 hs2 h3
    rw [hs4, ← hs5, ← shellAux_s_ofReal_sqrt, h4, shellAux_s_ofReal_sqrt, hv]
  filter_upwards [hkey, hm.ae_eq_mk] with w h1 h2
  rw [h1, ← h2]

theorem shellAux_s_circleEnergy_nonneg {X : Type*} [MetricSpace X] (I : X ≃ᵢ X) :
    0 ≤ circleEnergy I := by
  unfold circleEnergy
  positivity

theorem shellAux_s_circle {X : Type*} [MetricSpace X] {I : X ≃ᵢ X} {c : ℝ → X} {e : ℝ → ℝ≥0∞}
    (hfin : ∀ m : ℕ, ∫⁻ s in Set.Icc (-(m : ℝ)) m, e s < ⊤)
    (hline : ∀ a b : ℝ, edist (c a) (c b) ^ 2 ≤
      ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, e s)
    (hper : ∀ᵐ s ∂(volume : Measure ℝ), c (s + 2 * Real.pi) = I (c s)) :
    ENNReal.ofReal (circleEnergy I) ≤ ∫⁻ s in Set.Icc 0 (2 * Real.pi), e s := by
  have hcont : Continuous c := by
    rw [continuous_iff_continuousAt]
    intro s₀
    obtain ⟨m, hm⟩ := exists_nat_gt (|s₀| + 1)
    set M := ∫⁻ s in Set.Icc (-(m : ℝ)) m, e s with hM
    have hbound : ∀ᶠ s in 𝓝 s₀, edist (c s) (c s₀) ^ 2 ≤ ENNReal.ofReal |s₀ - s| * M := by
      filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      refine (hline s s₀).trans (mul_le_mul_right (lintegral_mono_set ?_) _)
      have h1 := abs_lt.1 hs
      have h2 := neg_abs_le s₀
      have h3 := le_abs_self s₀
      exact Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun s => ENNReal.ofReal |s₀ - s| * M) (𝓝 s₀) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal |s₀ - s|) (𝓝 s₀)
          (𝓝 (ENNReal.ofReal |s₀ - s₀|)) :=
        (ENNReal.continuous_ofReal.comp
          (by fun_prop : Continuous fun s : ℝ => |s₀ - s|)).tendsto s₀
      have h2 := ENNReal.Tendsto.mul_const (b := M) h1 (Or.inr (hfin m).ne)
      simpa using h2
    have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun s => zero_le) hbound
    rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
    rw [ENNReal.tendsto_nhds_zero] at hsq ⊢
    intro ε hε
    filter_upwards [hsq (ε ^ 2) (pos_iff_ne_zero.2 (pow_ne_zero 2 hε.ne'))] with s hs
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hs
  have heq : (fun s => c (s + 2 * Real.pi)) = fun s => I (c s) :=
    (Continuous.ae_eq_iff_eq volume (by fun_prop) (I.continuous.comp hcont)).1 hper
  have h0 : c (2 * Real.pi) = I (c 0) := by simpa using congrFun heq 0
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := hline 0 (2 * Real.pi)
  rw [h0, sub_zero, abs_of_pos hπ, Set.uIcc_of_le hπ.le] at h1
  have h2 : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (circleEnergy I) ≤
      edist (c 0) (I (c 0)) ^ 2 := by
    rw [← ENNReal.ofReal_mul hπ.le, circleEnergy, mul_div_cancel₀ _ hπ.ne', edist_dist,
      ← ENNReal.ofReal_pow dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (Metric.translationLength_nonneg I)
      (Metric.translationLength_le_dist I (c 0)) 2
  have h3 := h2.trans h1
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hπ) ENNReal.ofReal_ne_top).1 h3

theorem shellAux_s_line_finite {e : ℂ → ℝ≥0∞} (he : Measurable e)
    (hfin : ∀ K : Set ℂ, IsCompact K → K ⊆ diskHalfCylinder 1 → ∫⁻ w in K, e w < ⊤) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
      ∀ m : ℕ, ∫⁻ s in Set.Icc (-(m : ℝ)) m, e ⟨t, s⟩ < ⊤ := by
  have hU : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
      have h1 := (le_max_left t (1 / t)).trans_lt hn
      have h2 := (le_max_right t (1 / t)).trans_lt hn
      rw [div_lt_iff₀ ht] at h2
      refine ⟨n, ?_, by linarith⟩
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rintro ⟨n, h1, -⟩
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le h1
  have he' : Measurable fun x : ℝ × ℝ => e ⟨x.1, x.2⟩ :=
    he.comp Complex.measurableEquivRealProd.symm.measurable
  have h1 : ∀ n m : ℕ, ∀ᵐ t ∂(volume : Measure ℝ).restrict
      (Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)),
      ∫⁻ s in Set.Icc (-(m : ℝ)) m, e ⟨t, s⟩ < ⊤ := by
    intro n m
    have h2 := hfin (Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ℂ Set.Icc (-(m : ℝ)) m)
      (isCompact_Icc.reProdIm isCompact_Icc) (fun w hw => shellAux_s_mem_half.2
        ((by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le hw.1.1))
    have h3 := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding e
      (Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ℂ Set.Icc (-(m : ℝ)) m)
    have h4 : Complex.measurableEquivRealProd.symm ⁻¹'
        (Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ℂ Set.Icc (-(m : ℝ)) m) =
        Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Set.Icc (-(m : ℝ)) m := rfl
    rw [← h3, h4, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
    have h5 := lintegral_prod (μ := (volume : Measure ℝ).restrict
      (Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1))) (ν := (volume : Measure ℝ).restrict
      (Set.Icc (-(m : ℝ)) m)) (fun x : ℝ × ℝ => e ⟨x.1, x.2⟩) he'.aemeasurable
    have h6 := (h5.symm.trans_lt h2).ne
    exact ae_lt_top he'.lintegral_prod_right' h6
  rw [hU, ae_restrict_iUnion_iff]
  exact fun n => ae_all_iff.2 fun m => h1 n m

theorem shellAux_s_excess {A : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (h : ENNReal.ofReal c ≤ A) :
    ENNReal.ofReal c + ((A : EReal) - (c : EReal)).toENNReal = A := by
  rw [EReal.toENNReal_sub (by exact_mod_cast hc), EReal.toENNReal_coe, EReal.real_coe_toENNReal]
  exact add_tsub_cancel_of_le h

/-- Angular line coordinates `(y, s) ↦ y + i s`. -/
def shellAux_s_L₂ : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

/-- Radial line coordinates `(y, s) ↦ s + i y`. -/
def shellAux_s_L₁ : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm

theorem shellAux_s_L₁_apply (y s : ℝ) : shellAux_s_L₁ (y, s) = ⟨s, y⟩ := rfl

theorem shellAux_s_L₂_apply (y s : ℝ) : shellAux_s_L₂ (y, s) = ⟨y, s⟩ := rfl

theorem shellAux_s_L₁_mem (y s : ℝ) :
    shellAux_s_L₁ (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ Set.univ ∧ s ∈ Set.Ioi (0 : ℝ) := by
  rw [shellAux_s_L₁_apply, shellAux_s_mem_half]
  simp

theorem shellAux_s_L₂_mem (y s : ℝ) :
    shellAux_s_L₂ (y, s) ∈ diskHalfCylinder 1 ↔ y ∈ Set.Ioi (0 : ℝ) ∧ s ∈ Set.univ := by
  rw [shellAux_s_L₂_apply, shellAux_s_mem_half]
  simp

theorem shellAux_s_L₁_dir : shellAux_s_L₁ (0, 1) = 1 := by
  rw [shellAux_s_L₁_apply]
  rfl

theorem shellAux_s_L₂_dir : shellAux_s_L₂ (0, 1) = Complex.I := by
  rw [shellAux_s_L₂_apply]
  rfl

theorem shellAux_s_ambient_twist {Z : Type*} [MetricSpace Z] {I : Z ≃ᵢ Z} (s : DiskSection 1 I)
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    s.ambient ⟨t, θ + 2 * Real.pi⟩ = I (s.ambient ⟨t, θ⟩) := by
  have h1 : (⟨t, θ⟩ : ℂ) ∈ diskHalfCylinder 1 := shellAux_s_mem_half.2 ht
  have h2 : (⟨t, θ + 2 * Real.pi⟩ : ℂ) ∈ diskHalfCylinder 1 := shellAux_s_mem_half.2 ht
  rw [diskProto_ambient_eq s h1, diskProto_ambient_eq s h2, ← s.equivariant]
  congr 1
  refine Subtype.ext ?_
  change (⟨t, θ + 2 * Real.pi⟩ : ℂ) = ⟨t, θ⟩ + ⟨0, 2 * Real.pi⟩
  apply Complex.ext <;> simp

theorem shellAux_s_slice_package {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {I : Z ≃ᵢ Z} (s : DiskSection 1 I) {G₁ G₂ : ℂ → Z} {e₁ e₂ : ℂ → ℝ≥0∞} {ρ₁ ρ₂ : ℂ → ℝ}
    (he₁ : Measurable e₁) (he₂ : Measurable e₂)
    (hsm : AEStronglyMeasurable s.ambient ((volume : Measure ℂ).restrict (diskHalfCylinder 1)))
    (hL2 : ∀ K : Set ℂ, IsCompact K → K ⊆ diskHalfCylinder 1 → ∀ q : Z,
      ∫⁻ p in K, edist (s.ambient p) q ^ 2 < ⊤)
    (hi₁ : ∀ K : Set ℂ, IsCompact K → K ⊆ diskHalfCylinder 1 → ∫⁻ p in K, e₁ p < ⊤)
    (hi₂ : ∀ K : Set ℂ, IsCompact K → K ⊆ diskHalfCylinder 1 → ∫⁻ p in K, e₂ p < ⊤)
    (hG₁ : G₁ =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)] s.ambient)
    (hG₂ : G₂ =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)] s.ambient)
    (hρ₁ : e₁ =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)]
      fun w => ENNReal.ofReal (ρ₁ w))
    (hρ₂ : e₂ =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)]
      fun w => ENNReal.ofReal (ρ₂ w))
    (hl₁ : ∀ᵐ y ∂(volume : Measure ℝ).restrict Set.univ, ∀ a ∈ Set.Ioi (0 : ℝ),
      ∀ b ∈ Set.Ioi (0 : ℝ),
      edist (G₁ (shellAux_s_L₁ (y, a))) (G₁ (shellAux_s_L₁ (y, b))) ^ 2 ≤
        ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, e₁ (shellAux_s_L₁ (y, s)))
    (hl₂ : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Set.Ioi 0), ∀ a ∈ Set.univ, ∀ b ∈ Set.univ,
      edist (G₂ (shellAux_s_L₂ (y, a))) (G₂ (shellAux_s_L₂ (y, b))) ^ 2 ≤
        ENNReal.ofReal |b - a| * ∫⁻ s in Set.uIcc a b, e₂ (shellAux_s_L₂ (y, s)))
    (hd₁ : ∀ᵐ y ∂(volume : Measure ℝ).restrict Set.univ,
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
      Filter.Tendsto (fun h : ℝ => dist (G₁ (shellAux_s_L₁ (y, s + h)))
        (G₁ (shellAux_s_L₁ (y, s))) / |h|) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (ρ₁ (shellAux_s_L₁ (y, s))))))
    (hd₂ : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
      ∀ᵐ s ∂(volume : Measure ℝ).restrict Set.univ,
      Filter.Tendsto (fun h : ℝ => dist (G₂ (shellAux_s_L₂ (y, s + h)))
        (G₂ (shellAux_s_L₂ (y, s))) / |h|) (𝓝[≠] 0)
        (𝓝 (Real.sqrt (ρ₂ (shellAux_s_L₂ (y, s)))))) :
    ∃ hS : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient,
      (∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1),
        e₁ w + e₂ w = ENNReal.ofReal (normalTubeSlicePerpEnergy hS w)) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0), ENNReal.ofReal (circleEnergy I) ≤
        ∫⁻ θ in Set.Icc 0 (2 * Real.pi), e₂ ⟨t, θ⟩ := by
  have hS : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1) s.ambient :=
    shellAux_s_criterion he₁ he₂ shellAux_s_half_open hsm hL2 hi₁ hi₂ hG₁ hG₂
      (shellAux_s_toPoint shellAux_s_L₁ isOpen_univ shellAux_s_L₁_mem shellAux_s_L₁_dir hl₁)
      (shellAux_s_toPoint shellAux_s_L₂ isOpen_Ioi shellAux_s_L₂_mem shellAux_s_L₂_dir hl₂)
  refine ⟨hS, ?_, ?_⟩
  · have hT1 := shellAux_s_form2 hS shellAux_s_L₁ isOpen_univ isOpen_Ioi Set.ordConnected_Ioi
      shellAux_s_L₁_mem shellAux_s_L₁_dir hG₁ he₁ hρ₁ hd₁
    have hT2 := shellAux_s_form2 hS shellAux_s_L₂ isOpen_Ioi isOpen_univ Set.ordConnected_univ
      shellAux_s_L₂_mem shellAux_s_L₂_dir hG₂ he₂ hρ₂ hd₂
    have hn2 := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, ℂ) hS
    rw [diskProto_volume] at hn2
    filter_upwards [hT1, hT2, hn2] with w a1 a2 c2
    rw [a1, a2]
    exact (ENNReal.ofReal_add (c2.2 (1 : ℂ)) (c2.2 Complex.I)).symm
  · have hlG := shellAux_s_ae_lines shellAux_s_L₂ isOpen_Ioi isOpen_univ shellAux_s_L₂_mem hG₂
    have hlf := shellAux_s_line_finite he₂ hi₂
    filter_upwards [hlG, hlf, hl₂, ae_restrict_mem measurableSet_Ioi] with t k3 k4 k5 ht
    simp only [shellAux_s_L₂_apply, Measure.restrict_univ] at k3 k5
    refine shellAux_s_circle (c := fun θ => G₂ ⟨t, θ⟩) k4 (fun a b => k5 a trivial b trivial) ?_
    have k3' := (measurePreserving_add_right (volume : Measure ℝ)
      (2 * Real.pi)).quasiMeasurePreserving.ae k3
    filter_upwards [k3, k3'] with θ j1 j2
    rw [j2, j1]
    exact shellAux_s_ambient_twist s ht θ

theorem shellAux_s_frame₁ : shellAux_s_equiv (0, shellAux_s_L₁ (0, 1)) = EuclideanSpace.single 2 1 := by
  rw [shellAux_s_L₁_dir, shellAux_s_equiv_apply]
  ext i
  fin_cases i <;> simp [normalTubeCylinderPoint]

theorem shellAux_s_frame₂ : shellAux_s_equiv (0, shellAux_s_L₂ (0, 1)) = EuclideanSpace.single 3 1 := by
  rw [shellAux_s_L₂_dir, shellAux_s_equiv_apply]
  ext i
  fin_cases i <;> simp [normalTubeCylinderPoint]

theorem shellAux_s_slice_ambient {Ω : Set ℂ} {Z : Type*} [MetricSpace Z]
    (f : NormalTubeCylinderSection Ω Z) {p : ℂ} (hp : p ∈ Ω) {w : ℂ}
    (hw : w ∈ diskHalfCylinder 1) :
    (f.diskSlice ⟨p, hp⟩).ambient w = f.lift (shellAux_s_equiv (p, w)) := by
  rw [diskProto_ambient_eq _ hw]
  rfl

theorem shellAux_s_density_finite {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [IsCATZeroSpace Z] {F : NormalTubeCylinder → Z}
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) F)
    (e : NormalTubeCylinder) {E : NormalTubeCylinder → ℝ≥0∞}
    (hE : (fun q => ENNReal.ofReal (shellAux_s_form4 hf e q)) =ᵐ[(volume : Measure
        NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω)] E)
    (K : Set NormalTubeCylinder) (hK : IsCompact K) (hKD : K ⊆ normalTubeCylinderDomain Ω) :
    ∫⁻ q in K, E q < ⊤ := by
  have h1 : ∫⁻ q in K, E q = ∫⁻ q in K, ENNReal.ofReal (shellAux_s_form4 hf e q) :=
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hKD hE.symm)
  rw [h1]
  exact (shellAux_s_form4_integrable hf e hK hKD).lintegral_lt_top

/-- Almost every slice is Sobolev, its own tensor computes the ambient normal density, and the
circle energy bounds the angular integral. -/
theorem shellAux_s_slices {Ω : Set ℂ} (hΩ : IsOpen Ω) {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] (f : NormalTubeCylinderSection Ω Z)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    ∃ E₁ E₂ : NormalTubeCylinder → ℝ≥0∞,
      (∀ᵐ q ∂(volume : Measure NormalTubeCylinder).restrict (normalTubeCylinderDomain Ω),
        E₁ q + E₂ q = ENNReal.ofReal (normalTubePerpEnergy hf q)) ∧
      ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω, ∀ hp : p ∈ Ω,
        ∃ hS : HasLocallyFiniteKSEnergy 𝓘(ℝ, ℂ) (diskHalfCylinder 1)
          (f.diskSlice ⟨p, hp⟩).ambient,
        (∀ᵐ w ∂(volume : Measure ℂ).restrict (diskHalfCylinder 1),
          E₁ (shellAux_s_equiv (p, w)) + E₂ (shellAux_s_equiv (p, w)) =
            ENNReal.ofReal (normalTubeSlicePerpEnergy hS w)) ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
          ENNReal.ofReal (circleEnergy f.monodromy) ≤
            ∫⁻ θ in Set.Icc 0 (2 * Real.pi), E₂ (shellAux_s_equiv (p, ⟨t, θ⟩)) := by
  obtain ⟨E₁, hE₁m, hE₁⟩ := (shellAux_s_form4_aemeasurable hΩ hf
    (shellAux_s_equiv (0, shellAux_s_L₁ (0, 1)))).ennreal_ofReal
  obtain ⟨E₂, hE₂m, hE₂⟩ := (shellAux_s_form4_aemeasurable hΩ hf
    (shellAux_s_equiv (0, shellAux_s_L₂ (0, 1)))).ennreal_ofReal
  refine ⟨E₁, E₂, ?_, ?_⟩
  · have h1 := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, NormalTubeCylinder) hf
    rw [shellAux_s_volume] at h1
    filter_upwards [h1, hE₁, hE₂] with q hq h2 h3
    rw [← h2, ← h3, shellAux_s_frame₁, shellAux_s_frame₂]
    exact (ENNReal.ofReal_add (hq.2 _) (hq.2 _)).symm
  obtain ⟨G₁, hG₁, hs₁⟩ := shellAux_s_slice hΩ hf shellAux_s_L₁ isOpen_univ isOpen_Ioi
    Set.ordConnected_Ioi shellAux_s_L₁_mem hE₁.symm
  obtain ⟨G₂, hG₂, hs₂⟩ := shellAux_s_slice hΩ hf shellAux_s_L₂ isOpen_Ioi isOpen_univ
    Set.ordConnected_univ shellAux_s_L₂_mem hE₂.symm
  have hlen₁ := shellAux_s_slice_finite hΩ hE₁m.aemeasurable (shellAux_s_density_finite hf _ hE₁)
  have hlen₂ := shellAux_s_slice_finite hΩ hE₂m.aemeasurable (shellAux_s_density_finite hf _ hE₂)
  obtain ⟨-, hFm, hF2⟩ := id hf
  rw [shellAux_s_volume] at hFm hF2
  have hL2 := shellAux_s_slice_finite hΩ (Φ := fun q => edist (f.lift q) (f.lift 0) ^ 2)
    ((hFm.edist aestronglyMeasurable_const).pow_const 2)
    (fun K hK hKD => (hF2 K hK hKD).1 (f.lift 0))
  have hFs : ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω,
      AEStronglyMeasurable (fun w => f.lift (shellAux_s_equiv (p, w)))
        ((volume : Measure ℂ).restrict (diskHalfCylinder 1)) :=
    (hFm.comp_quasiMeasurePreserving
      (shellAux_s_mp_domain Ω).quasiMeasurePreserving).prodMk_left
  have hmeasΨ : ∀ p : ℂ, Measurable fun w : ℂ => shellAux_s_equiv (p, w) := fun p =>
    (shellAux_s_equiv.continuous.comp (by fun_prop : Continuous fun w : ℂ => (p, w))).measurable
  filter_upwards [hs₁, hs₂, shellAux_s_ae_slice hG₁, shellAux_s_ae_slice hG₂, hlen₁, hlen₂, hL2,
    hFs, shellAux_s_ae_slice hE₁, shellAux_s_ae_slice hE₂]
    with p h1 h2 hg1 hg2 hl1 hl2 hl hFp hr1 hr2 hp
  have hambae : (f.diskSlice ⟨p, hp⟩).ambient
      =ᵐ[(volume : Measure ℂ).restrict (diskHalfCylinder 1)]
      fun w => f.lift (shellAux_s_equiv (p, w)) := by
    filter_upwards [ae_restrict_mem shellAux_s_half_open.measurableSet] with w hw
    exact shellAux_s_slice_ambient f hp hw
  refine shellAux_s_slice_package (f.diskSlice ⟨p, hp⟩)
    (G₁ := fun w => G₁ (shellAux_s_equiv (p, w))) (G₂ := fun w => G₂ (shellAux_s_equiv (p, w)))
    (e₁ := fun w => E₁ (shellAux_s_equiv (p, w))) (e₂ := fun w => E₂ (shellAux_s_equiv (p, w)))
    (ρ₁ := fun w => shellAux_s_form4 hf (shellAux_s_equiv (0, shellAux_s_L₁ (0, 1)))
      (shellAux_s_equiv (p, w)))
    (ρ₂ := fun w => shellAux_s_form4 hf (shellAux_s_equiv (0, shellAux_s_L₂ (0, 1)))
      (shellAux_s_equiv (p, w)))
    (hE₁m.comp (hmeasΨ p)) (hE₂m.comp (hmeasΨ p)) (hFp.congr hambae.symm) ?_ hl1 hl2
    (Filter.EventuallyEq.trans hg1 hambae.symm) (Filter.EventuallyEq.trans hg2 hambae.symm)
    (Filter.EventuallyEq.symm hr1) (Filter.EventuallyEq.symm hr2) h1.1 h2.1 h1.2 h2.2
  intro K hK hKH q
  calc ∫⁻ w in K, edist ((f.diskSlice ⟨p, hp⟩).ambient w) q ^ 2
      ≤ ∫⁻ w in K, 2 * (edist (f.lift (shellAux_s_equiv (p, w))) (f.lift 0) ^ 2 +
          edist (f.lift 0) q ^ 2) := by
        refine setLIntegral_mono' hK.measurableSet fun w hw => ?_
        rw [shellAux_s_slice_ambient f hp (hKH hw)]
        exact shellAux_s_edist_sq _ _ _
    _ = 2 * ((∫⁻ w in K, edist (f.lift (shellAux_s_equiv (p, w))) (f.lift 0) ^ 2) +
          edist (f.lift 0) q ^ 2 * volume K) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const,
          setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hl K hK hKH,
        ENNReal.mul_lt_top (ENNReal.pow_lt_top (edist_lt_top _ _)) hK.measure_lt_top⟩)

theorem shellAux_slice_identity {Ω : Set ℂ} (hΩ : IsOpen Ω) {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] [IsCATZeroSpace Z] (f : NormalTubeCylinderSection Ω Z)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    ∀ᵐ p ∂(Measure.comap (Subtype.val : Ω → ℂ) normalTubeBaseArea),
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (circleEnergy f.monodromy) + (normalTubeEnergyExcess f p t).toENNReal =
          ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
            ENNReal.ofReal (normalTubePerpEnergy hf (normalTubeCylinderPoint p t θ)) := by
  obtain ⟨E₁, E₂, hE, hslice⟩ := shellAux_s_slices hΩ f hf
  have main : ∀ᵐ p ∂(volume : Measure ℂ).restrict Ω, ∀ hp : p ∈ Ω,
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (circleEnergy f.monodromy) +
            (normalTubeEnergyExcess f ⟨p, hp⟩ t).toENNReal =
          ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
            ENNReal.ofReal (normalTubePerpEnergy hf (normalTubeCylinderPoint p t θ)) := by
    filter_upwards [hslice, shellAux_s_ae_slice hE] with p h1 h2 hp
    obtain ⟨hS, h3, h4⟩ := h1 hp
    have k1 := shellAux_s_ae_lines shellAux_s_L₂ isOpen_Ioi isOpen_univ shellAux_s_L₂_mem h2
    have k2 := shellAux_s_ae_lines shellAux_s_L₂ isOpen_Ioi isOpen_univ shellAux_s_L₂_mem h3
    filter_upwards [k1, k2, h4] with t j1 j2 j3
    rw [Measure.restrict_univ] at j1 j2
    have hA : ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (normalTubePerpEnergy hf (normalTubeCylinderPoint p t θ)) =
        ∫⁻ θ in Set.Icc 0 (2 * Real.pi), ENNReal.ofReal (normalTubeSlicePerpEnergy hS ⟨t, θ⟩) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))
        (a := 0) (b := 2 * Real.pi))]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [j1, j2] with θ i1 i2
      exact i1.symm.trans i2
    rw [hA, normalTubeEnergyExcess_eq ⟨p, hp⟩ t hS]
    refine shellAux_s_excess (shellAux_s_circleEnergy_nonneg _)
      (j3.trans (lintegral_mono_ae (ae_restrict_of_ae ?_)))
    filter_upwards [j2] with θ i2
    exact le_add_self.trans_eq i2
  have h3 := (ae_restrict_iff_subtype hΩ.measurableSet).1 main
  unfold normalTubeBaseArea
  filter_upwards [h3] with p hp
  exact hp p.2
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

/-- A coordinate box in the logarithmic cylinder. -/
def shellAuxBox (U : Set ℂ) (I J : Set ℝ) : Set NormalTubeCylinder :=
  {q | (⟨q 0, q 1⟩ : ℂ) ∈ U ∧ q 2 ∈ I ∧ q 3 ∈ J}

theorem shellAux_f_box_measurable {U : Set ℂ} {I J : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) : MeasurableSet (shellAuxBox U I J) := by
  have h (i : Fin 4) : Measurable fun q : NormalTubeCylinder => q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have h01 : Measurable fun q : NormalTubeCylinder => (⟨q 0, q 1⟩ : ℂ) :=
    Complex.measurableEquivRealProd.symm.measurable.comp ((h 0).prodMk (h 1))
  exact (h01 hU).inter ((h 2 hI).inter (h 3 hJ))

theorem shellAux_f_log_pos {r : ℝ} (hr : 0 < r) (h : r ≤ 1 / 2) : 0 < Real.log (1 / r) := by
  apply Real.log_pos; rw [lt_div_iff₀ hr]; linarith

theorem shellAux_f_box_eq {U : Set ℂ} {R r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) (hR : r₂ ≤ R)
    (hR2 : R ≤ 1 / 2) :
    poincareTubeShellChart U R 0 ∩ normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus r₁ r₂) =
      shellAuxBox U (Set.Ioo (Real.log (1 / r₂)) (Real.log (1 / r₁))) (Set.Ioo 0 (2 * Real.pi)) := by
  have h2 : 0 < r₂ := hr₁.trans hr₂
  have hl2 := shellAux_f_log_pos h2 (hR.trans hR2)
  ext q
  have hn := smoothDensity_projection_norm q
  have e1 : r₁ < Real.exp (-q 2) ↔ q 2 < Real.log (1 / r₁) := by
    rw [one_div, Real.log_inv, ← Real.log_lt_iff_lt_exp hr₁]; constructor <;> intro h <;> linarith
  have e2 : Real.exp (-q 2) < r₂ ↔ Real.log (1 / r₂) < q 2 := by
    rw [one_div, Real.log_inv, ← Real.lt_log_iff_exp_lt h2]; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨⟨⟨hU, h0⟩, -⟩, h3⟩, h4⟩
    have h4' := h4.2
    change r₁ < ‖(normalTubeCylinderProjection q).2‖ ∧ ‖(normalTubeCylinderProjection q).2‖ < r₂ at h4'
    rw [hn, e1, e2] at h4'
    exact ⟨hU, ⟨h4'.2, h4'.1⟩, by simpa using h3⟩
  · rintro ⟨hU, ⟨h1, h2'⟩, h3⟩
    refine ⟨⟨⟨⟨hU, hl2.trans h1⟩, ?_⟩, by simpa using h3⟩, hU, ?_⟩
    · change 0 < ‖(normalTubeCylinderProjection q).2‖ ∧ ‖(normalTubeCylinderProjection q).2‖ < R
      rw [hn]; exact ⟨Real.exp_pos _, (e2.2 h1).trans_le hR⟩
    · change r₁ < ‖(normalTubeCylinderProjection q).2‖ ∧ ‖(normalTubeCylinderProjection q).2‖ < r₂
      rw [hn, e1, e2]; exact ⟨h2', h1⟩

theorem shellAux_f_restrict {Ω U : Set ℂ} (hUΩ : U ⊆ Ω) {a b : ℝ} (ha : 0 ≤ a) (J : Set ℝ)
    (hm : MeasurableSet (shellAuxBox U (Set.Ioo a b) J)) :
    (poincareTubeReferenceMeasure Ω).restrict (shellAuxBox U (Set.Ioo a b) J) =
      volume.restrict (shellAuxBox U (Set.Ioo a b) J) := by
  rw [poincareTubeReferenceMeasure, Measure.restrict_restrict hm, Set.inter_eq_left.2]
  exact fun q hq => ⟨hUΩ hq.1, ha.trans_lt hq.2.1.1⟩

/-- The elementary radial integral. -/
theorem shellAux_f_radial_integral (l κ K : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => l - κ / (2 * t) + K / t ^ 2) (Set.Ioo a b) ∧
    ∫ t in Set.Ioo a b, (l - κ / (2 * t) + K / t ^ 2) =
      l * (b - a) - κ / 2 * Real.log (b / a) + K * (1 / a - 1 / b) := by
  have hb : 0 < b := ha.trans_le hab
  have hcont : ContinuousOn (fun t : ℝ => l - κ / (2 * t) + K / t ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
    intro t ht
    have ht0 : t ≠ 0 := hne t ht
    have ht1 : (2 * t : ℝ) ≠ 0 := by positivity
    have ht2 : (t ^ 2 : ℝ) ≠ 0 := by positivity
    have c1 : ContinuousAt (fun t : ℝ => 2 * t) t := (continuous_const_mul 2).continuousAt
    have c2 : ContinuousAt (fun t : ℝ => t ^ 2) t := (continuous_pow 2).continuousAt
    have h1 : ContinuousAt (fun t : ℝ => κ / (2 * t)) t := continuousAt_const.div c1 ht1
    have h2 : ContinuousAt (fun t : ℝ => K / t ^ 2) t := continuousAt_const.div c2 ht2
    exact ((continuousAt_const.sub h1).add h2).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => l - κ / (2 * t) + K / t ^ 2) volume a b :=
    hcont.intervalIntegrable
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint).mono_set Set.Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => l * t - κ / 2 * Real.log t - K / t) ?_ hint]
  · rw [Real.log_div hb.ne' ha.ne']; ring
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have h1 := ((hasDerivAt_id t).const_mul l).sub ((Real.hasDerivAt_log ht0).const_mul (κ / 2))
    have h2 := h1.sub ((hasDerivAt_inv ht0).const_mul K)
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp; ring
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

theorem shellAux_f_base_measurable : Measurable fun q : NormalTubeCylinder => (⟨q 0, q 1⟩ : ℂ) := by
  have h (i : Fin 4) : Measurable fun q : NormalTubeCylinder => q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact Complex.measurableEquivRealProd.symm.measurable.comp ((h 0).prodMk (h 1))

theorem shellAux_f_base_qmp : QuasiMeasurePreserving
    (fun q : NormalTubeCylinder => (⟨q 0, q 1⟩ : ℂ)) volume volume := by
  refine ⟨shellAux_f_base_measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply shellAux_f_base_measurable hs]
  have h := shellAux_lintegral_cylinder (fun _ => 1) (U := s) (I := Set.univ) (J := Set.univ) hs
    MeasurableSet.univ MeasurableSet.univ aemeasurable_const
  rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure] at h
  change volume {q : NormalTubeCylinder | (⟨q 0, q 1⟩ : ℂ) ∈ s} = 0
  simpa using h

theorem shellAux_f_base_aemeasurable {Ω : Set ℂ} {g : ℂ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    AEMeasurable (fun q : NormalTubeCylinder => g ⟨q 0, q 1⟩)
      (volume.restrict (normalTubeCylinderDomain Ω)) :=
  hg.aemeasurable.comp_quasiMeasurePreserving
    (QuasiMeasurePreserving.restrict shellAux_f_base_qmp (fun _ hq => hq.1))

theorem shellAux_f_domain_open {Ω : Set ℂ} (hΩ : IsOpen Ω) : IsOpen (normalTubeCylinderDomain Ω) := by
  have h (i : Fin 4) : Continuous fun q : NormalTubeCylinder => q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h01 : Continuous fun q : NormalTubeCylinder => (⟨q 0, q 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))
  exact IsOpen.inter (hΩ.preimage h01)
    (isOpen_lt (f := fun _ : NormalTubeCylinder => (0 : ℝ)) continuous_const (h 2))

theorem shellAux_f_constField (U : Set NormalTubeCylinder) (v : NormalTubeCylinder) :
    IsLocallyLipschitzKSVectorField 𝓘(ℝ, NormalTubeCylinder) U (fun _ => v) := by
  intro a s y hy
  refine ⟨s, self_mem_nhdsWithin, 0, ?_⟩
  have : ksVectorFieldInChart 𝓘(ℝ, NormalTubeCylinder) a (fun _ => v) = fun _ => v := by
    funext y
    have h2 : ∀ e : PartialEquiv NormalTubeCylinder NormalTubeCylinder, e = PartialEquiv.refl _ →
        (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, NormalTubeCylinder) e (e.symm y) :
          NormalTubeCylinder →L[ℝ] NormalTubeCylinder) v = v := by
      rintro _ rfl
      change (mfderiv 𝓘(ℝ, NormalTubeCylinder) 𝓘(ℝ, NormalTubeCylinder) id y :
          NormalTubeCylinder →L[ℝ] NormalTubeCylinder) v = v
      rw [mfderiv_id]; rfl
    exact h2 _ (extChartAt_model_space_eq_id ℝ a)
  rw [this]
  exact LipschitzWith.lipschitzOnWith (LipschitzWith.const v)

section Energy
variable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {f : NormalTubeCylinderSection Ω Z}

theorem shellAux_f_energy_aemeasurable (hΩ : IsOpen Ω)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (i : Fin 4) : AEMeasurable (normalTubeDirectionalEnergy hf i)
      (volume.restrict (normalTubeCylinderDomain Ω)) := by
  have hD := shellAux_f_domain_open hΩ
  obtain ⟨K, hKc, hKi, hKU⟩ : ∃ K : ℕ → Set NormalTubeCylinder, (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ normalTubeCylinderDomain Ω) ∧ ⋃ n, K n = normalTubeCylinderDomain Ω := by
    have := hD.locallyCompactSpace
    refine ⟨fun n => Subtype.val '' compactCovering (normalTubeCylinderDomain Ω) n,
      fun n => (isCompact_compactCovering _ n).image continuous_subtype_val,
      fun n => by rintro _ ⟨x, -, rfl⟩; exact x.2, ?_⟩
    rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ, Subtype.range_coe]
  rw [← hKU, aemeasurable_iUnion_iff]
  intro n
  have h1 := ksPullbackTensor_integrableOn_compact 𝓘(ℝ, NormalTubeCylinder) hf
    (fun _ => (EuclideanSpace.single i 1 : NormalTubeCylinder))
    (fun _ => (EuclideanSpace.single i 1 : NormalTubeCylinder))
    (shellAux_f_constField _ _) (shellAux_f_constField _ _) (hKc n) (hKi n)
  exact h1.aestronglyMeasurable.aemeasurable.mono_ac (smoothDensity_cylinder_volume_ac.restrict _)

theorem shellAux_f_energy_nonneg
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    ∀ᵐ q ∂(volume.restrict (normalTubeCylinderDomain Ω)),
      0 ≤ normalTubePerpEnergy hf q ∧ 0 ≤ normalTubeParallelEnergy hf q := by
  have h := ksPullbackTensor_ae_symmetric_nonnegative 𝓘(ℝ, NormalTubeCylinder) hf
  have h' := (smoothDensity_cylinder_volume_ac.restrict (normalTubeCylinderDomain Ω)).ae_le h
  filter_upwards [h'] with q hq
  exact ⟨add_nonneg (hq.2 _) (hq.2 _), add_nonneg (hq.2 _) (hq.2 _)⟩

/-- The excess as a function on the ambient plane. -/
def shellAuxExc (f : NormalTubeCylinderSection Ω Z) (p : ℂ) (t : ℝ) : ℝ≥0∞ := by
  classical exact if h : p ∈ Ω then (normalTubeEnergyExcess f ⟨p, h⟩ t).toENNReal else 0

theorem shellAux_f_exc_identity (hΩ : IsOpen Ω)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    ∀ᵐ p ∂(volume.restrict Ω), ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (circleEnergy f.monodromy) + shellAuxExc f p t =
        ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (normalTubePerpEnergy hf (normalTubeCylinderPoint p t θ)) := by
  have h := shellAux_slice_identity hΩ f hf
  have hm : Measure.map (Subtype.val : Ω → ℂ) (Measure.comap Subtype.val normalTubeBaseArea) =
      volume.restrict Ω := map_comap_subtype_coe hΩ.measurableSet _
  rw [← hm, (MeasurableEmbedding.subtype_coe hΩ.measurableSet).ae_map_iff]
  filter_upwards [h] with p hp
  filter_upwards [hp] with t ht
  rw [← ht, shellAuxExc, dite_eq_left p.2]

theorem shellAux_f_defect_eq (hΩ : IsOpen Ω) {U : Set ℂ} (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (I : Set ℝ) :
    lintegral ((Measure.comap (Subtype.val : Ω → ℂ) normalTubeBaseArea).restrict (Subtype.val ⁻¹' U))
      (fun p => ∫⁻ t in I, (normalTubeEnergyExcess f p t).toENNReal) =
      ∫⁻ p in U, ∫⁻ t in I, shellAuxExc f p t := by
  have he := MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hm : Measure.map (Subtype.val : Ω → ℂ) (Measure.comap Subtype.val normalTubeBaseArea) =
      volume.restrict Ω := map_comap_subtype_coe hΩ.measurableSet _
  have h2 : volume.restrict U = Measure.map (Subtype.val : Ω → ℂ)
      ((Measure.comap Subtype.val normalTubeBaseArea).restrict (Subtype.val ⁻¹' U)) := by
    rw [← he.restrict_map, hm, Measure.restrict_restrict hU, Set.inter_eq_left.2 hUΩ]
  rw [h2, he.lintegral_map]
  refine lintegral_congr fun p => lintegral_congr fun t => ?_
  rw [shellAuxExc, dite_eq_left p.2]
end Energy

/-- Comparison of the coefficients with their explicit model. -/
theorem shellAux_f_coeff {κ A Λ C t ℓ : ℝ} (hκ : |κ| ≤ Λ) (hA : |A| ≤ Λ) (hC : 0 ≤ C) (ht : 1 ≤ t)
    (hℓ : ℓ = 2 * t + A) (h1 : t ≤ ℓ) :
    |κ / ℓ - κ / (2 * t)| + C / ℓ ^ 2 ≤ (Λ ^ 2 / 2 + C) / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hκ
  have e : κ / ℓ - κ / (2 * t) = -(κ * A) / (2 * t * ℓ) := by
    rw [div_sub_div _ _ hℓ0.ne' (by positivity)]
    rw [show κ * (2 * t) - ℓ * κ = -(κ * A) by rw [hℓ]; ring, mul_comm ℓ]
  have h2 : |κ / ℓ - κ / (2 * t)| ≤ Λ ^ 2 / 2 / t ^ 2 := by
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * t * ℓ), div_div]
    apply div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · rw [sq]; exact mul_le_mul hκ hA (abs_nonneg _) hΛ
    · nlinarith
  have h3 : C / ℓ ^ 2 ≤ C / t ^ 2 := by gcongr
  rw [add_div]; linarith
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Bounds
variable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {f : NormalTubeCylinderSection Ω Z}

theorem shellAux_f_box_domain {U : Set ℂ} (hUΩ : U ⊆ Ω) {a b : ℝ} (ha : 0 ≤ a) (J : Set ℝ) :
    shellAuxBox U (Set.Ioo a b) J ⊆ normalTubeCylinderDomain Ω :=
  fun _ hq => ⟨hUΩ hq.1, ha.trans_lt hq.2.1.1⟩

theorem shellAux_f_perp_aemeasurable (hΩ : IsOpen Ω)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift) :
    AEMeasurable (normalTubePerpEnergy hf) (volume.restrict (normalTubeCylinderDomain Ω)) :=
  (shellAux_f_energy_aemeasurable hΩ hf 2).add (shellAux_f_energy_aemeasurable hΩ hf 3)

theorem shellAux_f_coord_measurable (i : Fin 4) : Measurable fun q : NormalTubeCylinder => q i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- Fubini for the weighted normal energy, with the slice identity. -/
theorem shellAux_f_normal_fubini (hΩ : IsOpen Ω)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    {U : Set ℂ} (hU : MeasurableSet U) (hUΩ : U ⊆ Ω) {a b : ℝ} (ha : 0 ≤ a) (w : ℂ → ℝ → ℝ)
    (hw : AEMeasurable (fun q : NormalTubeCylinder => w ⟨q 0, q 1⟩ (q 2))
      (volume.restrict (normalTubeCylinderDomain Ω))) :
    ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)),
      ENNReal.ofReal (w ⟨q 0, q 1⟩ (q 2)) * ENNReal.ofReal (normalTubePerpEnergy hf q) =
    ∫⁻ p in U, ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (w p t) *
      (ENNReal.ofReal (circleEnergy f.monodromy) + shellAuxExc f p t) := by
  have hsub := shellAux_f_box_domain hUΩ ha (b := b) (Set.Ioo 0 (2 * Real.pi))
  have hm : AEMeasurable (fun q : NormalTubeCylinder => ENNReal.ofReal (w ⟨q 0, q 1⟩ (q 2)) *
      ENNReal.ofReal (normalTubePerpEnergy hf q))
      (volume.restrict (shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)))) :=
    ((hw.ennreal_ofReal.mul (shellAux_f_perp_aemeasurable hΩ hf).ennreal_ofReal)).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have h := shellAux_lintegral_cylinder _ hU measurableSet_Ioo measurableSet_Ioo hm
  refine Eq.trans h ?_
  have hid := ae_restrict_of_ae_restrict_of_subset hUΩ (shellAux_f_exc_identity hΩ hf)
  refine lintegral_congr_ae ?_
  filter_upwards [hid] with p hp
  have hp' := ae_restrict_of_ae_restrict_of_subset
    (fun t (ht : t ∈ Set.Ioo a b) => (show (0 : ℝ) < t from ha.trans_lt ht.1)) hp
  refine lintegral_congr_ae ?_
  filter_upwards [hp'] with t ht
  rw [ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  simp [normalTubeCylinderPoint]

theorem shellAux_f_lintegral_ofReal_ge {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  have h1 : ∫ x, g x ∂μ ≤ ∫ x, max (g x) 0 ∂μ :=
    integral_mono hg hg.pos_part (fun x => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg.pos_part (Filter.Eventually.of_forall fun x => le_max_right _ _)]
  refine lintegral_mono fun x => ?_
  rw [ENNReal.ofReal_max]; simp

/-- Integration over the base of the explicit radial integral. -/
theorem shellAux_f_base_integral {U : Set ℂ} (hUv : volume U ≠ ⊤) {l κ : ℂ → ℝ}
    (hl : IntegrableOn l U) (hκ : IntegrableOn κ U) (E K a b : ℝ) :
    IntegrableOn (fun p => E * (l p * (b - a) - κ p / 2 * Real.log (b / a) + K * (1 / a - 1 / b))) U ∧
    ∫ p in U, E * (l p * (b - a) - κ p / 2 * Real.log (b / a) + K * (1 / a - 1 / b)) =
      E * (∫ p in U, l p) * (b - a) - E / 2 * (∫ p in U, κ p) * Real.log (b / a) +
        E * K * (1 / a - 1 / b) * volume.real U := by
  have h1 : IntegrableOn (fun p => l p * (b - a)) U := hl.mul_const _
  have h2 : IntegrableOn (fun p => κ p / 2 * Real.log (b / a)) U := (hκ.div_const _).mul_const _
  have h3 : IntegrableOn (fun _ : ℂ => K * (1 / a - 1 / b)) U := integrableOn_const hUv
  refine ⟨((h1.sub h2).add h3).const_mul E, ?_⟩
  rw [integral_const_mul]
  have e1 : ∫ p in U, (l p * (b - a) - κ p / 2 * Real.log (b / a) + K * (1 / a - 1 / b)) =
      (∫ p in U, l p * (b - a)) - (∫ p in U, κ p / 2 * Real.log (b / a)) +
        ∫ _ in U, K * (1 / a - 1 / b) := by
    rw [← integral_sub h1 h2]; exact integral_add (h1.sub h2) h3
  rw [e1, integral_mul_const, integral_mul_const, integral_div, setIntegral_const, smul_eq_mul]
  ring
end Bounds
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Bounds
variable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {f : NormalTubeCylinderSection Ω Z} {l κ A : ℂ → ℝ}

theorem shellAux_f_weight_aemeasurable
    (hlm : AEStronglyMeasurable l (volume.restrict Ω))
    (hκm : AEStronglyMeasurable κ (volume.restrict Ω))
    (hAm : AEStronglyMeasurable A (volume.restrict Ω)) (C : ℝ) :
    AEMeasurable (fun q : NormalTubeCylinder => l ⟨q 0, q 1⟩ - κ ⟨q 0, q 1⟩ /
      (2 * q 2 + A ⟨q 0, q 1⟩) + C / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2)
      (volume.restrict (normalTubeCylinderDomain Ω)) := by
  have h2 : AEMeasurable (fun q : NormalTubeCylinder => 2 * q 2 + A ⟨q 0, q 1⟩)
      (volume.restrict (normalTubeCylinderDomain Ω)) :=
    ((shellAux_f_coord_measurable 2).const_mul 2).aemeasurable.add (shellAux_f_base_aemeasurable hAm)
  exact ((shellAux_f_base_aemeasurable hlm).sub ((shellAux_f_base_aemeasurable hκm).div h2)).add
    (aemeasurable_const.div (h2.pow_const 2))

theorem shellAux_f_radial_scaled (E l κ K : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => (l - κ / (2 * t) + K / t ^ 2) * E) (Set.Ioo a b) ∧
    ∫ t in Set.Ioo a b, (l - κ / (2 * t) + K / t ^ 2) * E =
      E * (l * (b - a) - κ / 2 * Real.log (b / a) + K * (1 / a - 1 / b)) := by
  obtain ⟨h1, h2⟩ := shellAux_f_radial_integral l κ K ha hab
  exact ⟨h1.mul_const E, by rw [integral_mul_const, h2, mul_comm]⟩

theorem shellAux_f_bounded_integrable {Ω U : Set ℂ} (hUv : volume U ≠ ⊤) (hU : MeasurableSet U)
    (hUΩ : U ⊆ Ω) {g : ℂ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict Ω)) {Λ : ℝ}
    (h : ∀ p ∈ Ω, |g p| ≤ Λ) : IntegrableOn g U := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hUv⟩
  refine Integrable.of_bound (hg.mono_measure (Measure.restrict_mono hUΩ le_rfl)) Λ ?_
  filter_upwards [ae_restrict_mem hU] with p hp
  exact h p (hUΩ hp)

/-- Integrated lower bound on a deep box. -/
theorem shellAux_f_lower (hΩ : IsOpen Ω) (hΩv : volume Ω ≠ ⊤) {Λ lo C₀ c T₀ : ℝ}
    (hlm : AEStronglyMeasurable l (volume.restrict Ω))
    (hκm : AEStronglyMeasurable κ (volume.restrict Ω))
    (hAm : AEStronglyMeasurable A (volume.restrict Ω))
    (hb : ∀ u ∈ Ω, 0 < l u ∧ l u ≤ Λ ∧ |κ u| ≤ Λ ∧ |A u| ≤ Λ) (hlo : 0 < lo) (hC : 0 ≤ C₀)
    (hc : 0 < c) (hT : 1 ≤ T₀)
    (hell : ∀ u ∈ Ω, ∀ t, T₀ < t → t ≤ 2 * t + A u ∧ 2 * t + A u ≤ 3 * t)
    (hw : ∀ u ∈ Ω, ∀ t, T₀ < t → lo ≤ l u - κ u / (2 * t + A u) - C₀ / (2 * t + A u) ^ 2)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (hE : 0 ≤ circleEnergy f.monodromy) {U : Set ℂ} (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    {a b : ℝ} (ha : T₀ ≤ a) (hab : a < b) (e : NormalTubeCylinder → ℝ)
    (he : ∀ᵐ q ∂volume.restrict (shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi))),
      (l ⟨q 0, q 1⟩ - κ ⟨q 0, q 1⟩ / (2 * q 2 + A ⟨q 0, q 1⟩) -
        C₀ / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2) * normalTubePerpEnergy hf q +
        c / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2 * normalTubeParallelEnergy hf q ≤ e q) :
    ENNReal.ofReal (circleEnergy f.monodromy * (∫ p in U, l p) * (b - a) -
        circleEnergy f.monodromy / 2 * (∫ p in U, κ p) * Real.log (b / a) +
        circleEnergy f.monodromy * (-(Λ ^ 2 / 2 + C₀)) * (1 / a - 1 / b) * volume.real U) +
      ENNReal.ofReal (min (c / 9) lo) * (∫⁻ p in U, ∫⁻ t in Set.Ioo a b, shellAuxExc f p t) +
      ENNReal.ofReal (min (c / 9) lo) *
        (∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)),
          ENNReal.ofReal (normalTubeParallelEnergy hf q / (q 2) ^ 2)) ≤
      ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)), ENNReal.ofReal (e q) := by
  set E := circleEnergy f.monodromy with hEdef
  set K := Λ ^ 2 / 2 + C₀ with hK
  set c₁ := min (c / 9) lo with hc₁
  have ha0 : 0 < a := by linarith
  have hBm := shellAux_f_box_measurable hU (measurableSet_Ioo (a := a) (b := b))
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * Real.pi))
  have hsub := shellAux_f_box_domain hUΩ ha0.le (b := b) (Set.Ioo 0 (2 * Real.pi))
  let w : ℂ → ℝ → ℝ := fun p t => l p - κ p / (2 * t + A p) + (-C₀) / (2 * t + A p) ^ 2
  have hwm : AEMeasurable (fun q : NormalTubeCylinder => w ⟨q 0, q 1⟩ (q 2))
      (volume.restrict (normalTubeCylinderDomain Ω)) :=
    shellAux_f_weight_aemeasurable hlm hκm hAm (-C₀)
  have hww : ∀ p t, w p t = l p - κ p / (2 * t + A p) - C₀ / (2 * t + A p) ^ 2 := by
    intro p t; simp only [w]; ring
  -- the normal part
  have h1 : ENNReal.ofReal (E * (∫ p in U, l p) * (b - a) - E / 2 * (∫ p in U, κ p) *
        Real.log (b / a) + E * (-K) * (1 / a - 1 / b) * volume.real U) +
      ENNReal.ofReal c₁ * (∫⁻ p in U, ∫⁻ t in Set.Ioo a b, shellAuxExc f p t) ≤
      ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)),
        ENNReal.ofReal (w ⟨q 0, q 1⟩ (q 2)) * ENNReal.ofReal (normalTubePerpEnergy hf q) := by
    rw [shellAux_f_normal_fubini hΩ hf hU hUΩ ha0.le w hwm]
    have hUv : volume U ≠ ⊤ := ((measure_mono hUΩ).trans_lt (lt_top_iff_ne_top.2 hΩv)).ne
    have hil : IntegrableOn l U := shellAux_f_bounded_integrable hUv hU hUΩ hlm
      (fun p hp => by rw [abs_of_pos (hb p hp).1]; exact (hb p hp).2.1)
    have hiκ : IntegrableOn κ U := shellAux_f_bounded_integrable hUv hU hUΩ hκm
      (fun p hp => (hb p hp).2.2.1)
    obtain ⟨hi, hval⟩ := shellAux_f_base_integral hUv hil hiκ E (-K) a b
    rw [← hval, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (shellAux_f_lintegral_ofReal_ge hi) le_rfl).trans
      ((le_lintegral_add _ _).trans (setLIntegral_mono' hU fun p hp => ?_))
    have hpΩ := hUΩ hp
    obtain ⟨hi2, hv2⟩ := shellAux_f_radial_scaled E (l p) (κ p) (-K) ha0 hab.le
    rw [← hv2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (shellAux_f_lintegral_ofReal_ge hi2) le_rfl).trans
      ((le_lintegral_add _ _).trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_))
    have htT : T₀ < t := ha.trans_lt ht.1
    have hw1 := hw p hpΩ t htT
    rw [← hww] at hw1
    have hco := shellAux_f_coeff (hb p hpΩ).2.2.1 (hb p hpΩ).2.2.2 hC (hT.trans htT.le)
      (rfl : 2 * t + A p = 2 * t + A p) (hell p hpΩ t htT).1
    have hcmp : l p - κ p / (2 * t) + -K / t ^ 2 ≤ w p t := by
      rw [hww]
      have := le_abs_self (κ p / (2 * t + A p) - κ p / (2 * t))
      rw [neg_div]; linarith
    rw [mul_add, ← ENNReal.ofReal_mul (by linarith)]
    gcongr
    exact (min_le_right _ _).trans hw1
  -- combine
  have h2 := lintegral_const_mul' (μ := volume.restrict (shellAuxBox U (Set.Ioo a b)
    (Set.Ioo 0 (2 * Real.pi)))) (ENNReal.ofReal c₁)
    (fun q => ENNReal.ofReal (normalTubeParallelEnergy hf q / (q 2) ^ 2)) ENNReal.ofReal_ne_top
  rw [← h2]
  refine (add_le_add h1 le_rfl).trans ((le_lintegral_add _ _).trans (lintegral_mono_ae ?_))
  filter_upwards [he, ae_restrict_mem hBm,
    ae_restrict_of_ae_restrict_of_subset hsub (shellAux_f_energy_nonneg hf)] with q hq hqB hn
  have hqΩ := hUΩ hqB.1
  have hqT : T₀ < q 2 := ha.trans_lt hqB.2.1.1
  have hq0 : 0 < q 2 := by linarith
  have hw1 := hw _ hqΩ _ hqT
  have hel := hell _ hqΩ _ hqT
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hq)
  rw [← hww, ← ENNReal.ofReal_mul (by rw [hww]; linarith),
    ← ENNReal.ofReal_mul (le_min (by positivity) hlo.le),
    ← ENNReal.ofReal_add (mul_nonneg (by rw [hww]; linarith) hn.1)
      (mul_nonneg (le_min (by positivity) hlo.le) (div_nonneg hn.2 (sq_nonneg _)))]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  have hℓ0 : 0 < 2 * q 2 + A ⟨q 0, q 1⟩ := hq0.trans_le hel.1
  have h3 : c / 9 / (q 2) ^ 2 ≤ c / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    nlinarith [hel.2]
  calc c₁ * (normalTubeParallelEnergy hf q / (q 2) ^ 2)
      ≤ c / 9 * (normalTubeParallelEnergy hf q / (q 2) ^ 2) := by
        gcongr
        · exact div_nonneg hn.2 (sq_nonneg _)
        · exact min_le_left _ _
    _ = c / 9 / (q 2) ^ 2 * normalTubeParallelEnergy hf q := by ring
    _ ≤ _ := by gcongr; exact hn.2
end Bounds
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Bounds
variable {Ω : Set ℂ} {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
  {f : NormalTubeCylinderSection Ω Z} {l κ A : ℂ → ℝ}

/-- Integrated upper bound on a deep box. -/
theorem shellAux_f_upper (hΩ : IsOpen Ω) (hΩv : volume Ω ≠ ⊤) {Λ lo C₀ T₀ : ℝ}
    (hlm : AEStronglyMeasurable l (volume.restrict Ω))
    (hκm : AEStronglyMeasurable κ (volume.restrict Ω))
    (hAm : AEStronglyMeasurable A (volume.restrict Ω))
    (hb : ∀ u ∈ Ω, 0 < l u ∧ l u ≤ Λ ∧ |κ u| ≤ Λ ∧ |A u| ≤ Λ) (hlo : 0 < lo) (hC : 0 ≤ C₀)
    (hT : 1 ≤ T₀)
    (hell : ∀ u ∈ Ω, ∀ t, T₀ < t → t ≤ 2 * t + A u ∧ 2 * t + A u ≤ 3 * t)
    (hw : ∀ u ∈ Ω, ∀ t, T₀ < t → lo ≤ l u - κ u / (2 * t + A u) - C₀ / (2 * t + A u) ^ 2)
    (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
    (hE : 0 ≤ circleEnergy f.monodromy) {U : Set ℂ} (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    {a b : ℝ} (ha : T₀ ≤ a) (hab : a < b) (e : NormalTubeCylinder → ℝ)
    (he : ∀ᵐ q ∂volume.restrict (shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi))),
      e q ≤ (l ⟨q 0, q 1⟩ - κ ⟨q 0, q 1⟩ / (2 * q 2 + A ⟨q 0, q 1⟩) +
        C₀ / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2) * normalTubePerpEnergy hf q +
        C₀ / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2 * normalTubeParallelEnergy hf q)
    {S : ℝ≥0∞} (hS : ∀ p ∈ Ω, ∫⁻ t in Set.Ioo a b, shellAuxExc f p t ≤ S) :
    ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)), ENNReal.ofReal (e q) ≤
      ENNReal.ofReal (circleEnergy f.monodromy * (∫ p in U, l p) * (b - a) -
        circleEnergy f.monodromy / 2 * (∫ p in U, κ p) * Real.log (b / a) +
        circleEnergy f.monodromy * (Λ ^ 2 / 2 + C₀) * (1 / a - 1 / b) * volume.real U) +
      ENNReal.ofReal (2 * Λ + C₀) * S * volume U +
      ENNReal.ofReal C₀ *
        (∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)),
          ENNReal.ofReal (normalTubeParallelEnergy hf q / (q 2) ^ 2)) := by
  set E := circleEnergy f.monodromy with hEdef
  set K := Λ ^ 2 / 2 + C₀ with hK
  have ha0 : 0 < a := by linarith
  have hBm := shellAux_f_box_measurable hU (measurableSet_Ioo (a := a) (b := b))
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * Real.pi))
  have hsub := shellAux_f_box_domain hUΩ ha0.le (b := b) (Set.Ioo 0 (2 * Real.pi))
  let w : ℂ → ℝ → ℝ := fun p t => l p - κ p / (2 * t + A p) + C₀ / (2 * t + A p) ^ 2
  have hwm : AEMeasurable (fun q : NormalTubeCylinder => w ⟨q 0, q 1⟩ (q 2))
      (volume.restrict (normalTubeCylinderDomain Ω)) :=
    shellAux_f_weight_aemeasurable hlm hκm hAm C₀
  have hpt : ∀ p ∈ Ω, ∀ t, T₀ < t → 0 < w p t ∧ w p t ≤ l p - κ p / (2 * t) + K / t ^ 2 ∧
      w p t ≤ 2 * Λ + C₀ := by
    intro p hp t ht
    have ht1 : 1 ≤ t := hT.trans ht.le
    have hl := hell p hp t ht
    have hℓ1 : 1 ≤ 2 * t + A p := ht1.trans hl.1
    have hw1 := hw p hp t ht
    have hq : 0 ≤ C₀ / (2 * t + A p) ^ 2 := div_nonneg hC (sq_nonneg _)
    have hco := shellAux_f_coeff (hb p hp).2.2.1 (hb p hp).2.2.2 hC ht1
      (rfl : 2 * t + A p = 2 * t + A p) hl.1
    have h3 := neg_le_abs (κ p / (2 * t + A p) - κ p / (2 * t))
    have h4 : |κ p / (2 * t + A p)| ≤ Λ := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * t + A p)]
      exact (div_le_self (abs_nonneg _) hℓ1).trans (hb p hp).2.2.1
    have h5 : C₀ / (2 * t + A p) ^ 2 ≤ C₀ := div_le_self hC (one_le_pow₀ hℓ1)
    have h6 := neg_le_abs (κ p / (2 * t + A p))
    have h7 := (hb p hp).2.1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [w] <;> linarith
  -- pointwise splitting
  have hPm : AEMeasurable (fun q : NormalTubeCylinder => ENNReal.ofReal (w ⟨q 0, q 1⟩ (q 2)) *
      ENNReal.ofReal (normalTubePerpEnergy hf q))
      (volume.restrict (shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)))) :=
    ((hwm.ennreal_ofReal.mul (shellAux_f_perp_aemeasurable hΩ hf).ennreal_ofReal)).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have h1 : ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)), ENNReal.ofReal (e q) ≤
      (∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)),
        ENNReal.ofReal (w ⟨q 0, q 1⟩ (q 2)) * ENNReal.ofReal (normalTubePerpEnergy hf q)) +
      ENNReal.ofReal C₀ * ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)),
          ENNReal.ofReal (normalTubeParallelEnergy hf q / (q 2) ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hPm]
    refine lintegral_mono_ae ?_
    filter_upwards [he, ae_restrict_mem hBm,
      ae_restrict_of_ae_restrict_of_subset hsub (shellAux_f_energy_nonneg hf)] with q hq hqB hn
    have hqΩ := hUΩ hqB.1
    have hqT : T₀ < q 2 := ha.trans_lt hqB.2.1.1
    have hq0 : 0 < q 2 := by linarith
    have hp1 := hpt _ hqΩ _ hqT
    have hel := hell _ hqΩ _ hqT
    refine (ENNReal.ofReal_le_ofReal hq).trans ?_
    rw [← ENNReal.ofReal_mul hp1.1.le, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_add (mul_nonneg hp1.1.le hn.1) (mul_nonneg hC (div_nonneg hn.2 (sq_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    have h3 : C₀ / (2 * q 2 + A ⟨q 0, q 1⟩) ^ 2 ≤ C₀ / (q 2) ^ 2 := by
      gcongr; exact hel.1
    calc _ ≤ C₀ / (q 2) ^ 2 * normalTubeParallelEnergy hf q := by gcongr; exact hn.2
      _ = _ := by ring
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [shellAux_f_normal_fubini hΩ hf hU hUΩ ha0.le w hwm]
  have hUv : volume U ≠ ⊤ := ((measure_mono hUΩ).trans_lt (lt_top_iff_ne_top.2 hΩv)).ne
  have hil : IntegrableOn l U := shellAux_f_bounded_integrable hUv hU hUΩ hlm
    (fun p hp => by rw [abs_of_pos (hb p hp).1]; exact (hb p hp).2.1)
  have hiκ : IntegrableOn κ U := shellAux_f_bounded_integrable hUv hU hUΩ hκm
    (fun p hp => (hb p hp).2.2.1)
  obtain ⟨hi, hval⟩ := shellAux_f_base_integral hUv hil hiκ E K a b
  -- the inner integral
  have hin : ∀ p ∈ U, 0 ≤ E * (l p * (b - a) - κ p / 2 * Real.log (b / a) + K * (1 / a - 1 / b)) ∧
      ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (w p t) * (ENNReal.ofReal E + shellAuxExc f p t) ≤
      ENNReal.ofReal (E * (l p * (b - a) - κ p / 2 * Real.log (b / a) + K * (1 / a - 1 / b))) +
        ENNReal.ofReal (2 * Λ + C₀) * S := by
    intro p hp
    have hpΩ := hUΩ hp
    obtain ⟨hi2, hv2⟩ := shellAux_f_radial_scaled E (l p) (κ p) K ha0 hab.le
    have hnn : ∀ t ∈ Set.Ioo a b, 0 ≤ (l p - κ p / (2 * t) + K / t ^ 2) * E := fun t ht => by
      have := hpt p hpΩ t (ha.trans_lt ht.1)
      exact mul_nonneg (by linarith) hE
    rw [← hv2]
    refine ⟨setIntegral_nonneg measurableSet_Ioo hnn, ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hi2
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hnn))]
    refine le_trans (setLIntegral_mono' (g := fun t => ENNReal.ofReal
      ((l p - κ p / (2 * t) + K / t ^ 2) * E) + ENNReal.ofReal (2 * Λ + C₀) * shellAuxExc f p t)
      measurableSet_Ioo fun t ht => ?_) ?_
    · have h2 := hpt p hpΩ t (ha.trans_lt ht.1)
      rw [mul_add, ← ENNReal.ofReal_mul h2.1.le]
      gcongr
      · exact h2.2.1
      · exact h2.2.2
    · rw [lintegral_add_left' hi2.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hS p hpΩ
  refine (setLIntegral_mono' hU fun p hp => (hin p hp).2).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, ← hval,
    ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall fun p hp => (hin p hp).1))]
end Bounds
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

section Pack
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
  [ConnectedSpace M] {S : SmoothQuasiProjectiveStructure E M}
  {C : QPCompactification S} {B : C.SNCBoundary} {N : C.NormalTubes B}
  {P : C.PoincareKahlerInput N} {K : C.PoincareKahler P}
  {j : Fin B.numComponents} {Ω : Set ℂ}
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- All deep constants, with the density bounds on deep boxes. -/
theorem shellAux_f_pack (D : PoincareTubeCoordinates K j Ω) {R : ℝ} (hR : 0 < R)
    (hRp : R ≤ D.patchRadius) (hRs : R ≤ 1 / 2)
    (hinside : ∀ u ∈ closure Ω, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → D.point (u, z) ∈ Set.range C.inclusion) :
    ∃ T₀ c C₀ Λ lo : ℝ, 1 ≤ T₀ ∧ Real.log 4 ≤ T₀ ∧ Real.log (1 / R) ≤ T₀ ∧ 0 < c ∧ 0 < C₀ ∧
      0 < lo ∧ 0 < Λ ∧
      (∀ u ∈ Ω, 0 < D.lambda u ∧ D.lambda u ≤ Λ ∧ |D.kappa u| ≤ Λ ∧ |D.A u| ≤ Λ) ∧
      (∀ u ∈ Ω, ∀ t, T₀ < t → t ≤ 2 * t + D.A u ∧ 2 * t + D.A u ≤ 3 * t) ∧
      (∀ u ∈ Ω, ∀ t, T₀ < t →
        lo ≤ D.lambda u - D.kappa u / (2 * t + D.A u) - C₀ / (2 * t + D.A u) ^ 2) ∧
      ∀ {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
        {f : NormalTubeCylinderSection Ω Z}
        (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder) (normalTubeCylinderDomain Ω) f.lift)
        {U : Set ℂ}, MeasurableSet U → U ⊆ Ω → ∀ {a b : ℝ}, T₀ ≤ a →
        ∀ᵐ q ∂volume.restrict (shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi))),
          (D.lambda ⟨q 0, q 1⟩ - D.kappa ⟨q 0, q 1⟩ / (2 * q 2 + D.A ⟨q 0, q 1⟩) -
              C₀ / (2 * q 2 + D.A ⟨q 0, q 1⟩) ^ 2) * normalTubePerpEnergy hf q +
              c / (2 * q 2 + D.A ⟨q 0, q 1⟩) ^ 2 * normalTubeParallelEnergy hf q ≤
            D.shellEnergyDensity R 0 hf q ∧
          D.shellEnergyDensity R 0 hf q ≤
            (D.lambda ⟨q 0, q 1⟩ - D.kappa ⟨q 0, q 1⟩ / (2 * q 2 + D.A ⟨q 0, q 1⟩) +
              C₀ / (2 * q 2 + D.A ⟨q 0, q 1⟩) ^ 2) * normalTubePerpEnergy hf q +
              C₀ / (2 * q 2 + D.A ⟨q 0, q 1⟩) ^ 2 * normalTubeParallelEnergy hf q := by
  obtain ⟨r₀, c, C₀, hr0, hr0R, hc, hC, hshell, hae⟩ := D.smooth_density hR hRs
  obtain ⟨t₀, ht₀⟩ := D.ell_bounds
  obtain ⟨Λ, hΛ, hb, -, -, -⟩ := shellAux_scalars_regular D
  obtain ⟨lower, hlow, hlowb⟩ := smoothDensity_lambda_lower D
  have hℓ : ∀ u t, D.ell u t = 2 * t + D.A u := fun u t => D.scalars.ell_eq u t
  have hlogR : Real.log (1 / R) ≤ Real.log (1 / r₀) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr0 hr0R)
  set T₀ := max (max 1 (Real.log 4)) (max t₀ (Real.log (1 / r₀))) with hT₀
  have hT1 : 1 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT4 : Real.log 4 ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hTt : t₀ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hTr : Real.log (1 / r₀) ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hexp : ∀ t, T₀ < t → Real.exp (-t) < r₀ := by
    intro t ht
    rw [← Real.lt_log_iff_exp_lt hr0]
    rw [one_div, Real.log_inv] at hTr; linarith
  refine ⟨T₀, c, C₀, Λ, lower / 2, hT1, hT4, hlogR.trans hTr, hc, hC, by linarith, hΛ, hb, ?_, ?_, ?_⟩
  · intro u hu t ht
    rw [← hℓ]; exact ht₀ u hu t (hTt.trans ht.le)
  · intro u hu t ht
    have hpt : (⟨(normalTubeCylinderPoint u t 0) 0, (normalTubeCylinderPoint u t 0) 1⟩ : ℂ) = u := by
      apply Complex.ext <;> simp [normalTubeCylinderPoint]
    have h2 : (normalTubeCylinderPoint u t 0) 2 = t := by simp [normalTubeCylinderPoint]
    have hmem : normalTubeCylinderPoint u t 0 ∈ poincareTubeShell Ω r₀ := by
      refine ⟨⟨by rw [hpt]; exact hu, by rw [h2]; linarith⟩, ?_⟩
      change 0 < ‖(normalTubeCylinderProjection _).2‖ ∧ ‖(normalTubeCylinderProjection _).2‖ < r₀
      rw [smoothDensity_projection_norm, h2]
      exact ⟨Real.exp_pos _, hexp t ht⟩
    have h := hshell _ hmem
    have hp1 : (normalTubeCylinderProjection (normalTubeCylinderPoint u t 0)).1 = u := hpt
    simp only [hp1, h2, hℓ] at h
    linarith [hlowb u hu]
  · intro Z _ _ _ f hf U hU hUΩ a b ha
    have hsub : shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)) ⊆
        poincareTubeShellChart Ω r₀ 0 := by
      rintro q ⟨h1, h2, h3⟩
      have hq2 : T₀ < q 2 := ha.trans_lt h2.1
      refine ⟨⟨⟨hUΩ h1, by linarith⟩, ?_⟩, by simpa using h3⟩
      change 0 < ‖(normalTubeCylinderProjection _).2‖ ∧ ‖(normalTubeCylinderProjection _).2‖ < r₀
      rw [smoothDensity_projection_norm]
      exact ⟨Real.exp_pos _, hexp _ hq2⟩
    have hBm := shellAux_f_box_measurable hU (measurableSet_Ioo (a := a) (b := b))
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * Real.pi))
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub (hae hf 0)
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub
      (shellAux_density_congr D hr0R hRp hinside hf)
    rw [shellAux_f_restrict hUΩ (by linarith) _ hBm] at h1 h2
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hq2] at hq1
    have hp1 : (normalTubeCylinderProjection q).1 = ⟨q 0, q 1⟩ := rfl
    simpa only [hℓ, hp1] using hq1
end Pack

/-- The corrected model is nonnegative. -/
theorem shellAux_f_model_nonneg {Ω U : Set ℂ} {l κ A : ℂ → ℝ} {Λ lo C₀ T₀ e : ℝ}
    (hUv : volume U ≠ ⊤) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (hlm : AEStronglyMeasurable l (volume.restrict Ω))
    (hκm : AEStronglyMeasurable κ (volume.restrict Ω))
    (hb : ∀ u ∈ Ω, 0 < l u ∧ l u ≤ Λ ∧ |κ u| ≤ Λ ∧ |A u| ≤ Λ) (hlo : 0 < lo) (hC : 0 ≤ C₀)
    (hT : 1 ≤ T₀)
    (hell : ∀ u ∈ Ω, ∀ t, T₀ < t → t ≤ 2 * t + A u ∧ 2 * t + A u ≤ 3 * t)
    (hw : ∀ u ∈ Ω, ∀ t, T₀ < t → lo ≤ l u - κ u / (2 * t + A u) - C₀ / (2 * t + A u) ^ 2)
    (he : 0 ≤ e) {a b : ℝ} (ha : T₀ ≤ a) (hab : a < b) :
    0 ≤ e * (∫ p in U, l p) * (b - a) - e / 2 * (∫ p in U, κ p) * Real.log (b / a) +
        e * (Λ ^ 2 / 2 + C₀) * (1 / a - 1 / b) * volume.real U := by
  have ha0 : 0 < a := by linarith
  have hil : IntegrableOn l U := shellAux_f_bounded_integrable hUv hU hUΩ hlm
    (fun p hp => by rw [abs_of_pos (hb p hp).1]; exact (hb p hp).2.1)
  have hiκ : IntegrableOn κ U := shellAux_f_bounded_integrable hUv hU hUΩ hκm
    (fun p hp => (hb p hp).2.2.1)
  rw [← (shellAux_f_base_integral hUv hil hiκ e (Λ ^ 2 / 2 + C₀) a b).2]
  refine setIntegral_nonneg hU fun p hp => ?_
  rw [← (shellAux_f_radial_scaled e (l p) (κ p) (Λ ^ 2 / 2 + C₀) ha0 hab.le).2]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
  have htT := ha.trans_lt ht.1
  have hco := shellAux_f_coeff (hb p (hUΩ hp)).2.2.1 (hb p (hUΩ hp)).2.2.2 hC (hT.trans htT.le)
    (rfl : 2 * t + A p = 2 * t + A p) (hell p (hUΩ hp) t htT).1
  have h1 := hw p (hUΩ hp) t htT
  have h2 := neg_le_abs (κ p / (2 * t + A p) - κ p / (2 * t))
  have h3 : 0 ≤ C₀ / (2 * t + A p) ^ 2 := div_nonneg hC (sq_nonneg _)
  exact mul_nonneg (by linarith) he

/-- Moving the outer end of the model annulus changes the model by a bounded amount. -/
theorem shellAux_f_model_shift {e l κ L τ T₀ s t t' : ℝ} (he : 0 ≤ e) (hl : |l| ≤ L)
    (hκ : |κ| ≤ L) (hτ : 0 < τ) (hs : τ ≤ s) (hst : s ≤ t) (ht : t ≤ t') (hT : s = t ∨ t ≤ T₀) :
    |(e * l * (t' - s) - e / 2 * κ * Real.log (t' / s)) -
      (e * l * (t' - t) - e / 2 * κ * Real.log (t' / t))| ≤
      e * L * (|T₀| + |Real.log (T₀ / τ)|) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans hl
  have hs0 : 0 < s := hτ.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have ht'0 : 0 < t' := ht0.trans_le ht
  have e1 : (e * l * (t' - s) - e / 2 * κ * Real.log (t' / s)) -
      (e * l * (t' - t) - e / 2 * κ * Real.log (t' / t)) =
      e * (l * (t - s) - κ * (Real.log (t / s) / 2)) := by
    rw [Real.log_div ht'0.ne' hs0.ne', Real.log_div ht'0.ne' ht0.ne', Real.log_div ht0.ne' hs0.ne']
    ring
  rw [e1, abs_mul, abs_of_nonneg he, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he
  have h1 : |t - s| ≤ |T₀| := by
    rcases hT with h | h
    · rw [h]; simp
    · rw [abs_of_nonneg (by linarith)]
      exact (by linarith : t - s ≤ T₀).trans (le_abs_self _)
  have h2 : |Real.log (t / s) / 2| ≤ |Real.log (T₀ / τ)| := by
    have h0 : 0 ≤ Real.log (t / s) := Real.log_nonneg ((one_le_div hs0).2 hst)
    rw [abs_of_nonneg (by linarith)]
    rcases hT with h | h
    · rw [h, div_self ht0.ne', Real.log_one]; simp
    · have : Real.log (t / s) ≤ Real.log (T₀ / τ) :=
        Real.log_le_log (by positivity) (by have : 0 ≤ T₀ := by linarith
                                            gcongr)
      exact (by linarith : Real.log (t / s) / 2 ≤ Real.log (T₀ / τ)).trans (le_abs_self _)
  calc _ ≤ |l * (t - s)| + |κ * (Real.log (t / s) / 2)| := abs_sub _ _
    _ ≤ L * |T₀| + L * |Real.log (T₀ / τ)| := by
      rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring
end

noncomputable section
open MeasureTheory TauCeti Manifold
open scoped Manifold ENNReal NNReal Topology
attribute [local instance] IsometryEquiv.instMulAction

theorem shellAux_f_point_continuous :
    Continuous fun q : ℂ × ℝ × ℝ => normalTubeCylinderPoint q.1 q.2.1 q.2.2 := by
  unfold normalTubeCylinderPoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

theorem shellAux_f_point_mp : MeasurePreserving
    (fun q : ℂ × ℝ × ℝ => normalTubeCylinderPoint q.1 q.2.1 q.2.2)
    ((volume : Measure ℂ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (volume : Measure NormalTubeCylinder) := by
  have hmeas := shellAux_f_point_continuous.measurable
  refine ⟨hmeas, Measure.ext fun A hA => ?_⟩
  have h := shellAux_lintegral_cylinder (A.indicator 1) (U := Set.univ) (I := Set.univ)
    (J := Set.univ) MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    ((measurable_one.indicator hA).aemeasurable)
  simp only [Set.mem_univ, and_self, Set.ofPred_true, Measure.restrict_univ,
    lintegral_indicator_one hA] at h
  rw [h, Measure.map_apply hmeas hA, ← lintegral_indicator_one (hmeas hA),
    lintegral_prod _ ((measurable_one.indicator (hmeas hA)).aemeasurable)]
  refine lintegral_congr fun p => ?_
  refine (lintegral_prod _ ?_).trans rfl
  exact ((measurable_one.indicator (hmeas hA)).comp measurable_prodMk_left).aemeasurable

theorem shellAux_f_point_injective :
    Function.Injective fun q : ℂ × ℝ × ℝ => normalTubeCylinderPoint q.1 q.2.1 q.2.2 := by
  rintro ⟨p, t, θ⟩ ⟨p', t', θ'⟩ h
  have h' : ∀ i : Fin 4, (normalTubeCylinderPoint p t θ) i = (normalTubeCylinderPoint p' t' θ') i :=
    fun i => congrArg (fun q : NormalTubeCylinder => q i) h
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3
  simp only [normalTubeCylinderPoint] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  exact Prod.ext (Complex.ext h0 h1) (Prod.ext h2 h3)

/-- Bounding a box integral by the product integral of the weighted parallel energy. -/
theorem shellAux_f_box_le_prod (G : NormalTubeCylinder → ℝ≥0∞) {U D : Set ℂ} (hUD : U ⊆ D)
    {a b a₀ : ℝ} (ha : a₀ ≤ a) :
    ∫⁻ q in shellAuxBox U (Set.Ioo a b) (Set.Ioo 0 (2 * Real.pi)), G q ≤
      ∫⁻ q in D ×ˢ (Set.Ioi a₀ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)),
        G (normalTubeCylinderPoint q.1 q.2.1 q.2.2)
        ∂(normalTubeBaseArea.prod (volume.prod volume)) := by
  have he : MeasurableEmbedding fun q : ℂ × ℝ × ℝ => normalTubeCylinderPoint q.1 q.2.1 q.2.2 :=
    shellAux_f_point_continuous.measurable.measurableEmbedding shellAux_f_point_injective
  rw [← shellAux_f_point_mp.setLIntegral_comp_preimage_emb he]
  refine lintegral_mono_set ?_
  rintro ⟨p, t, θ⟩ hq
  obtain ⟨h1, h2, h3⟩ := hq
  have e2 : (normalTubeCylinderPoint p t θ) 2 = t := by simp [normalTubeCylinderPoint]
  have e3 : (normalTubeCylinderPoint p t θ) 3 = θ := by simp [normalTubeCylinderPoint]
  have e0 : (⟨(normalTubeCylinderPoint p t θ) 0, (normalTubeCylinderPoint p t θ) 1⟩ : ℂ) = p := by
    apply Complex.ext <;> simp [normalTubeCylinderPoint]
  simp only [e0, e2, e3] at h1 h2 h3
  exact ⟨hUD h1, ha.trans_lt h2.1, h3.1.le, h3.2.le⟩

theorem shellAux_f_coe_ofReal_ge (x : ℝ) : ((x : ℝ) : EReal) ≤ ((ENNReal.ofReal x : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
end

/-- Uniform energy comparisons for annuli in a smooth-divisor product patch. -/
theorem poincareTube_shell_annulus
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {S : SmoothQuasiProjectiveStructure E M} {C : QPCompactification S}
    {B : C.SNCBoundary} {N : C.NormalTubes B}
    {P : C.PoincareKahlerInput N} {K : C.PoincareKahler P}
    {X G Z : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [SimplyConnectedSpace X] [MetricSpace Z] [CompleteSpace Z] [IsCATZeroSpace Z]
    {π : X → M} {ρ : G →* (Z ≃ᵢ Z)} {k : FlatBundleSection ρ X}
    (hπ : IsQuotientCoveringMap π G)
    (hk : PrototypeLocallyLipschitz E π (k : X → Z))
    (hss : PrototypePeripheralSemisimple N π ρ)
    (Q : PrototypeTubeDiskPatch (G := G) N π)
    (D : PoincareTubeCoordinates K Q.component Q.disk)
    (hcenter : D.center = Q.frameCenter) (hchart : D.chart = Q.chart)
    {R : ℝ} (hR : 0 < R) (hRpatch : R ≤ D.patchRadius) (hRsmall : R ≤ 1 / 2)
    (hv : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
      (normalTubeCylinderDomain Q.disk)
      (Q.cylinderSection (buildPrototypeSection N k hπ hk hss)).lift) :
    ∃ r₀ c C₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (U : Set ℂ), MeasurableSet U → U ⊆ Q.disk →
      ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
        let V := poincareTubeShellChart U R 0 ∩
          normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus r₁ r₂)
        let μ := poincareTubeReferenceMeasure Q.disk
        let m := D.modelAnnulusIntegral (ρ Q.meridian) U r₁ r₂
        let Ev := ∫⁻ q in V, ENNReal.ofReal (D.shellEnergyDensity R 0 hv q) ∂μ
        (Ev < ∞ ∧ |Ev.toReal - m| ≤ C₀) ∧
        ∀ (f : NormalTubeCylinderSection Q.disk Z), f.monodromy = ρ Q.meridian →
        ∀ (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
            (normalTubeCylinderDomain Q.disk) f.lift),
          let Ef := ∫⁻ q in V, ENNReal.ofReal (D.shellEnergyDensity R 0 hf q) ∂μ
          let defect := lintegral
            ((Measure.comap (Subtype.val : Q.disk → ℂ) normalTubeBaseArea).restrict
              (Subtype.val ⁻¹' U))
            (fun p => ∫⁻ t in Set.Ioo (Real.log (1 / r₂)) (Real.log (1 / r₁)),
              (normalTubeEnergyExcess f p t).toENNReal)
          let tangential := ∫⁻ q in V,
            ENNReal.ofReal (normalTubeParallelEnergy hf q / (q 2) ^ 2) ∂μ
          ((m - C₀ : ℝ) : EReal) ≤ Ef.toEReal ∧
            (r₂ ≤ r₀ → ((m - C₀ : ℝ) : EReal) +
              (ENNReal.ofReal c * defect).toEReal +
              (ENNReal.ofReal c * tangential).toEReal ≤ Ef.toEReal) := by
  have hΩ : IsOpen Q.disk := Metric.isOpen_ball
  have hΩv : volume Q.disk ≠ ⊤ := (measure_ball_lt_top (x := Q.center) (r := Q.radius)).ne
  have hin := shellAux_patch_inside Q D hcenter hchart
  obtain ⟨T₀, c, C₀, Λ, lo, hT1, hT4, hTR, hc, hC, hlo, hΛ, hb, hell, hw, hae⟩ :=
    shellAux_f_pack D hR hRpatch hRsmall hin
  obtain ⟨-, -, -, hlm, hκm, hAm⟩ := shellAux_scalars_regular D
  have hLip := shellAux_prototype_locallyLipschitz N hπ hk hss (buildPrototypeSection N k hπ hk hss)
  have hexc := prototypeSection_uniform_normalExcess hπ hk hss Q hLip
  have hpar := prototypeSection_weighted_parallelEnergy hπ hk hss Q hLip hv
  set v := Q.cylinderSection (buildPrototypeSection N k hπ hk hss) with hvdef
  have hvm : v.monodromy = ρ Q.meridian := rfl
  set E₀ := circleEnergy (ρ Q.meridian) with hE₀
  have hE : 0 ≤ E₀ := by rw [hE₀, circleEnergy]; positivity
  set τ := Real.log (1 / R) with hτdef
  have hτ : 0 < τ := shellAux_f_log_pos hR hRsmall
  obtain ⟨Cout, hCout0, hout⟩ := shellAux_density_outer D hR hRpatch hin (T₀ + 1)
  obtain ⟨Wf, hWf, hWfle⟩ := shellAux_lipschitz_outer_finite Q D hcenter hchart hLip v
    (fun q => rfl) hv hτ (T₀ + 1)
  simp only at hexc hpar
  set S := ⨆ p : Q.disk, ∫⁻ t in Set.Ioi (Real.log 4), (normalTubeEnergyExcess v p t).toENNReal
    with hS
  set Wpar := ∫⁻ q in Q.disk ×ˢ (Set.Ioi (Real.log 4) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)),
        ENNReal.ofReal (normalTubeParallelEnergy (f := v) hv
          (normalTubeCylinderPoint q.1 q.2.1 q.2.2) / q.2.1 ^ 2)
        ∂(normalTubeBaseArea.prod (volume.prod volume)) with hWpar
  set a₀ := volume.real Q.disk with ha₀
  have ha₀0 : 0 ≤ a₀ := measureReal_nonneg
  set Cd := E₀ * (Λ * a₀) * (|T₀| + |Real.log (T₀ / τ)|) with hCd
  set Ck := E₀ * (Λ ^ 2 / 2 + C₀) * a₀ with hCk
  have hCd0 : 0 ≤ Cd := by positivity
  have hCk0 : 0 ≤ Ck := by positivity
  set Wv : ℝ≥0∞ := ENNReal.ofReal Cout * Wf + (ENNReal.ofReal (2 * Λ + C₀) * S * volume Q.disk +
    ENNReal.ofReal C₀ * Wpar) with hWv
  have hWvfin : Wv ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWf.ne,
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hexc.ne) hΩv,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpar.ne⟩⟩
  have hWv0 : 0 ≤ Wv.toReal := ENNReal.toReal_nonneg
  refine ⟨Real.exp (-T₀), min (c / 9) lo, Cd + Ck + Wv.toReal + 1, Real.exp_pos _, ?_,
    lt_min (by positivity) hlo, by positivity, ?_⟩
  · rw [← Real.le_log_iff_exp_le hR]
    rw [hτdef, one_div, Real.log_inv] at hTR; linarith
  intro U hU hUΩ r₁ r₂ hr1 hr12 hr2R
  have hr2 : 0 < r₂ := hr1.trans hr12
  set t₁ := Real.log (1 / r₁) with ht₁
  set t₂ := Real.log (1 / r₂) with ht₂
  have h2τ : τ ≤ t₂ := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr2 hr2R)
  have h12 : t₂ < t₁ := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hr1 hr12)
  have ht20 : 0 < t₂ := hτ.trans_le h2τ
  set J : Set ℝ := Set.Ioo 0 (2 * Real.pi) with hJ
  have hbox : poincareTubeShellChart U R 0 ∩
      normalTubeCylinderProjection ⁻¹' (U ×ˢ complexAnnulus r₁ r₂) = shellAuxBox U (Set.Ioo t₂ t₁) J :=
    shellAux_f_box_eq hr1 hr12 hr2R hRsmall
  have hBm : ∀ (V : Set ℂ) (_ : MeasurableSet V) (a b : ℝ), MeasurableSet (shellAuxBox V (Set.Ioo a b) J) :=
    fun V hV a b => shellAux_f_box_measurable hV measurableSet_Ioo measurableSet_Ioo
  have hres : (poincareTubeReferenceMeasure Q.disk).restrict (shellAuxBox U (Set.Ioo t₂ t₁) J) =
      volume.restrict (shellAuxBox U (Set.Ioo t₂ t₁) J) :=
    shellAux_f_restrict hUΩ ht20.le J (hBm U hU _ _)
  have hUv : volume U ≠ ⊤ := ((measure_mono hUΩ).trans_lt (lt_top_iff_ne_top.2 hΩv)).ne
  have hUa : volume.real U ≤ a₀ := measureReal_mono hUΩ hΩv
  set lU := ∫ p in U, D.lambda p with hlU
  set κU := ∫ p in U, D.kappa p with hκU
  have hlUb : |lU| ≤ Λ * a₀ := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := U) (f := D.lambda) (C := Λ)
      (lt_top_iff_ne_top.2 hUv) (fun p hp => by
        rw [Real.norm_of_nonneg (hb p (hUΩ hp)).1.le]; exact (hb p (hUΩ hp)).2.1)
    exact this.trans (by gcongr)
  have hκUb : |κU| ≤ Λ * a₀ := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := U) (f := D.kappa) (C := Λ)
      (lt_top_iff_ne_top.2 hUv) (fun p hp => (hb p (hUΩ hp)).2.2.1)
    exact this.trans (by gcongr)
  have hm : D.modelAnnulusIntegral (ρ Q.meridian) U r₁ r₂ =
      E₀ * lU * (t₁ - t₂) - E₀ / 2 * κU * Real.log (t₁ / t₂) := rfl
  set m := D.modelAnnulusIntegral (ρ Q.meridian) U r₁ r₂ with hmdef
  -- size of the correction term
  have hcorr : ∀ a b : ℝ, T₀ ≤ a → a < b → 0 ≤ (1 / a - 1 / b) * volume.real U ∧
      E₀ * (Λ ^ 2 / 2 + C₀) * (1 / a - 1 / b) * volume.real U ≤ Ck := by
    intro a b ha hab
    have ha1 : 1 ≤ a := hT1.trans ha
    have h1 : 0 ≤ 1 / a - 1 / b := sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hab.le)
    have h2 : 1 / a - 1 / b ≤ 1 := by
      have h3 : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1
      have h4 : 0 ≤ 1 / b := by have : 0 < b := by linarith
                                positivity
      linarith
    have h5 : (0 : ℝ) ≤ volume.real U := measureReal_nonneg
    refine ⟨mul_nonneg h1 h5, ?_⟩
    calc _ = E₀ * (Λ ^ 2 / 2 + C₀) * ((1 / a - 1 / b) * volume.real U) := by ring
      _ ≤ E₀ * (Λ ^ 2 / 2 + C₀) * (1 * a₀) := by gcongr
      _ = Ck := by rw [hCk]; ring
  -- comparison of the models
  have hshift : max t₂ T₀ < t₁ → |m - (E₀ * lU * (t₁ - max t₂ T₀) -
      E₀ / 2 * κU * Real.log (t₁ / max t₂ T₀))| ≤ Cd := by
    intro h
    rw [hm]
    exact shellAux_f_model_shift hE hlUb hκUb hτ h2τ (le_max_left _ _) h.le
      (by rcases le_total t₂ T₀ with h' | h'
          · right; rw [max_eq_right h']
          · left; rw [max_eq_left h'])
  have hsmallm : t₁ ≤ max t₂ T₀ → |m| ≤ Cd := by
    intro h
    have h' : t₁ ≤ T₀ := by
      rcases le_max_iff.1 h with h | h
      · linarith
      · exact h
    have := shellAux_f_model_shift (t := t₁) (t' := t₁) hE hlUb hκUb hτ h2τ h12.le le_rfl (Or.inr h')
    rw [sub_self, mul_zero, div_self (by linarith : t₁ ≠ 0), Real.log_one, mul_zero, sub_zero, sub_zero,
      ← hm] at this
    exact this
  simp only [hbox, hres]
  -- lower bounds
  have lower : ∀ (f : NormalTubeCylinderSection Q.disk Z), f.monodromy = ρ Q.meridian →
      ∀ (hf : HasLocallyFiniteKSEnergy 𝓘(ℝ, NormalTubeCylinder)
        (normalTubeCylinderDomain Q.disk) f.lift),
        ((m - (Cd + Ck) : ℝ) : EReal) ≤ ((∫⁻ q in shellAuxBox U (Set.Ioo t₂ t₁) J,
          ENNReal.ofReal (D.shellEnergyDensity R 0 hf q) : ℝ≥0∞) : EReal) := by
    intro f hfm hf
    by_cases hat : max t₂ T₀ < t₁
    · have h := shellAux_f_lower hΩ hΩv hlm hκm hAm hb hlo hC.le hc hT1 hell hw hf
        (by rw [hfm]; exact hE) hU hUΩ (le_max_right t₂ T₀) hat (D.shellEnergyDensity R 0 hf)
        ((hae hf hU hUΩ (le_max_right t₂ T₀)).mono fun q hq => hq.1)
      rw [hfm] at h
      have h1 := (le_self_add.trans le_self_add).trans h
      have h2 := h1.trans (lintegral_mono_set (show shellAuxBox U (Set.Ioo (max t₂ T₀) t₁) J ⊆
        shellAuxBox U (Set.Ioo t₂ t₁) J from fun q hq =>
          ⟨hq.1, ⟨(le_max_left _ _).trans_lt hq.2.1.1, hq.2.1.2⟩, hq.2.2⟩))
      refine le_trans (le_trans ?_ (shellAux_f_coe_ofReal_ge _)) (EReal.coe_ennreal_le_coe_ennreal_iff.2 h2)
      refine EReal.coe_le_coe_iff.2 ?_
      have h3 := (abs_le.1 (hshift hat)).2
      have h4 := (hcorr _ _ (le_max_right t₂ T₀) hat).2
      have h5 : E₀ * (-(Λ ^ 2 / 2 + C₀)) * (1 / max t₂ T₀ - 1 / t₁) * volume.real U =
        -(E₀ * (Λ ^ 2 / 2 + C₀) * (1 / max t₂ T₀ - 1 / t₁) * volume.real U) := by ring
      change m - (Cd + Ck) ≤ E₀ * lU * (t₁ - max t₂ T₀) - E₀ / 2 * κU * Real.log (t₁ / max t₂ T₀) +
        E₀ * (-(Λ ^ 2 / 2 + C₀)) * (1 / max t₂ T₀ - 1 / t₁) * volume.real U
      rw [h5]; linarith
    · have h1 := (abs_le.1 (hsmallm (not_lt.1 hat))).2
      refine le_trans ?_ (EReal.coe_ennreal_nonneg _)
      exact EReal.coe_nonpos.2 (by linarith)
  -- upper bound for the prototype
  have upper : ∃ x : ℝ, 0 ≤ x ∧ x ≤ m + (Cd + Ck) ∧
      ∫⁻ q in shellAuxBox U (Set.Ioo t₂ t₁) J, ENNReal.ofReal (D.shellEnergyDensity R 0 hv q) ≤
        ENNReal.ofReal x + Wv := by
    have hB1 : shellAuxBox Q.disk (Set.Ioo τ (T₀ + 1)) J ⊆ poincareTubeShellChart Q.disk R 0 := by
      rintro q ⟨h1, h2, h3⟩
      refine ⟨⟨⟨h1, hτ.trans h2.1⟩, ?_⟩, by simpa [hJ] using h3⟩
      change 0 < ‖(normalTubeCylinderProjection _).2‖ ∧ ‖(normalTubeCylinderProjection _).2‖ < R
      rw [smoothDensity_projection_norm, ← Real.lt_log_iff_exp_lt hR]
      refine ⟨Real.exp_pos _, ?_⟩
      have := h2.1
      rw [hτdef, one_div, Real.log_inv] at this; linarith
    have hfirst : ∫⁻ q in shellAuxBox Q.disk (Set.Ioo τ (T₀ + 1)) J,
        ENNReal.ofReal (D.shellEnergyDensity R 0 hv q) ≤ ENNReal.ofReal Cout * Wf := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hB1 (hout hv)
      rw [shellAux_f_restrict subset_rfl hτ.le J (hBm _ hΩ.measurableSet _ _)] at h1
      calc _ ≤ ∫⁻ q in shellAuxBox Q.disk (Set.Ioo τ (T₀ + 1)) J, ENNReal.ofReal Cout *
            ENNReal.ofReal (normalTubePerpEnergy hv q + normalTubeParallelEnergy hv q) := by
            refine lintegral_mono_ae ?_
            filter_upwards [h1, ae_restrict_mem (hBm _ hΩ.measurableSet _ _)] with q hq hqB
            rw [← ENNReal.ofReal_mul hCout0]
            exact ENNReal.ofReal_le_ofReal (hq hqB.2.1.2.le)
        _ = ENNReal.ofReal Cout * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr; exact hWfle
    have hcover : shellAuxBox U (Set.Ioo t₂ t₁) J ⊆ shellAuxBox Q.disk (Set.Ioo τ (T₀ + 1)) J ∪
        shellAuxBox U (Set.Ioo (max t₂ T₀) t₁) J := by
      rintro q ⟨h1, h2, h3⟩
      by_cases h : q 2 < T₀ + 1
      · exact Or.inl ⟨hUΩ h1, ⟨h2τ.trans_lt h2.1, h⟩, h3⟩
      · exact Or.inr ⟨h1, ⟨max_lt h2.1 (by linarith [not_lt.1 h]), h2.2⟩, h3⟩
    have hsplit := (lintegral_mono_set (μ := volume) (f := fun q =>
      ENNReal.ofReal (D.shellEnergyDensity R 0 hv q)) hcover).trans (lintegral_union_le _ _ _)
    by_cases hat : max t₂ T₀ < t₁
    · have hSb : ∀ p ∈ Q.disk, ∫⁻ t in Set.Ioo (max t₂ T₀) t₁, shellAuxExc v p t ≤ S := by
        intro p hp
        refine le_trans (lintegral_mono_set (show Set.Ioo (max t₂ T₀) t₁ ⊆ Set.Ioi (Real.log 4) from
          fun t ht => (hT4.trans (le_max_right _ _)).trans_lt ht.1)) ?_
        refine le_trans (le_of_eq ?_) (le_iSup (fun p : Q.disk => ∫⁻ t in Set.Ioi (Real.log 4),
          (normalTubeEnergyExcess v p t).toENNReal) ⟨p, hp⟩)
        refine lintegral_congr fun t => ?_
        rw [shellAuxExc, dite_eq_left hp]
      have h := shellAux_f_upper hΩ hΩv hlm hκm hAm hb hlo hC.le hT1 hell hw hv hE hU hUΩ
        (le_max_right t₂ T₀) hat (D.shellEnergyDensity R 0 hv)
        ((hae hv hU hUΩ (le_max_right t₂ T₀)).mono fun q hq => hq.2) hSb
      have hpb : ∫⁻ q in shellAuxBox U (Set.Ioo (max t₂ T₀) t₁) J,
          ENNReal.ofReal (normalTubeParallelEnergy hv q / (q 2) ^ 2) ≤ Wpar := by
        have h1 := shellAux_f_box_le_prod (fun q => ENNReal.ofReal
          (normalTubeParallelEnergy hv q / (q 2) ^ 2)) hUΩ (a := max t₂ T₀) (b := t₁)
          (hT4.trans (le_max_right t₂ T₀))
        refine h1.trans (le_of_eq (lintegral_congr fun q => ?_))
        simp [normalTubeCylinderPoint]
      have hnn := shellAux_f_model_nonneg hUv hU hUΩ hlm hκm hb hlo hC.le hT1 hell hw hE
        (le_max_right t₂ T₀) hat
      refine ⟨_, hnn, ?_, ?_⟩
      · have h3 := (abs_le.1 (hshift hat)).1
        have h4 := (hcorr _ _ (le_max_right t₂ T₀) hat).2
        change E₀ * lU * (t₁ - max t₂ T₀) - E₀ / 2 * κU * Real.log (t₁ / max t₂ T₀) +
          E₀ * (Λ ^ 2 / 2 + C₀) * (1 / max t₂ T₀ - 1 / t₁) * volume.real U ≤ m + (Cd + Ck)
        linarith
      · refine hsplit.trans ((add_le_add hfirst h).trans ?_)
        have hvU : volume U ≤ volume Q.disk := measure_mono hUΩ
        rw [hWv]
        refine (add_le_add le_rfl (add_le_add (add_le_add le_rfl
          (mul_le_mul' le_rfl hvU)) (mul_le_mul' le_rfl hpb))).trans (le_of_eq ?_)
        rw [add_assoc (ENNReal.ofReal _), add_left_comm (ENNReal.ofReal Cout * Wf)]
        rfl
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · have := (abs_le.1 (hsmallm (not_lt.1 hat))).1; linarith
      · have hemp : shellAuxBox U (Set.Ioo (max t₂ T₀) t₁) J = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro q ⟨-, h2, -⟩; exact hat (h2.1.trans h2.2)
        rw [hemp, Measure.restrict_empty, lintegral_zero_measure, add_zero] at hsplit
        rw [ENNReal.ofReal_zero, zero_add]
        exact (hsplit.trans hfirst).trans le_self_add
  obtain ⟨x, hx0, hxm, hxE⟩ := upper
  have hEvfin : ∫⁻ q in shellAuxBox U (Set.Ioo t₂ t₁) J,
      ENNReal.ofReal (D.shellEnergyDensity R 0 hv q) < ⊤ :=
    hxE.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.2 hWvfin⟩)
  refine ⟨⟨hEvfin, ?_⟩, ?_⟩
  · have hup := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hWvfin⟩) hxE
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hWvfin, ENNReal.toReal_ofReal hx0] at hup
    have hlow := lower v hvm hv
    rw [← EReal.coe_ennreal_toReal hEvfin.ne, EReal.coe_le_coe_iff] at hlow
    rw [abs_le]; constructor <;> linarith
  · intro f hfm hf
    refine ⟨(EReal.coe_le_coe_iff.2 (by linarith)).trans (lower f hfm hf), fun hr => ?_⟩
    have hT2 : T₀ ≤ t₂ := by
      rw [ht₂, one_div, Real.log_inv]
      have := Real.log_le_log hr2 hr
      rw [Real.log_exp] at this; linarith
    have h := shellAux_f_lower hΩ hΩv hlm hκm hAm hb hlo hC.le hc hT1 hell hw hf
      (by rw [hfm]; exact hE) hU hUΩ hT2 h12 (D.shellEnergyDensity R 0 hf)
      ((hae hf hU hUΩ hT2).mono fun q hq => hq.1)
    rw [hfm] at h
    rw [shellAux_f_defect_eq hΩ hU hUΩ (Set.Ioo t₂ t₁)]
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add]
    refine add_le_add (add_le_add ((EReal.coe_le_coe_iff.2 ?_).trans (shellAux_f_coe_ofReal_ge _)) le_rfl)
      le_rfl
    have h4 := (hcorr _ _ hT2 h12).2
    have h5 : E₀ * (-(Λ ^ 2 / 2 + C₀)) * (1 / t₂ - 1 / t₁) * volume.real U =
      -(E₀ * (Λ ^ 2 / 2 + C₀) * (1 / t₂ - 1 / t₁) * volume.real U) := by ring
    change m - (Cd + Ck + Wv.toReal + 1) ≤ E₀ * lU * (t₁ - t₂) - E₀ / 2 * κU * Real.log (t₁ / t₂) +
      E₀ * (-(Λ ^ 2 / 2 + C₀)) * (1 / t₂ - 1 / t₁) * volume.real U
    rw [h5, hm]; linarith