-- lemma_rank_three: the node's text; its module (AwmState.P58_6208ef0f.Dmain_0d6e4079.Nlemma_rank_three_be970b40) was built before module sources were kept,
-- and wraps this text in its imports and the document's header.
open TauCeti Manifold Bundle

open scoped Manifold ContDiff TauCeti.ComplexManifold

/-- The Wirtinger part of a real differential between complex tangent spaces.
`false` selects the complex-linear part and `true` the conjugate-linear part. -/
noncomputable def siuDifferentialPart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (bar : Bool) (L : E →L[ℝ] F) : E → F :=
  fun v => (2⁻¹ : ℂ) • (L v + (if bar then Complex.I else -Complex.I) • L (Complex.I • v))

theorem siuRankThree_eval₂_eq_neg_im {M E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (e : E ≃L[ℂ] (Fin n → ℂ)) (p : M)
    (he : ∀ i j : Fin n,
      let vec := fun idx : Fin n ↦ e.symm (Pi.single idx 1)
      form.eval₂ p (vec i) (vec j) = 0 ∧
      form.eval₂ p (vec i) (Complex.I • vec j) = (if i = j then 1 else 0)) :
    ∀ left right : E, form.eval₂ p left right = -(∑ idx, e left idx * star (e right idx)).im := by
  classical
  let er := e.toLinearEquiv.restrictScalars ℝ
  let formMap : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (form.eval₂ p)
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_add_left ..)
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_smul_left ..)
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_add_right ..)
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_smul_right ..)
  let coordMap : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun left right ↦ ∑ idx, ((er left idx).re * (er right idx).im -
      (er left idx).im * (er right idx).re))
    (by
      intro left other right
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro idx _
      simp only [map_add, Pi.add_apply, Complex.add_re, Complex.add_im]
      ring)
    (by
      intro scale left right
      rw [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro idx _
      simp only [map_smul, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      ring)
    (by
      intro left right other
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro idx _
      simp only [map_add, Pi.add_apply, Complex.add_re, Complex.add_im]
      ring)
    (by
      intro scale left right
      rw [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro idx _
      simp only [map_smul, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      ring)
  suffices hMaps : formMap = coordMap by
    intro left right
    have hEval := LinearMap.congr_fun (LinearMap.congr_fun hMaps left) right
    change form.eval₂ p left right = ∑ idx, ((e left idx).re * (e right idx).im -
      (e left idx).im * (e right idx).re) at hEval
    rw [hEval, Complex.im_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro idx _
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  let basis := (Pi.basis (fun _ : Fin n ↦ Complex.basisOneI)).map er.symm
  have hBasis (idx : Fin n) (part : Fin 2) :
      basis ⟨idx, part⟩ = e.symm (Pi.single idx (Complex.basisOneI part)) := by
    simp only [basis, Module.Basis.map_apply, Pi.basis_apply]
    rfl
  have hCoords (idx jdx : Fin n) (first second : ℂ) :
      (∑ kdx, (((Pi.single idx first : Fin n → ℂ) kdx).re *
          ((Pi.single jdx second : Fin n → ℂ) kdx).im -
        ((Pi.single idx first : Fin n → ℂ) kdx).im *
          ((Pi.single jdx second : Fin n → ℂ) kdx).re)) =
        if idx = jdx then first.re * second.im - first.im * second.re else 0 := by
    rw [Finset.sum_eq_single idx]
    · by_cases hij : idx = jdx <;> simp [hij]
    · intro kdx _ hki
      simp [Pi.single_apply, hki]
    · simp
  let vec := fun idx : Fin n ↦ e.symm (Pi.single idx 1)
  have hRotate (idx : Fin n) : e.symm (Pi.single idx Complex.I) = Complex.I • vec idx := by
    change e.symm (Pi.single idx Complex.I) = Complex.I • e.symm (Pi.single idx 1)
    rw [← map_smul, ← Pi.single_smul]
    simp [smul_eq_mul]
  have hPart (part : Fin 2) : part = 0 ∨ part = 1 := by omega
  apply basis.ext
  rintro ⟨idx, first⟩
  apply basis.ext
  rintro ⟨jdx, second⟩
  change form.eval₂ p (basis ⟨idx, first⟩) (basis ⟨jdx, second⟩) =
    ∑ kdx, ((e (basis ⟨idx, first⟩) kdx).re * (e (basis ⟨jdx, second⟩) kdx).im -
      (e (basis ⟨idx, first⟩) kdx).im * (e (basis ⟨jdx, second⟩) kdx).re)
  simp only [hBasis, ContinuousLinearEquiv.apply_symm_apply, hCoords]
  rcases hPart first with rfl | rfl <;> rcases hPart second with rfl | rfl <;>
    simp only [Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, zero_sub, ite_self, hRotate]
  · exact (he idx jdx).1
  · exact (he idx jdx).2
  · calc
      _ = -form.eval₂ p (vec jdx) (Complex.I • vec idx) :=
        SmoothBundleForm.eval₂_swap form p (Complex.I • vec idx) (vec jdx)
      _ = -(if jdx = idx then 1 else 0) := congrArg Neg.neg (he jdx idx).2
      _ = _ := by by_cases hij : idx = jdx <;> simp [hij, eq_comm]
  · have hInvariant := hform.compatible.invariant p (vec idx) (vec jdx)
    simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hInvariant
    exact hInvariant.trans (he idx jdx).1

theorem siuRankThree_wedge_scale {V : Type*} {k r : ℕ} (scale : ℝ)
    (forms : Fin k → V → ℂ) (w : V → V → ℝ) (frame : Fin (k + 2 * r) → V) :
    siuWedgeWithKahlerPower forms (fun left right ↦ scale * w left right) frame =
      (scale : ℂ) ^ r * siuWedgeWithKahlerPower forms w frame := by
  classical
  simp only [siuWedgeWithKahlerPower, Complex.ofReal_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl ?_)
  intro perm _
  ring

theorem siuRankThree_density_two_smul {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (h : RiemannianMetric (fun y : Y ↦ TangentSpace 𝓘(ℝ, F) y))
    (u : M → Y) (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ)) (p : M) :
    siuCurvatureDensity ((2 : ℝ) • form) h u e b p = siuCurvatureDensity form h u e b p / 4 := by
  have hQuot (num vol : ℂ) :
      ((2 : ℂ) ^ d * num / ((2 : ℂ) ^ (d + 2) * vol)).re = (num / vol).re / 4 := by
    rw [pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num)),
      mul_comm ((2 : ℂ) ^ 2), ← div_div]
    rw [show (2 : ℂ) ^ 2 = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  have hEval : (fun left right : E ↦ ((2 : ℝ) • form).eval₂ p left right) =
      (fun left right : E ↦ 2 * form.eval₂ p left right) :=
    funext fun left ↦ funext fun right ↦ SmoothForm.eval₂_smul (2 : ℝ) form p left right
  have hWedge {k r : ℕ} (forms : Fin k → E → ℂ) (frame : Fin (k + 2 * r) → E) :
      siuWedgeWithKahlerPower forms (fun left right ↦ ((2 : ℝ) • form).eval₂ p left right) frame =
        (2 : ℂ) ^ r * siuWedgeWithKahlerPower forms (fun left right ↦ form.eval₂ p left right)
          frame := by
    rw [hEval]
    exact siuRankThree_wedge_scale 2 forms (fun left right ↦ form.eval₂ p left right) frame
  unfold siuCurvatureDensity
  dsimp only
  simp only [hWedge]
  simp only [mul_left_comm _ ((2 : ℂ) ^ d), ← Finset.mul_sum, ← mul_neg]
  exact hQuot _ _

/-- Vanishing Siu density forces every mixed differential tensor to vanish at a
point of strongly negative curvature. -/
theorem siu_mixedDifferentialTensor_eq_zero_of_density_eq_zero {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (h : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y) (hη : IsSiuKahlerMetric h η)
    (u : M → Y) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ)) (p : M)
    (he : ∀ i j : Fin (d + 2),
      let v := fun k : Fin (d + 2) => e.symm (Pi.single k 1)
      SmoothBundleForm.eval₂ form p (v i) (v j) = 0 ∧
      SmoothBundleForm.eval₂ form p (v i) (Complex.I • v j) = (if i = j then 1 else 0))
    (hR : IsSiuStronglyNegativeAt h b (u p))
    (hQ : siuCurvatureDensity form h u e b p = 0) :
    ∀ i j, siuMixedDifferentialTensor u e b p i j = 0 := by
  classical
  let S := (Finset.univ : Finset (Fin (d + 2) × Fin (d + 2))).filter (fun ij => ij.1 < ij.2)
  let f := fun ij : Fin (d + 2) × Fin (d + 2) =>
    siuCurvatureValue (siuKahlerCurvatureAt h b (u p))
      (siuMixedDifferentialTensor u e b p ij.1 ij.2)
  let scaledForm := (2 : ℝ) • form
  have hScaled : scaledForm.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
    refine ⟨hform.isClosed.smul _, ⟨?_, ?_⟩, hform.nijenhuis_eq_zero⟩
    · intro point left right
      simp only [scaledForm, SmoothForm.eval₂_smul, hform.compatible.invariant point left right]
    · intro point vec hvec
      simpa only [scaledForm, SmoothForm.eval₂_smul, smul_eq_mul] using
        mul_pos (by norm_num : (0 : ℝ) < 2) (hform.compatible.tames point vec hvec)
  have hNormalized (left right : E) : scaledForm.eval₂ p left right =
      -2 * (∑ idx, e left idx * star (e right idx)).im := by
    calc
      _ = 2 * form.eval₂ p left right := SmoothForm.eval₂_smul (2 : ℝ) form p left right
      _ = _ := by
        rw [siuRankThree_eval₂_eq_neg_im form hform e p he, mul_neg, neg_mul]
  have hScaledZero : siuCurvatureDensity scaledForm h u e b p = 0 := by
    change siuCurvatureDensity ((2 : ℝ) • form) h u e b p = 0
    rw [siuRankThree_density_two_smul, hQ, zero_div]
  obtain ⟨c, hc, hsum⟩ :=
    siu_curvatureDensity_eq_neg_sum scaledForm hScaled h η hη u hu e b p hNormalized
  change siuCurvatureDensity scaledForm h u e b p = c * (-(∑ ij ∈ S, f ij)) at hsum
  have hzero : (∑ ij ∈ S, -f ij) = 0 := by
    rw [hScaledZero, ← Finset.sum_neg_distrib] at hsum
    exact ((mul_eq_zero.mp hsum.symm).resolve_left hc.ne')
  have hRnonpos : IsSiuStronglyNonpositiveAt h b (u p) := by
    intro first second third fourth
    by_cases hTensor : siuTestTensor first second third fourth = 0
    · simp [hTensor, siuCurvatureValue]
    · exact (hR first second third fourth hTensor).le
  have hn : ∀ ij ∈ S, 0 ≤ -f ij := fun ij _ =>
    siu_mixedDifferentialTensor_curvature_nonneg h u e b p hRnonpos ij.1 ij.2
  have hzlt : ∀ i j : Fin (d + 2), i < j → siuMixedDifferentialTensor u e b p i j = 0 := by
    intro i j hij
    have hm : (i, j) ∈ S := by simp [S, hij]
    have hv := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero (i, j) hm
    by_contra hz
    have hs : f (i, j) < 0 := by
      unfold f siuMixedDifferentialTensor at *
      exact hR _ _ _ _ hz
    exact (neg_pos.mpr hs).ne' hv
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hzlt i j hij
  · ext a k
    simp [siuMixedDifferentialTensor, siuTestTensor]
  · have hh := hzlt j i hji
    ext a k
    have hh' := congrFun (congrFun hh a) k
    simp only [siuMixedDifferentialTensor, siuTestTensor, Matrix.zero_apply] at hh' ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp hh').symm

/-- At a point of real differential rank at least three, vanishing Siu density
forces one of the two Wirtinger parts of the differential to vanish. -/
theorem siu_partial_or_partialBar_eq_zero_of_density_eq_zero {M Y E F : Type*} {d m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ⊤ Y]
    (form : SmoothTwoForm 𝓘(ℝ, E) M)
    (hform : form.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (h : RiemannianMetric (fun y : Y => TangentSpace 𝓘(ℝ, F) y))
    (η : SmoothTwoForm 𝓘(ℝ, F) Y) (hη : IsSiuKahlerMetric h η)
    (u : M → Y) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (e : E ≃L[ℂ] (Fin (d + 2) → ℂ)) (b : F ≃L[ℂ] (Fin m → ℂ)) (p : M)
    (he : ∀ i j : Fin (d + 2),
      let v := fun k : Fin (d + 2) => e.symm (Pi.single k 1)
      SmoothBundleForm.eval₂ form p (v i) (v j) = 0 ∧
      SmoothBundleForm.eval₂ form p (v i) (Complex.I • v j) = (if i = j then 1 else 0))
    (hR : IsSiuStronglyNegativeAt h b (u p))
    (hQ : siuCurvatureDensity form h u e b p = 0)
    (hrank : 3 ≤ Module.finrank ℝ (LinearMap.range
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u p).toLinearMap)) :
    let L : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u p
    siuDifferentialPart false L = 0 ∨ siuDifferentialPart true L = 0 := by
  classical
  dsimp only
  let L : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u p
  let D : E →L[ℝ] (Fin m → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ)
    (fun y => b (extChartAt 𝓘(ℂ, F) (u p) (u y))) p
  have hD : ∀ v, D v = b (L v) := by
    letI : IsManifold 𝓘(ℝ, F) ⊤ Y :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, F) ⊤ Y)
    let c : Y → F := extChartAt 𝓘(ℝ, F) (u p)
    let br := b.toContinuousLinearMap.restrictScalars ℝ
    have hc : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c (u p) :=
      mdifferentiableAt_extChartAt (mem_chart_source F (u p))
    have hcb : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) c (u p) (ContinuousLinearMap.id ℝ F) := by
      have hh := hc.hasMFDerivAt
      rw [show mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c (u p) = ContinuousLinearMap.id ℝ F from
        mfderiv_extChartAt_self] at hh
      exact hh
    have hh := (br.hasMFDerivAt (x := c (u p))).comp p
      (hcb.comp p (hu.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)
    intro v
    have heq : D = br.comp ((ContinuousLinearMap.id ℝ F).comp L) := hh.mfderiv
    rw [heq]
    rfl
  let v₀ : Fin (d + 2) → E := fun i => e.symm (Pi.single i 1)
  let a := fun i => siuDifferentialPart false D (v₀ i)
  let β := fun i => siuDifferentialPart true D (v₀ i)
  have hentry : ∀ (i j : Fin (d + 2)) (r s : Fin m),
      a i r * star (β j s) = a j r * star (β i s) := by
    have ha (i : Fin (d + 2)) (r : Fin m) :
        (D (v₀ i) r - Complex.I * D (Complex.I • v₀ i) r) / 2 = a i r := by
      simp only [a, siuDifferentialPart, Bool.false_eq_true, ite_false, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      ring
    have hb (i : Fin (d + 2)) (r : Fin m) :
        (D (v₀ i) r + Complex.I * D (Complex.I • v₀ i) r) / 2 = β i r := by
      simp only [β, siuDifferentialPart, ite_true, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    intro i j r s
    have hZ := siu_mixedDifferentialTensor_eq_zero_of_density_eq_zero
      form hform h η hη u hu e b p he hR hQ i j
    have hZrs := congrFun (congrFun hZ r) s
    change ((D (v₀ i) r - Complex.I * D (Complex.I • v₀ i) r) / 2) *
        star ((D (v₀ j) s + Complex.I * D (Complex.I • v₀ j) s) / 2) -
        ((D (v₀ j) r - Complex.I * D (Complex.I • v₀ j) r) / 2) *
        star ((D (v₀ i) s + Complex.I * D (Complex.I • v₀ i) s) / 2) = 0 at hZrs
    simpa only [ha, hb, sub_eq_zero] using hZrs
  have hsmul (bar : Bool) (z : ℂ) (v : E) (r : Fin m) :
      siuDifferentialPart bar D (z • v) r =
        (if bar then star z else z) * siuDifferentialPart bar D v r := by
    have hsplit : ∀ w : E, z • w = z.re • w + z.im • (Complex.I • w) := by
      intro w
      conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      rfl
    have hi : Complex.I • (Complex.I • v) = -v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hDz : ∀ w : E, D (z • w) r = (z.re : ℂ) * D w r + (z.im : ℂ) * D (Complex.I • w) r := by
      intro w
      rw [hsplit, map_add, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have hconj : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
      calc
        star z = star ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := congrArg star (Complex.re_add_im z).symm
        _ = _ := by simp [Complex.star_def, sub_eq_add_neg, mul_comm]
    have hI : D (Complex.I • (z • v)) r = (z.re : ℂ) * D (Complex.I • v) r - (z.im : ℂ) * D v r := by
      rw [smul_comm Complex.I z v, hDz, hi, map_neg]
      simp [sub_eq_add_neg]
    cases bar <;>
      simp only [siuDifferentialPart, Bool.false_eq_true, ite_false, ite_true, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, hI, hDz]
    · conv_rhs => rw [← Complex.re_add_im z]
      linear_combination ((2⁻¹ : ℂ) * (z.im : ℂ) * D (Complex.I • v) r) * Complex.I_mul_I
    · rw [hconj]
      linear_combination ((2⁻¹ : ℂ) * (z.im : ℂ) * D (Complex.I • v) r) * Complex.I_mul_I
  have hexpand (bar : Bool) (v : E) (r : Fin m) :
      siuDifferentialPart bar D v r = ∑ i, (if bar then star (e v i) else e v i) *
        siuDifferentialPart bar D (v₀ i) r := by
    have hv : (∑ i, e v i • v₀ i) = v := by
      apply e.injective
      simp only [map_sum, map_smul, v₀, ContinuousLinearEquiv.apply_symm_apply]
      have hsingle (i : Fin (d + 2)) : e v i • (Pi.single i (1 : ℂ)) = Pi.single i (e v i) := by
        funext j
        by_cases hij : j = i <;> simp [Pi.single_apply, hij]
      simp only [hsingle, Finset.univ_sum_single]
    let P : E →+ (Fin m → ℂ) :=
      { toFun := siuDifferentialPart bar D
        map_zero' := by simp [siuDifferentialPart]
        map_add' := by
          intro x y
          simp only [siuDifferentialPart, smul_add, map_add]
          abel }
    change P v r = _
    conv_lhs => rw [← hv, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => hsmul bar (e v i) (v₀ i) r)
  have hpart (bar : Bool) (hz : ∀ i, siuDifferentialPart bar D (v₀ i) = 0) :
      siuDifferentialPart bar L = 0 := by
    funext v
    apply b.injective
    change b (siuDifferentialPart bar L v) = b 0
    rw [show b (siuDifferentialPart bar L v) = siuDifferentialPart bar D v by
      simp only [siuDifferentialPart, map_smul, map_add, hD], map_zero]
    funext r
    rw [hexpand]
    simp [hz]
  by_cases ha : ∀ i r, a i r = 0
  · exact Or.inl (hpart false (fun i => funext (ha i)))
  by_cases hb : ∀ i s, β i s = 0
  · exact Or.inr (hpart true (fun i => funext (hb i)))
  exfalso
  push Not at ha hb
  obtain ⟨i₀, r₀, ha₀⟩ := ha
  obtain ⟨k, s₀, hb₀⟩ := hb
  have hsk : star (β k s₀) ≠ 0 := fun hs => hb₀ (star_eq_zero.mp hs)
  have hak : a k r₀ ≠ 0 := by
    intro hh
    apply mul_ne_zero ha₀ hsk
    rw [hentry i₀ k r₀ s₀, hh, zero_mul]
  let lam := fun i => star (β i s₀) / star (β k s₀)
  have hA (i : Fin (d + 2)) (r : Fin m) : a i r = lam i * a k r := by
    calc
      a i r = (a i r * star (β k s₀)) / star (β k s₀) := (mul_div_cancel_right₀ _ hsk).symm
      _ = (a k r * star (β i s₀)) / star (β k s₀) := by rw [hentry i k r s₀]
      _ = _ := by simp only [lam, div_eq_mul_inv]; ring
  have hB (i : Fin (d + 2)) (s : Fin m) : β i s = star (lam i) * β k s := by
    have hs : star (β i s) = lam i * star (β k s) := by
      apply mul_left_cancel₀ hak
      rw [← hentry i k r₀ s, hA i r₀]
      ring
    simpa only [star_mul, star_star, mul_comm] using congrArg star hs
  let T : ℂ →ₗ[ℝ] (Fin m → ℂ) :=
    { toFun := fun w r => w * a k r + star w * β k r
      map_add' := by
        intro x y
        funext r
        simp only [Pi.add_apply, star_add, add_mul]
        ring
      map_smul' := by
        intro c x
        funext r
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, star_mul, Complex.star_def,
          Complex.conj_ofReal]
        ring }
  let U : ℂ →ₗ[ℝ] F := (b.symm.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp T
  have hrange : LinearMap.range L.toLinearMap ≤ LinearMap.range U := by
    rintro _ ⟨v, rfl⟩
    let w : ℂ := ∑ i, e v i * lam i
    refine ⟨w, ?_⟩
    apply b.injective
    change b (b.symm (T w)) = b (L v)
    rw [b.apply_symm_apply, ← hD]
    funext r
    change w * a k r + star w * β k r = D v r
    calc
      _ = (∑ i, e v i * a i r) + (∑ i, star (e v i) * β i r) := by
        simp only [w, star_sum, Finset.sum_mul, star_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
        · intro i _
          rw [hA i r]
          ring
        · intro i _
          rw [hB i r]
          ring
      _ = siuDifferentialPart false D v r + siuDifferentialPart true D v r := by
        rw [hexpand false, hexpand true]
        rfl
      _ = _ := by
        simp only [siuDifferentialPart, Bool.false_eq_true, ite_false, ite_true, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul]
        ring
  have hle := (Submodule.finrank_mono hrange).trans U.finrank_range_le
  rw [Complex.finrank_real_complex] at hle
  change 3 ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap) at hrank
  exact (by omega : False)